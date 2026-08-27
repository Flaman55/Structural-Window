"""
witness_scan6_monitor.py -- external, zero-cost progress monitor for
witness_scan6_diskprimes.py. Does NOT touch the running process and does NOT change
ANYTHING in its loop -- it only reads the finished checkpoint file
(witness_scan6_N<N>.ckpt), which the main script already writes (atomically,
write-tmp+os.replace) after EVERY completed work unit, so reading it is always safe
(it will never land on a half-written file).

The monitoring loop computes its own rate: every --interval seconds it reads the
checkpoint, remembers (time, number of completed chunks), and from the DIFFERENCE
against the previous read computes chunks/min and ETA -- all the overhead sits in
this separate process, zero extra conditions or time measurements added to the hot
loop of the actual counting script.

Usage (in a second terminal, alongside a running witness_scan6_diskprimes.py):
    python3 witness_scan6_monitor.py --n 6000000000000 --total-chunks 10915
    # default checkpoint: witness_scan6_N<N>.ckpt (same default as in the main script)
    # --total-chunks: paste the number from the "[main] NNNN file-aligned work units."
    #   line printed by the main script at startup; without it the monitor only shows
    #   raw counts (no %/ETA)
    # --interval 60  -- how often to refresh, in seconds (default 60)
"""
import argparse
import os
import pickle
import time
import sys
from datetime import datetime

# Must match witness_scan6_diskprimes.py's DEFAULT_CKPT_DIR exactly, so the monitor finds
# the checkpoint without you having to pass --checkpoint by hand on either side.
DEFAULT_CKPT_DIR = os.environ.get(
    "WITNESS_SCAN6_CKPT_DIR",
    os.path.join(os.path.expanduser("~"), ".witness_scan6_ckpt"),
)


def load_ckpt(path):
    try:
        mtime = os.path.getmtime(path)
        with open(path, "rb") as f:
            return pickle.load(f), mtime
    except (FileNotFoundError, EOFError, pickle.UnpicklingError):
        return None, None


def fmt_eta(seconds):
    if seconds is None or seconds != seconds or seconds < 0:  # NaN/negative guard
        return "?"
    h = int(seconds // 3600)
    m = int((seconds % 3600) // 60)
    return f"{h}h{m:02d}m"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True,
                     help="the same --n given to witness_scan6_diskprimes.py "
                          "(only used to compute the default checkpoint name)")
    ap.add_argument("--checkpoint", type=str, default=None,
                     help="explicit checkpoint path -- only if the main script was also "
                          "given an explicit --checkpoint; normally leave blank")
    ap.add_argument("--checkpoint-dir", type=str, default=DEFAULT_CKPT_DIR,
                     help=f"must match the main script's --checkpoint-dir "
                          f"(default is the same: {DEFAULT_CKPT_DIR})")
    ap.add_argument("--total-chunks", type=int, default=None,
                     help="the number from '[main] NNNN file-aligned work units.' in the "
                          "main script's log -- without it there's no %%/ETA")
    ap.add_argument("--interval", type=float, default=20.0,
                     help="how often to refresh, in seconds (default 20)")
    args = ap.parse_args()

    ckpt_path = args.checkpoint or os.path.join(args.checkpoint_dir, f"witness_scan6_N{args.n}.ckpt")
    total = args.total_chunks

    print(f"[monitor] watching {ckpt_path} every {args.interval:.0f}s "
          f"(Ctrl+C to stop, main process untouched)", flush=True)

    prev_t = None
    prev_p1 = None
    prev_p2 = None

    while True:
        now = time.time()
        ts = datetime.now().strftime("%H:%M:%S")
        ckpt, mtime = load_ckpt(ckpt_path)

        if ckpt is None:
            print(f"[{ts}] waiting for the first checkpoint ({ckpt_path} doesn't exist yet)...",
                  flush=True)
        else:
            p1_done = len(ckpt["pass1_done"])
            p1_complete = ckpt.get("pass1_complete", False)
            p2_done = len(ckpt["pass2_done"])

            phase = "PASS2" if p1_complete else "PASS1"
            done = p2_done if p1_complete else p1_done

            age = now - mtime
            age_str = f"  (file is {age:.0f}s old)" if age > args.interval * 1.5 else ""

            rate_str = ""
            eta_str = ""
            if total:
                pct = 100.0 * done / total
                extra = f" ({pct:5.1f}%)"
            else:
                extra = ""

            prev_done = prev_p2 if p1_complete else prev_p1
            if prev_t is not None and prev_done is not None:
                dt = now - prev_t
                ddone = done - prev_done
                if dt > 0 and ddone >= 0:
                    rate = ddone / dt * 60.0  # chunks/min
                    rate_str = f"  rate={rate:6.1f} chunks/min"
                    if ddone == 0:
                        rate_str += "  <- NO CHANGE since the last read"
                    if total and rate > 0:
                        remaining = total - done
                        eta_sec = remaining / (ddone / dt) if ddone > 0 else None
                        eta_str = f"  ETA(this phase)={fmt_eta(eta_sec)}"

            print(f"[{ts}] {phase}: {done}/{total if total else '?'}{extra}"
                  f"{rate_str}{eta_str}{age_str}", flush=True)

            prev_p1, prev_p2, prev_t = p1_done, p2_done, now

        time.sleep(args.interval)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print("\n[monitor] stopped.")
        sys.exit(0)
