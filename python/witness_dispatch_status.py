"""
witness_dispatch_status.py -- one-glance status table for all witness_verify_stepbound.py
instances launched by witness_dispatch.py (or by hand, via the nohup block), read
directly from their checkpoint files (progress, cumulative time) and log files (running
vs finished vs halted).

Usage:
    python3 witness_dispatch_status.py
    python3 witness_dispatch_status.py --dir /some/other/folder
    watch -n 30 python3 witness_dispatch_status.py     # auto-refresh every 30s
"""
import argparse
import glob
import json
import os
import re


def fmt_secs(s):
    h = int(s // 3600)
    m = int((s % 3600) // 60)
    return f"{h}h{m:02d}m"


def log_state(log_path):
    """RUNNING / DONE / STOPPED(violation) / no-log, from the log's own tail."""
    if not os.path.exists(log_path):
        return "no log", None
    with open(log_path, "rb") as f:
        f.seek(0, os.SEEK_END)
        size = f.tell()
        f.seek(max(0, size - 4000))
        tail = f.read().decode(errors="replace")
    if "DONE" in tail:
        return "DONE", tail
    if "STOPPING" in tail or "VIOLATION" in tail:
        return "STOPPED (violation/no witness)", tail
    if tail.strip():
        return "running", tail
    return "no output yet", tail


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", type=str, default=os.path.dirname(os.path.abspath(__file__)))
    args = ap.parse_args()

    ckpt_files = sorted(glob.glob(os.path.join(args.dir, "witness_verify_stepbound_*.ckpt")))
    log_files = sorted(glob.glob(os.path.join(args.dir, "instance*.log")))

    # map log -> (start, target) parsed from its own first "new run"/"resuming" line
    log_ranges = {}
    for lp in log_files:
        with open(lp) as f:
            head = f.read(500)
        m = re.search(r"(?:start|next_n)=([\d,]+)\s+target=([\d,]+)", head)
        if m:
            lo = int(m.group(1).replace(",", ""))
            hi = int(m.group(2).replace(",", ""))
            log_ranges[(lo, hi)] = lp

    if not ckpt_files:
        print(f"no witness_verify_stepbound_*.ckpt checkpoints found in {args.dir}")
        return

    print(f"{'range (start..target)':<48} {'progress':>10} {'state':>28} {'total time':>12} "
          f"{'chunks':>8}")
    print("-" * 112)
    pcts = []
    n_running = n_done = n_halted = 0
    for cp in ckpt_files:
        d = json.load(open(cp))
        # same fix as witness_verify_stepbound.py's own progress line: measure over
        # THIS instance's own span (start..target), not raw next_n/target -- the raw
        # ratio is nonsense once an instance's start is a large fraction of its target
        # (true for every slice but the first one dispatch.py hands out).
        span = max(1, d["target"] - d["start"])
        pct = min(100.0, 100 * (d["next_n"] - d["start"]) / span)
        pcts.append(pct)
        rng_label = f"{d['start']:,} .. {d['target']:,}"

        log_path = log_ranges.get((d["start"], d["target"]))
        if log_path is None:
            # fall back: guess by filename order if exact range match failed
            state = "?"
        else:
            state, _ = log_state(log_path)

        if state == "DONE":
            n_done += 1
        elif "STOPPED" in state:
            n_halted += 1
        elif state == "running":
            n_running += 1

        print(f"{rng_label:<48} {pct:>9.6f}% {state:>28} "
              f"{fmt_secs(d['cumulative_seconds']):>12} {d['chunks_done']:>8,}")

    print("-" * 112)
    print(f"instances: {len(ckpt_files)} total -- {n_running} running, {n_done} done, "
          f"{n_halted} stopped (check!)")
    print(f"average progress: {sum(pcts)/len(pcts):.6f}%  "
          f"(the whole march is FINISHED only once every instance shows DONE)")


if __name__ == "__main__":
    main()
