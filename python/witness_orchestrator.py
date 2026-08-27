"""
witness_orchestrator.py -- wave-based orchestrator for witness_verify_stepbound.py, modeled
directly on a wave-based orchestrator design Artur had already built for a separate
prime-generation project. Per Artur, 2026-07-25: "see how I wrote the orchestrator for
generating primes on the h drive, it's somehow done better there."

WHAT THAT DESIGN DOES BETTER THAN witness_dispatch.py's one-shot split:
  - witness_dispatch.py hands each of N instances one HUGE, fixed contiguous slice of
    the whole range and gets out of the way. If per-unit cost isn't perfectly flat
    across magnitude (it isn't -- later slices need bigger base prefixes, sqrt(n)
    grows), some instances finish long before others, leaving cores idle while
    stragglers grind on. There's also no single "is this still alive" view -- N
    background processes/terminals to manage and reconcile by hand (this is exactly
    what produced the confusing per-instance percentage table earlier today).
  - That design instead runs ONE long-lived orchestrator process that repeatedly
    launches a bounded "wave" of INSTANCE workers, each covering a small fixed packet,
    waits for the WHOLE wave to finish, reports one throughput/ETA number for the whole
    job, and launches the next wave -- self-balancing (a wave only advances once every
    worker in it is done, so no slice can silently starve the others), self-reporting
    (one number, not N logs to reconcile), and trivially resumable (the only state that
    matters is "next packet start").

This script does the same thing for witness_verify_stepbound.py: instead of a handful of
huge, independent, multi-week background instances, it runs continuously, dispatching
--packet-size-wide packets across --instances parallel worker processes per wave, one
wave after another, until --target is reached -- or a worker reports a StepBound/
Goldbach violation, in which case the whole orchestrator stops immediately and prints
the offending packet's own tail output.

HONEST NUMBER, UNCHANGED BY THIS REDESIGN: this makes the run more efficient and far
easier to manage, but does not change the underlying arithmetic from earlier today -- at
the best measured single-instance throughput, exhaustively reaching n~4.1e18 is order
~32,000 single-threaded-years / ~1,300 years even at 24-way parallelism. This
orchestrator is the right tool if you want to let it run indefinitely and see how far it
gets, or if you pick a much closer, actually-reachable --target; it does not make
4.1e18 itself reachable.

Usage:
    python3 witness_orchestrator.py --start 6002700000002 --target 4100000000000000000 \\
        --instances 12 --packet-size 2000000000
    (--start is required on a fresh run -- 2026-08-06: the disk prime warehouse this used
    to default off of is gone, base is generated on the fly via primesieve, see
    prime_source_primesieve.py. Ctrl+C between waves is safe -- resumes from the last
    completed packet boundary; state file: witness_orchestrator_state.json, next to this script)
"""
import argparse
import json
import math
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
WORKER = os.path.join(HERE, "witness_verify_stepbound.py")
PACKET_DIR = os.path.join(HERE, "orchestrator_packets")
STATE_FILE_DEFAULT = os.path.join(HERE, "witness_orchestrator_state.json")

DEFAULT_TARGET = 4_100_000_000_000_000_000
DEFAULT_INSTANCES = 8
DEFAULT_PACKET_SIZE = 2_000_000_000  # ~10 internal chunks/packet at the default chunk-width
# MEMORY FIX 2026-07-25: was 200_000_000, same as the single-instance orchestrator's
# default. That's fine for ONE process, but each witness_verify_stepbound.py instance
# independently loads its own copy of the prime base (~1.2-2.5GB peak while loading)
# PLUS several chunk-width-sized working arrays (roughly ~15-20 bytes per n at
# chunk-width, after the int32/float32 fix in witness_verify_stepbound.py's own
# StepBound check) -- at 200_000_000 that's several GB per instance, and 12 instances
# starting together (as happened in the real run that got SIGTERM'd/"Terminated") can
# spike well past whatever RAM the machine/WSL VM has. 20_000_000 (10x smaller) cuts
# per-instance peak roughly 10x on the working-array side, at the cost of the base
# being "touched" 10x more often per packet (marking cost was shown to be sub-dominant
# vs the per-prime-check fixed cost at these widths, so the wall-clock cost of this
# tradeoff is real but modest -- see the chunk-width benchmarking earlier the same
# day). Raise this back up if you have RAM to spare and want to trade it for speed.
DEFAULT_CHUNK_WIDTH = 20_000_000

sys.path.insert(0, HERE)
from witness_dispatch import build_shared_cascade  # noqa: E402


def fmt_secs(s):
    h = int(s // 3600)
    m = int((s % 3600) // 60)
    return f"{h}h{m:02d}m"


def load_state(path):
    if os.path.exists(path):
        with open(path) as f:
            return json.load(f)
    return None


def save_state(path, state):
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(state, f)
    os.replace(tmp, path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--start", type=int, default=None)
    ap.add_argument("--target", type=int, default=DEFAULT_TARGET)
    ap.add_argument("--instances", type=int, default=DEFAULT_INSTANCES)
    ap.add_argument("--packet-size", type=int, default=DEFAULT_PACKET_SIZE)
    ap.add_argument("--chunk-width", type=int, default=DEFAULT_CHUNK_WIDTH)
    ap.add_argument("--state-file", type=str, default=STATE_FILE_DEFAULT)
    args = ap.parse_args()

    state = load_state(args.state_file)
    if state is None:
        if args.start is None:
            print("[orchestrator] no state in --state-file and no --start -- without the "
                  "disk warehouse (removed 2026-08-06) there's no longer a way to infer a "
                  "default starting point, pass --start explicitly.", flush=True)
            sys.exit(1)
        start = args.start
        if start % 2 != 0:
            start += 1
        state = {
            "next_packet": start, "target": args.target,
            "instances": args.instances, "packet_size": args.packet_size,
            "chunk_width": args.chunk_width,
            "cumulative_seconds": 0.0, "waves_done": 0, "packets_done": 0,
        }
        print(f"[orchestrator] new run: start={start:,}  target={args.target:,}  "
              f"instances={args.instances}  packet={args.packet_size:,}", flush=True)
    else:
        print(f"[orchestrator] resuming {args.state_file}: next_packet={state['next_packet']:,}  "
              f"target={state['target']:,}  cumulative time="
              f"{fmt_secs(state['cumulative_seconds'])}  "
              f"waves={state['waves_done']:,}  packets={state['packets_done']:,}", flush=True)

    target = state["target"]
    instances = state["instances"]
    packet_size = state["packet_size"]
    chunk_width = state["chunk_width"]

    cascade_path = os.path.join(HERE, f"witness_cascade_shared_to_{target}.json")
    build_shared_cascade(target, cascade_path)

    os.makedirs(PACKET_DIR, exist_ok=True)

    # rough per-instance peak memory estimate (base load spike + chunk-width-sized
    # working arrays) -- printed so a bad instances*chunk_width combo is visible BEFORE
    # committing, not discovered via a "Terminated" kill like the 12-instance run today.
    # 2026-08-06: base is now generated via primesieve rather than read off disk, so the
    # prime count is estimated via the prime number theorem (pi(x) ~ x/ln(x)) instead of
    # summing warehouse file spans -- same "order-of-magnitude, not a hard limit" caveat.
    required_base_max = math.isqrt(target) + 1
    approx_base_count = (required_base_max / math.log(required_base_max)
                          if required_base_max > 2 else 1)
    base_bytes = approx_base_count * 8
    base_gb_per_instance = max(0.1, base_bytes / 1e9)
    working_gb_per_instance = chunk_width * 20 / 1e9  # ~20 bytes/n, post int32/float32 fix
    peak_gb_per_instance = base_gb_per_instance * 2 + working_gb_per_instance  # x2 for the
    # transient uint64->int64 copy during np.fromfile().astype() at load time
    total_peak_gb = peak_gb_per_instance * instances
    print(f"[orchestrator] estimated peak memory: ~{peak_gb_per_instance:.1f}GB/instance x "
          f"{instances} = ~{total_peak_gb:.1f}GB total (a rough estimate -- if this comes "
          f"close to the machine's RAM/WSL limit, reduce --instances or "
          f"--chunk-width before running)", flush=True)

    print(f"\n[orchestrator] START -- {instances} parallel instances, packet "
          f"{packet_size:,}, chunk_width {chunk_width:,}\n", flush=True)

    try:
        while state["next_packet"] <= target:
            t_wave0 = time.time()
            wave_start = state["next_packet"]
            wave_workers = []

            for _ in range(instances):
                s = state["next_packet"]
                if s > target:
                    break
                e = min(target, s + packet_size - 1)
                if e % 2 != 0:
                    e -= 1
                if e < s:
                    break
                ckpt = os.path.join(PACKET_DIR, f"packet_{s}_{e}.ckpt")
                log_path = os.path.join(PACKET_DIR, f"packet_{s}_{e}.log")
                log_f = open(log_path, "w")
                cmd = ["python3", WORKER, "--start", str(s), "--target", str(e),
                       "--chunk-width", str(chunk_width),
                       "--checkpoint", ckpt, "--cascade-file", cascade_path]
                p = subprocess.Popen(cmd, stdout=log_f, stderr=subprocess.STDOUT)
                wave_workers.append({"s": s, "e": e, "proc": p, "log": log_path,
                                      "log_f": log_f})
                state["next_packet"] = e + 2

            if not wave_workers:
                break

            violation = False
            for w in wave_workers:
                rc = w["proc"].wait()
                w["log_f"].close()
                if rc != 0:
                    violation = True
                    print(f"\n[orchestrator] !!!! PACKET [{w['s']:,},{w['e']:,}] FINISHED "
                          f"WITH AN ERROR (code {rc}) -- likely a WitnessStepBound "
                          f"violation or a missing witness. Last lines from "
                          f"{w['log']}:", flush=True)
                    with open(w["log"]) as lf:
                        lines = lf.readlines()
                    print("".join(lines[-15:]), flush=True)

            wave_elapsed = time.time() - t_wave0
            state["waves_done"] += 1
            state["packets_done"] += len(wave_workers)
            state["cumulative_seconds"] += wave_elapsed
            save_state(args.state_file, state)

            if violation:
                print(f"\n[orchestrator] STOPPING -- at least one packet in this "
                      f"wave reported a violation. State saved, check the packet above "
                      f"before resuming.", flush=True)
                sys.exit(1)

            done_span = state["next_packet"] - wave_start
            rate = done_span / wave_elapsed if wave_elapsed > 0 else 0
            remaining = max(0, target - state["next_packet"])
            eta = remaining / rate if rate > 0 else 0
            print(f"[orchestrator] wave {state['waves_done']:,} finished: "
                  f"{wave_start:,} -> {state['next_packet']:,} "
                  f"({len(wave_workers)} packets, {wave_elapsed:.1f}s), "
                  f"rate={rate:,.0f} units/s, ETA={fmt_secs(eta)}, "
                  f"cumulative time so far={fmt_secs(state['cumulative_seconds'])}",
                  flush=True)

    except KeyboardInterrupt:
        print(f"\n[orchestrator] interrupted between waves -- state saved "
              f"(next_packet={state['next_packet']:,}). Run the same command to "
              f"resume.", flush=True)
        return

    print(f"\n[orchestrator] DONE -- the whole range up to {target:,} has been verified. "
          f"Total time: {fmt_secs(state['cumulative_seconds'])}", flush=True)


if __name__ == "__main__":
    main()
