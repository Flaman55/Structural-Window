"""
witness_dispatch.py -- splits a range [--from, --to] into N independent instances of
witness_verify_stepbound.py, each a fully separate OS process with its own checkpoint,
no shared runtime state, no interpreter-level threading overhead. Per Artur (2026-07-25):
"an orchestrator that splits into instances and we assign threads to the instances, no
interpreter overhead from threading, the process is completely independent between
ranges, the ability to run more instances than threads, the ability to run on multiple
PCs."

WHY SEPARATE PROCESSES, NOT THREADS: witness_verify_stepbound.py is numpy-vectorized --
the actual heavy lifting (sieve marking, array ops) already releases the GIL inside
numpy's C code, so Python threads WOULD parallelize the compute reasonably well in
principle. But separate processes have three properties threads don't: (1) truly zero
interpreter coordination overhead -- no shared state, no GIL contention of any kind,
(2) a hard crash or memory issue in one instance can't touch any other, (3) an instance
is just a command line -- it can run on this machine, a second WSL machine, a friend's
PC, anywhere with a copy of this folder and libprimesieve (2026-08-06: no longer needs
access to a shared prime warehouse -- see prime_source_primesieve.py). None of that is
available from a thread pool inside one process.

WHY ONE SHARED CASCADE FILE: every instance needs the cascade (anchor/top sequence)
from k=0 up through ITS OWN target, because WitnessStepBound's ceiling for a given n
depends on n's cascade step k, which depends on the whole history of anchors before it
-- there is no way to start the cascade "in the middle." Computing it independently in
every instance would be correct but wasteful (redundant work, and the later steps --
once anchors exceed the warehouse's own coverage -- are not free, each one costs
roughly as much as one witness-search chunk). So this script builds the cascade ONCE,
for the highest --to needed across all instances, and every instance loads it via
--cascade-file instead of rebuilding it.

RANGE SPLIT: N sub-ranges of equal width (simplest fair split -- per-unit-width cost is
close to flat once each instance's own base subset is loaded, see
witness_scan7_orchestrator.py's chunk-width benchmarking from earlier the same day).
Boundaries are rounded to even numbers.

Usage:
    # just print the N commands -- run them yourself, in N terminals, on N machines,
    # however you like:
    python3 witness_dispatch.py --from 6002700000002 --to 4100000000000000000 --instances 8

    # or let this script spawn them locally as background processes (stdout/stderr to
    # per-instance log files you can `tail -f`):
    python3 witness_dispatch.py --from 6002700000002 --to 4100000000000000000 \\
        --instances 8 --launch-local

    # check on locally-launched instances later:
    python3 witness_dispatch.py --status
"""
import argparse
import json
import math
import os
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from witness_verify_stepbound import build_cascade
import prime_source_primesieve

HERE = os.path.dirname(os.path.abspath(__file__))
WORKER_SCRIPT = os.path.join(HERE, "witness_verify_stepbound.py")
LAUNCH_LOG_INDEX = os.path.join(HERE, "witness_dispatch_launched.json")


def split_range(lo, hi, n_instances):
    lo = lo if lo % 2 == 0 else lo + 1
    hi = hi if hi % 2 == 0 else hi - 1
    total = hi - lo
    piece = total // n_instances
    ranges = []
    cur = lo
    for i in range(n_instances):
        piece_hi = hi if i == n_instances - 1 else cur + piece
        if piece_hi % 2 != 0:
            piece_hi -= 1
        ranges.append((cur, piece_hi))
        cur = piece_hi + 2
    return ranges


def build_shared_cascade(target, cascade_path):
    if os.path.exists(cascade_path):
        with open(cascade_path) as f:
            casc = json.load(f)
        if casc["tops"][-1] >= target:
            print(f"[dispatch] using the existing shared cascade {cascade_path} "
                  f"({len(casc['anchors'])} steps, top={casc['tops'][-1]:,})", flush=True)
            return cascade_path
        print(f"[dispatch] existing cascade too short (top={casc['tops'][-1]:,} < "
              f"target={target:,}) -- recomputing from scratch", flush=True)

    required_base_max = math.isqrt(target) + 1
    print(f"[dispatch] generating the base for the shared cascade via primesieve "
          f"(up to sqrt(target)={required_base_max:,}, no disk warehouse)...", flush=True)
    t0 = time.time()
    full_base = prime_source_primesieve.generate_primes_up_to(required_base_max)
    print(f"[dispatch] base ready: {len(full_base):,} numbers in {time.time()-t0:.1f}s, "
          f"building the cascade up to target={target:,}...", flush=True)
    t0 = time.time()
    anchors, tops = build_cascade(target, full_base)
    with open(cascade_path, "w") as f:
        json.dump({"anchors": anchors, "tops": tops}, f)
    print(f"[dispatch] shared cascade ready: {len(anchors)} steps in "
          f"{time.time()-t0:.1f}s, saved to {cascade_path}", flush=True)
    return cascade_path


def instance_command(lo, hi, cascade_path, chunk_width):
    ckpt = os.path.join(HERE, f"witness_verify_stepbound_{lo}_{hi}.ckpt")
    cmd = [
        "python3", WORKER_SCRIPT,
        "--start", str(lo), "--target", str(hi),
        "--chunk-width", str(chunk_width),
        "--checkpoint", ckpt,
        "--cascade-file", cascade_path,
    ]
    return cmd, ckpt


def show_status():
    if not os.path.exists(LAUNCH_LOG_INDEX):
        print("[dispatch] no locally launched instances registered "
              f"({LAUNCH_LOG_INDEX} does not exist).")
        return
    with open(LAUNCH_LOG_INDEX) as f:
        launched = json.load(f)
    for entry in launched:
        pid = entry["pid"]
        alive = os.path.exists(f"/proc/{pid}")
        state = "RUNNING" if alive else "finished/not found"
        ckpt_info = ""
        if os.path.exists(entry["checkpoint"]):
            with open(entry["checkpoint"]) as cf:
                c = json.load(cf)
            ckpt_info = (f"next_n={c['next_n']:,} / target={c['target']:,} "
                         f"({100*c['next_n']/c['target']:.6f}%), "
                         f"time={c['cumulative_seconds']:.0f}s")
        print(f"  pid={pid:>7}  [{state:>25}]  range=[{entry['lo']:,},{entry['hi']:,}]  "
              f"log={entry['log']}  {ckpt_info}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--from", dest="range_from", type=int, default=None)
    ap.add_argument("--to", dest="range_to", type=int, default=None)
    ap.add_argument("--instances", type=int, default=None)
    ap.add_argument("--chunk-width", type=int, default=200_000_000)
    ap.add_argument("--launch-local", action="store_true",
                     help="launch the instances locally as background processes "
                          "(without this, the script only prints ready-to-copy commands -- "
                          "for the same machine in other terminals, or for other PCs)")
    ap.add_argument("--status", action="store_true",
                     help="show the status of instances launched locally via --launch-local")
    args = ap.parse_args()

    if args.status:
        show_status()
        return

    if args.range_from is None or args.range_to is None or args.instances is None:
        print("usage: --from LO --to HI --instances N [--launch-local]  or  --status")
        sys.exit(1)

    cascade_path = os.path.join(HERE, f"witness_cascade_shared_to_{args.range_to}.json")
    build_shared_cascade(args.range_to, cascade_path)

    ranges = split_range(args.range_from, args.range_to, args.instances)
    print(f"\n[dispatch] {args.instances} instances, range [{args.range_from:,}, "
          f"{args.range_to:,}] split into:", flush=True)
    for lo, hi in ranges:
        print(f"  [{lo:,}, {hi:,}]  (width {hi-lo:,})")

    commands = []
    for lo, hi in ranges:
        cmd, ckpt = instance_command(lo, hi, cascade_path, args.chunk_width)
        commands.append((lo, hi, cmd, ckpt))

    if not args.launch_local:
        print("\n[dispatch] commands to run (copy each into your own "
              "terminal/machine):\n")
        for lo, hi, cmd, ckpt in commands:
            print(" ".join(f'"{c}"' if " " in c else c for c in cmd))
            print()
        return

    launched = []
    for lo, hi, cmd, ckpt in commands:
        log_path = os.path.join(HERE, f"witness_instance_{lo}_{hi}.log")
        log_f = open(log_path, "w")
        proc = subprocess.Popen(cmd, stdout=log_f, stderr=subprocess.STDOUT,
                                 start_new_session=True)
        launched.append({"pid": proc.pid, "lo": lo, "hi": hi,
                          "log": log_path, "checkpoint": ckpt})
        print(f"[dispatch] launched pid={proc.pid} range=[{lo:,},{hi:,}] "
              f"log={log_path}", flush=True)

    with open(LAUNCH_LOG_INDEX, "w") as f:
        json.dump(launched, f)

    print(f"\n[dispatch] all {len(launched)} instances launched in the background. "
          f"Check status: python3 witness_dispatch.py --status")
    print(f"Watch a specific one: tail -f <log>")


if __name__ == "__main__":
    main()
