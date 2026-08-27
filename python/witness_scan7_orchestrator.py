"""
witness_scan7_orchestrator.py -- systematic, checkpointed, resumable Goldbach witness
verification march from --start up to a target boundary, using the trial-division sieve
mechanism from witness_scan7_bigbase.py (validated 2026-07-25 against sympy ground truth,
and against real hardware: two live runs at n~5e12 and n~6.0027e12 both found a witness
for 100% of 500,001 tested even n in ~18-19s each).

SUPERSEDED (2026-07-25) by witness_verify_stepbound.py, which checks the precise
WitnessStepBound ceiling per cascade step rather than this script's flat WITNESS_CAP --
kept and maintained for its independent verification value, but witness_verify_
stepbound.py is the tool of record for new runs (see that script's own module docstring).

DEFAULT TARGET: 4.1e18, a safety margin above the most recent documented Goldbach-
verification record found 2026-07-25 -- Oliveira e Silva's original 4e18 (2013),
extended by the crowdsourced Gridbach project to ~4.00047e18 as of December 2025
(https://medium.com/@jay_gridbach/... ; a cited Dec-2025 figure of
4,000,470,667,200,000,000). Gridbach is an actively running crowdsourced project, so the
live number may have moved further since -- check https://app.gridbach.com/frontier for
the current exact figure and pass --target explicitly if you want to match it precisely
rather than rely on this script's margin.

BASE SOURCE (2026-08-06): originally loaded once at startup from the prime warehouse
(sqrt(4.1e18) =~ 2.02e9, which used to be entirely covered by the warehouse's first file
alone). The warehouse has since been deleted -- base is now generated once via primesieve
instead (prime_source_primesieve.generate_primes_up_to()), same "load once, reuse for
every chunk" shape, zero disk I/O, no per-chunk regeneration. --start no longer has an
implicit warehouse-coverage-based default (there is no more warehouse to measure from),
so it is now a required argument on a fresh run (no checkpoint yet).

CHECKPOINTING: after every chunk, atomically (temp+os.replace) saves the next starting
n, running totals, and CUMULATIVE elapsed wall-clock seconds ACROSS ALL RUNS of this
script (not just the current process) -- so stopping and restarting (Artur, 2026-07-25:
"I'll just turn it on and off as I like") keeps an honest running total of real compute time spent, and the
final summary reports that total. NOTE: --target and --chunk-width are only read on the
very first run (no checkpoint yet) -- they get locked into the checkpoint file after
that, so all chunks in one march stay the same size. To change them, delete the
checkpoint and start over.

If a chunk of even numbers ever comes back with NO witness under WITNESS_CAP, the script
stops immediately rather than silently continuing -- that would be either a genuine
Goldbach counterexample (extraordinarily unlikely) or a signal to raise WITNESS_CAP.

Usage:
    python3 witness_scan7_orchestrator.py --start 6002700000002 --target 4100000000000000000 --chunk-width 200000000
    (Ctrl+C any time -- safe, resumes exactly where it left off on the next run of the
    same command; checkpoint file default: witness_scan7_orchestrator.ckpt)
"""
import argparse
import json
import math
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prime_source_primesieve  # noqa: E402

WITNESS_CAP = 200_000
DRUM_SIZE = 2_000
INT64_SAFE = 1 << 62
DEFAULT_TARGET = 4_100_000_000_000_000_000  # see module docstring
DEFAULT_CHUNK_WIDTH = 200_000_000
CKPT_PATH_DEFAULT = "witness_scan7_orchestrator.ckpt"


def sieve_window_bigbase(lo, hi, prime_blocks, alive=None):
    window_size = hi - lo
    if alive is None:
        alive = np.ones(window_size, dtype=bool)
    for block in prime_blocks:
        n = len(block)
        for start in range(0, n, DRUM_SIZE):
            drum = block[start:start + DRUM_SIZE]
            kotwica = int(drum[0])
            if kotwica < 2:
                for p in drum.tolist():
                    if p < 2:
                        continue
                    off = (-lo) % p
                    if lo + off == p:
                        # BUG FIXED 2026-07-25: skip marking p itself as composite when
                        # the window's lo is small enough to coincide with a base prime
                        # (see witness_verify_stepbound.py's cascade construction for
                        # where this actually bites -- doesn't affect this script's own
                        # witness-search windows, which are always far above the base's
                        # own magnitude, but fixed here too for consistency/reuse).
                        off += p
                    if off < window_size:
                        alive[off::p] = False
                continue
            N, R = divmod(lo, kotwica)
            if N < INT64_SAFE:
                deltas = (drum - kotwica).astype(np.int64)
                beben = drum.astype(np.int64)
                N64 = np.int64(N)
                R64 = np.int64(R)
                N_mod = N64 % beben
                poprawka = (N_mod * deltas) % beben
                res = (R64 - poprawka) % beben
                offsets = (beben - res) % beben
            else:
                offsets = np.array([(-lo) % int(p) for p in drum.tolist()], dtype=np.int64)
            for i in range(len(drum)):
                off = int(offsets[i])
                p = int(drum[i])
                if lo + off == p:
                    off += p
                if off < window_size:
                    alive[off::p] = False
    return alive


def load_checkpoint(path):
    if os.path.exists(path):
        with open(path) as f:
            return json.load(f)
    return None


def save_checkpoint(path, state):
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(state, f)
    os.replace(tmp, path)


def fmt_secs(s):
    h = int(s // 3600)
    m = int((s % 3600) // 60)
    sec = s % 60
    return f"{h}h{m:02d}m{sec:04.1f}s"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--start", type=int, default=None,
                     help="starting n (required on a fresh run -- without the disk "
                          "warehouse, removed 2026-08-06, there's no longer a default "
                          "value 'just past the warehouse's reach')")
    ap.add_argument("--target", type=int, default=DEFAULT_TARGET,
                     help=f"target n (default {DEFAULT_TARGET:,} -- a margin above the "
                          f"documented Gridbach record from December 2025; check "
                          f"https://app.gridbach.com/frontier for the current value)")
    ap.add_argument("--chunk-width", type=int, default=DEFAULT_CHUNK_WIDTH)
    ap.add_argument("--checkpoint", type=str, default=CKPT_PATH_DEFAULT)
    args = ap.parse_args()

    ckpt = load_checkpoint(args.checkpoint)
    if ckpt is None:
        if args.start is None:
            print("[main] no checkpoint and no --start -- without the disk warehouse "
                  "(removed 2026-08-06) there's no longer a way to infer a default "
                  "starting point, pass --start explicitly.", flush=True)
            sys.exit(1)
        start = args.start
        if start % 2 != 0:
            start += 1
        ckpt = {
            "start": start,
            "next_n": start,
            "target": args.target,
            "chunk_width": args.chunk_width,
            "n_checked": 0,
            "n_with_witness": 0,
            "min_witness": None,
            "max_witness": 0,
            "sum_witness": 0,
            "cumulative_seconds": 0.0,
            "chunks_done": 0,
        }
        print(f"[main] new run: start={start:,}  target={args.target:,}  "
              f"chunk_width={args.chunk_width:,}", flush=True)
    else:
        print(f"[main] resuming from checkpoint {args.checkpoint}: "
              f"next_n={ckpt['next_n']:,}  target={ckpt['target']:,}  "
              f"cumulative time so far={fmt_secs(ckpt['cumulative_seconds'])}  "
              f"chunks_done={ckpt['chunks_done']:,}", flush=True)
        # chunk-width is safe to change between runs (each chunk's boundaries are only
        # ever derived from "next_n" + the CURRENT chunk_width, nothing structural
        # depends on it staying fixed) -- so honor --chunk-width if explicitly passed
        # again on a resume, instead of forever locking in whatever the first run used.
        if args.chunk_width != DEFAULT_CHUNK_WIDTH and args.chunk_width != ckpt["chunk_width"]:
            print(f"[main] changing chunk_width: {ckpt['chunk_width']:,} -> "
                  f"{args.chunk_width:,}", flush=True)
            ckpt["chunk_width"] = args.chunk_width

    target = ckpt["target"]
    chunk_width = ckpt["chunk_width"]

    required_base_max = math.isqrt(target) + 1
    print(f"[main] base: generating via primesieve up to sqrt(target)={required_base_max:,} "
          f"(no disk warehouse)", flush=True)

    t_load0 = time.time()
    base = prime_source_primesieve.generate_primes_up_to(required_base_max)
    print(f"[main] base generated ONCE into memory: {len(base):,} primes "
          f"in {time.time() - t_load0:.1f}s (reused for every chunk, no "
          f"repeated I/O)", flush=True)

    base_blocks = [base]
    small_primes = base[base <= WITNESS_CAP]

    run_start_time = time.time()
    try:
        while ckpt["next_n"] <= target:
            n_lo = ckpt["next_n"]
            n_hi = min(target, n_lo + chunk_width - 1)
            if n_hi % 2 != 0:
                n_hi -= 1

            window_lo = max(2, n_lo - WITNESS_CAP)
            window_hi = n_hi + 1
            t0 = time.time()
            alive = sieve_window_bigbase(window_lo, window_hi, base_blocks)

            n_vals = np.arange(n_lo, n_hi + 1, 2)
            witness = np.zeros(len(n_vals), dtype=np.int64)
            unsolved = np.ones(len(n_vals), dtype=bool)
            for p in small_primes.tolist():
                if not unsolved.any():
                    break
                idx = np.nonzero(unsolved)[0]
                cand = n_vals[idx] - p
                valid = cand >= p
                ok = np.zeros(len(idx), dtype=bool)
                if valid.any():
                    ok[valid] = alive[cand[valid] - window_lo]
                found = idx[ok]
                if len(found):
                    witness[found] = p
                    unsolved[found] = False

            chunk_elapsed = time.time() - t0
            found_w = witness[witness > 0]
            n_missing = int(unsolved.sum())

            if n_missing:
                first_missing = int(n_vals[unsolved][0])
                print(f"[main] !! {n_missing} n with no witness <= {WITNESS_CAP:,} in "
                      f"[{n_lo:,},{n_hi:,}], e.g. n={first_missing:,} -- STOPPING "
                      f"(either a counterexample or WITNESS_CAP needs to be raised).", flush=True)
                ckpt["cumulative_seconds"] += time.time() - run_start_time
                save_checkpoint(args.checkpoint, ckpt)
                sys.exit(1)

            ckpt["n_checked"] += len(n_vals)
            ckpt["n_with_witness"] += len(found_w)
            ckpt["sum_witness"] += int(found_w.sum())
            if len(found_w):
                mx = int(found_w.max())
                mn = int(found_w.min())
                ckpt["max_witness"] = max(ckpt["max_witness"], mx)
                ckpt["min_witness"] = mn if ckpt["min_witness"] is None else min(ckpt["min_witness"], mn)
            ckpt["chunks_done"] += 1
            ckpt["next_n"] = n_hi + 2
            ckpt["cumulative_seconds"] += chunk_elapsed
            save_checkpoint(args.checkpoint, ckpt)

            remaining = max(0, target - ckpt["next_n"])
            rate_n_per_s = len(n_vals) / chunk_elapsed if chunk_elapsed > 0 else 0
            eta_s = remaining / rate_n_per_s if rate_n_per_s > 0 else 0.0
            pct = min(100.0, 100 * ckpt["next_n"] / target)
            print(f"[main] chunk {ckpt['chunks_done']:,}: n up to {n_hi:,} "
                  f"({pct:.6f}% of target), {chunk_elapsed:.1f}s, {rate_n_per_s:,.0f} n/s, "
                  f"ETA for the remaining range ~{fmt_secs(eta_s)}, "
                  f"cumulative time so far {fmt_secs(ckpt['cumulative_seconds'])}",
                  flush=True)

    except KeyboardInterrupt:
        ckpt["cumulative_seconds"] += time.time() - run_start_time
        save_checkpoint(args.checkpoint, ckpt)
        print(f"\n[main] interrupted -- checkpoint saved, next_n={ckpt['next_n']:,}, "
              f"cumulative time so far {fmt_secs(ckpt['cumulative_seconds'])}. "
              f"Run the same command to resume.", flush=True)
        return

    mean_w = ckpt["sum_witness"] / ckpt["n_with_witness"] if ckpt["n_with_witness"] else float("nan")
    print("=" * 78, flush=True)
    print(f"[main] DONE -- verified every even n in [{ckpt['start']:,}, "
          f"{target:,}]", flush=True)
    print(f"  n checked: {ckpt['n_checked']:,}", flush=True)
    print(f"  with a witness: {ckpt['n_with_witness']:,} (100% -- any missing witness "
          f"would have stopped the run earlier)", flush=True)
    print(f"  min/max/mean witness: {ckpt['min_witness']} / {ckpt['max_witness']} / "
          f"{mean_w:.2f}", flush=True)
    print(f"  TOTAL COMPUTE TIME (sum of all runs): "
          f"{fmt_secs(ckpt['cumulative_seconds'])}", flush=True)
    print("=" * 78, flush=True)


if __name__ == "__main__":
    main()
