"""
witness_verify_warehouse.py -- EXHAUSTIVE Goldbach witness existence check for every
even n in [4, --n-hi], using direct primesieve-generated window primes (fast lookup, not
trial division -- same shape as the old disk-backed lookup this replaces).

WHY THIS EXISTS (2026-07-25): Artur asked what's covered below the warehouse's own top
end (4 to the largest prime in the warehouse, minus one). Checked before writing this: NO
completed run of witness_scan6_diskprimes.py exists on disk (no witness_scan6_N*.ckpt,
no witness_stats_summary6.txt, no witness_by_step6.csv) -- only smaller ranges up to 1e10
were ever finished, via the older live-sieve v3-v5 scripts. scan6 itself was built for
CRT-modulus-exclusion-correlation STATISTICS (mean witness by cascade step, Pearson r),
which is a different, heavier job than a clean pass/fail existence check across a whole
range. This script does ONLY the existence check -- no CRT stats, no cascade construction
-- so it is much lighter and faster than a full scan6 run, and (like
witness_scan7_orchestrator.py) halts immediately if any n comes back with no witness
under WITNESS_CAP, checkpoints after every finished chunk, and accumulates total
wall-clock time across runs (stop/restart freely -- same pattern Artur asked for on the
scan7 orchestrator). Counts only, no (p, n-p) pairs stored anywhere.

BASE SOURCE (2026-08-06): the disk warehouse (STORAGE_BIG/Range_0) this script used to
binary-search against (FileIndex/PrimeStore/sieve_window_disk, memmap'd Base_1GB_*.bin
files) has been deleted -- H:\\Prime_Storage moved to on-the-fly primesieve
generation and reached performance high enough that pre-generating and storing a 1.6TB
prime warehouse is no longer worth it for any consumer, including this script. Window
primes are now fetched directly from primesieve per chunk (see sieve_window() and
prime_source_primesieve.py) -- same output shape (boolean is-prime array over the
window), zero disk I/O, zero warehouse dependency. One side effect: the old default of
"--n-hi = whichever prime the warehouse happened to end at" no longer has a natural
meaning, so --n-hi is now a required argument, and chunking is by fixed --chunk-width
instead of by warehouse file (make_chunks() replaces make_file_chunks()).

Usage:
    python3 witness_verify_warehouse.py --n-hi 6002700000000 --workers 24
    python3 witness_verify_warehouse.py --n-hi 1000000000000 --workers 12   (partial range,
        e.g. to get a first real ETA before committing to a much larger n-hi)
"""
import argparse
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prime_source_primesieve  # noqa: E402

WITNESS_CAP = 200_000
CKPT_PATH_DEFAULT = "witness_verify_warehouse.ckpt"
DEFAULT_CHUNK_WIDTH = 12_000_000  # similar per-chunk granularity to the old
                                   # subchunks_per_file(=6) split against ~1GB-span files


# ---------------------------------------------------------------------------------------
# window primes, direct from primesieve -- replaces the old memmap+binary-search
# PrimeStore.primes_in_range()/sieve_window_disk() 1:1 (same output shape: boolean
# is-prime array over [win_lo, hi]), no cache/eviction machinery needed since primesieve
# generates a window's primes fast enough to just call it fresh each time.
# ---------------------------------------------------------------------------------------
def sieve_window(lo, hi):
    win_lo = max(lo, 2)
    primes = prime_source_primesieve.generate_primes(win_lo, hi)
    window = np.zeros(hi - win_lo + 1, dtype=bool)
    window[primes - win_lo] = True
    return window, win_lo


def make_chunks(n_lo, n_hi, chunk_width):
    chunks = []
    lo = n_lo if n_lo % 2 == 0 else n_lo + 1
    while lo <= n_hi:
        hi = min(n_hi, lo + chunk_width - 1)
        if hi % 2 != 0:
            hi -= 1
        if hi < lo:
            break
        chunks.append((lo, hi))
        lo = hi + 2
    return chunks


# ---------------------------------------------------------------------------------------
# worker: existence check only, MINI_SEGMENT_SIZE-bounded pieces (same reasoning as
# witness_scan6_diskprimes.py's generator fix -- never materialize a whole chunk's worth
# of n_vals at once).
# ---------------------------------------------------------------------------------------
MINI_SEGMENT_SIZE = 2_000_000
_W: dict = {}


def _init_worker():
    _W["small_primes"] = prime_source_primesieve.generate_primes(2, WITNESS_CAP)


def worker_verify(chunk):
    chunk_lo, chunk_hi = chunk
    small_primes = _W["small_primes"]

    n_checked = 0
    n_with_witness = 0
    sum_w = 0
    min_w = None
    max_w = 0
    first_missing = None

    cur = chunk_lo
    while cur <= chunk_hi:
        seg_hi = min(chunk_hi, cur + MINI_SEGMENT_SIZE - 2)
        is_prime_local, win_lo = sieve_window(cur - WITNESS_CAP, seg_hi)

        n_vals = np.arange(cur, seg_hi + 1, 2)
        witness = np.zeros(len(n_vals), dtype=np.int64)
        unsolved = np.ones(len(n_vals), dtype=bool)
        for p in small_primes.tolist():
            if p > seg_hi // 2:
                break
            if not unsolved.any():
                break
            idx = np.nonzero(unsolved)[0]
            n_sub = n_vals[idx]
            cand = n_sub - p
            valid = cand >= p
            ok = np.zeros(len(idx), dtype=bool)
            if valid.any():
                ok[valid] = is_prime_local[cand[valid] - win_lo]
            found = idx[ok]
            if len(found):
                witness[found] = p
                unsolved[found] = False

        n_checked += len(n_vals)
        found_w = witness[witness > 0]
        n_with_witness += len(found_w)
        sum_w += int(found_w.sum())
        if len(found_w):
            mn = int(found_w.min())
            mx = int(found_w.max())
            min_w = mn if min_w is None else min(min_w, mn)
            max_w = max(max_w, mx)
        if unsolved.any() and first_missing is None:
            first_missing = int(n_vals[unsolved][0])
            return (n_checked, n_with_witness, min_w, max_w, sum_w, first_missing)

        cur = seg_hi + 2

    return (n_checked, n_with_witness, min_w, max_w, sum_w, first_missing)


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
    ap.add_argument("--n-hi", type=int, required=True,
                     help="upper bound (required -- without the disk warehouse there's no "
                          "longer a default 'whole' upper bound)")
    ap.add_argument("--workers", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--checkpoint", type=str, default=CKPT_PATH_DEFAULT)
    ap.add_argument("--chunk-width", type=int, default=DEFAULT_CHUNK_WIDTH)
    args = ap.parse_args()

    n_hi = args.n_hi
    print(f"[main] verifying every even n in 4..{n_hi:,} (base via primesieve, "
          f"no disk warehouse)", flush=True)

    chunks = make_chunks(4, n_hi, args.chunk_width)

    ckpt = load_checkpoint(args.checkpoint)
    if ckpt is None:
        ckpt = {
            "n_hi": n_hi, "done": [], "n_checked": 0, "n_with_witness": 0,
            "min_witness": None, "max_witness": 0, "sum_witness": 0,
            "cumulative_seconds": 0.0, "chunks_total": len(chunks),
        }
        print(f"[main] new run: {len(chunks)} chunks", flush=True)
    else:
        print(f"[main] resuming from checkpoint: {len(ckpt['done'])}/{ckpt['chunks_total']} "
              f"chunks done, cumulative time so far="
              f"{fmt_secs(ckpt['cumulative_seconds'])}", flush=True)

    done_set = set(tuple(c) for c in ckpt["done"])
    remaining = [c for c in chunks if c not in done_set]

    ctx = get_context("spawn")
    run_start = time.time()
    try:
        with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx,
                                  initializer=_init_worker) as pool:
            t0 = time.time()
            done_count = len(ckpt["done"])
            for chunk, result in zip(remaining, pool.map(worker_verify, remaining)):
                n_checked, n_with_witness, min_w, max_w, sum_w, first_missing = result
                ckpt["n_checked"] += n_checked
                ckpt["n_with_witness"] += n_with_witness
                ckpt["sum_witness"] += sum_w
                if min_w is not None:
                    ckpt["min_witness"] = min_w if ckpt["min_witness"] is None else min(ckpt["min_witness"], min_w)
                ckpt["max_witness"] = max(ckpt["max_witness"], max_w)
                ckpt["done"].append(list(chunk))
                done_count += 1
                ckpt["cumulative_seconds"] += time.time() - t0
                t0 = time.time()
                save_checkpoint(args.checkpoint, ckpt)

                if first_missing is not None:
                    print(f"[main] !! NO WITNESS <= {WITNESS_CAP:,} at n={first_missing:,} "
                          f"in chunk {chunk} -- STOPPING.", flush=True)
                    sys.exit(1)

                if done_count % max(1, len(chunks) // 50) == 0:
                    pct = 100 * done_count / len(chunks)
                    print(f"[main] {done_count:,}/{len(chunks):,} chunks ({pct:.1f}%), "
                          f"cumulative time so far {fmt_secs(ckpt['cumulative_seconds'])}",
                          flush=True)
    except KeyboardInterrupt:
        print(f"\n[main] interrupted -- checkpoint saved, "
              f"{len(ckpt['done'])}/{ckpt['chunks_total']} chunks done, "
              f"cumulative time so far {fmt_secs(ckpt['cumulative_seconds'])}. "
              f"Run the same command to resume.", flush=True)
        return

    mean_w = ckpt["sum_witness"] / ckpt["n_with_witness"] if ckpt["n_with_witness"] else float("nan")
    print("=" * 78, flush=True)
    print(f"[main] DONE -- verified every even n in [4, {n_hi:,}]", flush=True)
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
