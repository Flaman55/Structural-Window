"""
witness_scan4_parallel.py -- extended Phase 3, multi-core version meant to run
locally (e.g. 12 cores / 24 threads, 64GB RAM).

Continuation of witness_scan3.py: checking whether the correlation of log(d_actual(n))
vs. the remainder log(witness) keeps increasing as SMALL_MODULI is extended beyond the
base 8 primes (4, 8, 11, 15, 19, 25, 32, 40 consecutive odd primes), at a much larger N
than was previously possible in the sandbox (which had a hard 45s/call limit).

Architecture:
  - Sieve of Eratosthenes built once in the main process (numpy, vectorized).
  - The sieve is placed into shared memory (multiprocessing.shared_memory) -- works on
    both Linux (fork) and Windows (spawn), workers do NOT get their own copy.
  - Pass 1 (mean log(witness) per cascade step) and pass 2 (correlations for each
    modulus-set size) are split into chunks of the n range and computed in parallel via
    ProcessPoolExecutor.
  - d_actual optimization: for every candidate we compute ONLY "the first modulus index
    that excludes it" (walking ascending through the full list of up to 40 moduli,
    breaking the loop at the first hit) -- this immediately gives the result for
    ALL set sizes (4,8,11,...,40) at once, without recomputing from scratch for
    each set separately (~6-8x less work than naive repetition).

Usage:
    pip install numpy
    python witness_scan4_parallel.py --n 500000000 --workers 24

Defaults to N=500_000_000, workers=auto-detected logical core count.
Sandbox test (N=2e6, 4 workers): sieve <1s, pass 1 ~1s, pass 2 ~24s,
roughly linear scaling with the number of workers and points -- for N=500M/24 threads
expect on the order of several to a dozen-plus minutes for the whole pass 2 (the biggest cost).

Output: witness_stats_summary4.txt -- a table of r for every modulus-set size,
plus (for comparison with witness_stats_summary3.txt) the mean d_theory/d_actual of the
base 8-element set.
"""
import argparse
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import shared_memory, get_context

import numpy as np

EMPIRICAL_CANDIDATE_COUNT = 60
SET_SIZES = [4, 8, 11, 15, 19, 25, 32, 40]


def primes_upto(n: int) -> list[int]:
    sieve = np.ones(n + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i * i:: i] = False
    return np.nonzero(sieve)[0].tolist()


# Odd primes to use as CRT moduli -- 45 of them is enough for a set of up to 40
# elements, a comfortably large margin.
_ALL_ODD_PRIMES = [p for p in primes_upto(300) if p != 2]
assert len(_ALL_ODD_PRIMES) >= max(SET_SIZES), "not enough moduli generated"
ALL_MODULI = _ALL_ODD_PRIMES[: max(SET_SIZES)]


# ---------------------------------------------------------------------------
# sieve (single-threaded, but vectorized -- this is not the bottleneck)
# ---------------------------------------------------------------------------
def build_sieve(limit: int) -> np.ndarray:
    print(f"[main] Sieve up to {limit:,} ...", flush=True)
    t0 = time.time()
    is_prime = np.ones(limit + 1, dtype=np.uint8)
    is_prime[0] = is_prime[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_prime[i]:
            is_prime[i * i:: i] = 0
    print(f"[main]   sieve ready in {time.time() - t0:.1f}s", flush=True)
    return is_prime


def small_primes_list(is_prime: np.ndarray, cap: int) -> list[int]:
    idx = np.nonzero(is_prime[: cap + 1])[0]
    return idx.tolist()


def cascade_steps_to(limit: int, is_prime: np.ndarray) -> list[tuple[int, int, int]]:
    steps = []
    anchor = 2
    k = 0
    while True:
        top = 2 * anchor
        steps.append((k, anchor, top))
        if top > limit:
            break
        nxt = None
        for cand in range(2 * anchor, anchor, -1):
            if is_prime[cand]:
                nxt = cand
                break
        if nxt is None:
            nxt = 2 * anchor
        anchor = nxt
        k += 1
    return steps


def make_chunks(n_lo: int, n_hi: int, n_chunks: int) -> list[tuple[int, int]]:
    """Ranges of n (even), n_chunks chunks of roughly equal length."""
    total = (n_hi - n_lo) // 2 + 1
    size = max(1, total // n_chunks)
    chunks = []
    cur = n_lo
    while cur <= n_hi:
        end = min(n_hi, cur + 2 * size - 2)
        chunks.append((cur, end))
        cur = end + 2
    return chunks


# ---------------------------------------------------------------------------
# worker state -- set once by the initializer, sieve shared via shared_memory
# (no copying between processes)
# ---------------------------------------------------------------------------
_W: dict = {}


def _init_worker(shm_name: str, shm_shape: tuple, shm_dtype: str,
                  primes_small: list[int], small_primes_for_d: list[int],
                  step_boundaries: list[int]):
    shm = shared_memory.SharedMemory(name=shm_name)
    is_prime = np.ndarray(shm_shape, dtype=np.dtype(shm_dtype), buffer=shm.buf)
    _W["shm"] = shm  # keep the reference alive
    _W["is_prime"] = is_prime
    _W["primes_small"] = primes_small
    _W["small_primes_for_d"] = small_primes_for_d
    _W["step_boundaries"] = step_boundaries
    # cp_mods[cp] = [cp % L for L in ALL_MODULI], computed once per worker
    _W["cp_mods"] = {cp: [cp % L for L in ALL_MODULI] for cp in small_primes_for_d}


def _least_witness(is_prime, n: int, primes_small: list[int]):
    half = n // 2
    for p in primes_small:
        if p > half:
            return None
        if is_prime[n - p]:
            return p
    return None


def _step_index_for(n: int, step_boundaries: list[int]) -> int:
    lo, hi = 0, len(step_boundaries) - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if step_boundaries[mid] >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def worker_pass1(chunk: tuple[int, int]):
    n_lo, n_hi = chunk
    is_prime = _W["is_prime"]
    primes_small = _W["primes_small"]
    step_boundaries = _W["step_boundaries"]
    nsteps = len(step_boundaries)
    sum_log = [0.0] * nsteps
    count = [0] * nsteps
    for n in range(n_lo, n_hi + 1, 2):
        p = _least_witness(is_prime, n, primes_small)
        if p is None:
            continue
        k = _step_index_for(n, step_boundaries)
        sum_log[k] += math.log(p)
        count[k] += 1
    return sum_log, count


def worker_pass2(args):
    n_lo, n_hi, step_mean_log = args
    is_prime = _W["is_prime"]
    primes_small = _W["primes_small"]
    small_primes_for_d = _W["small_primes_for_d"]
    step_boundaries = _W["step_boundaries"]
    cp_mods = _W["cp_mods"]

    nmoduli = len(ALL_MODULI)
    nsets = len(SET_SIZES)
    # accumulators per set-size: sx, sy, sxx, syy, sxy  (x = log d_actual, y = residual)
    acc = [[0.0, 0.0, 0.0, 0.0, 0.0] for _ in range(nsets)]
    dsum = [0.0] * nsets
    npts = 0

    for n in range(n_lo, n_hi + 1, 2):
        p = _least_witness(is_prime, n, primes_small)
        if p is None:
            continue
        k = _step_index_for(n, step_boundaries)
        resid = math.log(p) - step_mean_log[k]

        nmods = [n % L for L in ALL_MODULI]
        first_excl = []  # per candidate: index in ALL_MODULI of first exclusion, or nmoduli if none
        total = 0
        for cp in small_primes_for_d:
            if total >= EMPIRICAL_CANDIDATE_COUNT:
                break
            total += 1
            cpm = cp_mods[cp]
            fe = nmoduli
            for i in range(nmoduli):
                if cpm[i] == nmods[i]:
                    fe = i
                    break
            first_excl.append(fe)

        npts += 1
        for si, k_size in enumerate(SET_SIZES):
            survive = sum(1 for fe in first_excl if fe >= k_size)
            da = survive / total if total else float("nan")
            dsum[si] += da
            lda = math.log(da) if da > 0 else 0.0
            a = acc[si]
            a[0] += lda; a[1] += resid; a[2] += lda * lda; a[3] += resid * resid; a[4] += lda * resid

    return acc, dsum, npts


def pearson_from_acc(a, n):
    sx, sy, sxx, syy, sxy = a
    mx, my = sx / n, sy / n
    cov = sxy / n - mx * my
    vx = sxx / n - mx * mx
    vy = syy / n - my * my
    return cov / math.sqrt(vx * vy) if vx > 0 and vy > 0 else float("nan")


def _parse_int(raw: str, default: int) -> int:
    raw = raw.strip().replace("_", "").replace(",", "")
    return int(raw) if raw else default


def main():
    default_n = 500_000_000
    default_workers = os.cpu_count() or 4

    # Two ways in: `python witness_scan4_parallel.py --n 500000000 --workers 24` from a
    # terminal (as before), or just hit Run in VSCode with no args -- that prompts for N
    # and worker count in the integrated terminal instead of requiring launch.json args.
    if len(sys.argv) > 1:
        ap = argparse.ArgumentParser()
        ap.add_argument("--n", type=int, default=default_n, help="maximum N (even n up to N)")
        ap.add_argument("--workers", type=int, default=default_workers)
        ap.add_argument("--chunks-per-worker", type=int, default=8,
                         help="more chunks than workers = better load balance")
        ap.add_argument("--out", type=str, default="witness_stats_summary4.txt")
        args = ap.parse_args()
        N = args.n
        workers = args.workers
        chunks_per_worker = args.chunks_per_worker
        out_path = args.out
    else:
        raw_n = input(f"N (Enter for default {default_n:,}): ")
        N = _parse_int(raw_n, default_n)
        raw_w = input(f"workers (Enter for default {default_workers}, detected cores): ")
        workers = _parse_int(raw_w, default_workers)
        chunks_per_worker = 8
        out_path = "witness_stats_summary4.txt"

    print(f"[main] N={N:,}, workers={workers}, chunks_per_worker={chunks_per_worker}, "
          f"out={out_path}", flush=True)

    sieve_limit = 2 * N + 2

    t_start = time.time()
    is_prime = build_sieve(sieve_limit)
    primes_small = small_primes_list(is_prime, min(N, 200_000))
    small_primes_for_d = [p for p in primes_small if p != 2][: EMPIRICAL_CANDIDATE_COUNT + 5]
    print(f"[main] {len(primes_small):,} small primes for the witness search.",
          flush=True)

    steps = cascade_steps_to(N, is_prime)
    step_boundaries = [top for _, _, top in steps]
    print(f"[main] {len(steps)} cascade steps.", flush=True)
    print(f"[main] ALL_MODULI ({len(ALL_MODULI)}): {ALL_MODULI}", flush=True)

    # shared memory for the sieve
    shm = shared_memory.SharedMemory(create=True, size=is_prime.nbytes)
    shm_arr = np.ndarray(is_prime.shape, dtype=is_prime.dtype, buffer=shm.buf)
    shm_arr[:] = is_prime[:]
    del is_prime  # free the original, workers read from shm

    ctx = get_context("spawn")  # also safe on Windows
    try:
        with ProcessPoolExecutor(
            max_workers=workers,
            mp_context=ctx,
            initializer=_init_worker,
            initargs=(shm.name, shm_arr.shape, str(shm_arr.dtype), primes_small,
                      small_primes_for_d, step_boundaries),
        ) as pool:
            n_chunks = workers * chunks_per_worker
            chunks = make_chunks(4, N, n_chunks)

            print(f"[main] Pass 1/2 (mean log-witness per step) -- "
                  f"{len(chunks)} chunks on {workers} workers ...", flush=True)
            t0 = time.time()
            nsteps = len(steps)
            total_sum_log = [0.0] * nsteps
            total_count = [0] * nsteps
            done = 0
            for sum_log, count in pool.map(worker_pass1, chunks):
                for k in range(nsteps):
                    total_sum_log[k] += sum_log[k]
                    total_count[k] += count[k]
                done += 1
                if done % max(1, len(chunks) // 10) == 0:
                    print(f"[main]   pass1 {done}/{len(chunks)} chunks "
                          f"({time.time() - t0:.1f}s)", flush=True)
            step_mean_log = [total_sum_log[k] / total_count[k] if total_count[k] else 0.0
                              for k in range(nsteps)]
            print(f"[main] Pass 1 ready in {time.time() - t0:.1f}s.", flush=True)

            print(f"[main] Pass 2/2 (correlations for {len(SET_SIZES)} modulus "
                  f"sets) ...", flush=True)
            t0 = time.time()
            nsets = len(SET_SIZES)
            total_acc = [[0.0, 0.0, 0.0, 0.0, 0.0] for _ in range(nsets)]
            total_dsum = [0.0] * nsets
            total_npts = 0
            pass2_args = [(lo, hi, step_mean_log) for lo, hi in chunks]
            done = 0
            for acc, dsum, npts in pool.map(worker_pass2, pass2_args):
                for si in range(nsets):
                    for j in range(5):
                        total_acc[si][j] += acc[si][j]
                    total_dsum[si] += dsum[si]
                total_npts += npts
                done += 1
                if done % max(1, len(chunks) // 10) == 0:
                    print(f"[main]   pass2 {done}/{len(chunks)} chunks "
                          f"({time.time() - t0:.1f}s)", flush=True)
            print(f"[main] Pass 2 ready in {time.time() - t0:.1f}s.", flush=True)
    finally:
        shm.close()
        shm.unlink()

    with open(out_path, "w") as f:
        def w(line=""):
            print(line)
            f.write(line + "\n")

        w(f"witness_scan4_parallel.py summary -- N={N:,}, n_corr={total_npts:,}, "
          f"workers={workers}, total_time={time.time() - t_start:.1f}s")
        w(f"ALL_MODULI (up to {max(SET_SIZES)} elements): {ALL_MODULI}")
        w("=" * 78)
        w(f"{'set size':>18} | {'moduli (max L)':>15} | {'mean d_actual':>13} | {'r':>8}")
        for si, k_size in enumerate(SET_SIZES):
            r = pearson_from_acc(total_acc[si], total_npts)
            mean_d = total_dsum[si] / total_npts
            max_L = ALL_MODULI[k_size - 1]
            w(f"{k_size:>18} | {'<=' + str(max_L):>15} | {mean_d:>13.4f} | {r:>+8.4f}")
        w()
        w("-> if |r| keeps growing monotonically with set size without leveling off,")
        w("   the CRT-exclusion mechanism hasn't been exhausted yet at this N level;")
        w("   if it levels off/reverses, that's the limit of how much can be squeezed out of")
        w("   just the small moduli at this N.")

    print(f"\n[main] Wrote {out_path}", flush=True)


if __name__ == "__main__":
    main()
