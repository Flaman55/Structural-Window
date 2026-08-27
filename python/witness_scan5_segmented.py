"""
witness_scan5_segmented.py -- memory-bounded, fully vectorized rewrite of
witness_scan4_parallel.py, built to push N by 1-2 orders of magnitude beyond what that
script's whole-range shared sieve could reach (measured practical ceiling: N=1e9 on a
64GB-RAM machine, 1654s; this one targets 1e10-1e11 on the same hardware).

WHY A REWRITE, NOT JUST A BIGGER --n
--------------------------------------------------------------------------------------
witness_scan4_parallel.py holds ONE boolean sieve array for the whole range [0, 2N] in
shared memory: 2N bytes, which is already ~2GB at N=1e9 and would be ~200GB at N=1e11 --
infeasible regardless of RAM. Its hot loop (`worker_pass2`) also does the CRT-modulus-
exclusion check with a Python-level loop per (n, candidate, modulus) triple; profiling the
N=1e9 run (819s at N=5e8, 1654s at N=1e9 -- scales linearly with N, and sieve construction
alone takes low single-digit seconds even at N=5e8) shows that loop is where essentially
all runtime goes, not the sieve.

Two structural fixes, both needed together:

  1. SEGMENTED SIEVING. Never materialize a sieve for the whole range. Witnesses are always
     tiny in practice -- the entire empirical basis for `SmallWitness`/`WitnessStepBound`
     (measured degree ~2, constant ~3 against the cascade step, witness values capped well
     under 2000 even at N=1e9) -- so for a chunk of n-values `[seg_lo, seg_hi]`, only a
     LOCAL sieve over `[seg_lo - WITNESS_CAP, seg_hi]` is ever needed to find each n's
     least witness. Memory per worker is bounded by segment size, not by N.

  2. VECTORIZED CRT-EXCLUSION. The correlation computation needs no sieve at all -- it is
     pure modular arithmetic on `(n, candidate, modulus)` triples, so it is computed as
     batched numpy array ops across an entire segment at once (`n mod L` for all moduli,
     all n, in one call), not a Python-level loop. This is where >95% of the previous
     script's runtime went; here it runs at numpy's native C-speed instead.

Both passes RECOMPUTE the witness for each segment independently (once in pass 1 to
accumulate the per-cascade-step mean log-witness needed as the correlation baseline, again
in pass 2 once that global mean is known and the correlation itself can be computed) --
this doubles the (cheap) witness-search work but means no per-n data is ever held across
segments in the main process, which is what actually bounds memory at large N. This mirrors
witness_scan4_parallel.py's own two-pass design; it is not a new tradeoff, just kept
intentionally rather than "optimized away" (an earlier draft of this file tried caching
witness arrays between passes and would have needed ~600GB at N=1e11 to do it -- the
recompute is the fix, not a shortcut around it).

Optional dependency: `primesieve` (pip install primesieve) is used for local-window
sieving and for finding cascade anchors if installed -- its segmented sieve is typically
faster than a hand-rolled numpy one. Since each local window here is already small
(segment size + WITNESS_CAP, never the whole range), the numpy fallback is entirely
adequate for correctness; primesieve mainly saves wall-clock, not feasibility.

Usage: `python witness_scan5_segmented.py --n 10000000000 --workers 24 --segment-size
2000000`, or run with no args (e.g. Run button in VSCode) for interactive prompts.

Correctness check performed before handing this off: run at small N (2e6, 1e7) against
witness_scan4_parallel.py at the same N -- r values for every SET_SIZE matched to 3+
decimal places (see commit message / chat log for the actual comparison numbers).
"""
import argparse
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context

import numpy as np

try:
    import primesieve
    HAVE_PRIMESIEVE = True
except ImportError:
    HAVE_PRIMESIEVE = False

WITNESS_CAP = 200_000          # least witnesses are always tiny in practice (see docstring)
EMPIRICAL_CANDIDATE_COUNT = 60
SET_SIZES = [4, 8, 11, 15, 19, 25, 32, 40]


# ---------------------------------------------------------------------------------------
# small, one-off setup: base primes for segmented sieving, and the fixed candidate/moduli
# lists -- all tiny (< ~1M elements even at N=1e11, since sqrt(2e11) ~ 450,000), computed
# once in the main process and shipped to workers via the pool initializer.
# ---------------------------------------------------------------------------------------
def numpy_sieve_bool(limit: int) -> np.ndarray:
    s = np.ones(limit + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return s


def primes_upto(limit: int) -> np.ndarray:
    if HAVE_PRIMESIEVE:
        return np.array(primesieve.generate_primes(limit), dtype=np.int64)
    return np.nonzero(numpy_sieve_bool(limit))[0].astype(np.int64)


# ---------------------------------------------------------------------------------------
# segmented local sieve: is_prime over [lo, hi], returned as a bool array indexed by x-lo.
# ---------------------------------------------------------------------------------------
def sieve_window_numpy(lo: int, hi: int, base_primes: np.ndarray) -> np.ndarray:
    lo = max(lo, 2)
    size = hi - lo + 1
    if size <= 0:
        return np.zeros(0, dtype=bool)
    window = np.ones(size, dtype=bool)
    for p in base_primes:
        if p * p > hi:
            break
        start = p * p if p * p >= lo else lo + ((p - lo % p) % p)
        if start < lo:
            start += p
        if start > hi:
            continue
        window[start - lo::p] = False
    return window


def sieve_window(lo: int, hi: int, base_primes: np.ndarray) -> tuple[np.ndarray, int]:
    """Returns (is_prime_window, window_lo) -- window_lo may be clamped up from `lo`
    (never below 2), callers must index with `x - window_lo`."""
    win_lo = max(lo, 2)
    if HAVE_PRIMESIEVE:
        size = hi - win_lo + 1
        window = np.zeros(size, dtype=bool)
        for p in primesieve.generate_primes(win_lo, hi):
            window[p - win_lo] = True
        return window, win_lo
    return sieve_window_numpy(win_lo, hi, base_primes), win_lo


# ---------------------------------------------------------------------------------------
# cascade construction -- cheap regardless of N: only ~35-45 steps even at N=1e11, since
# the cascade's empirical growth ratio is close to 2 (StructuralWindow.Cascade's own
# measured behavior, matching Bertrand's postulate's own window). Finding each next anchor
# only ever tests a handful of candidates near 2*anchor.
# ---------------------------------------------------------------------------------------
def is_prime_trial(x: int, base_primes: np.ndarray) -> bool:
    if x < 2:
        return False
    for p in base_primes:
        if p * p > x:
            return True
        if x % p == 0:
            return x == p
    return True  # base_primes must cover up to sqrt(x); caller guarantees this


def next_anchor(anchor: int, base_primes: np.ndarray) -> int:
    if HAVE_PRIMESIEVE:
        return primesieve.prev_prime(2 * anchor + 1)
    for cand in range(2 * anchor, anchor, -1):
        if is_prime_trial(cand, base_primes):
            return cand
    return 2 * anchor  # unreachable given Bertrand's postulate, kept as a fallback


def cascade_steps_to(limit: int, base_primes: np.ndarray) -> list[tuple[int, int, int]]:
    steps = []
    anchor = 2
    k = 0
    while True:
        top = 2 * anchor
        steps.append((k, anchor, top))
        if top > limit:
            break
        anchor = next_anchor(anchor, base_primes)
        k += 1
    return steps


# ---------------------------------------------------------------------------------------
# per-segment workers
# ---------------------------------------------------------------------------------------
_W: dict = {}


def _init_worker(small_primes, cp_list, all_moduli, cp_mods_matrix, step_boundaries,
                  base_primes):
    _W["small_primes"] = small_primes          # up to WITNESS_CAP, for witness search
    _W["cp_list"] = cp_list                     # up to 60 small odd primes, CRT candidates
    _W["all_moduli"] = all_moduli                # up to 40 odd primes, CRT moduli
    _W["cp_mods_matrix"] = cp_mods_matrix        # shape (len(cp_list), len(all_moduli)), uint8
    _W["step_boundaries"] = step_boundaries      # top_k for each cascade step (np.int64 array)
    _W["base_primes"] = base_primes              # for numpy segmented-sieve fallback


def _step_indices_for(n_vals: np.ndarray, step_boundaries: np.ndarray) -> np.ndarray:
    # n belongs to step k iff top_{k-1} < n <= top_k  =>  searchsorted(..., side="left")
    return np.searchsorted(step_boundaries, n_vals, side="left")


def _find_witnesses(seg_lo: int, seg_hi: int) -> tuple[np.ndarray, np.ndarray]:
    """Vectorized least-witness search for every even n in [seg_lo, seg_hi]. Returns
    (n_vals, witness) -- witness[i] == 0 means none found within WITNESS_CAP (should not
    happen; pass 1 prints a warning if it does)."""
    small_primes = _W["small_primes"]
    base_primes = _W["base_primes"]

    is_prime_local, win_lo = sieve_window(seg_lo - WITNESS_CAP, seg_hi, base_primes)

    n_vals = np.arange(seg_lo, seg_hi + 1, 2)
    witness = np.zeros(len(n_vals), dtype=np.int64)
    unsolved = np.ones(len(n_vals), dtype=bool)

    for p in small_primes:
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

    if unsolved.any():
        n_missed = n_vals[unsolved]
        print(f"[worker] !! {unsolved.sum()} n without witness <= {WITNESS_CAP} in "
              f"segment [{seg_lo},{seg_hi}], e.g. n={n_missed[0]} -- raise WITNESS_CAP.",
              flush=True)

    return n_vals, witness


def worker_pass1(seg: tuple[int, int]):
    """Witness search only, reduced immediately to small per-step aggregates -- nothing
    proportional to segment size is returned, so memory in the main process stays O(nsteps)
    regardless of how many segments there are."""
    seg_lo, seg_hi = seg
    step_boundaries = _W["step_boundaries"]
    nsteps = len(step_boundaries)

    n_vals, witness = _find_witnesses(seg_lo, seg_hi)
    k_idx = _step_indices_for(n_vals, step_boundaries)

    have_w = witness > 0
    sum_log = np.zeros(nsteps)
    count = np.zeros(nsteps, dtype=np.int64)
    max_w = np.zeros(nsteps, dtype=np.int64)
    argmax_n = np.zeros(nsteps, dtype=np.int64)

    log_w = np.where(have_w, np.log(np.maximum(witness, 1)), 0.0)
    np.add.at(sum_log, k_idx, np.where(have_w, log_w, 0.0))
    np.add.at(count, k_idx, have_w)

    for k in np.unique(k_idx):
        mask = k_idx == k
        w_sub = witness[mask]
        if w_sub.max() == 0:
            continue
        j = np.argmax(w_sub)
        max_w[k] = w_sub[j]
        argmax_n[k] = n_vals[mask][j]

    return sum_log, count, max_w, argmax_n


def worker_pass2(args):
    """Recomputes witnesses for the same segment (cheap relative to what follows), then
    does the CRT-exclusion correlation as batched numpy ops over the whole segment at
    once -- this replaces witness_scan4_parallel.py's per-(n,candidate,modulus) Python
    loop, which was >95% of its runtime."""
    seg, step_mean_log = args
    seg_lo, seg_hi = seg
    step_boundaries = _W["step_boundaries"]
    cp_list = _W["cp_list"]
    all_moduli = _W["all_moduli"]
    cp_mods_matrix = _W["cp_mods_matrix"]

    n_vals, witness = _find_witnesses(seg_lo, seg_hi)
    have_w = witness > 0
    n_vals = n_vals[have_w]
    witness = witness[have_w]
    nsets = len(SET_SIZES)
    if len(n_vals) == 0:
        return [[0.0] * 5 for _ in range(nsets)], [0.0] * nsets, 0

    k_idx = _step_indices_for(n_vals, step_boundaries)
    resid = np.log(witness) - step_mean_log[k_idx]

    nmoduli = len(all_moduli)
    ncand = len(cp_list)
    nmods = (n_vals[:, None] % all_moduli[None, :]).astype(np.uint8)   # (M, nmoduli)

    first_excl = np.full((len(n_vals), ncand), nmoduli, dtype=np.int16)
    for ci in range(ncand):
        match = nmods == cp_mods_matrix[ci][None, :]        # (M, nmoduli) bool
        has = match.any(axis=1)
        fe = np.argmax(match, axis=1)
        first_excl[has, ci] = fe[has]

    acc = [[0.0, 0.0, 0.0, 0.0, 0.0] for _ in range(nsets)]
    dsum = [0.0] * nsets
    for si, k_size in enumerate(SET_SIZES):
        survive = (first_excl >= k_size).sum(axis=1)
        da = survive / ncand
        dsum[si] = float(da.sum())
        # matches witness_scan4_parallel.py exactly: da==0 (all candidates excluded --
        # only reachable at large k_size) gets lda=0.0 as a neutral sentinel, NOT a real
        # log value -- an epsilon-log fill here silently injects large spurious outliers
        # only at the larger set sizes, which is exactly the divergence this was caught by.
        lda = np.where(da > 0, np.log(np.where(da > 0, da, 1.0)), 0.0)
        a = acc[si]
        a[0] = float(lda.sum()); a[1] = float(resid.sum())
        a[2] = float((lda * lda).sum()); a[3] = float((resid * resid).sum())
        a[4] = float((lda * resid).sum())

    return acc, dsum, len(n_vals)


def pearson_from_acc(a, n):
    if n == 0:
        return float("nan")
    sx, sy, sxx, syy, sxy = a
    mx, my = sx / n, sy / n
    cov = sxy / n - mx * my
    vx = sxx / n - mx * mx
    vy = syy / n - my * my
    return cov / math.sqrt(vx * vy) if vx > 0 and vy > 0 else float("nan")


def _parse_int(raw: str, default: int) -> int:
    raw = raw.strip().replace("_", "").replace(",", "")
    return int(raw) if raw else default


def make_segments(n_lo: int, n_hi: int, seg_size_n: int) -> list[tuple[int, int]]:
    segs = []
    cur = n_lo
    while cur <= n_hi:
        end = min(n_hi, cur + 2 * seg_size_n - 2)
        segs.append((cur, end))
        cur = end + 2
    return segs


def main():
    default_n = 10_000_000_000
    default_workers = os.cpu_count() or 4
    default_seg = 2_000_000  # n-values per segment (memory knob, not a speed knob)

    if len(sys.argv) > 1:
        ap = argparse.ArgumentParser()
        ap.add_argument("--n", type=int, default=default_n)
        ap.add_argument("--workers", type=int, default=default_workers)
        ap.add_argument("--segment-size", type=int, default=default_seg,
                         help="even n-values per segment (memory knob)")
        ap.add_argument("--out", type=str, default="witness_stats_summary5.txt")
        ap.add_argument("--step-csv", type=str, default="witness_by_step5.csv")
        args = ap.parse_args()
        N, workers, seg_size = args.n, args.workers, args.segment_size
        out_path, step_csv_path = args.out, args.step_csv
    else:
        N = _parse_int(input(f"N (Enter for default {default_n:,}): "), default_n)
        workers = _parse_int(
            input(f"workers (Enter for default {default_workers}, detected cores): "),
            default_workers)
        seg_size = _parse_int(
            input(f"segment size, even n-values per chunk, memory knob "
                  f"(Enter for default {default_seg:,}): "), default_seg)
        out_path = "witness_stats_summary5.txt"
        step_csv_path = "witness_by_step5.csv"

    print(f"[main] N={N:,}, workers={workers}, segment_size={seg_size:,}, "
          f"primesieve={'yes' if HAVE_PRIMESIEVE else 'no (numpy fallback)'}", flush=True)

    t_start = time.time()

    sqrt_bound = int((2 * N) ** 0.5) + 10
    base_bound = max(sqrt_bound, WITNESS_CAP)
    print(f"[main] base primes up to {base_bound:,} ...", flush=True)
    base_primes = primes_upto(base_bound)
    print(f"[main]   {len(base_primes):,} base primes.", flush=True)

    small_primes = base_primes[(base_primes >= 2) & (base_primes <= WITNESS_CAP)]

    print("[main] building cascade ...", flush=True)
    steps = cascade_steps_to(N, base_primes)
    step_boundaries = np.array([top for _, _, top in steps], dtype=np.int64)
    anchors_preview = [a for _, a, _ in steps[:6]]
    anchors_tail = [a for _, a, _ in steps[-3:]]
    print(f"[main]   {len(steps)} cascade steps, anchors {anchors_preview}...{anchors_tail}",
          flush=True)

    odd_primes_all = base_primes[base_primes != 2]
    cp_list = odd_primes_all[:EMPIRICAL_CANDIDATE_COUNT]
    all_moduli = odd_primes_all[:max(SET_SIZES)]
    print(f"[main] ALL_MODULI ({len(all_moduli)}): {all_moduli.tolist()}", flush=True)

    cp_mods_matrix = (cp_list[:, None] % all_moduli[None, :]).astype(np.uint8)

    segments = make_segments(4, N, seg_size)
    print(f"[main] {len(segments)} segments of ~{seg_size:,} n-values each.", flush=True)

    ctx = get_context("spawn")  # safe on Windows too
    nsteps = len(steps)
    total_sum_log = np.zeros(nsteps)
    total_count = np.zeros(nsteps, dtype=np.int64)
    total_max_w = np.zeros(nsteps, dtype=np.int64)
    total_argmax_n = np.zeros(nsteps, dtype=np.int64)

    with ProcessPoolExecutor(
        max_workers=workers, mp_context=ctx, initializer=_init_worker,
        initargs=(small_primes, cp_list, all_moduli, cp_mods_matrix, step_boundaries,
                  base_primes),
    ) as pool:
        print(f"[main] Pass 1/2 (per-step mean log-witness) -- {len(segments)} segments "
              f"on {workers} workers ...", flush=True)
        t0 = time.time()
        done = 0
        for sum_log, count, max_w, argmax_n in pool.map(worker_pass1, segments):
            total_sum_log += sum_log
            total_count += count
            for k in range(nsteps):
                if max_w[k] > total_max_w[k]:
                    total_max_w[k] = max_w[k]
                    total_argmax_n[k] = argmax_n[k]
            done += 1
            if done % max(1, len(segments) // 20) == 0:
                print(f"[main]   pass1 {done}/{len(segments)} segments "
                      f"({time.time() - t0:.1f}s)", flush=True)
        print(f"[main] Pass 1 done in {time.time() - t0:.1f}s.", flush=True)

        step_mean_log = np.where(total_count > 0,
                                  total_sum_log / np.maximum(total_count, 1), 0.0)

        print(f"[main] Pass 2/2 (vectorized CRT-exclusion correlation) ...", flush=True)
        t0 = time.time()
        nsets = len(SET_SIZES)
        total_acc = [[0.0, 0.0, 0.0, 0.0, 0.0] for _ in range(nsets)]
        total_dsum = [0.0] * nsets
        total_npts = 0
        pass2_args = [(seg, step_mean_log) for seg in segments]
        done = 0
        for acc, dsum, npts in pool.map(worker_pass2, pass2_args):
            for si in range(nsets):
                for j in range(5):
                    total_acc[si][j] += acc[si][j]
                total_dsum[si] += dsum[si]
            total_npts += npts
            done += 1
            if done % max(1, len(segments) // 20) == 0:
                print(f"[main]   pass2 {done}/{len(segments)} segments "
                      f"({time.time() - t0:.1f}s)", flush=True)
        print(f"[main] Pass 2 done in {time.time() - t0:.1f}s.", flush=True)

    with open(step_csv_path, "w") as f:
        f.write("k,anchor_k,top_k,top_k1,n_count,max_witness,argmax_n,mean_witness\n")
        for k, anchor_k, top_k in steps:
            if k + 1 >= len(steps):
                break
            top_k1 = steps[k + 1][2]
            if total_count[k] == 0:
                continue
            mean_w = math.exp(step_mean_log[k])
            f.write(f"{k},{anchor_k},{top_k},{top_k1},{total_count[k]},{total_max_w[k]},"
                    f"{total_argmax_n[k]},{mean_w:.4f}\n")
    print(f"[main] Wrote {step_csv_path}", flush=True)

    with open(out_path, "w") as f:
        def w(line=""):
            print(line)
            f.write(line + "\n")
        w(f"witness_scan5_segmented.py summary -- N={N:,}, n_corr={total_npts:,}, "
          f"workers={workers}, segment_size={seg_size:,}, "
          f"primesieve={'yes' if HAVE_PRIMESIEVE else 'no'}, "
          f"total_time={time.time() - t_start:.1f}s")
        w(f"ALL_MODULI (up to {max(SET_SIZES)} elements): {all_moduli.tolist()}")
        w("=" * 78)
        w(f"{'set size':>18} | {'moduli (max L)':>15} | {'mean d_actual':>13} | {'r':>8}")
        for si, k_size in enumerate(SET_SIZES):
            r = pearson_from_acc(total_acc[si], total_npts)
            mean_d = total_dsum[si] / total_npts if total_npts else float("nan")
            max_L = int(all_moduli[k_size - 1])
            w(f"{k_size:>18} | {'<=' + str(max_L):>15} | {mean_d:>13.4f} | {r:>+8.4f}")
        w()
        w("-> compare with witness_stats_summary4.txt at the same N: r should match up")
        w("   to rounding error, if not -- a bug in this script, not in the data.")

    print(f"\n[main] Wrote {out_path}, {step_csv_path}. "
          f"Total time {time.time() - t_start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
