"""
base_puncture_scan.py -- how fast does Goldbach-window coverage collapse as we
puncture the prime base?

A fixed full base of primes <= P_MAX (2 is ALWAYS present -- its contribution is
negligible/trivial against odd+odd sums, so it's not a candidate for removal in this
experiment; only odd elements get "punctured"). For every even n in the window
[4, 2*Pmax] (Pmax = the largest prime in the base) we check whether n = p+q can be
built from a SUBSET of the base's odd primes (plus the always-available 2). Then we
EXHAUSTIVELY (not sampled) walk through all C(m,k) subsets, for
k = m, m-1, m-2, ..., 1 (m = number of odd primes in the base), and measure how
quickly:
  - the fraction of even numbers built in the window drops,
  - the largest gap grows (the longest run of consecutive UNbuilt even numbers).

For every level k we report mean/min/max over ALL C(m,k) subsets, plus the SPECIFIC
worst subset (which primes remained/dropped out) -- not just the count.

Implementation: a full scan of the entire power set is too large to hold in memory
(2^24 ~ 16.8M for the default Pmax=97), so the combinations at each level k are
generated in place (next-combination-in-lex-order, amortized O(1) per step) and split
into chunks via COMBINATORIAL UNRANKING (directly computing the r-th combination
without generating the previous ones) -- this allows the work to be split across
multiple processes in parallel without holding the whole combination list in RAM.

Sandbox test: pmax=7 (base 2,3,5,7) reproduces the manual computation exactly
(k=2: coverage 66.67%, worst -- removing 7 gives a gap of 2). pmax=60 (16 odd primes,
65536 subsets) took 0.4s on 2 cores -- the full base gave only 87.93% coverage of the
window [4,118], not 100% (consistent with the previously measured 87-99% coverage
outside B+2 from the Pmin+Pmax analysis -- this is NOT a bug, it's the same
self-containment boundary). Extrapolating to the default pmax=97 (2^24=16.8M subsets)
suggests on the order of tens of seconds to a few minutes on 24 threads.

Usage:
    python base_puncture_scan.py --pmax 97 --workers 24

Output: base_puncture_summary.txt -- a table by k (from the full base down to 1
remaining odd prime), with examples of the worst subsets.
"""
import argparse
import os
import time
from math import comb
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context


def primes_upto(n: int) -> list[int]:
    if n < 2:
        return []
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i * i:: i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if sieve[i]]


def unrank_combination(n: int, k: int, r: int) -> list[int]:
    """The r-th (0-indexed) k-combination from range(n), in lexicographic order."""
    combo = []
    x = 0
    for i in range(k):
        while comb(n - x - 1, k - i - 1) <= r:
            r -= comb(n - x - 1, k - i - 1)
            x += 1
        combo.append(x)
        x += 1
    return combo


def next_combination(combo: list[int], n: int) -> list[int] | None:
    """The next k-combination from range(n) in lexicographic order, or None."""
    k = len(combo)
    combo = list(combo)
    i = k - 1
    while i >= 0 and combo[i] == i + n - k:
        i -= 1
    if i < 0:
        return None
    combo[i] += 1
    for j in range(i + 1, k):
        combo[j] = combo[j - 1] + 1
    return combo


def make_rank_chunks(total: int, n_chunks: int) -> list[tuple[int, int]]:
    n_chunks = max(1, min(n_chunks, total))
    size = total // n_chunks
    rem = total % n_chunks
    chunks = []
    start = 0
    for c in range(n_chunks):
        this_size = size + (1 if c < rem else 0)
        if this_size == 0:
            continue
        chunks.append((start, start + this_size))
        start += this_size
    return chunks


# ---------------------------------------------------------------------------
# worker state
# ---------------------------------------------------------------------------
_W: dict = {}


def _init_worker(evens: list[int], always2: list[bool], pair_masks: list[list[int]], m: int):
    _W["evens"] = evens
    _W["always2"] = always2
    _W["pair_masks"] = pair_masks
    _W["m"] = m


def _eval_subset(subset_mask: int) -> tuple[int, int]:
    """(coverage_count, max_gap_run_length) for a given subset (bitmask over
    the indices of odd primes)."""
    always2 = _W["always2"]
    pair_masks = _W["pair_masks"]
    n_evens = len(always2)
    coverage = 0
    max_gap = 0
    cur_gap = 0
    for idx in range(n_evens):
        built = always2[idx]
        if not built:
            for pm in pair_masks[idx]:
                if pm & subset_mask == pm:
                    built = True
                    break
        if built:
            coverage += 1
            if cur_gap > max_gap:
                max_gap = cur_gap
            cur_gap = 0
        else:
            cur_gap += 1
    if cur_gap > max_gap:
        max_gap = cur_gap
    return coverage, max_gap


def _worker_task(args):
    k, n_total, m, r_lo, r_hi = args
    combo = unrank_combination(m, k, r_lo)
    n_evens = len(_W["evens"])

    sum_cov = 0
    min_cov = n_evens + 1
    min_cov_combo = None
    max_cov = -1
    max_cov_combo = None
    sum_gap = 0
    max_gap_seen = -1
    max_gap_combo = None

    r = r_lo
    while r < r_hi:
        mask = 0
        for i in combo:
            mask |= (1 << i)
        cov, gap = _eval_subset(mask)
        sum_cov += cov
        sum_gap += gap
        if cov < min_cov:
            min_cov = cov
            min_cov_combo = tuple(combo)
        if cov > max_cov:
            max_cov = cov
            max_cov_combo = tuple(combo)
        if gap > max_gap_seen:
            max_gap_seen = gap
            max_gap_combo = tuple(combo)
        r += 1
        if r < r_hi:
            nxt = next_combination(combo, m)
            if nxt is None:
                break
            combo = nxt

    count = r - r_lo
    return (k, count, sum_cov, min_cov, min_cov_combo, max_cov, max_cov_combo,
            sum_gap, max_gap_seen, max_gap_combo)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pmax", type=int, default=97, help="upper bound of the prime base")
    ap.add_argument("--workers", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--chunks-per-worker", type=int, default=16)
    ap.add_argument("--max-combos-per-level-hard-cap", type=int, default=200_000_000,
                     help="safeguard: if C(m,k) exceeds this for some k, that level is "
                          "SKIPPED instead of computed exhaustively "
                          "(should not happen at the default pmax=97)")
    ap.add_argument("--out", type=str, default="base_puncture_summary.txt")
    args = ap.parse_args()

    t_start = time.time()
    primes = primes_upto(args.pmax)
    if not primes or primes[0] != 2:
        raise SystemExit("the base must contain 2")
    p_max_eff = primes[-1]
    odd_primes = [p for p in primes if p != 2]
    m = len(odd_primes)
    prime_set = set(primes)
    prime_index = {p: i for i, p in enumerate(odd_primes)}

    window_hi = 2 * p_max_eff
    evens = list(range(4, window_hi + 1, 2))

    print(f"[main] Base: {len(primes)} primes <= {args.pmax} (effective Pmax={p_max_eff}), "
          f"{m} odd primes to puncture.", flush=True)
    print(f"[main] Window: [4, {window_hi}], {len(evens)} even numbers to check.", flush=True)

    always2 = []
    pair_masks: list[list[int]] = []
    for n in evens:
        c = n - 2
        always2.append(c in prime_set)
        masks = []
        for p in odd_primes:
            if p > n // 2:
                break
            q = n - p
            if q in prime_index or q == p:
                if q in prime_index:
                    i, j = prime_index[p], prime_index[q]
                    masks.append((1 << i) | (1 << j))
        pair_masks.append(masks)

    # baseline sanity check (full base)
    full_mask = (1 << m) - 1
    cov0, gap0 = 0, 0
    cur = 0
    for idx, n in enumerate(evens):
        built = always2[idx] or any(pm & full_mask == pm for pm in pair_masks[idx])
        if built:
            cov0 += 1
            cur = 0
        else:
            cur += 1
            gap0 = max(gap0, cur)
    print(f"[main] Full base: coverage {cov0}/{len(evens)} "
          f"({100*cov0/len(evens):.2f}%), max gap (in steps of 2) = {gap0}", flush=True)

    ctx = get_context("spawn")
    results_by_k = {}
    with ProcessPoolExecutor(
        max_workers=args.workers, mp_context=ctx,
        initializer=_init_worker, initargs=(evens, always2, pair_masks, m),
    ) as pool:
        for k in range(m, 0, -1):
            total = comb(m, k)
            t0 = time.time()
            n_chunks = args.workers * args.chunks_per_worker
            if total > args.max_combos_per_level_hard_cap:
                print(f"[main] k={k}: C({m},{k})={total:,} exceeds the limit -- "
                      f"SKIPPING the exhaustive scan (unexpected at the default pmax).",
                      flush=True)
                continue
            chunks = make_rank_chunks(total, min(n_chunks, total))
            tasks = [(k, total, m, lo, hi) for lo, hi in chunks]

            sum_cov = 0
            min_cov = len(evens) + 1
            min_cov_combo = None
            max_cov = -1
            max_cov_combo = None
            sum_gap = 0
            max_gap_seen = -1
            max_gap_combo = None
            done_count = 0

            for (_, count, s_cov, mn_cov, mn_combo, mx_cov, mx_combo,
                 s_gap, mx_gap, mx_gap_combo) in pool.map(_worker_task, tasks):
                sum_cov += s_cov
                sum_gap += s_gap
                done_count += count
                if mn_cov < min_cov:
                    min_cov, min_cov_combo = mn_cov, mn_combo
                if mx_cov > max_cov:
                    max_cov, max_cov_combo = mx_cov, mx_combo
                if mx_gap > max_gap_seen:
                    max_gap_seen, max_gap_combo = mx_gap, mx_gap_combo

            results_by_k[k] = dict(
                total=total, mean_cov=sum_cov / done_count, min_cov=min_cov,
                min_cov_combo=min_cov_combo, max_cov=max_cov, max_cov_combo=max_cov_combo,
                mean_gap=sum_gap / done_count, max_gap=max_gap_seen,
                max_gap_combo=max_gap_combo,
            )
            print(f"[main] k={k:>2} (removed {m-k:>2}/{m}): C({m},{k})={total:>10,} "
                  f"subsets in {time.time()-t0:.1f}s -- "
                  f"mean_cov={100*sum_cov/done_count/len(evens):.2f}%  "
                  f"worst_cov={100*min_cov/len(evens):.2f}%  max_gap={max_gap_seen}",
                  flush=True)

    with open(args.out, "w") as f:
        def w(line=""):
            print(line)
            f.write(line + "\n")

        w(f"base_puncture_scan.py summary -- base of primes <= {args.pmax} "
          f"(effective Pmax={p_max_eff}, {len(primes)} primes, {m} odd primes)")
        w(f"window = [4, {window_hi}], {len(evens)} even numbers, "
          f"total_time={time.time()-t_start:.1f}s")
        w(f"FULL BASE: coverage {cov0}/{len(evens)} ({100*cov0/len(evens):.2f}%), "
          f"max gap = {gap0}")
        w("=" * 100)
        w(f"{'k':>3} {'removed':>9} {'C(m,k)':>12} {'mean cov%':>10} {'worst cov%':>11} "
          f"{'mean maxgap':>12} {'worst maxgap':>13}")
        for k in range(m, 0, -1):
            r = results_by_k.get(k)
            if r is None:
                continue
            w(f"{k:>3} {m-k:>9} {r['total']:>12,} "
              f"{100*r['mean_cov']/len(evens):>9.2f}% {100*r['min_cov']/len(evens):>10.2f}% "
              f"{r['mean_gap']:>12.2f} {r['max_gap']:>13}")
        w()
        w("Worst specific subsets (lowest coverage) at several k levels:")
        for k in sorted(results_by_k, reverse=True):
            r = results_by_k[k]
            kept = sorted(odd_primes[i] for i in r["min_cov_combo"])
            removed = sorted(set(odd_primes) - set(kept))
            w(f"  k={k}: coverage {100*r['min_cov']/len(evens):.2f}% -- "
              f"REMAINING odd primes: {kept}" if len(kept) <= len(removed) else
              f"  k={k}: coverage {100*r['min_cov']/len(evens):.2f}% -- "
              f"REMOVED: {removed}")
        w()
        w("Subsets with the largest gap (longest run of unbuilt even numbers):")
        for k in sorted(results_by_k, reverse=True):
            r = results_by_k[k]
            kept = sorted(odd_primes[i] for i in r["max_gap_combo"])
            removed = sorted(set(odd_primes) - set(kept))
            w(f"  k={k}: max gap = {r['max_gap']} -- "
              f"REMAINING odd primes: {kept}" if len(kept) <= len(removed) else
              f"  k={k}: max gap = {r['max_gap']} -- "
              f"REMOVED: {removed}")

    print(f"\n[main] Wrote {args.out}", flush=True)


if __name__ == "__main__":
    main()
