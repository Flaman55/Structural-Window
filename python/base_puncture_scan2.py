"""
base_puncture_scan2.py -- how Goldbach coverage collapses as the base is punctured,
split into a "core" zone [4, Pmin+Pmax(S)] and an "extension" zone
(Pmin+Pmax(S), 2*Pmax_full_base] -- in a SINGLE result, per subset S.

Continuation of base_puncture_scan.py. That earlier script measured coverage of the
whole, FIXED window [4, 2*Pmax_full_base] (Pmax_full_base = Pmax of the full,
unpunctured base) -- and showed that even a full base does NOT cover 100% of that
window (87.93% at pmax=60), consistent with the earlier measurement of "87-99%
coverage outside Pmin+Pmax" from the Pmin+Pmax vs 2Pmax analysis.

Now: instead of a single window, for EVERY SUBSET S we separately determine its OWN
necessity threshold t(S) = Pmin(S) + Pmax(S). In this experiment 2 is always in the
base, so Pmin(S) = 2 always, and Pmax(S) = the largest odd prime remaining in S --
i.e. t(S) = 2 + max(S), exactly the counterpart of `B+2` from
`additiveSelfContained_of_hasGoldbachRep` in Lean, applied to THIS subset, not to the
full base.

Every even n in the FIXED window [4, 2*Pmax_full_base] falls into one of two zones,
per subset:
  * CORE:      n <= t(S)   -- the zone where (if a representation existed) necessity
               forces p,q <= max(S); this is the narrowest region where full coverage
               could be expected at all.
  * EXTENSION: n >  t(S)   -- the rest of the fixed window, up to 2*Pmax_full_base;
               here necessity guarantees nothing anymore, it's measurement only.

For every level k (number of odd primes remaining) we report THREE sets of
statistics over ALL C(m,k) subsets: the WHOLE fixed window (as in the previous
script), CORE, EXTENSION -- each with mean/worst coverage and the largest gap, plus
the specific worst subset for each zone separately.

A test on the base 2,3,5,7 (pmax=7) showed something concrete: at k=2 (removing one
odd prime), the CORE suffers most from removing the SMALLEST prime (removing 3 ->
CORE drops to 33%), while the EXTENSION suffers most from removing the LARGEST
(removing 7 -> EXTENSION drops to 50%) -- DIFFERENT elements hurt different zones,
not the same one.
A test at pmax=50 (14 odd primes, 16384 subsets) took 0.2s on 2 cores.

Usage:
    python base_puncture_scan2.py --pmax 97 --workers 24

Output: base_puncture_summary2.txt
"""
import argparse
import bisect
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


_W: dict = {}


def _init_worker(evens: list[int], always2: list[bool], pair_masks: list[list[int]],
                  m: int, split_idx_for_maxidx: list[int]):
    _W["evens"] = evens
    _W["always2"] = always2
    _W["pair_masks"] = pair_masks
    _W["m"] = m
    _W["split_idx_for_maxidx"] = split_idx_for_maxidx


def _eval_subset_split(subset_mask: int, split_idx: int):
    """A single pass over the window, computing WHOLE, CORE (idx<split_idx) and
    EXTENSION (idx>=split_idx) simultaneously. Returns (covTotal,gapTotal,covA,gapA,sizeA,
    covB,gapB,sizeB)."""
    always2 = _W["always2"]
    pair_masks = _W["pair_masks"]
    n_evens = len(always2)

    cov_t = cov_a = cov_b = 0
    cur_t = cur_a = cur_b = 0
    max_t = max_a = max_b = 0

    for idx in range(n_evens):
        built = always2[idx]
        if not built:
            for pm in pair_masks[idx]:
                if pm & subset_mask == pm:
                    built = True
                    break
        if built:
            cov_t += 1
            if cur_t > max_t:
                max_t = cur_t
            cur_t = 0
        else:
            cur_t += 1

        if idx < split_idx:
            if built:
                cov_a += 1
                if cur_a > max_a:
                    max_a = cur_a
                cur_a = 0
            else:
                cur_a += 1
        else:
            if built:
                cov_b += 1
                if cur_b > max_b:
                    max_b = cur_b
                cur_b = 0
            else:
                cur_b += 1

    if cur_t > max_t:
        max_t = cur_t
    if cur_a > max_a:
        max_a = cur_a
    if cur_b > max_b:
        max_b = cur_b

    size_a = split_idx
    size_b = n_evens - split_idx
    return cov_t, max_t, cov_a, max_a, size_a, cov_b, max_b, size_b


def _worker_task(args):
    k, m, r_lo, r_hi = args
    split_idx_for_maxidx = _W["split_idx_for_maxidx"]
    combo = unrank_combination(m, k, r_lo)

    sum_fracT = 0.0
    min_fracT = 2.0
    min_fracT_combo = None
    sum_gapT = 0
    max_gapT = -1
    max_gapT_combo = None

    sum_fracA = 0.0
    min_fracA = 2.0
    min_fracA_combo = None
    sum_gapA = 0
    max_gapA = -1
    max_gapA_combo = None

    sum_fracB = 0.0
    min_fracB = 2.0
    min_fracB_combo = None
    countB = 0
    sum_gapB = 0
    max_gapB = -1
    max_gapB_combo = None

    r = r_lo
    while r < r_hi:
        mask = 0
        for i in combo:
            mask |= (1 << i)
        split_idx = split_idx_for_maxidx[combo[-1]]
        cov_t, gap_t, cov_a, gap_a, size_a, cov_b, gap_b, size_b = \
            _eval_subset_split(mask, split_idx)

        n_evens = size_a + size_b
        frac_t = cov_t / n_evens
        frac_a = cov_a / size_a
        sum_fracT += frac_t
        sum_gapT += gap_t
        if frac_t < min_fracT:
            min_fracT, min_fracT_combo = frac_t, tuple(combo)
        if gap_t > max_gapT:
            max_gapT, max_gapT_combo = gap_t, tuple(combo)

        sum_fracA += frac_a
        sum_gapA += gap_a
        if frac_a < min_fracA:
            min_fracA, min_fracA_combo = frac_a, tuple(combo)
        if gap_a > max_gapA:
            max_gapA, max_gapA_combo = gap_a, tuple(combo)

        if size_b > 0:
            frac_b = cov_b / size_b
            sum_fracB += frac_b
            sum_gapB += gap_b
            countB += 1
            if frac_b < min_fracB:
                min_fracB, min_fracB_combo = frac_b, tuple(combo)
            if gap_b > max_gapB:
                max_gapB, max_gapB_combo = gap_b, tuple(combo)

        r += 1
        if r < r_hi:
            nxt = next_combination(combo, m)
            if nxt is None:
                break
            combo = nxt

    count = r - r_lo
    return (k, count, sum_fracT, min_fracT, min_fracT_combo, sum_gapT, max_gapT, max_gapT_combo,
            sum_fracA, min_fracA, min_fracA_combo, sum_gapA, max_gapA, max_gapA_combo,
            sum_fracB, min_fracB, min_fracB_combo, sum_gapB, max_gapB, max_gapB_combo, countB)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pmax", type=int, default=97)
    ap.add_argument("--workers", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--chunks-per-worker", type=int, default=16)
    ap.add_argument("--max-combos-per-level-hard-cap", type=int, default=200_000_000)
    ap.add_argument("--out", type=str, default="base_puncture_summary2.txt")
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
    print(f"[main] Fixed window: [4, {window_hi}], {len(evens)} even numbers.", flush=True)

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
            if q in prime_index:
                i, j = prime_index[p], prime_index[q]
                masks.append((1 << i) | (1 << j))
        pair_masks.append(masks)

    # for every possible "largest index of a present prime" j, the threshold
    # t = 2 + odd_primes[j]; split_idx = how many evens <= t
    split_idx_for_maxidx = [bisect.bisect_right(evens, 2 + odd_primes[j]) for j in range(m)]

    ctx = get_context("spawn")
    results_by_k = {}
    with ProcessPoolExecutor(
        max_workers=args.workers, mp_context=ctx,
        initializer=_init_worker,
        initargs=(evens, always2, pair_masks, m, split_idx_for_maxidx),
    ) as pool:
        for k in range(m, 0, -1):
            total = comb(m, k)
            if total > args.max_combos_per_level_hard_cap:
                print(f"[main] k={k}: C({m},{k})={total:,} exceeds the limit -- SKIPPING.",
                      flush=True)
                continue
            t0 = time.time()
            n_chunks = min(args.workers * args.chunks_per_worker, total)
            chunks = make_rank_chunks(total, n_chunks)
            tasks = [(k, m, lo, hi) for lo, hi in chunks]

            sum_fracT = 0.0; min_fracT = 2.0; min_fracT_combo = None
            sum_gapT = 0; max_gapT = -1; max_gapT_combo = None
            sum_fracA = 0.0; min_fracA = 2.0; min_fracA_combo = None
            sum_gapA = 0; max_gapA = -1; max_gapA_combo = None
            sum_fracB = 0.0; min_fracB = 2.0; min_fracB_combo = None
            sum_gapB = 0; max_gapB = -1; max_gapB_combo = None
            done = 0; countB_total = 0

            for (_, count, s_fT, mn_fT, mn_fT_c, s_gT, mx_gT, mx_gT_c,
                 s_fA, mn_fA, mn_fA_c, s_gA, mx_gA, mx_gA_c,
                 s_fB, mn_fB, mn_fB_c, s_gB, mx_gB, mx_gB_c, cB) in pool.map(_worker_task, tasks):
                sum_fracT += s_fT; sum_gapT += s_gT; done += count
                if mn_fT < min_fracT: min_fracT, min_fracT_combo = mn_fT, mn_fT_c
                if mx_gT > max_gapT: max_gapT, max_gapT_combo = mx_gT, mx_gT_c
                sum_fracA += s_fA; sum_gapA += s_gA
                if mn_fA < min_fracA: min_fracA, min_fracA_combo = mn_fA, mn_fA_c
                if mx_gA > max_gapA: max_gapA, max_gapA_combo = mx_gA, mx_gA_c
                sum_fracB += s_fB; sum_gapB += s_gB; countB_total += cB
                if cB > 0 and mn_fB < min_fracB: min_fracB, min_fracB_combo = mn_fB, mn_fB_c
                if mx_gB > max_gapB: max_gapB, max_gapB_combo = mx_gB, mx_gB_c

            results_by_k[k] = dict(
                total=total, done=done,
                mean_fracT=sum_fracT / done, min_fracT=min_fracT, min_fracT_combo=min_fracT_combo,
                mean_gapT=sum_gapT / done, max_gapT=max_gapT, max_gapT_combo=max_gapT_combo,
                mean_fracA=sum_fracA / done, min_fracA=min_fracA, min_fracA_combo=min_fracA_combo,
                mean_gapA=sum_gapA / done, max_gapA=max_gapA, max_gapA_combo=max_gapA_combo,
                mean_fracB=(sum_fracB / countB_total) if countB_total else float("nan"),
                min_fracB=min_fracB, min_fracB_combo=min_fracB_combo,
                mean_gapB=(sum_gapB / countB_total) if countB_total else float("nan"),
                max_gapB=max_gapB, max_gapB_combo=max_gapB_combo,
            )
            print(f"[main] k={k:>2} (removed {m-k:>2}/{m}): C({m},{k})={total:>10,} in "
                  f"{time.time()-t0:.1f}s -- "
                  f"WHOLE mean={100*sum_fracT/done:.2f}% worst={100*min_fracT:.2f}%  |  "
                  f"CORE mean={100*sum_fracA/done:.2f}% worst={100*min_fracA:.2f}%  |  "
                  f"EXT mean={100*sum_fracB/countB_total if countB_total else float('nan'):.2f}% "
                  f"worst={100*min_fracB:.2f}%", flush=True)

    def describe(combo):
        kept = sorted(odd_primes[i] for i in combo)
        removed = sorted(set(odd_primes) - set(kept))
        if len(kept) <= len(removed):
            return f"KEPT: {kept}"
        return f"REMOVED: {removed}"

    with open(args.out, "w") as f:
        def w(line=""):
            print(line)
            f.write(line + "\n")

        w(f"base_puncture_scan2.py summary -- base of primes <= {args.pmax} "
          f"(effective Pmax={p_max_eff}, {len(primes)} primes, {m} odd primes)")
        w(f"fixed window = [4, {window_hi}], {len(evens)} even numbers. "
          f"CORE(S) = [4, 2+max(S)] (= Pmin+Pmax(S), Pmin=2 always). "
          f"EXTENSION(S) = (2+max(S), {window_hi}].")
        w(f"total_time={time.time()-t_start:.1f}s")
        w("=" * 118)
        w(f"{'k':>3} {'rem':>5} {'C(m,k)':>12} | "
          f"{'WHOLE mean%':>10} {'WHOLE worst%':>11} {'WHOLE gap':>9} | "
          f"{'CORE mean%':>11} {'CORE worst%':>12} {'CORE gap':>10} | "
          f"{'EXT mean%':>11} {'EXT worst%':>12} {'EXT gap':>10}")
        for k in range(m, 0, -1):
            r = results_by_k.get(k)
            if r is None:
                continue
            mfb = r['mean_fracB']
            wfb = r['min_fracB'] if r['min_fracB'] <= 1.0 else float('nan')
            w(f"{k:>3} {m-k:>5} {r['total']:>12,} | "
              f"{100*r['mean_fracT']:>9.2f}% {100*r['min_fracT']:>10.2f}% {r['max_gapT']:>9} | "
              f"{100*r['mean_fracA']:>10.2f}% {100*r['min_fracA']:>11.2f}% {r['max_gapA']:>10} | "
              f"{100*mfb:>10.2f}% {100*wfb:>11.2f}% {r['max_gapB']:>10}")
        w()
        w("Worst specific subsets -- WHOLE window (lowest coverage):")
        for k in sorted(results_by_k, reverse=True):
            r = results_by_k[k]
            w(f"  k={k}: {100*r['min_fracT']:.2f}% -- {describe(r['min_fracT_combo'])}")
        w()
        w("Worst specific subsets -- CORE [4,Pmin+Pmax(S)] (lowest coverage):")
        for k in sorted(results_by_k, reverse=True):
            r = results_by_k[k]
            w(f"  k={k}: {100*r['min_fracA']:.2f}% -- {describe(r['min_fracA_combo'])}")
        w()
        w("Worst specific subsets -- EXTENSION (lowest coverage):")
        for k in sorted(results_by_k, reverse=True):
            r = results_by_k[k]
            if r['min_fracB_combo'] is None:
                continue
            w(f"  k={k}: {100*r['min_fracB']:.2f}% -- {describe(r['min_fracB_combo'])}")
        w()
        w("Subsets with the largest gap -- WHOLE window:")
        for k in sorted(results_by_k, reverse=True):
            r = results_by_k[k]
            w(f"  k={k}: gap={r['max_gapT']} -- {describe(r['max_gapT_combo'])}")
        w()
        w("Subsets with the largest gap -- CORE:")
        for k in sorted(results_by_k, reverse=True):
            r = results_by_k[k]
            w(f"  k={k}: gap={r['max_gapA']} -- {describe(r['max_gapA_combo'])}")
        w()
        w("Subsets with the largest gap -- EXTENSION:")
        for k in sorted(results_by_k, reverse=True):
            r = results_by_k[k]
            if r['max_gapB_combo'] is None:
                continue
            w(f"  k={k}: gap={r['max_gapB']} -- {describe(r['max_gapB_combo'])}")

    print(f"\n[main] Wrote {args.out}", flush=True)


if __name__ == "__main__":
    main()
