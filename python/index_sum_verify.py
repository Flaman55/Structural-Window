"""
index_sum_verify.py -- builds Goldbach sums EXCLUSIVELY from base indices (not values),
substituting the actual values only at the end, and verifies that this correctly
produces ALL even numbers in the window -- exactly `reachableSums` from
MonotoneReach.lean, checked empirically.

The base is fully ordered (the next prime in the base is always larger), so index
pairs can be walked ascending (i,j) i=0..m-1, j=i..m-1 -- or descending, from the
largest indices down. Both orderings must produce EXACTLY the same set, since these
are just two ways of walking the same full set of pairs -- this is a test of whether
the "full ordering" of indices really is independent of scan direction.

A third, INDEPENDENT method (ground truth): for every even n in the window, directly
check whether there's a prime p<=n/2 from the base such that n-p is also prime in the
base -- this is EXACTLY what the earlier scripts (base_puncture_scan*.py) computed,
but rewritten from scratch, independently of the index-based approach, so it's a true
cross-check rather than the same code copied twice.

Result (pmax=7,30,60,97, run in the sandbox): ascending == descending == ground_truth
in ALL four cases, exactly matching the previously measured full-base coverage
(93.75% at pmax=97, 87.93% at pmax=60) -- the `reachableSums`-style construction from
indices alone is confirmed correct, independent of scan direction.

Usage:
    python index_sum_verify.py            # by default tests pmax = 7, 30, 60, 97
    python index_sum_verify.py --pmax 200  # a single larger test
"""
import argparse
import time


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i * i:: i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if sieve[i]]


def build_via_indices_ascending(odd_primes):
    """i=0..m-1, j=i..m-1 ascending -- pure index geometry, values substituted
    at the end."""
    m = len(odd_primes)
    reached = set()
    for i in range(m):
        for j in range(i, m):
            reached.add(odd_primes[i] + odd_primes[j])
    return reached


def build_via_indices_descending(odd_primes):
    """The same thing, but walked from the largest indices down -- must yield an
    identical set, since it's the same full set of pairs, just a different visiting
    order."""
    m = len(odd_primes)
    reached = set()
    for i in range(m - 1, -1, -1):
        for j in range(i, -1, -1):
            reached.add(odd_primes[i] + odd_primes[j])
    return reached


def ground_truth_direct(primes, odd_primes, window_hi):
    """Independent method: direct check of every even n against VALUES (not
    indices) -- the same kind of computation as base_puncture_scan*.py, but written
    from scratch as an independent cross-check."""
    pset = set(primes)
    covered = set()
    for n in range(4, window_hi + 1, 2):
        if n - 2 in pset:  # 2+2=4, the only case where this happens
            covered.add(n)
            continue
        for p in odd_primes:
            if p > n - p:
                break
            q = n - p
            if q in pset:
                covered.add(n)
                break
    return covered


def run(pmax):
    primes = primes_upto(pmax)
    odd_primes = [p for p in primes if p != 2]
    m = len(odd_primes)
    Pmax_eff = primes[-1]
    window_hi = 2 * Pmax_eff

    t0 = time.time()
    asc = build_via_indices_ascending(odd_primes)
    asc.add(4)  # trivial case 2+2, outside the odd indices
    t1 = time.time()
    desc = build_via_indices_descending(odd_primes)
    desc.add(4)
    t2 = time.time()
    gt = ground_truth_direct(primes, odd_primes, window_hi)
    t3 = time.time()

    all_evens = set(range(4, window_hi + 1, 2))

    print(f"pmax={pmax}, Pmax_eff={Pmax_eff}, m={m} odd primes, "
          f"window=[4,{window_hi}], {len(all_evens)} even numbers")
    print(f"time: ascending={t1-t0:.4f}s descending={t2-t1:.4f}s ground_truth={t3-t2:.4f}s")
    print()
    print(f"ascending == descending:  {asc == desc}  "
          f"(|ascending|={len(asc)}, |descending|={len(desc)})")
    print(f"ascending == ground_truth:  {asc == gt}  "
          f"(|ascending|={len(asc)}, |ground_truth|={len(gt)})")
    if asc != gt:
        print(f"  DIFFERENCE (ascending - ground_truth): {sorted(asc - gt)}")
        print(f"  DIFFERENCE (ground_truth - ascending): {sorted(gt - asc)}")

    uncovered = sorted(all_evens - gt)
    print()
    print(f"full-base coverage: {len(gt)}/{len(all_evens)} = {100*len(gt)/len(all_evens):.2f}%")
    if uncovered:
        print(f"  UNcovered n (outside the reach of the index construction): {uncovered}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--pmax", type=int, default=None)
    args = ap.parse_args()

    if args.pmax is not None:
        run(args.pmax)
    else:
        for pmax in (7, 30, 60, 97):
            run(pmax)
            print("=" * 90)
