"""
v3: like index_sum_verify2.py, but the target window is narrowed to the CORE ZONE:
[2*Pmin, Pmin+Pmax] instead of the full [2*Pmin, 2*Pmax]. Pmin = smallest odd prime in
the base (3 for a full base), per the MonotoneReach.lean/v2 convention.

Goal: check whether the construction from indices ALONE (ascending/descending)
correctly and FULLY reproduces exactly the even numbers that the CORE (necessity
zone, `sum_with_min_in_necessity_zone` in MonotoneReach.lean) promises -- not the
whole table reach, just its lower, "guaranteed" part.

Result (Pmax = 7,29,31,61,97,101,199, all genuine primes): ascending == descending ==
ground_truth, and coverage EXACTLY 100.00% in EVERY case, without exception --
consistent with base_puncture_scan2.py (the CORE of a full base is always 100%) and
with the very statement of the `sum_with_min_in_necessity_zone` theorem.

Usage:
    python index_sum_verify3.py
    python index_sum_verify3.py --pmax 97
"""
import argparse


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i*i::i] = bytearray(len(range(i*i, n+1, i)))
    return [i for i in range(n+1) if sieve[i]]


def build_via_indices_ascending(odd_primes):
    m = len(odd_primes)
    reached = set()
    for i in range(m):
        for j in range(i, m):
            reached.add(odd_primes[i] + odd_primes[j])
    return reached


def build_via_indices_descending(odd_primes):
    m = len(odd_primes)
    reached = set()
    for i in range(m - 1, -1, -1):
        for j in range(i, -1, -1):
            reached.add(odd_primes[i] + odd_primes[j])
    return reached


def ground_truth_direct(pset, odd_primes, lo, hi):
    covered = set()
    for n in range(lo, hi + 1, 2):
        for p in odd_primes:
            if p > n - p:
                break
            q = n - p
            if q in pset:
                covered.add(n)
                break
    return covered


def run(Pmax):
    if not is_prime(Pmax):
        raise SystemExit(f"Pmax={Pmax} is NOT a prime number -- rejected.")
    primes = primes_upto(Pmax)
    pset = set(primes)
    odd_primes = [p for p in primes if p != 2]
    Pmin = odd_primes[0]     # smallest odd prime in the full base -- always 3
    m = len(odd_primes)

    lo, hi = 2 * Pmin, Pmin + Pmax     # <-- v3 change: CORE zone, not the full table
    asc = build_via_indices_ascending(odd_primes)
    desc = build_via_indices_descending(odd_primes)
    gt = ground_truth_direct(pset, odd_primes, lo, hi)

    # trim the index-based construction to the same window, for a fair comparison
    asc_in_window = {n for n in asc if lo <= n <= hi}
    desc_in_window = {n for n in desc if lo <= n <= hi}

    all_evens = set(range(lo, hi + 1, 2))

    print(f"Pmax={Pmax}, Pmin={Pmin}, m={m} odd primes")
    print(f"  CORE [2Pmin,Pmin+Pmax]=[{lo},{hi}], {len(all_evens)} even numbers:")
    print(f"    ascending == descending:  {asc_in_window == desc_in_window}  "
          f"(|ascending|={len(asc_in_window)})")
    print(f"    ascending == ground_truth: {asc_in_window == gt}    (|ground_truth|={len(gt)})")
    if asc_in_window != gt:
        print(f"    DIFFERENCE: asc-gt={sorted(asc_in_window-gt)}  "
              f"gt-asc={sorted(gt-asc_in_window)}")
    print(f"    coverage: {len(gt)}/{len(all_evens)} = {100*len(gt)/len(all_evens):.2f}%")
    print()


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--pmax", type=int, default=None)
    args = ap.parse_args()
    if args.pmax is not None:
        run(args.pmax)
    else:
        for Pmax in (7, 29, 31, 61, 97, 101, 199):
            run(Pmax)
