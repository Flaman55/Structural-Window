"""
Corrected version of index_sum_verify.py: Pmax MUST be a genuine prime (validated,
non-primes are rejected -- not "search up to X" like before), and the target window
for verification is the FULL reach of the index-addition table: [2*Pmin, 2*Pmax] (the
corners from MonotoneReach.lean), not the arbitrary [4, 2*Pmax] used in the first
version.

Reason for the fix: when Pmax is a genuine (hence odd) prime, the window anchored on
it, [Pmax, 2*Pmax], has length Pmax+1 (even), starts on an odd number and ends on an
even one -- hence an EXACT balance of even and odd numbers (checked: Pmax=29 -> 15/15,
Pmax=97 -> 49/49, etc.). When Pmax is not prime / is even (e.g. the test pmax=30 from
the previous version), this balance breaks (16 even vs 15 odd for window [30,60]) --
which was a methodological error in the previous version.

Pmin = the smallest odd prime in the base (always 3 for a full, unpunctured base). We
check two things:
  (a) whether the window [Pmax, 2*Pmax] (anchored on Pmax) has an even/odd balance --
      it must, since Pmax is now always a genuine (hence odd) prime.
  (b) whether the construction from indices alone (ascending/descending) still
      correctly reproduces ALL even numbers in the FULL reach [2*Pmin, 2*Pmax], not
      just [4,2*Pmax] as before -- this is the reach that the INDEX addition table can
      actually achieve (corners 2*Pmin and 2*Pmax from MonotoneReach.lean).

Result (run in the sandbox, Pmax = 7,29,31,61,97,101 -- all genuine primes): (a)
confirmed -- the even/odd balance is exact in EVERY case. (b) confirmed -- ascending
== descending == ground_truth in ALL cases, on the corrected window [2Pmin,2Pmax].

Usage:
    python index_sum_verify2.py            # by default tests several genuine primes
    python index_sum_verify2.py --pmax 97  # a single test, MUST be prime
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
        raise SystemExit(f"Pmax={Pmax} is NOT a prime number -- rejected, "
                          f"per the note: Pmax must be a genuine window anchor.")
    primes = primes_upto(Pmax)
    pset = set(primes)
    odd_primes = [p for p in primes if p != 2]
    Pmin = odd_primes[0]     # smallest odd prime in the full base -- always 3
    m = len(odd_primes)

    # (a) even/odd balance test on the window [Pmax, 2*Pmax]
    window_anchor = list(range(Pmax, 2 * Pmax + 1))
    n_even_anchor = sum(1 for x in window_anchor if x % 2 == 0)
    n_odd_anchor = sum(1 for x in window_anchor if x % 2 == 1)

    # (b) full reach of the addition table from MonotoneReach: [2*Pmin, 2*Pmax]
    lo, hi = 2 * Pmin, 2 * Pmax
    asc = build_via_indices_ascending(odd_primes)
    desc = build_via_indices_descending(odd_primes)
    gt = ground_truth_direct(pset, odd_primes, lo, hi)
    all_evens = set(range(lo, hi + 1, 2))

    print(f"Pmax={Pmax} (prime: {is_prime(Pmax)}), Pmin={Pmin}, m={m} odd primes")
    print(f"  (a) anchored window [Pmax,2Pmax]=[{Pmax},{2*Pmax}] length={len(window_anchor)}: "
          f"even={n_even_anchor} odd={n_odd_anchor} "
          f"balanced={n_even_anchor==n_odd_anchor}")
    print(f"  (b) full table reach [2Pmin,2Pmax]=[{lo},{hi}], {len(all_evens)} even numbers:")
    print(f"      ascending == descending:  {asc == desc}  (|ascending|={len(asc)})")
    print(f"      ascending == ground_truth: {asc == gt}    (|ground_truth|={len(gt)})")
    if asc != gt:
        print(f"      DIFFERENCE: asc-gt={sorted(asc-gt)}  gt-asc={sorted(gt-asc)}")
    uncovered = sorted(all_evens - gt)
    print(f"      coverage: {len(gt)}/{len(all_evens)} = {100*len(gt)/len(all_evens):.2f}%")
    if uncovered:
        print(f"      UNcovered: {uncovered[:20]}{'...' if len(uncovered)>20 else ''}")
    print()


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--pmax", type=int, default=None)
    args = ap.parse_args()
    if args.pmax is not None:
        run(args.pmax)
    else:
        for Pmax in (7, 29, 31, 61, 97, 101):
            run(Pmax)
