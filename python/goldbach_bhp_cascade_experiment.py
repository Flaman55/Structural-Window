"""
Does Goldbach extraction still work without gaps when the base is grown via BHP's window
instead of Bertrand's?

So far in this project, StructuralWindow.Cascade generates the base's Pmax via Bertrand's
postulate: anchor(k+1) = the largest prime in (anchor k, 2*anchor k] -- a wide window,
doubling Pmax at (worst case) every step. StructuralWindow.Goldbach's necessity-zone coverage
(CascadeOldBaseSufficiency, MonotoneReach, NecessityZoneCheck) is built and checked against
that same Bertrand-driven cascade.

This script drives the identical cascade construction with BHP's much narrower window instead
(anchor(k+1) = the largest prime in (anchor k, anchor k + ceil(anchor_k^0.52)]), and asks the
same structural question at every step: does the OLD base (primes <= Pmax before this step)
already cover every even number newly entering the necessity zone [2*Pmin, Pmin+Pmax], or does
covering it require primes only unlocked by this step's new window -- and if so, does the FULL
new base (old + everything in the new window) always patch it, or can a genuine, permanent gap
appear?

Known from window_sieve_legendre_experiment.py's own scan: BHP's window (theta=0.52) has NO
prime for exactly three small anchors (A=7, 113, 114) and none found beyond that in a dense
scan to 60,000 -- matching BHP_GapCertificate_eventually's own honest "some A0" qualifier (the
window guarantee only kicks in eventually, not for every A). So a BHP-driven cascade seeded at
Bertrand's own anchor(0)=2 stalls almost immediately; this script seeds the BHP cascade past
that zone (seed=1000) to test it in the regime where BHP's certificate is actually meant to
apply, and reports the stall from seed=2 as a separate, expected data point.
"""
import math
import bisect
import time

LIMIT = 6_000_000
Pmin = 2
SEED = 1000
TARGET = 5_000_000


def sieve(limit):
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i:limit + 1:i] = bytearray(len(range(i * i, limit + 1, i)))
    return is_p, [i for i in range(2, limit + 1) if is_p[i]]


def bhp_law(A):
    return math.ceil(A ** 0.52)


def make_next_anchor(primes, window_fn):
    def next_anchor(A):
        hi = A + window_fn(A)
        idx = bisect.bisect_right(primes, hi) - 1
        if idx < 0 or primes[idx] <= A:
            return None
        return primes[idx]
    return next_anchor


def build_cascade(step_fn, seed, target):
    seq = [seed]
    A = seed
    while A < target:
        nA = step_fn(A)
        if nA is None:
            print(f"  cascade stalled at A={A}")
            break
        seq.append(nA)
        A = nA
    return seq


def old_base_check(seq, primes, is_p, label):
    def has_rep_le(n, pmax_idx_hi):
        half = n // 2
        for i in range(pmax_idx_hi):
            p = primes[i]
            if p > half:
                return False
            if is_p[n - p]:
                return True
        return False

    t0 = time.time()
    old_base_holes = 0
    unpatched = 0
    total_checked = 0
    hole_examples = []
    for k in range(len(seq) - 1):
        Pold, Pnew = seq[k], seq[k + 1]
        idx_old = bisect.bisect_right(primes, Pold)
        idx_new = bisect.bisect_right(primes, Pnew)
        lo, hi = Pmin + Pold, Pmin + Pnew
        n = lo + 1 if (lo + 1) % 2 == 0 else lo + 2
        while n <= hi:
            total_checked += 1
            if not has_rep_le(n, idx_old):
                old_base_holes += 1
                if not has_rep_le(n, idx_new):
                    unpatched += 1
                    if len(hole_examples) < 10:
                        hole_examples.append((n, Pold, Pnew))
            n += 2
    print(f"[{label}] {len(seq) - 1} steps, {total_checked} evens checked in {time.time() - t0:.1f}s")
    print(f"[{label}]   old-base-alone holes: {old_base_holes}  |  UNPATCHED (genuine gap): {unpatched}")
    if hole_examples:
        print(f"[{label}]   examples: {hole_examples}")


t0 = time.time()
is_p, primes = sieve(LIMIT)
print(f"sieved {len(primes)} primes up to {LIMIT} in {time.time() - t0:.1f}s")

next_bhp = make_next_anchor(primes, bhp_law)
next_bertrand = make_next_anchor(primes, lambda A: A)  # window A -> hi=2A, i.e. law=A (Bertrand)

print()
print("BHP cascade seeded at Cascade's own anchor(0)=2 (expect early stall -- BHP is only")
print("eventually true, per BHP_GapCertificate_eventually / the known failures at A=7,113,114):")
bhp_from_2 = build_cascade(next_bhp, 2, TARGET)
print(f"  sequence: {bhp_from_2}")

print()
print(f"BHP cascade seeded past that zone (seed={SEED}), and Bertrand cascade from the same seed,")
print(f"both run to target Pmax~{TARGET}:")
bhp_seq = build_cascade(next_bhp, SEED, TARGET)
bert_seq = build_cascade(next_bertrand, SEED, TARGET)
print(f"  BHP: {len(bhp_seq)} steps to Pmax={bhp_seq[-1]}")
print(f"  Bertrand: {len(bert_seq)} steps to Pmax={bert_seq[-1]}  "
      f"({len(bhp_seq) / len(bert_seq):.0f}x fewer steps than BHP)")
print()
old_base_check(bhp_seq, primes, is_p, "BHP")
print()
old_base_check(bert_seq, primes, is_p, "Bertrand")

print()
print("Also from Cascade's true seed=2 (Bertrand only, BHP already shown to stall there):")
bert_from_2 = build_cascade(next_bertrand, 2, TARGET)
old_base_check(bert_from_2, primes, is_p, "Bertrand(seed=2)")
