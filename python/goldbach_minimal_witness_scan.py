"""
Minimal-witness Goldbach scan: for each even n, find only the SMALLEST-index witness
(the smallest prime p with n-p also prime) and move on -- no enumeration of other
representations, no full index-pair sumset (contrast with MonotoneReach.reachableSums /
index_sum_verify*.py, which builds ALL pairs (i,j) from the base at once). Base growth is
driven by Bertrand's own window (StructuralWindow.Cascade: nextAnchor = largest prime in
(A,2A]), so every cascade step's base is unconditionally guaranteed nonempty and growing.

This is a self-contained, in-memory-sieve version of what witness_verify_stepbound.py
already does against the on-disk prime warehouse (H:\\Prime_Storage) at far larger
scale (up to ~4.1e18) -- this script exists to see how far the identical minimal-witness
methodology reaches using nothing but an ordinary numpy sieve, inside a single run, with no
warehouse dependency.

Result at LIMIT=36,000,000 (this run): every even 4..36,000,000 has a witness, none missing,
smallest witness never exceeding 941, ~35s total (sieve + scan) on the machine this was run
on. Bottleneck is the sieve/array size (O(LIMIT) memory), not the witness search itself --
witnesses stay tiny (empirically <1000 throughout), so almost all of the scan time is spent on
the first several primes, which still have to touch every not-yet-solved n once.

SCOPE NOTE, added after review: this script's Bertrand cascade tracking is bookkeeping only --
n is allowed to run all the way to LIMIT regardless of where the cascade's anchor (Pmax)
currently stands, and q=n-p is accepted as soon as it is prime, with no check that q<=Pmax.
For large n this means q is frequently *larger* than the cascade's current base (e.g. checking
n=36,000,000 while the cascade anchor is still far below that). That is a perfectly valid check
of unrestricted Goldbach for n up to LIMIT, but it is NOT the same claim as the paper's
CascadeOldBaseSufficiency / NecessityZoneCovered (SS4.2-4.3), which require p,q to both come
from the base actually established by the current cascade step -- n must not outrun Pmax+2. See
goldbach_paced_necessity_zone_scan.py for the version that paces n to the cascade correctly and
explicitly asserts q<=Pmax at every witness found.
"""
import time
import numpy as np


def sieve(limit):
    is_p = np.ones(limit + 1, dtype=bool)
    is_p[:2] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i::i] = False
    return is_p


def next_anchor(A, primes):
    """StructuralWindow.Cascade.nextAnchor: the largest prime in (A, 2A]."""
    idx = np.searchsorted(primes, 2 * A, side="right") - 1
    return int(primes[idx])


def build_bertrand_cascade(limit, primes):
    anchors = [2]
    while anchors[-1] < limit:
        a = next_anchor(anchors[-1], primes)
        if a <= anchors[-1]:
            break
        anchors.append(a)
    return anchors


def minimal_witness_scan(limit, is_p, primes):
    """For each even n in [4, limit], find the smallest prime p with n-p also prime.
    Processes candidates in increasing p order across all not-yet-solved n at once
    (vectorized), but the RESULT for each n is exactly its smallest-index witness --
    the same value a strictly sequential, n-by-n, smallest-p-first search would find."""
    n_vals = np.arange(4, limit + 1, 2, dtype=np.int64)
    witness = np.zeros(len(n_vals), dtype=np.int64)
    unsolved = np.ones(len(n_vals), dtype=bool)
    for p in primes.tolist():
        if not unsolved.any():
            break
        if p > limit // 2:
            break
        idx = np.nonzero(unsolved)[0]
        cand = n_vals[idx] - p
        valid = cand >= p
        ok = np.zeros(len(idx), dtype=bool)
        if valid.any():
            ok[valid] = is_p[cand[valid]]
        found = idx[ok]
        if len(found):
            witness[found] = p
            unsolved[found] = False
    return n_vals, witness, unsolved


if __name__ == "__main__":
    LIMIT = 36_000_000

    t0 = time.time()
    is_p = sieve(LIMIT)
    primes = np.nonzero(is_p)[0]
    print(f"sieved {len(primes)} primes up to {LIMIT} in {time.time() - t0:.1f}s")

    t0 = time.time()
    anchors = build_bertrand_cascade(LIMIT, primes)
    print(f"Bertrand cascade: {len(anchors)} steps to anchor={anchors[-1]} "
          f"in {time.time() - t0:.2f}s")

    t0 = time.time()
    n_vals, witness, unsolved = minimal_witness_scan(LIMIT, is_p, primes)
    elapsed = time.time() - t0
    missing = int(unsolved.sum())
    print(f"minimal-witness scan: {len(n_vals)} evens in {elapsed:.1f}s "
          f"({len(n_vals) / elapsed:,.0f} n/s)")
    print(f"  missing (no witness found): {missing}")
    if missing:
        print(f"  first missing n: {int(n_vals[unsolved][0])}")
    else:
        print(f"  witness min/max/mean: {int(witness.min())} / {int(witness.max())} / "
              f"{witness.mean():.2f}")
