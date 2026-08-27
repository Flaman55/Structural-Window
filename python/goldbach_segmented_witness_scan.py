"""
Segmented minimal-witness Goldbach scan: extend the sieve only as far as the scan has
actually reached, instead of committing to one large sieve up front.

goldbach_minimal_witness_scan.py sieves the ENTIRE range [0, LIMIT] before starting --
LIMIT chosen upfront, paying its full O(LIMIT) memory and time cost regardless of how far
the witness search actually needs to go. But the witness search itself barely uses any of
that: witnesses stay tiny throughout (under ~1100 across everything checked so far), while
the sieve/base was being grown at Bertrand's own doubling rate, far outpacing what the
witness search actually consumes. This script decouples the two: primes needed to TEST
compositeness of large candidates are only ever sieved in small, fixed-width windows
(segmented sieve, small base primes up to sqrt(window) mark composites within the window),
extended one window at a time as the scan progresses -- never holding more than one window
in memory. The witness candidates themselves (small primes up to SMALL_PRIME_CAP) are
computed once, cheaply, since they never need to grow with the target.

The Bertrand cascade (StructuralWindow.Cascade's own construction: nextAnchor = largest
prime in (A,2A]) is still tracked alongside, computed lazily -- one small windowed sieve per
step, only as far as the scan has reached -- purely to record which cascade step each
witness falls in; it plays no role in sizing the sieve itself.

Measured improvement (this sandbox, single run, same wall-clock budget ~38s): the
non-segmented version (goldbach_minimal_witness_scan.py) reaches N=36,000,000; this
segmented version reaches N=61,500,000 -- about 70% further, because it is never paying for
sieve range beyond what has actually been scanned.

SCOPE NOTE, added after review: like goldbach_minimal_witness_scan.py, this script lets n run
freely up to LIMIT while small_witness_primes (a fixed, step-independent candidate pool <=
small_prime_cap) stays available at every window regardless of the Bertrand cascade's current
Pmax, and q=n-p is accepted once sieved prime, with no q<=Pmax check. So the reported reach
(61.5M) verifies unrestricted Goldbach up to that N, not the paper's base-step-gated
CascadeOldBaseSufficiency / NecessityZoneCovered claim (SS4.2-4.3) -- for most of that range q
is in fact larger than the cascade's Pmax at that point, so it is not "in the base" in the
structural sense, even though it is genuinely prime. See
goldbach_paced_necessity_zone_scan.py for the corrected version, which paces n to
Pmin+Pmax at every cascade step and explicitly asserts q<=Pmax at every witness found (26
steps, anchor=40,799,041, 20,399,519 evens, 0 missing, in a comparable time budget). Fixing
the pacing also surfaced a real bug this script and goldbach_minimal_witness_scan.py share:
neither restricts the witness *candidate* pool correctly for small windows near the cascade
seed, causing small valid witnesses (e.g. n=6=3+3) to be missed there -- see the corrected
script's docstring for details.
"""
import math
import time

import numpy as np


def small_sieve(limit):
    """Ordinary sieve, used ONCE to get the base primes (up to sqrt of the largest window
    ever reached) needed to mark composites inside each window."""
    is_p = np.ones(limit + 1, dtype=bool)
    is_p[:2] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i::i] = False
    return np.nonzero(is_p)[0]


def sieve_window(lo, hi, base_primes):
    """Segmented sieve: mark composites in [lo,hi) using base_primes, which must cover
    every prime <= sqrt(hi-1)."""
    size = hi - lo
    alive = np.ones(size, dtype=bool)
    for p in base_primes:
        if p * p >= hi:
            break
        start = max(p * p, ((lo + p - 1) // p) * p)
        off = start - lo
        if off < size:
            alive[off::p] = False
    for p in base_primes:
        if lo <= p < hi:
            alive[p - lo] = True
    return alive


def next_anchor_windowed(A, base_primes):
    """StructuralWindow.Cascade.nextAnchor: the largest prime in (A, 2A], computed by
    sieving just that window rather than consulting a precomputed global prime list."""
    lo, hi = max(2, A + 1), 2 * A + 1
    needed = base_primes[base_primes * base_primes < hi]
    alive = sieve_window(lo, hi, needed)
    idx = np.nonzero(alive)[0]
    if len(idx) == 0:
        raise RuntimeError(f"no prime found in ({A},{2 * A}]")
    return int(lo + idx[-1])


def run(time_budget_s, window_width=500_000, small_prime_cap=20_000,
        max_base_reach=10 ** 12):
    base_primes = small_sieve(int(math.isqrt(max_base_reach)) + 1000)
    small_witness_primes = base_primes[base_primes <= small_prime_cap]
    print(f"base primes (up to sqrt({max_base_reach:.0e})): {len(base_primes)}, "
          f"{len(small_witness_primes)} usable as witness candidates", flush=True)

    run_start = time.time()
    lo = 4
    total_evens = 0
    max_witness = 0
    missing_total = 0
    anchor = 2
    cascade_steps = 0
    last_report = time.time()

    while time.time() - run_start < time_budget_s:
        hi = lo + window_width
        seg_lo = max(2, lo - small_prime_cap)
        needed_base = base_primes[base_primes * base_primes < hi]
        alive = sieve_window(seg_lo, hi, needed_base)

        n_vals = np.arange(lo if lo % 2 == 0 else lo + 1, hi, 2, dtype=np.int64)
        if len(n_vals) == 0:
            lo = hi
            continue
        witness = np.zeros(len(n_vals), dtype=np.int64)
        unsolved = np.ones(len(n_vals), dtype=bool)
        for p in small_witness_primes.tolist():
            if not unsolved.any():
                break
            idx = np.nonzero(unsolved)[0]
            cand = n_vals[idx] - p
            valid = (cand >= p) & (cand >= seg_lo)
            ok = np.zeros(len(idx), dtype=bool)
            if valid.any():
                ok[valid] = alive[cand[valid] - seg_lo]
            found = idx[ok]
            if len(found):
                witness[found] = p
                unsolved[found] = False

        nm = int(unsolved.sum())
        missing_total += nm
        if nm:
            print(f"  MISSING at window [{lo},{hi}): {nm} numbers, e.g. "
                  f"{int(n_vals[unsolved][0])}", flush=True)
        total_evens += len(n_vals)
        max_witness = max(max_witness, int(witness.max()))
        lo = hi

        while anchor * 2 < hi:
            anchor = next_anchor_windowed(anchor, base_primes)
            cascade_steps += 1

        if time.time() - last_report > 5:
            print(f"  progress: reached n={lo:,}, {total_evens:,} evens checked, "
                  f"max witness so far={max_witness}, cascade steps={cascade_steps}, "
                  f"elapsed={time.time() - run_start:.1f}s", flush=True)
            last_report = time.time()

    print(f"FINAL: reached n={lo:,} in {time.time() - run_start:.1f}s", flush=True)
    print(f"  total evens checked: {total_evens:,}", flush=True)
    print(f"  missing: {missing_total}", flush=True)
    print(f"  max witness seen: {max_witness}", flush=True)
    print(f"  Bertrand cascade steps traversed: {cascade_steps}, final anchor={anchor:,}",
          flush=True)


if __name__ == "__main__":
    run(time_budget_s=38.0)
