"""
Sieve-cost comparison across the width-exponent family, anchored at Legendre.

Companion to window_sieve_experiment.py (which compares Bertrand W=A against
BHP W=ceil(A^0.52)). This script instead uses Legendre's own literal window
law as the baseline -- StructuralWindow.Legendre.WidthLaw.legendreLaw,
W = 2*Nat.sqrt(A) + 1 -- and compares it against three narrower windows:
BHP/Li (theta=0.52, cited and proved "eventually"), and two UNCITED probes
below Legendre's own exponent 0.5: theta=0.49 and theta=0.3. No theorem in
this project or in the literature backs a window that narrow; the question
this script asks empirically is what "no theorem backs it" actually looks
like in the sieve mechanism -- does the coupled window (A, A+W] ever come up
completely empty (windowHasVoid fails, no witness at all), and if so, does
that stay confined to tiny anchors (an expected "not yet in the eventual
regime" edge case) or does it persist into windows that are already
comfortably wide?

Part 1 mirrors the cost/survivor comparison table of the Bertrand/BHP script.
Part 2 is new: a dense scan for VOID FAILURES -- anchors where the sieve
finds no witness whatsoever -- distinguishing tiny-window noise from
persistent breakdown.
"""

import bisect
import math
from sympy import isprime, primerange

# ---------------------------------------------------------------------------
# Core sieve mechanism, mirroring StructuralWindow.Core exactly:
#   activeBase(top)          = primes p with p^2 <= top
#   isVoid / windowHasVoid   = the window (A, A+W] survives marking by activeBase
# ---------------------------------------------------------------------------

def sieve_window(A, W, all_primes):
    """
    Sieve the coupled window (A, A+W] against the active base for top=A+W.
    all_primes: a precomputed sorted list of primes, must cover up to sqrt(A+W).
    Returns (work, survivors, base_size).
    """
    top = A + W
    bound = math.isqrt(top)
    hi = bisect.bisect_right(all_primes, bound)
    base = all_primes[:hi]
    marked = bytearray(W + 1)
    work = 0
    for p in base:
        start = ((A // p) + 1) * p
        if start <= A:
            start += p
        m = start
        while m <= top:
            marked[m - A] = 1
            work += 1
            m += p
    survivors = [A + i for i in range(1, W + 1) if not marked[i]]
    return work, survivors, len(base)


# --- Window/width laws, mirroring the Lean definitions exactly ---

def legendre_window(A):
    # StructuralWindow.Legendre.WidthLaw.legendreLaw: W A = 2*Nat.sqrt A + 1
    return 2 * math.isqrt(A) + 1


def bhp_window(A):
    # StructuralWindow.BHP / ShortInterval.law at theta=0.52 (Li 2024): ceil(A^0.52)
    return math.ceil(A ** 0.52)


def theta_window(theta, A):
    # StructuralWindow.ShortInterval.law at arbitrary theta: ceil(A^theta)
    return math.ceil(A ** theta)


# ============================================================
# Part 1: standard cost/survivor comparison, Legendre vs BHP vs the two sub-0.5 probes
# ============================================================

print("=" * 100)
print("Part 1: sieve cost, Legendre (theta=0.5) vs BHP (theta=0.52) vs theta=0.49 vs theta=0.3")
print("=" * 100)

anchors = [10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**10, 10**11, 10**12, 10**13, 10**14, 10**15, 10**16]
max_top = max(A + legendre_window(A) for A in anchors)
prime_bound = math.isqrt(max_top) + 1
all_primes = list(primerange(2, prime_bound + 1))
print(f"(precomputed {len(all_primes)} primes up to {prime_bound})")
print()

header = (f"{'A':>12} | {'W_leg':>9} {'work_leg':>10} {'surv_leg':>9} | "
          f"{'W_bhp':>8} {'work_bhp':>9} {'surv_bhp':>9} | "
          f"{'W_.49':>8} {'work_.49':>9} {'surv_.49':>9} | "
          f"{'W_.3':>7} {'work_.3':>8} {'surv_.3':>8}")
print(header)
print("-" * len(header))

all_results = []
for A in anchors:
    Wl = legendre_window(A)
    Wb = bhp_window(A)
    W49 = theta_window(0.49, A)
    W3 = theta_window(0.3, A)

    work_l, surv_l, _ = sieve_window(A, Wl, all_primes)
    work_b, surv_b, _ = sieve_window(A, Wb, all_primes)
    work_49, surv_49, _ = sieve_window(A, W49, all_primes)
    work_3, surv_3, _ = sieve_window(A, W3, all_primes)

    all_results.append((A, Wl, work_l, surv_l, Wb, work_b, surv_b, W49, work_49, surv_49, W3, work_3, surv_3))

    print(f"{A:>12} | {Wl:>9} {work_l:>10} {len(surv_l):>9} | {Wb:>8} {work_b:>9} {len(surv_b):>9} | "
          f"{W49:>8} {work_49:>9} {len(surv_49):>9} | {W3:>7} {work_3:>8} {len(surv_3):>8}")

print()
print("Work ratio relative to Legendre (Legendre/other -- how much cheaper the narrower window is):")
print(f"{'A':>12} | {'BHP':>8} {'theta=.49':>10} {'theta=.3':>9}")
for A, Wl, work_l, surv_l, Wb, work_b, surv_b, W49, work_49, surv_49, W3, work_3, surv_3 in all_results:
    r_b = work_l / work_b if work_b else float('inf')
    r_49 = work_l / work_49 if work_49 else float('inf')
    r_3 = work_l / work_3 if work_3 else float('inf')
    print(f"{A:>12} | {r_b:>8.2f} {r_49:>10.2f} {r_3:>9.2f}")

print()
print("Independent primality verification of every survivor found above (sympy.isprime):")
all_ok = True
total_checked = 0
for A, Wl, work_l, surv_l, Wb, work_b, surv_b, W49, work_49, surv_49, W3, work_3, surv_3 in all_results:
    for label, survs in [("legendre", surv_l), ("bhp", surv_b), ("theta.49", surv_49), ("theta.3", surv_3)]:
        for s in survs:
            total_checked += 1
            if not isprime(s):
                all_ok = False
                print(f"  MISMATCH at A={A} [{label}]: {s} survived the sieve but is NOT prime!")
print(f"  checked {total_checked} survivors across {len(all_results)} anchors x 4 windows: "
      f"{'ALL PRIME, no mismatches' if all_ok else 'MISMATCH FOUND'}")

# ============================================================
# Part 2: does it break? Dense scan for VOID FAILURES -- anchors A where the window
# (A,A+W] is entirely covered by the active base, i.e. NO survivor at all.
# ============================================================

A_MAX = 60000

print()
print("=" * 100)
print(f"Part 2: dense scan A=2..{A_MAX} for VOID FAILURES -- an anchor A where the window (A,A+W]")
print("is entirely covered by the active base, i.e. NO survivor at all (windowHasVoid fails).")
print("This is the exact combinatorial question, not the Jacobsthal-floor sufficient condition")
print("(that argument's own first failure for literal Legendre is the well-known n=42, A=1764 --")
print("a proof-technique gap, not an actual absence of primes; the scan below is the real thing).")
print("=" * 100)

scan_bound = math.isqrt(A_MAX + 2 * math.isqrt(A_MAX) + 1) + 1
if scan_bound > prime_bound:
    all_primes = list(primerange(2, scan_bound + 1))
    prime_bound = scan_bound


def scan_failures(width_fn, label, A_max, A_min=2):
    fails = []
    for A in range(A_min, A_max + 1):
        W = width_fn(A)
        if W < 1:
            continue
        _, surv, _ = sieve_window(A, W, all_primes)
        if not surv:
            fails.append(A)
    if fails:
        # summarize: how many failures, first/last few, and whether they persist
        # into the "wide" regime (W >= 20) or are confined to tiny windows (W < 20)
        wide_fails = [A for A in fails if width_fn(A) >= 20]
        print(f"[{label}] {len(fails)} failures out of {A_max - A_min + 1} anchors scanned.")
        print(f"    first 10: {fails[:10]}")
        print(f"    last  10: {fails[-10:]}")
        print(f"    failures with W>=20 (i.e. not just a tiny-window edge case): {len(wide_fails)}"
              + (f", e.g. {wide_fails[:10]}" if wide_fails else ""))
    else:
        print(f"[{label}] 0 failures out of {A_max - A_min + 1} anchors scanned -- window never empty.")
    return fails


scan_failures(legendre_window, "legendre (theta=0.5, W=2*sqrt(A)+1)", A_MAX)
scan_failures(bhp_window, "bhp (theta=0.52, W=ceil(A^0.52))", A_MAX)
scan_failures(lambda A: theta_window(0.49, A), "theta=0.49 (W=ceil(A^0.49))", A_MAX)
scan_failures(lambda A: theta_window(0.3, A), "theta=0.3 (W=ceil(A^0.3))", A_MAX)
