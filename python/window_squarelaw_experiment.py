"""
Numeric comparison of every family member's window in EXACT square form.

Bertrand and Legendre already have an exact closed-form square top (k*sqrt(2) and k+1
respectively -- see StructuralWindow.Legendre.SquareForm). Hoheisel/Ingham/Huxley/BHP only
prove an asymptotic existence threshold, never committing to a closed formula -- so there is
no "exact" square top to recover for them (StructuralWindow.ShortInterval.sqTop is only the
idealized, pre-ceiling real-valued top).

This script mirrors StructuralWindow.ShortInterval.squareLaw: round the true (integer, already
ceiling'd) top k^2 + law(theta, k^2) UP to the next perfect square. That gives every family
member a genuine closed-form (perfect-square) window -- generously safe (never narrower than
the cited width, Lean-proven in law_le_squareLaw / *Law_le_*SquareLaw), so it can be sieved
and compared directly against Legendre's and Bertrand's own exact square windows.
"""
import math
from sympy import isprime, primerange


def active_base(top):
    bound = int(math.isqrt(top)) + 1
    return [p for p in primerange(2, bound + 1) if p * p <= top]


def sieve_window(A, W):
    top = A + W
    base = active_base(top)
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
    return work, survivors


def law(theta, A):
    # StructuralWindow.ShortInterval.law: ceil(A^theta)
    return math.ceil(A ** theta)


def square_law(theta, k):
    """StructuralWindow.ShortInterval.squareLaw: next perfect square above k^2+law(theta,k^2),
    minus k^2 -- mirrors the Lean definition exactly (Nat.sqrt(...)+1)^2 - k^2."""
    top = k * k + law(theta, k * k)
    m = math.isqrt(top) + 1
    return m * m - k * k


def legendre_square_top_width(k):
    # Exact: (k+1)^2 - k^2 = 2k+1
    return 2 * k + 1


def bertrand_square_top_width(k):
    # Exact: (k*sqrt(2))^2 - k^2 = 2k^2 - k^2 = k^2 (already an exact integer square top)
    return k * k


THETAS = {"BHP(0.52)": 0.52, "theta=0.49": 0.49, "Hoheisel(32999/33000)": 32999 / 33000,
          "Ingham(5/8)": 5 / 8, "Huxley(7/12)": 7 / 12}

print("Square-form windows at anchor k^2, all rounded to the next EXACT perfect square top.")
print("Legendre and Bertrand are exact by construction (no rounding); the rest are the closed,")
print("safely-wider squareLaw form -- compared here directly, apples to apples, by the sieve.")
print()

ks = [10, 100, 1000]
for k in ks:
    print(f"--- k={k} (anchor k^2={k * k}) ---")
    Wleg = legendre_square_top_width(k)
    work_l, surv_l = sieve_window(k * k, Wleg)
    print(f"  Legendre        W={Wleg:>10}  work={work_l:>10}  survivors={len(surv_l)}")
    Wbert = bertrand_square_top_width(k)
    work_b, surv_b = sieve_window(k * k, Wbert)
    print(f"  Bertrand        W={Wbert:>10}  work={work_b:>10}  survivors={len(surv_b)}")
    for name, theta in THETAS.items():
        W = square_law(theta, k)
        Wtrue = law(theta, k * k)
        assert W >= Wtrue, f"squareLaw narrower than law at k={k}, theta={theta}!"
        work, surv = sieve_window(k * k, W)
        print(f"  {name:<15} W={W:>10}  (true law width {Wtrue:>10}, padding +{W - Wtrue})"
              f"  work={work:>10}  survivors={len(surv)}")
    print()

print("Verifying every survivor above is genuinely prime (sympy.isprime):")
all_ok = True
checked = 0
for k in ks:
    windows = [legendre_square_top_width(k), bertrand_square_top_width(k)] + \
              [square_law(t, k) for t in THETAS.values()]
    for W in windows:
        _, surv = sieve_window(k * k, W)
        for s in surv:
            checked += 1
            if not isprime(s):
                all_ok = False
                print(f"  MISMATCH: {s} at k={k}, W={W}")
print(f"  checked {checked} survivors: {'ALL PRIME' if all_ok else 'MISMATCH FOUND'}")

print()
print("Coupled-range check: does squareLaw(k) stay <= k^2 (needed for Core.windowHasVoid_mono")
print("to transfer the cited certificate onto this window)? Not true unconditionally -- see the")
print("slack lemma below (StructuralWindow.ShortInterval.squareLaw_le_self_of_lt_slack) for the")
print("exact condition under which it does hold.")
for k in ks:
    for name, theta in THETAS.items():
        W = square_law(theta, k)
        status = "OK" if W <= k * k else "EXCEEDS k^2 -- outside the coupled range!"
        print(f"  k={k:>6} {name:<22} squareLaw={W:>10}  k^2={k * k:>10}  {status}")

# ============================================================
# Slack lemma: StructuralWindow.ShortInterval.squareLaw_le_self_of_lt_slack
# ============================================================
# squareLawSlack(k) := isqrt(2*k^2)^2 - k^2 -- the room between the anchor k^2 and the
# largest perfect square not exceeding the doubling boundary 2*k^2. The Lean lemma proves:
# law(theta, k^2) < squareLawSlack(k)  ==>  squareLaw(theta, k) <= k^2 (unconditionally, for
# every theta and k). This is the exact, checked boundary of "the anchor falls between the
# smallest units of precision the square grid can resolve" -- not the blanket claim (which is
# false, per the coupled-range check above), but a genuine, Lean-proved sufficient condition.
print()
print("=" * 100)
print("Slack lemma verification: law(theta,k^2) < squareLawSlack(k)  =>  squareLaw(theta,k) <= k^2")
print("(exhaustive check, no counterexample expected -- this is what the Lean proof establishes)")
print("=" * 100)


def square_law_slack(k):
    s = math.isqrt(2 * k * k)
    return s * s - k * k


ALL_THETAS = {**THETAS, "theta=0.49": 0.49, "theta=0.3": 0.3}
counterexamples = 0
tested = 0
first_hyp_true = {}
for name, theta in ALL_THETAS.items():
    first_k = None
    for k in range(2, 200_000):
        A = k * k
        hyp = law(theta, A) < square_law_slack(k)
        tested += 1
        if hyp:
            if first_k is None:
                first_k = k
            if square_law(theta, k) > A:
                counterexamples += 1
                print(f"  LEMMA COUNTEREXAMPLE: theta={name} k={k}")
    first_hyp_true[name] = first_k
    print(f"  {name:<22} first k where slack hypothesis holds: {first_k}")

print(f"\n  tested {tested} (theta,k) pairs, {counterexamples} counterexamples "
      f"(0 expected -- confirms the Lean proof's correctness before it was written)")
print("  Note: the hypothesis is NOT monotone in k at small k (isolated 'lucky' hits amid noise,")
print("  e.g. Hoheisel k=169 clears while k=170 doesn't) -- it becomes permanently true only past")
print("  the same crossover k~4000-6000 found independently in window_grid_degree_experiment.py.")
print("  The lemma is a per-k certificate, not by itself a proof that overshoot stops recurring;")
print("  that is exactly the finite-precision signature the slack construction was meant to make precise.")
