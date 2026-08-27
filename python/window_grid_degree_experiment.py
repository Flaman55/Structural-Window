"""
Does a higher-degree power grid (cube, quartic, ...) resolve Hoheisel's square-grid
overshoot sooner than the quadratic grid does? Two ways to ask the question give two
different -- both correct -- answers, and reconciling them is the point of this script.

Background: StructuralWindow.ShortInterval.squareLaw rounds the true (ceiling'd) top
k^2 + law(theta, k^2) UP to the next perfect SQUARE. For Hoheisel (theta = 32999/33000,
almost indistinguishable from Bertrand's theta=1) this rounding can overshoot the coupled
range: squareLaw(k) > k^2 at small k (verified in window_squarelaw_experiment.py, k=10,
100, 1000). The natural question: does rounding to the next perfect CUBE, or 4th power,
resolve this overshoot at smaller k?

  1) Fixed-k view: hold k fixed, vary the grid degree n, ask "at what k does the
     overshoot stop?" Answer: the crossover k is essentially THE SAME (order 10^3-10^4)
     for every degree n=2..5. Grid shape alone does not move this threshold.

  2) Fixed-A view: hold the ANCHOR MAGNITUDE A fixed (the actual number you're sieving
     near -- e.g. "primes around 10^15"), and ask "for this A, which grid degree clears
     the overshoot?" Because k = A^(1/n) SHRINKS as n grows, a higher-degree grid gives
     you a much SMALLER k at the same A -- and it is k, not n, that governs the
     crossover (per view 1). So at fixed A, higher degree is *worse*: the overshoot
     persists to a much larger A than it does for the plain square grid.

Both views are correct and reconcile without conflict: the crossover is governed by k
alone (view 1), and swapping to a higher-degree grid is exactly a way of shrinking k at
fixed A (view 2) -- so it can only push the overshoot to larger A, never smaller.
Concretely (theta = Hoheisel's 32999/33000, computed below): at A~10^15, quadratic and
cubic grids are already clear of the overshoot, but the quartic grid still overshoots;
the quartic grid only clears at A~10^18. Going to a higher-degree grid does not help
resolve the overshoot sooner -- it delays it.
"""
import math


def law(theta, A):
    return math.ceil(A ** theta)


def iroot(x, n):
    """Exact integer n-th root, floor."""
    if x == 0:
        return 0
    r = int(round(x ** (1.0 / n)))
    while r ** n > x:
        r -= 1
    while (r + 1) ** n <= x:
        r += 1
    return r


def power_grid_width(theta, k, n):
    """Round k^n + law(theta, k^n) UP to the next perfect n-th power, minus k^n.
    Generalizes StructuralWindow.ShortInterval.squareLaw (n=2) to arbitrary degree n."""
    A = k ** n
    top = A + law(theta, A)
    r = iroot(top, n)
    m = r if r ** n >= top else r + 1
    return m ** n - A, A


THETA_HOHEISEL = 32999 / 33000

print("View 1 -- fixed k, varying grid degree n: crossover k is degree-independent")
print("=" * 90)
for n in [2, 3, 4, 5]:
    fails = []
    for k in [10, 100, 1000, 3000, 5000, 8000, 10000, 30000]:
        W, A = power_grid_width(THETA_HOHEISEL, k, n)
        if W > A:
            fails.append(k)
    print(f"  n={n}: overshoots at k in {fails}")
print()

print("View 2 -- fixed target anchor A, varying grid degree n: higher n needs larger A")
print("=" * 90)
for A_target in [10**6, 10**9, 10**12, 10**15, 10**18]:
    print(f"  A ~ {A_target:.0e}:")
    for n in [2, 3, 4, 5]:
        k = max(iroot(A_target, n), 2)
        W, A_actual = power_grid_width(THETA_HOHEISEL, k, n)
        verdict = "EXCEEDS (overshoot)" if W > A_actual else "clear"
        print(f"    n={n}: k={k:>10}  A=k^n={A_actual:.3e}  {verdict}")
    print()

print("Conclusion: the two views are the same fact seen two ways. The crossover is a")
print("function of k, not of grid shape (view 1); a higher-degree grid is precisely a")
print("way of trading a smaller k for the same A (view 2, since k=A^(1/n) shrinks as n")
print("grows). So moving to cubic/quartic grids to fix Hoheisel's overshoot makes it")
print("worse, not better, at any fixed real anchor magnitude -- confirming this is a")
print("finite-precision quantization artifact (theta_Hoheisel almost equals theta_Bertrand)")
print("localized entirely to small k / small A, exactly as expected, with no grid-shape fix.")
