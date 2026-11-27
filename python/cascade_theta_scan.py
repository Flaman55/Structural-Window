"""Cascade windows below the square-root barrier: an empirical scan.

The cascade of StructuralWindow.Cascade: P_0 = 2, P_(k+1) = the largest prime <= 2 P_k. At each
step the base {primes <= P_k} is self-closed up to 2 P_k: every composite n <= 2 P_k has all its
prime factors <= P_k. The window of exponent theta is the right part (2P - W, 2P] of Bertrand's
window, W = ceil((2P)^theta). It contains a prime exactly when the gap just below 2P is < W.

For each step the script records the gap g = 2P - prevprime(2P) and the smallest exponent that
would still work, log(g)/log(2P). Primality: deterministic Miller-Rabin below 3.3e24, probabilistic
above (not a proof; a Lean version needs primality certificates).

Usage: python3 -I cascade_theta_scan.py [steps] [theta ...]   (default: 330 steps, theta 0.4 0.3)
Writes cascade_theta_scan.csv next to the script.
"""
import csv, math, os, random, sys

SMALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
DETERMINISTIC_BOUND = 3317044064679887385961981

def is_prime(n):
    if n < 2:
        return False
    for p in SMALL:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    bases = SMALL if n < DETERMINISTIC_BOUND else SMALL + [random.randrange(2, n - 1) for _ in range(20)]
    for a in bases:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def prevprime(n):
    q = n
    while not is_prime(q):
        q -= 1
    return q

def main():
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 330
    thetas = [float(t) for t in sys.argv[2:]] or [0.4, 0.3]
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cascade_theta_scan.csv")
    P = 2
    fails = {t: [] for t in thetas}
    worst_after_start = 0.0
    with open(out, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["k", "two_P", "gap_below_two_P", "theta_needed", "deterministic"] +
                   [f"ok_theta_{t}" for t in thetas])
        for k in range(1, steps + 1):
            T = 2 * P
            q = prevprime(T)
            g = T - q
            lg = math.log(T)
            need = math.log(g) / lg if g > 1 else 0.0
            oks = []
            for t in thetas:
                ok = g < math.ceil(math.exp(t * lg)) if lg < 690 else math.log(g) < t * lg
                oks.append(ok)
                if not ok:
                    fails[t].append((k, T, g))
            if k > 3:
                worst_after_start = max(worst_after_start, need)
            w.writerow([k, T, g, f"{need:.4f}", T < DETERMINISTIC_BOUND] + oks)
            P = q
    print(f"{steps} steps, 2P up to about 10^{len(str(2 * P)) - 1}; table: {out}")
    for t in thetas:
        print(f"theta={t}: failures {fails[t]}")
    print(f"largest theta needed after the first three steps: {worst_after_start:.4f}")

if __name__ == "__main__":
    main()
