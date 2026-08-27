import math
from sympy import isprime, primerange

def active_base(top):
    """Primes p with p^2 <= top -- exactly StructuralWindow.Core.activeBase(top)."""
    bound = int(math.isqrt(top)) + 1
    return [p for p in primerange(2, bound + 1) if p * p <= top]

def sieve_window(A, W):
    """
    Sieve the coupled window (A, A+W] against the active base for top=A+W,
    exactly as StructuralWindow.Core.isVoid / windowHasVoid define it.
    Returns (work, survivors, base_size, base_max) where work is the number
    of (prime, multiple) marking operations actually performed -- the real
    cost of an Eratosthenes-style sieve restricted to this window, not len(window)*len(base).
    """
    top = A + W
    base = active_base(top)
    marked = bytearray(W + 1)  # index i (1..W) <-> position A+i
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
    return work, survivors, len(base), (base[-1] if base else None)

def bertrand_window(A):
    return A  # (A, 2A]

def bhp_window(A):
    return math.ceil(A ** 0.52)

print(f"{'A':>14} | {'W_bert':>10} {'work_bert':>12} {'surv_bert':>10} | "
      f"{'W_bhp':>8} {'work_bhp':>10} {'surv_bhp':>9} | {'work ratio (bert/bhp)':>22}")
print("-" * 120)

anchors = [10**3, 10**4, 10**5, 10**6, 10**7]

results = []
for A in anchors:
    Wb = bertrand_window(A)
    Wh = bhp_window(A)
    work_b, surv_b, base_b_size, base_b_max = sieve_window(A, Wb)
    work_h, surv_h, base_h_size, base_h_max = sieve_window(A, Wh)
    results.append((A, Wb, work_b, surv_b, Wh, work_h, surv_h))
    ratio = work_b / work_h if work_h else float('inf')
    print(f"{A:>14} | {Wb:>10} {work_b:>12} {len(surv_b):>10} | "
          f"{Wh:>8} {work_h:>10} {len(surv_h):>9} | {ratio:>22.1f}")

print()
print("Verifying every BHP-window survivor is genuinely prime (sympy.isprime, independent check):")
all_ok = True
total_surv_checked = 0
for A, Wb, work_b, surv_b, Wh, work_h, surv_h in results:
    for s in surv_h:
        total_surv_checked += 1
        if not isprime(s):
            all_ok = False
            print(f"  MISMATCH at A={A}: {s} survived the sieve but is NOT prime!")
print(f"  checked {total_surv_checked} survivors across {len(results)} anchors: "
      f"{'ALL PRIME, no mismatches' if all_ok else 'MISMATCH FOUND'}")

print()
print("Larger A: BHP alone (Bertrand's own window would need ~A sieve-work, infeasible to run here)")
print(f"{'A':>16} | {'W_bhp':>10} {'work_bhp':>10} {'surv_bhp count':>15} | first survivor")
for A in [10**8, 10**9, 10**10, 10**11, 10**12, 10**13, 10**14, 10**15, 10**16, 10**17, 10**18]:
    Wh = bhp_window(A)
    work_h, surv_h, base_h_size, base_h_max = sieve_window(A, Wh)
    ok = all(isprime(s) for s in surv_h)
    print(f"{A:>16} | {Wh:>10} {work_h:>10} {len(surv_h):>15} | "
          f"{surv_h[0] if surv_h else None}  (all_prime={ok})")
