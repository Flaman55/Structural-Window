"""
witness_scan3.py -- Faza 3: does the CRT-combined exclusion (WitnessModular.lean) actually
predict witness size, where raw local prime density (H2 in witness_scan2.py, r=0.006, null)
did not?

Background: `WitnessModular.lean`'s `not_prime_of_modL_forced` shows, for any prime L, that a
candidate p with p%L == n%L can never be a witness once its partner exceeds L (n-p is then
forced divisible by, and larger than, L). This is a purely elementary, deterministic exclusion
rule -- no analytic input. Combined over several small primes L via CRT, it predicts, for each
n, a THEORETICAL surviving-candidate fraction:

    d_theory(n) = prod over L in SMALL_MODULI of:
        (L-2)/(L-1)   if n % L != 0   (one of the L-1 nonzero residue classes mod L is excluded)
        ~1            if n % L == 0   (only the single prime L itself is excluded -- negligible)

This mirrors the SHAPE of the classical Hardy-Littlewood singular series (a product of local
factors, special-cased at primes dividing n) -- reached here purely combinatorially, from the
elementary exclusion argument, not imported from the analytic literature.

This script tests, with real statistical power (millions of n, not the 27-29 points
`witness_records.csv` had), whether d_theory(n) actually predicts the (detrended) witness
size, and cross-checks d_theory against the EMPIRICALLY measured survival fraction among the
first few dozen actual primes (residues of real primes aren't perfectly uniform, especially
among the very smallest ones -- worth checking the heuristic isn't fooling itself).

Two passes again (step-mean trend, then residual correlation), same reasoning as
witness_scan2.py: log(witness) trends upward with n/k regardless of any covariate, so
correlations must be taken against the RESIDUAL from the per-cascade-step mean, not the raw
witness size.
"""
import math

SMALL_MODULI = [3, 5, 7, 11, 13, 17, 19, 23]  # primes L combined via CRT exclusion
EMPIRICAL_CANDIDATE_COUNT = 60  # how many of the smallest odd primes to test directly, for d_actual


def sieve_of_eratosthenes(limit: int) -> bytearray:
    is_prime = bytearray([1]) * (limit + 1)
    is_prime[0] = is_prime[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_prime[i]:
            is_prime[i * i: limit + 1: i] = bytearray(len(range(i * i, limit + 1, i)))
    return is_prime


def small_primes_list(is_prime: bytearray, cap: int) -> list[int]:
    return [p for p in range(2, cap + 1) if is_prime[p]]


def least_witness(is_prime: bytearray, n: int, primes: list[int]) -> tuple[int, int] | None:
    for p in primes:
        if p > n // 2:
            return None
        q = n - p
        if is_prime[q]:
            return p, q
    return None


def cascade_steps_to(limit: int, is_prime: bytearray) -> list[tuple[int, int, int]]:
    steps = []
    anchor = 2
    k = 0
    while True:
        top = 2 * anchor
        steps.append((k, anchor, top))
        if top > limit:
            break
        nxt = None
        for cand in range(2 * anchor, anchor, -1):
            if is_prime[cand]:
                nxt = cand
                break
        if nxt is None:
            nxt = 2 * anchor
        anchor = nxt
        k += 1
    return steps


def step_index_for(n: int, steps: list[tuple[int, int, int]], k_ptr: int) -> int:
    while steps[k_ptr + 1][2] < n:
        k_ptr += 1
    return k_ptr


def d_theory(n: int) -> float:
    d = 1.0
    for L in SMALL_MODULI:
        if n % L != 0:
            d *= (L - 2) / (L - 1)
    return d


def d_actual(n: int, small_primes: list[int]) -> float:
    """Fraction of the first EMPIRICAL_CANDIDATE_COUNT odd primes that survive ALL exclusions
    (p % L != n % L for every L in SMALL_MODULI), using REAL prime residues, not the uniform-
    residue assumption `d_theory` makes."""
    survive = 0
    total = 0
    for p in small_primes:
        if p == 2:
            continue
        if total >= EMPIRICAL_CANDIDATE_COUNT:
            break
        total += 1
        ok = True
        for L in SMALL_MODULI:
            if p % L == n % L:
                ok = False
                break
        if ok:
            survive += 1
    return survive / total if total else float("nan")


def run(N: int, out_dir: str = ".") -> None:
    print(f"Sieving primality up to N={N:,} ...", flush=True)
    sieve_limit = 2 * N + 2
    is_prime = sieve_of_eratosthenes(sieve_limit)
    primes = small_primes_list(is_prime, min(N, 200_000))
    small_primes_for_d = primes[:EMPIRICAL_CANDIDATE_COUNT + 5]
    print(f"  {len(primes):,} candidate primes.", flush=True)

    steps = cascade_steps_to(N, is_prime)
    print(f"  {len(steps)} cascade steps.", flush=True)

    print("Pass 1/2: per-step mean log(witness) ...", flush=True)
    step_sum_log = {k: 0.0 for k, _, _ in steps}
    step_count = {k: 0 for k, _, _ in steps}
    k_ptr = 0
    for n in range(4, N + 1, 2):
        w = least_witness(is_prime, n, primes)
        if w is None:
            continue
        p, _ = w
        k_ptr = step_index_for(n, steps, k_ptr)
        step_sum_log[k_ptr] += math.log(p)
        step_count[k_ptr] += 1
    step_mean_log = {k: (step_sum_log[k] / step_count[k] if step_count[k] else 0.0)
                      for k in step_sum_log}

    print("Pass 2/2: residual vs d_theory / d_actual correlation ...", flush=True)
    sx1 = sy1 = sxx1 = syy1 = sxy1 = 0.0  # log(d_theory) vs residual
    sx2 = sy2 = sxx2 = syy2 = sxy2 = 0.0  # log(d_actual) vs residual
    n_corr = 0
    sum_dtheory = sum_dactual = 0.0

    k_ptr = 0
    for n in range(4, N + 1, 2):
        w = least_witness(is_prime, n, primes)
        if w is None:
            continue
        p, _ = w
        k_ptr = step_index_for(n, steps, k_ptr)
        resid = math.log(p) - step_mean_log[k_ptr]

        dt = d_theory(n)
        da = d_actual(n, small_primes_for_d)
        sum_dtheory += dt
        sum_dactual += da
        ldt = math.log(dt) if dt > 0 else 0.0
        lda = math.log(da) if da > 0 else 0.0

        sx1 += ldt; sy1 += resid; sxx1 += ldt * ldt; syy1 += resid * resid; sxy1 += ldt * resid
        sx2 += lda; sy2 += resid; sxx2 += lda * lda; syy2 += resid * resid; sxy2 += lda * resid
        n_corr += 1

    def pearson(sx, sy, sxx, syy, sxy, n):
        mx, my = sx / n, sy / n
        cov = sxy / n - mx * my
        vx = sxx / n - mx * mx
        vy = syy / n - my * my
        return cov / math.sqrt(vx * vy) if vx > 0 and vy > 0 else float("nan")

    r_theory = pearson(sx1, sy1, sxx1, syy1, sxy1, n_corr)
    r_actual = pearson(sx2, sy2, sxx2, syy2, sxy2, n_corr)

    path = f"{out_dir}/witness_stats_summary3.txt"
    with open(path, "w") as f:
        def w(line=""):
            print(line)
            f.write(line + "\n")

        w(f"witness_scan3.py summary -- N={N:,}, n_corr={n_corr:,}")
        w(f"SMALL_MODULI = {SMALL_MODULI}")
        w("=" * 70)
        w(f"mean d_theory(n) = {sum_dtheory / n_corr:.4f}  "
          f"(predicted surviving fraction, uniform-residue heuristic)")
        w(f"mean d_actual(n) = {sum_dactual / n_corr:.4f}  "
          f"(empirical, first {EMPIRICAL_CANDIDATE_COUNT} real odd primes)")
        w()
        w(f"Pearson r(log d_theory(n), residual log-witness) = {r_theory:.4f}   (n={n_corr:,})")
        w(f"Pearson r(log d_actual(n), residual log-witness) = {r_actual:.4f}   (n={n_corr:,})")
        w()
        w("-> expect r < 0 for BOTH: more surviving candidates (higher d) should mean a")
        w("   smaller witness. Compare the magnitude here against H2 in witness_scan2.py")
        w("   (raw local prime density around n/2: r=0.0057-0.0081, i.e. null) -- if |r| here")
        w("   is meaningfully larger, the CRT-exclusion covariate is real explanatory content,")
        w("   not just another null covariate; if it's similarly tiny, this hypothesis is")
        w("   rejected too and should be reported as such, not massaged.")

    print(f"\nWrote {path}", flush=True)


if __name__ == "__main__":
    N = 100_000_000
    run(N)
