"""
witness_scan2.py -- Faza 1b: full statistical power, not just record-breakers.

`witness_scan.py`'s `witness_records.csv` only ever produces O(log N) rows (witness records
are rare by construction), and at N=1e8 that was 27 non-trivial points -- too few to trust any
correlation found by eyeballing the extremes (checked: the "large local gap near q explains
records" hypothesis got Pearson r=0.18 on that sample, i.e. noise; rejected).

This script instead looks at EVERY even n up to N (tens of millions of points at N=1e8), and
tests two concrete hypotheses with real statistical power:

  H1 (mod-3 richness). `analyze_goldbach_base_v2_2.py` found E cong 0 (mod 3) has far more
     balanced/small-step decompositions than E cong 1,2 (mod 3) (~41% vs ~26-28% at N<4000).
     Does that translate into a systematically SMALLER witness for n divisible by 3? Tested via
     group means of log(witness), by n mod 6 and n mod 30 (finer, folds in mod 5 too).

  H2 (local density). Does the LOCAL density of primes around n/2 (count of primes in
     [n/2-W, n/2+W]) predict the witness size -- i.e. does a locally dense neighborhood make a
     small witness more likely, holding the overall n-dependent growth trend fixed?

Both are computed against a RESIDUAL, not the raw witness: `log(p) - step_mean_log_p[k]`, the
deviation from that cascade step's own average, computed in a first pass. This matters --
log(witness) trends upward with n/k regardless of any covariate, so a naive global correlation
would just rediscover that trend, not test either hypothesis.

Two full passes over N (recompute the witness twice rather than store 5e7+ values) -- cheap,
~90s combined at N=1e8 per the first script's measured timing; cost doesn't matter here,
correctness does.

Output: a small summary (`witness_stats_summary.txt`), NOT a huge per-n CSV -- this is
aggregate statistics, meant to be read directly, not re-processed.
"""
import math
import statistics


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
    """Same construction as witness_scan.py, reusing an already-large-enough sieve."""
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


def run(N: int, W: int = 100, out_dir: str = ".") -> None:
    print(f"Sieving primality up to N={N:,} (need 2N+2 for cascade/gap lookahead) ...", flush=True)
    sieve_limit = 2 * N + 2
    is_prime = sieve_of_eratosthenes(sieve_limit)
    primes = small_primes_list(is_prime, min(N, 200_000))
    print(f"  {len(primes):,} candidate primes.", flush=True)

    steps = cascade_steps_to(N, is_prime)
    print(f"  {len(steps)} cascade steps.", flush=True)

    # ---------- Pass 1: per-step mean of log(witness) ----------
    print("Pass 1/2: per-step mean log(witness) ...", flush=True)
    step_sum_log = {k: 0.0 for k, _, _ in steps}
    step_count = {k: 0 for k, _, _ in steps}
    k_ptr = 0
    n_done = 0
    for n in range(4, N + 1, 2):
        w = least_witness(is_prime, n, primes)
        if w is None:
            continue
        p, _ = w
        k_ptr = step_index_for(n, steps, k_ptr)
        step_sum_log[k_ptr] += math.log(p)
        step_count[k_ptr] += 1
        n_done += 1
        if n_done % 5_000_000 == 0:
            print(f"  pass1 n={n:,} / {N:,}", flush=True)
    step_mean_log = {k: (step_sum_log[k] / step_count[k] if step_count[k] else 0.0)
                      for k in step_sum_log}

    # ---------- Pass 2: residuals, grouped by n mod 6 / n mod 30, and density correlation ----------
    print("Pass 2/2: residual stats by residue class + local-density correlation ...", flush=True)
    mod6_sum = {0: 0.0, 2: 0.0, 4: 0.0}
    mod6_sumsq = {0: 0.0, 2: 0.0, 4: 0.0}
    mod6_count = {0: 0, 2: 0, 4: 0}
    mod30_sum: dict[int, float] = {}
    mod30_count: dict[int, int] = {}

    # running correlation sums: x = local density (primes in [n/2-W, n/2+W]), y = residual
    sx = sy = sxx = syy = sxy = 0.0
    n_corr = 0

    k_ptr = 0
    n_done = 0
    for n in range(4, N + 1, 2):
        w = least_witness(is_prime, n, primes)
        if w is None:
            continue
        p, _ = w
        k_ptr = step_index_for(n, steps, k_ptr)
        resid = math.log(p) - step_mean_log[k_ptr]

        m6 = n % 6
        mod6_sum[m6] += resid
        mod6_sumsq[m6] += resid * resid
        mod6_count[m6] += 1

        m30 = n % 30
        mod30_sum[m30] = mod30_sum.get(m30, 0.0) + resid
        mod30_count[m30] = mod30_count.get(m30, 0) + 1

        half = n // 2
        lo, hi = max(0, half - W), min(sieve_limit, half + W)
        density = is_prime[lo:hi + 1].count(1)

        sx += density; sy += resid
        sxx += density * density; syy += resid * resid
        sxy += density * resid
        n_corr += 1

        n_done += 1
        if n_done % 5_000_000 == 0:
            print(f"  pass2 n={n:,} / {N:,}", flush=True)

    mean_x = sx / n_corr
    mean_y = sy / n_corr
    cov = sxy / n_corr - mean_x * mean_y
    var_x = sxx / n_corr - mean_x * mean_x
    var_y = syy / n_corr - mean_y * mean_y
    r_density = cov / math.sqrt(var_x * var_y) if var_x > 0 and var_y > 0 else float("nan")

    # ---------- write summary ----------
    path = f"{out_dir}/witness_stats_summary.txt"
    with open(path, "w") as f:
        def w(line=""):
            print(line)
            f.write(line + "\n")

        w(f"witness_scan2.py summary -- N={N:,}, W={W}, n_corr={n_corr:,}")
        w("=" * 70)
        w("H1: mean RESIDUAL log(witness) by n mod 6 (0 = divisible by 3)")
        w("  residual = log(p) - step_mean_log[k]  (removes the k-dependent growth trend)")
        w(f"  {'n mod 6':>8} | {'count':>10} | {'mean resid':>12} | {'std resid':>10}")
        for m6 in (0, 2, 4):
            c = mod6_count[m6]
            mean_r = mod6_sum[m6] / c if c else float("nan")
            var_r = mod6_sumsq[m6] / c - mean_r ** 2 if c else float("nan")
            std_r = math.sqrt(var_r) if var_r > 0 else 0.0
            w(f"  {m6:>8} | {c:>10,} | {mean_r:>12.5f} | {std_r:>10.5f}")
        w()
        w("  -> if H1 holds, n mod 6 == 0 (divisible by 3) should show a MORE NEGATIVE mean")
        w("     residual (smaller-than-average witness) than 2 or 4.")
        w()

        w("H1b: mean RESIDUAL log(witness) by n mod 30 (folds in mod-5 too)")
        w(f"  {'n mod 30':>9} | {'count':>10} | {'mean resid':>12}")
        for m30 in sorted(mod30_sum):
            c = mod30_count[m30]
            mean_r = mod30_sum[m30] / c if c else float("nan")
            w(f"  {m30:>9} | {c:>10,} | {mean_r:>12.5f}")
        w()

        w(f"H2: Pearson r(local prime density in [n/2-{W},n/2+{W}], residual log-witness)")
        w(f"  r = {r_density:.4f}   (n = {n_corr:,})")
        w("  -> expect r < 0 if denser local neighborhoods give smaller witnesses; |r| should")
        w("     be judged against this sample size, not eyeballed -- with n in the millions,")
        w("     even |r| ~ 0.02-0.05 can be statistically real (not the same as PRACTICALLY")
        w("     useful for an elementary bound -- report both the number and that caveat).")

    print(f"\nWrote {path}", flush=True)


if __name__ == "__main__":
    N = 100_000_000
    run(N)
