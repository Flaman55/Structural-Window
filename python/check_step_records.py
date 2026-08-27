"""
check_step_records.py -- extreme-value companion to witness_scan5_segmented.py.

Tests a sharper hypothesis than the population-wide correlation in
witness_stats_summary*.txt: do witness RECORDS (the argmax_n per cascade step --
the n needing the largest witness in that window) have systematically lower
d_actual (CRT-modular survivor fraction among small candidate primes) than the
population average at that same N?

Found on a first pass over witness_records.csv (N~6e7, 29 records, checked in chat):
YES, strongly -- mean d_actual for records was 76.5% of the population mean at
k_size=4, falling to 42.9% at k_size=40, with 100% of records below the population
mean at k_size=40 (vs ~50% expected if witness-record status were unrelated to
CRT-modular exclusion). Re-confirmed independently on witness_by_step.csv's
argmax_n column (N=1e8, 27 steps): same monotone pattern, ratio 0.814 -> 0.495,
sign-test p down to 1.49e-08 at k_size=40. This script reproduces that check, and
costs nothing extra once the big WSL run (N=1e10-1e11) finishes -- argmax_n per
cascade step is already being written to witness_by_step5.csv by
witness_scan5_segmented.py, no rerun needed.

Usage: python check_step_records.py witness_by_step5.csv [witness_stats_summary5.txt]
(second arg optional -- pulls the population mean_d row for the SAME N if given;
otherwise falls back to the baseline confirmed N-independent across
N=1e8/5e8/1e9 runs, which should still be a fair reference point.)
"""
import sys
import csv
import math

import numpy as np

sys.path.insert(0, ".")
import witness_scan5_segmented as w5


def load_step_records(path):
    rows = []
    with open(path) as f:
        r = csv.DictReader(f)
        for row in r:
            rows.append((int(row["k"]), int(row["argmax_n"]), int(row["max_witness"])))
    return rows


def load_pop_mean_d(summary_path):
    """Parses the 'rozmiar zestawu | moduly | mean d_actual | r' table."""
    pop = {}
    with open(summary_path) as f:
        for line in f:
            parts = [p.strip() for p in line.split("|")]
            if len(parts) == 4:
                try:
                    k = int(parts[0])
                    d = float(parts[2])
                    pop[k] = d
                except ValueError:
                    continue
    return pop


def sign_test_p(k_below, n_total):
    """Two-sided binomial sign-test p-value against p=0.5 (exact, small n)."""
    from math import comb
    lo = min(k_below, n_total - k_below)
    p_tail = sum(comb(n_total, i) for i in range(0, lo + 1)) / 2 ** n_total
    return min(1.0, 2 * p_tail)


def main():
    if len(sys.argv) < 2:
        print("usage: check_step_records.py witness_by_step5.csv [witness_stats_summary5.txt]")
        sys.exit(1)

    step_path = sys.argv[1]
    steps = load_step_records(step_path)
    n_vals_all = [n for _, n, _ in steps if n > 4]  # skip degenerate tiny-n steps
    N_APPROX = max(n_vals_all)
    print(f"{len(n_vals_all)} cascade-step records (argmax_n), n up to {N_APPROX:,}")

    if len(sys.argv) >= 3:
        pop = load_pop_mean_d(sys.argv[2])
        print(f"Population mean d_actual loaded from {sys.argv[2]}: {pop}")
    else:
        pop = {4: 0.4156, 8: 0.3272, 11: 0.2974, 15: 0.2722, 19: 0.2556,
               25: 0.2383, 32: 0.2243, 40: 0.2132}
        print("No population-summary file given -- using the stable baseline "
              "confirmed N-independent across N=1e8/5e8/1e9 runs.")

    SET_SIZES = w5.SET_SIZES
    base_bound = max(int((2 * N_APPROX) ** 0.5) + 10, w5.WITNESS_CAP)
    base_primes = w5.primes_upto(base_bound)
    odd_primes_all = base_primes[base_primes != 2]
    cp_list = odd_primes_all[: w5.EMPIRICAL_CANDIDATE_COUNT]
    all_moduli = odd_primes_all[: max(SET_SIZES)]
    cp_mods_matrix = (cp_list[:, None] % all_moduli[None, :]).astype(np.uint8)

    n_vals = np.array(n_vals_all, dtype=np.int64)
    nmods = (n_vals[:, None] % all_moduli[None, :]).astype(np.uint8)
    ncand = len(cp_list)
    nmoduli = len(all_moduli)

    first_excl = np.full((len(n_vals), ncand), nmoduli, dtype=np.int16)
    for ci in range(ncand):
        match = nmods == cp_mods_matrix[ci][None, :]
        has = match.any(axis=1)
        fe = np.argmax(match, axis=1)
        first_excl[has, ci] = fe[has]

    print(f"\n{'k_size':>8} {'pop.mean d':>11} {'records mean d':>15} {'ratio':>8} "
          f"{'records < pop.mean':>20} {'sign-test p':>12}")
    for k_size in SET_SIZES:
        if k_size not in pop:
            continue
        survive = (first_excl >= k_size).sum(axis=1)
        da = survive / ncand
        pop_mean = pop[k_size]
        below = int((da < pop_mean).sum())
        n_total = len(da)
        p_val = sign_test_p(below, n_total)
        print(f"{k_size:>8} {pop_mean:>11.4f} {da.mean():>15.4f} {da.mean()/pop_mean:>8.3f} "
              f"{below}/{n_total:>3} ({below/n_total:>5.1%})   {p_val:>10.2e}")


if __name__ == "__main__":
    main()
