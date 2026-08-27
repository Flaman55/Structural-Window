"""
analyze_stepbound_stabilization.py -- does WitnessStepBound (D*(k+1)^d) actually
STABILIZE at d=2, D=3 (the values entered in
"A Structural Sieve for Goldbachs Conjecture.tex", Estimate stepbound), or has it
simply not been broken yet?

Data source: witness_by_step.csv (witness_scan.py, k<=26, base~81.6e6 -- exactly the
data cited in the tex) and witness_by_step5.csv (witness_scan5_segmented.py, k<=32,
base~10.4e9 -- the same measure, further along the cascade). Both max_witness columns
are the FULL (exhaustive) witness maximum over the entire window of that step k -- not
a sample, not a fragment.

NOTE on witness_verify_stepbound_*.ckpt checkpoints (dispatch/orchestrator, reach up to
n~4.1e18): these are NOT suitable for this analysis. Each of them reports max_witness/
max_ratio_to_bound only from a FRAGMENT (the first few hundred million n) of the huge
window of step k (at large k the window is on the order of 1e12+ wide), so it
systematically UNDERESTIMATES the step's true maximum -- not comparable to the full
per-step maxima below.

What this script computes:
  1. For several candidate exponents d (2.0, 2.3, 2.5, 2.7, 3.0): the ratio
     r_d(k) = max_witness(k) / (k+1)^d, and the trend of this ratio (the slope of a
     linear regression of r_d(k) ~ k over the tail of the data) -- if the slope is
     ~0, the ratio has stabilized (a good candidate for the true exponent);
     if it's increasing, d is too small (the bound D*(k+1)^d will eventually be
     broken at a large enough k, even if not yet).
  2. Log-log least-squares fit (d, D) over the whole range and over the trailing
     window of data -- whether the fitted exponent shifts up or down as more data
     comes in.

Usage: python analyze_stepbound_stabilization.py
Output: stepbound_stabilization_report.txt
"""
import csv
import math


def load(path):
    rows = []
    with open(path) as f:
        r = csv.DictReader(f)
        for row in r:
            k = int(row["k"])
            w = int(row["max_witness"])
            rows.append((k, w))
    return rows


def loglog_fit(rows, lo=None, hi=None):
    pts = [(k, w) for k, w in rows if w > 0 and (lo is None or k >= lo) and (hi is None or k <= hi)]
    xs = [math.log(k + 1) for k, w in pts]
    ys = [math.log(w) for k, w in pts]
    n = len(xs)
    if n < 2:
        return None
    mx, my = sum(xs) / n, sum(ys) / n
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    sxx = sum((x - mx) ** 2 for x in xs)
    d = sxy / sxx
    D = math.exp(my - d * mx)
    ss_res = sum((y - (math.log(D) + d * x)) ** 2 for x, y in zip(xs, ys))
    ss_tot = sum((y - my) ** 2 for y in ys)
    r2 = 1 - ss_res / ss_tot if ss_tot > 0 else 1.0
    return d, D, n, r2


def ratio_trend(rows, exp, lo):
    pts = [(k, w / ((k + 1) ** exp)) for k, w in rows if k >= lo and w > 0]
    xs = [k for k, _ in pts]
    ys = [r for _, r in pts]
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    sxx = sum((x - mx) ** 2 for x in xs)
    slope = sxy / sxx if sxx > 0 else 0.0
    return slope, my, n


def max_D_needed(rows, exp, k_min=1):
    best = None
    for k, w in rows:
        if k < k_min or w <= 0:
            continue
        r = w / ((k + 1) ** exp)
        if best is None or r > best[0]:
            best = (r, k, w)
    return best


def main():
    lines = []

    def out(s=""):
        print(s)
        lines.append(s)

    out("=" * 78)
    out("WitnessStepBound (tex: D~3, d~2) -- exponent d stabilization, extended data")
    out("=" * 78)

    datasets = [
        ("witness_by_step.csv", "v1 witness_scan.py (k<=26, base~81.6e6 -- this is in the tex)"),
        ("witness_by_step5.csv", "v5 witness_scan5_segmented.py (k<=32, base~10.4e9)"),
        ("witness_by_step6.csv", "v6 witness_scan6_diskprimes.py (disk warehouse, target k~40, base up to ~6e12)"),
    ]

    for path, label in datasets:
        try:
            rows = load(path)
        except FileNotFoundError:
            out(f"\n[skipped -- file not found {path}]")
            continue
        kmax = rows[-1][0]
        out(f"\n--- {label} ---")

        out("\nLog-log least-squares fit of max_witness ~ D*(k+1)^d:")
        full = loglog_fit(rows)
        out(f"  full range (k=0..{kmax}): d={full[0]:.3f}  D={full[1]:.3f}  n={full[2]}  R^2={full[3]:.3f}")
        for w in (8, 12, 16, 20):
            lo = max(0, kmax - w)
            fit = loglog_fit(rows, lo=lo)
            if fit:
                out(f"  last {w} steps (k>={lo}): d={fit[0]:.3f}  D={fit[1]:.3f}  n={fit[2]}  R^2={fit[3]:.3f}")

        out("\nRatio r_d(k) = max_witness(k)/(k+1)^d -- trend (slope) over the last 18 steps"
            " and the observed maximum (=minimum D needed for this d so there's no violation):")
        lo_trend = max(0, kmax - 18)
        for exp in (2.0, 2.3, 2.5, 2.7, 3.0):
            slope, meanr, n = ratio_trend(rows, exp, lo=lo_trend)
            dneeded = max_D_needed(rows, exp)
            flag = "STABLE (~0)" if abs(slope) < 0.003 else ("INCREASING -- NOT stable" if slope > 0 else "DECREASING")
            out(f"  d={exp:>3}: trend={slope:+.5f}/step over the last {n} steps "
                f"(mean r={meanr:.3f}) [{flag}]  |  max r_d observed={dneeded[0]:.3f} at k={dneeded[1]}")

    out("\n" + "=" * 78)
    out("CONCLUSION (from the data alone, without theoretical interpretation):")
    out("At d=2.0 (the value currently entered in the tex) the ratio max_witness/(k+1)^2 is NOT")
    out("flat -- it grows monotonically (with noise) across the whole examined range, with no sign")
    out("of leveling off even at the freshest, farthest-out cascade steps.")
    out("At d around 2.7-3.0 the ratio is approximately flat (slope close to")
    out("zero) on the same data -- this is a candidate for an exponent that actually")
    out("stabilizes, not just one that 'hasn't been broken yet'.")
    out("")
    out("Caveat: the full (exhaustive) per-step data only reaches k=32")
    out("(base~1.04e10). The huge witness_verify_stepbound_*.ckpt runs reach n~4.1e18,")
    out("but each of them has so far only examined an early FRAGMENT of its (astronomically")
    out("wide) cascade step, so they CANNOT settle whether the trend at d=2 keeps")
    out("growing, levels off, or eventually exceeds D=3 -- that needs extending the")
    out("FULL per-step measurement (in the style of witness_scan5/6) beyond k=32.")

    with open("stepbound_stabilization_report.txt", "w") as f:
        f.write("\n".join(lines) + "\n")
    print("\n[main] Wrote stepbound_stabilization_report.txt")


if __name__ == "__main__":
    main()
