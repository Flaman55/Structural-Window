"""
For every real cascade step (StructuralWindow.Cascade.anchor) and every even number in
the necessity zone [4, Pmin+Pmax] (Pmin=2): lists all prime pairs p<=q with p+q=n, tags
each one as diagonal (p=q, i.e. n/2 is prime) or non-diagonal (p!=q), and reports, per
step, how many even numbers in the window have a diagonal representation versus a
non-diagonal-only one. Writes the full printout to a text file.

Follows the established convention: base = primeBase(Pmax) = all primes <= Pmax; zone =
[4, Pmin+Pmax] with Pmin=2 (not the full doubling window (Pmax,2Pmax]).
"""

def is_prime(n):
    if n < 2: return False
    if n < 4: return True
    if n % 2 == 0: return False
    i = 3
    while i * i <= n:
        if n % i == 0: return False
        i += 2
    return True

def next_anchor(P):
    for x in range(2 * P, P, -1):
        if is_prime(x):
            return x
    return None

def cascade(n_steps):
    anchors = [2]
    for _ in range(n_steps):
        anchors.append(next_anchor(anchors[-1]))
    return anchors

def primes_upto(x):
    return [p for p in range(2, x + 1) if is_prime(p)]

def run(n_steps, out_path):
    anchors = cascade(n_steps)
    lines = []
    lines.append("Diagonal/non-diagonal breakdown for every window of the real cascade")
    lines.append("Cascade (anchor): " + ", ".join(str(a) for a in anchors))
    lines.append("")

    total_diag = 0
    total_nondiag_only = 0

    for k, Pmax in enumerate(anchors):
        if Pmax < 4:
            continue
        Pmin = 2
        base = primes_upto(Pmax)
        base_set = set(base)
        zone_lo, zone_hi = 2 * Pmin, Pmin + Pmax
        evens = [n for n in range(zone_lo, zone_hi + 1) if n % 2 == 0]

        lines.append(f"=== step k={k}  sieve window ({Pmax},{2*Pmax}]  |base|={len(base)}  "
                      f"even zone=[4,{zone_hi}]  ({len(evens)} even numbers) ===")

        diag_count = 0
        nondiag_only_count = 0
        uncovered_count = 0

        for n in evens:
            pairs = []
            for p in base:
                if p > n - p:
                    break
                q = n - p
                if q in base_set:
                    tag = "diagonal" if p == q else "non-diagonal"
                    pairs.append((p, q, tag))

            has_diag = any(t == "diagonal" for _, _, t in pairs)
            has_nondiag = any(t == "non-diagonal" for _, _, t in pairs)

            if has_diag:
                diag_count += 1
                klasa = "DIAGONAL"
            elif has_nondiag:
                nondiag_only_count += 1
                klasa = "NON-DIAGONAL"
            else:
                uncovered_count += 1
                klasa = "NO COVERAGE"

            pair_str = "; ".join(f"{p}+{q} [{t}]" for p, q, t in pairs) if pairs else "(no pairs)"
            lines.append(f"  n={n:>6}  [{klasa:>13}]  {pair_str}")

        lines.append(f"  -- step k={k} summary: diagonal={diag_count}  "
                      f"non-diagonal(no diagonal)={nondiag_only_count}  "
                      f"no coverage={uncovered_count}  total={len(evens)}")
        lines.append("")

        total_diag += diag_count
        total_nondiag_only += nondiag_only_count

    lines.append(f"=== TOTAL ACROSS ALL STEPS: diagonal={total_diag}  "
                  f"non-diagonal(no diagonal)={total_nondiag_only} ===")

    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))

    print(f"Wrote {len(lines)} lines to {out_path}")
    print(f"TOTAL: diagonal={total_diag}  non-diagonal={total_nondiag_only}")

if __name__ == "__main__":
    run(9, "diagonal_split_output.txt")
