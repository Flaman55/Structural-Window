"""
v4: genuinely two-stage (STAGE 1 = index pairs only, STAGE 2 = value substitution),
driven directly by the REAL `StructuralWindow.Cascade`, not manually chosen
(Pmax_old, Pmax_new) pairs. `next_anchor`/`cascade` is an exact port of
`nextAnchor`/`anchor` from Cascade.lean (the largest prime in `(Pmax, 2*Pmax]`,
starting from `anchor 0 = 2`) -- zero manual selection. The only input is the
number of windows/steps (`--windows N`).

Three phases for every consecutive cascade step k -> k+1 (old_base = primes <=
anchor(k), new_base = primes <= anchor(k+1)):

  PHASE 0 (old-base-sufficiency, established together with Artur): checks whether
  the OLD base (before this step, INCLUDING 2) already covers ALL even numbers in the
  range [4, Pmax_new+1] on its own -- i.e. all the way up to the even number JUST
  PAST the new anchor, before the new anchor even enters the game. For every gap
  found, it checks WHICH of the newly arrived primes (there can be more than one per
  step!) patch it in the full new base -- and it's always patched by MORE THAN ONE
  pair, never just the anchor alone.

  STAGE 1 (indices, before values): the set of INDEX PAIRS (i,j) where at least one
  index is "new" (>= m_old). Zero reference to values. From the sheer power of this
  set (pure combinatorics) -- the CEILING of new even numbers = |new pairs| = exactly
  the formula Δpairs = Δm*m_old + Δm*(Δm+1)/2 from PairGrowth.lean (cross-checked at
  every step).

  STAGE 2 (values): only now do we substitute the real values of the new cascade
  primes into the same index pairs from Stage 1 -- and measure how many of the
  ceiling actually materialized as a DISTINCT new even number (unreachable before),
  and how many "were lost" to collisions (between new pairs themselves, or with a
  pair from the old base). Cross-check: fully recomputing the new base minus the old
  base MUST give exactly the same set as substituting values into the Stage-1 set
  alone.

Honestly, about the limits: Stage 1 gives the EXACT count of new PAIRS, but only a
CEILING (upper bound) on the count of new VALUES -- collisions are a matter of
arithmetic (irregular gaps between primes), not index geometry. Phase 0 works the
other way: it shows that geometry/combinatorics ALONE does NOT guarantee continuity
(the old base does NOT always suffice up to Pmax_new+1) -- gaps start appearing from
step 5->6 onward (44, then 76, then 148/160/164, then 292/304/310/316/318), and they
are always patched by MULTIPLE new primes at once, never by the anchor(k+1) alone.

Usage:
    python index_sum_verify4.py --windows 9
    python index_sum_verify4.py            # 8 cascade steps by default
"""
import argparse


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def next_anchor(Pmax):
    """Exact port of StructuralWindow.Cascade.nextAnchor: the largest prime in
    (Pmax, 2*Pmax], falling back to 2*Pmax (never happens -- guaranteed by Bertrand)."""
    for p in range(2 * Pmax, Pmax, -1):
        if is_prime(p):
            return p
    return 2 * Pmax


def cascade(steps):
    """anchor 0 = 2, anchor(k+1) = next_anchor(anchor k) -- exactly Cascade.lean."""
    a = [2]
    for _ in range(steps):
        a.append(next_anchor(a[-1]))
    return a


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i*i::i] = bytearray(len(range(i*i, n+1, i)))
    return [i for i in range(n+1) if sieve[i]]


def buildable(pset_sorted, pset_set, n):
    """Is n the sum of two elements of pset (sorted list of primes, INCLUDING 2)?"""
    for p in pset_sorted:
        if p > n - p:
            break
        if (n - p) in pset_set:
            return True
    return False


def old_base_sufficiency(Pmax_old, Pmax_new, primes_full_old, primes_full_new):
    """PHASE 0: does the old base (<=Pmax_old, including 2) cover all even numbers
    4..Pmax_new+1 on its own? For every gap: which of the newly arrived primes patch
    it (in the full new base), paired with any element of the new base."""
    old_sorted = sorted(primes_full_old)
    old_set = set(old_sorted)
    new_sorted = sorted(primes_full_new)
    new_set = set(new_sorted)
    newly_added = [p for p in new_sorted if p not in old_set]

    target_hi = Pmax_new + 1
    targets = list(range(4, target_hi + 1, 2))
    gaps = [n for n in targets if not buildable(old_sorted, old_set, n)]

    patch_report = {}
    for g in gaps:
        patchers = [(p, g - p) for p in newly_added if (g - p) in new_set]
        patch_report[g] = patchers

    return dict(target_hi=target_hi, n_targets=len(targets), newly_added=newly_added,
                gaps=gaps, patch_report=patch_report)


def reachable_values(odds):
    """Full set of reachable sums (values) from a list of odd primes."""
    m = len(odds)
    s = set()
    for i in range(m):
        for j in range(i, m):
            s.add(odds[i] + odds[j])
    return s


def new_index_pairs(m_old, m_new):
    """STAGE 1: the set of INDEX PAIRS (i,j), 0<=i<=j<m_new, where AT LEAST one of
    i,j is 'new' (>= m_old). Zero reference to values -- pure index geometry."""
    pairs = set()
    for i in range(m_new):
        for j in range(i, m_new):
            if i >= m_old or j >= m_old:
                pairs.add((i, j))
    return pairs


def step(Pmax_old, Pmax_new, odd_old, odd_new):
    m_old, m_new = len(odd_old), len(odd_new)
    delta_m = m_new - m_old

    # ---- STAGE 1: pure index combinatorics, ZERO new values ----
    idx_pairs = new_index_pairs(m_old, m_new)
    delta_pairs_formula = delta_m * m_old + delta_m * (delta_m + 1) // 2
    formula_ok = len(idx_pairs) == delta_pairs_formula

    # ---- STAGE 2: substitute the real values, verify ----
    old_reach = reachable_values(odd_old)
    new_pair_sums_raw = set()
    for (i, j) in idx_pairs:
        new_pair_sums_raw.add(odd_new[i] + odd_new[j])
    genuinely_new = new_pair_sums_raw - old_reach

    full_new_reach = reachable_values(odd_new)
    cross_check = full_new_reach - old_reach
    zgodnosc = cross_check == genuinely_new

    return dict(
        Pmax_old=Pmax_old, Pmax_new=Pmax_new, m_old=m_old, m_new=m_new, delta_m=delta_m,
        delta_pairs=len(idx_pairs), formula_ok=formula_ok,
        distinct_new_sums_raw=len(new_pair_sums_raw), genuinely_new=len(genuinely_new),
        collisions_internal=len(idx_pairs) - len(new_pair_sums_raw),
        collisions_with_old=len(new_pair_sums_raw) - len(genuinely_new),
        realized_pct=100 * len(genuinely_new) / len(idx_pairs) if idx_pairs else 0.0,
        cross_check_ok=zgodnosc,
        min_new=min(genuinely_new) if genuinely_new else None,
        max_new=max(genuinely_new) if genuinely_new else None,
    )


def run(n_windows):
    anchors = cascade(n_windows)
    print(f"cascade (exactly StructuralWindow.Cascade.anchor), {n_windows} windows/steps:")
    print(f"  anchor: {anchors}")
    print()

    rows = []
    for k in range(n_windows):
        Pmax_old, Pmax_new = anchors[k], anchors[k + 1]
        primes_full_old = primes_upto(Pmax_old)
        primes_full_new = primes_upto(Pmax_new)
        odd_old = [p for p in primes_full_old if p != 2]
        odd_new = [p for p in primes_full_new if p != 2]
        r = step(Pmax_old, Pmax_new, odd_old, odd_new)
        rows.append(r)
        print(f"[step {k} -> {k+1}]  anchor {Pmax_old} -> {Pmax_new}  "
              f"(m {r['m_old']}->{r['m_new']}, delta_m={r['delta_m']})")

        f0 = old_base_sufficiency(Pmax_old, Pmax_new, primes_full_old, primes_full_new)
        print(f"  PHASE 0 (old-base-sufficiency): target = even 4..{f0['target_hi']} "
              f"({f0['n_targets']} numbers), newly arrived primes in this step = "
              f"{f0['newly_added']}")
        if not f0['gaps']:
            print(f"    NO GAPS -- the old base alone suffices up to Pmax_new+1")
        else:
            print(f"    gaps: {f0['gaps']}")
            for g, patchers in f0['patch_report'].items():
                print(f"      {g}: patched by (in the full new base) -> {patchers}")

        print(f"  STAGE 1 (indices): ceiling delta_pairs = {r['delta_pairs']}  "
              f"(matches the PairGrowth.lean formula: {r['formula_ok']})")
        print(f"  STAGE 2 (values): distinct new sums after substitution = "
              f"{r['distinct_new_sums_raw']}  "
              f"(collisions-among-new={r['collisions_internal']})")
        print(f"    genuinely new (vs old base) = {r['genuinely_new']}  "
              f"(collisions-with-old={r['collisions_with_old']})")
        print(f"    ceiling realization: {r['realized_pct']:.1f}%  "
              f"(range: {r['min_new']}..{r['max_new']})")
        print(f"    cross-check (full recompute - old base): {r['cross_check_ok']}")
        print()

    print("TREND SUMMARY (across cascade steps):")
    print(f"{'step':>4} {'Pmax':>6} {'dm':>4} {'d_pairs':>7} {'new':>6} {'realiz%':>8} {'match':>9}")
    for k, r in enumerate(rows):
        print(f"{k:>4} {r['Pmax_new']:>6} {r['delta_m']:>4} {r['delta_pairs']:>7} "
              f"{r['genuinely_new']:>6} {r['realized_pct']:>7.1f}% {str(r['cross_check_ok']):>9}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--windows", type=int, default=8, help="how many cascade steps (windows)")
    args = ap.parse_args()
    run(args.windows)
