module

public import StructuralWindow.Goldbach.CascadeBaseScope
public import StructuralWindow.Goldbach.SmallGapPropagation
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# The new cascade layer beyond the old base's possible reach

For an actual Bertrand-cascade step `a → b`, the old complete prime
base `≤a` can only form sums up to `2*a`. Bertrand gives `b≤2*a`.
Since `b` is a prime at least three and hence odd, the
new Goldbach edge `b+3` is at most `2*a+2`. Consequently any even target
of the new layer beyond `2*a` must equal `b+3`, with the direct pair
`b+3` from prime summands `b` and `3` in the new base.

This removes at most one target from the pointwise existence task.
It says nothing about targets within the old possible reach; the
`23→43` step has no target above `2*23=46`, and target `44` was not
formed by the base `≤23` despite lying below that reach.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- The next actual cascade anchor is strictly below twice the old
anchor. The strictness uses that the next anchor is an odd prime while
twice the old anchor is even. -/
theorem cascade_next_anchor_lt_double (k : ℕ) :
    anchor (k + 1) < 2 * anchor k := by
  have ha : 1 ≤ anchor k := by
    have h := anchor_ge_two k
    omega
  have hbprime : (anchor (k + 1)).Prime := by
    change (nextAnchor (anchor k)).Prime
    exact nextAnchor_prime ha
  have hb3 : 3 ≤ anchor (k + 1) := by
    have h0 := anchor_ge_two k
    have hstep := anchor_lt_succ k
    omega
  have hbodd : anchor (k + 1) % 2 = 1 := by
    have hne : anchor (k + 1) ≠ 2 := by omega
    obtain ⟨j, hj⟩ := hbprime.odd_of_ne_two hne
    omega
  have hbound : anchor (k + 1) ≤ 2 * anchor k := by
    change nextAnchor (anchor k) ≤ 2 * anchor k
    exact nextAnchor_le_double_audit ha
  omega

/-- Any even number above the old possible sum reach but still within
the new Goldbach edge is exactly the edge target. -/
theorem cascade_even_beyond_old_reach_eq_edge {k n : ℕ}
    (hreach : 2 * anchor k < n)
    (hhi : n ≤ anchor (k + 1) + 3)
    (heven : n % 2 = 0) :
    n = anchor (k + 1) + 3 := by
  have hbound := cascade_next_anchor_lt_double k
  omega

/-- The unique possible even target beyond the old reach has the
direct pair `(b,3)` in the complete new base `≤b`. -/
theorem cascade_even_beyond_old_reach_direct {k n : ℕ}
    (hreach : 2 * anchor k < n)
    (hhi : n ≤ anchor (k + 1) + 3)
    (heven : n % 2 = 0) :
    additiveSelfContained (anchor (k + 1)) n := by
  have hn := cascade_even_beyond_old_reach_eq_edge hreach hhi heven
  have ha : 1 ≤ anchor k := by
    have h := anchor_ge_two k
    omega
  have hbprime : (anchor (k + 1)).Prime := by
    change (nextAnchor (anchor k)).Prime
    exact nextAnchor_prime ha
  have hb3 : 3 ≤ anchor (k + 1) := by
    have h0 := anchor_ge_two k
    have hstep := anchor_lt_succ k
    omega
  rw [hn]
  exact ⟨anchor (k + 1), 3, le_refl _, by omega,
    hbprime, by decide, rfl⟩

/-- Exact reduction of the new-layer coverage task to even targets
within the old base's possible reach. Existence for those targets is
still an open pointwise condition. -/
theorem cascade_layer_coverage_iff_within_old_reach (k : ℕ) :
    (∀ n : ℕ, anchor k + 3 < n →
      n ≤ anchor (k + 1) + 3 → n % 2 = 0 →
      additiveSelfContained (anchor (k + 1)) n) ↔
    (∀ n : ℕ, anchor k + 3 < n →
      n ≤ anchor (k + 1) + 3 → n ≤ 2 * anchor k →
      n % 2 = 0 → additiveSelfContained (anchor (k + 1)) n) := by
  constructor
  · intro h n hlo hhi _ heven
    exact h n hlo hhi heven
  · intro h n hlo hhi heven
    by_cases hreach : n ≤ 2 * anchor k
    · exact h n hlo hhi hreach heven
    · exact cascade_even_beyond_old_reach_direct (by omega) hhi heven

end StructuralWindow.Goldbach
