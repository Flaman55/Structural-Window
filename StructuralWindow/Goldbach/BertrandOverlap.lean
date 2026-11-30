module

public import StructuralWindow.Goldbach.SmallGapPropagation
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# Exact even overlap of the Bertrand and Goldbach windows

For an odd prime anchor `a`, the even targets in the Bertrand interval
`(a, 2*a]` that are also at or below the Goldbach edge `a+3` are exactly
`a+1` and `a+3`. The latter has the direct pair `a+3` inside the complete
base `≤a`. Coverage of this entire overlap is therefore equivalent to a
Goldbach pair for `a+1`. This isolates an open existence requirement; it
does not prove that requirement.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- The Goldbach edge lies inside the Bertrand interval once the prime
anchor is at least three. The remaining `(a+3,2*a]` part is the
Bertrand-only tail for the current anchor. -/
theorem goldbach_edge_le_bertrand_top {a : ℕ} (ha : 3 ≤ a) :
    a + 3 ≤ 2 * a := by
  omega

/-- There are precisely two possible even targets in the overlap of the
Bertrand interval with the Goldbach edge for an odd anchor. -/
theorem overlap_even_cases {a n : ℕ} (haodd : a % 2 = 1)
    (hlo : a < n) (hhi : n ≤ a + 3) (heven : n % 2 = 0) :
    n = a + 1 ∨ n = a + 3 := by
  omega

/-- Exact pointwise obligation for coverage of the two even overlap
targets by the complete prime base `≤a`. The upper target is automatic;
the lower target is equivalent to an ordinary Goldbach representation. -/
theorem overlap_covered_iff_first_even {a : ℕ}
    (ha : 3 ≤ a) (haprime : a.Prime) :
    (∀ n : ℕ, a < n → n ≤ a + 3 → n % 2 = 0 →
      additiveSelfContained a n) ↔ hasGoldbachRep (a + 1) := by
  have haodd : a % 2 = 1 := by
    have hne : a ≠ 2 := by omega
    obtain ⟨k, hk⟩ := haprime.odd_of_ne_two hne
    omega
  constructor
  · intro h
    obtain ⟨p, q, _, _, hp, hq, hsum⟩ :=
      h (a + 1) (by omega) (by omega) (by omega)
    exact ⟨p, q, hp, hq, hsum⟩
  · intro h n hlo hhi heven
    rcases overlap_even_cases haodd hlo hhi heven with hn | hn
    · rw [hn]
      exact additiveSelfContained_of_hasGoldbachRep (by omega) h
    · rw [hn]
      exact first_exposed_even_old_base ha haprime

/-- Every noninitial Bertrand-cascade anchor has the same exact overlap
obligation. This is a specialization of the preceding equivalence, not a
proof that its right side holds for every step. -/
theorem cascade_overlap_covered_iff_first_even (k : ℕ) :
    (∀ n : ℕ, anchor (k + 1) < n →
      n ≤ anchor (k + 1) + 3 → n % 2 = 0 →
      additiveSelfContained (anchor (k + 1)) n) ↔
      hasGoldbachRep (anchor (k + 1) + 1) := by
  have ha : 3 ≤ anchor (k + 1) := by
    have h0 := anchor_ge_two k
    have hstep := anchor_lt_succ k
    omega
  have haprime : (anchor (k + 1)).Prime := by
    change (nextAnchor (anchor k)).Prime
    exact nextAnchor_prime (by have h0 := anchor_ge_two k; omega)
  exact overlap_covered_iff_first_even ha haprime

end StructuralWindow.Goldbach
