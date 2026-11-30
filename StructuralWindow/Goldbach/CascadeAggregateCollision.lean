module

public import StructuralWindow.Goldbach.OverlapNewPrimeExample
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# Aggregate pair surplus does not imply pointwise old-base coverage

The actual Bertrand-cascade step `23 → 43` exposes ten even targets in
`(23+3,43+3]`. The complete old prime base `≤23` makes fourteen
unordered pairs whose sums land in this new layer, but none sums to
forty-four. This is a finite, kernel-checked counterexample to the
specific inference from aggregate old-base pair count to coverage of
every new target. The new base does represent forty-four, and at old
anchor twenty-three it is outside the current Goldbach edge twenty-six.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- The complete old prime base of the actual `23→43` cascade step. -/
def oldPrimeBase23 : Finset ℕ :=
  (Finset.Icc 2 23).filter Nat.Prime

/-- Even targets in the new Goldbach edge layer `(26,46]`. -/
def cascadeLayer23to43 : Finset ℕ :=
  (Finset.Icc 27 46).filter (fun n => n % 2 = 0)

/-- Unordered old-base pairs whose sums lie in that new layer. -/
def oldLayerPairs23to43 : Finset (ℕ × ℕ) :=
  (oldPrimeBase23.product oldPrimeBase23).filter
    (fun pq => pq.1 ≤ pq.2 ∧ 26 < pq.1 + pq.2 ∧
      pq.1 + pq.2 ≤ 46 ∧ (pq.1 + pq.2) % 2 = 0)

/-- The actual new layer has ten even targets. Finite computation. -/
theorem cascadeLayer23to43_card : cascadeLayer23to43.card = 10 := by
  decide

/-- Fourteen unordered pairs from the old complete base land in the
new layer. Finite computation, not an existence theorem for each sum. -/
theorem oldLayerPairs23to43_card : oldLayerPairs23to43.card = 14 := by
  decide

/-- On this actual prime-base step, the aggregate old-pair count
exceeds the number of new targets, yet target forty-four has no pair
in the old base. The enlarged base has pairs for it; there is no
Goldbach counterexample here. -/
theorem cascade_aggregate_surplus_without_old_pointwise_coverage :
    anchor 5 = 23 ∧ anchor 6 = 43 ∧
      cascadeLayer23to43.card ≤ oldLayerPairs23to43.card ∧
      ¬ (∀ n ∈ cascadeLayer23to43, additiveSelfContained 23 n) := by
  obtain ⟨h23, h43⟩ := cascade_twenty_three_to_forty_three
  refine ⟨h23, h43, ?_, ?_⟩
  · rw [cascadeLayer23to43_card, oldLayerPairs23to43_card]
    omega
  · intro h
    have h44 : 44 ∈ cascadeLayer23to43 := by decide
    exact forty_four_not_prepared_by_base_twenty_three (h 44 h44)

end StructuralWindow.Goldbach
