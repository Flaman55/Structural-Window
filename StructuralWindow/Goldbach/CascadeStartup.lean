module

public import StructuralWindow.Goldbach.NecessityZoneCheck
public import StructuralWindow.Goldbach.Microstep
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# Startup of the actual Bertrand-driven Goldbach cascade

`nextAnchor r` is the largest prime in `(r, 2*r]`. It need not be the
immediate next prime. The initial cascade jumps from `7` to `13` and
adds both `11` and `13` to the complete base. Consequently the theorem
for a consecutive-prime microstep cannot be applied to this cascade jump.

For an odd prime bound `r`, `r+3` is the first even sum using `r` and
the smallest odd prime `3`; `2*r` is only the possible additive reach.
An even target can be represented in advance of its necessity boundary.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- For even targets above four, both prime summands are at least three.
Thus `B+3`, rather than the generic `B+2` bound obtained from primes at
least two, is the exact conditional base-containment threshold on this
even-number track. This asserts containment of an existing pair, not its
existence. -/
theorem even_rep_below_base_plus_three_is_old {B n : ℕ}
    (hn4 : 4 < n) (heven : n % 2 = 0) (hn : n ≤ B + 3)
    (hrep : hasGoldbachRep n) : additiveSelfContained B n := by
  obtain ⟨p, q, hp, hq, hpq⟩ := hrep
  obtain ⟨hp3, hq3⟩ := odd_prime_summands_of_even_rep hn4 heven hp hq hpq
  exact ⟨p, q, by omega, by omega, hp, hq, hpq⟩

/-- The actual initial anchors, computed from `nextAnchor`, not assumed to
be every consecutive prime. -/
theorem cascade_startup_anchors :
    anchor 0 = 2 ∧ anchor 1 = 3 ∧ anchor 2 = 5 ∧
      anchor 3 = 7 ∧ anchor 4 = 13 ∧ anchor 5 = 23 := by
  decide

/-- Eleven is a prime skipped as an anchor by the `7 → 13` cascade step. -/
theorem cascade_seven_to_thirteen_skips_eleven :
    anchor 3 = 7 ∧ anchor 4 = 13 ∧ (11 : ℕ).Prime ∧
      7 < 11 ∧ 11 < 13 := by
  obtain ⟨_, _, _, h7, h13, _⟩ := cascade_startup_anchors
  exact ⟨h7, h13, by norm_num, by omega, by omega⟩

/-- The consecutive-prime hypothesis of `Microstep` is false on the
actual cascade jump from seven to thirteen. -/
theorem cascade_seven_to_thirteen_not_microstep :
    ¬ NoPrimeBetween 7 13 := by
  intro h
  have h13 : 13 ≤ 11 := h 11 (by norm_num) (by omega)
  omega

/-- Explicit pairs for the small targets at the first cascade stage whose
`r+3` edge reaches them, except that eighteen is already prepared at
anchor thirteen before its edge reaches eighteen. These are finite facts. -/
theorem cascade_startup_pairs :
    additiveSelfContained 2 4 ∧
      additiveSelfContained 3 6 ∧
      additiveSelfContained 5 8 ∧
      additiveSelfContained 7 10 ∧
      additiveSelfContained 13 12 ∧
      additiveSelfContained 13 14 ∧
      additiveSelfContained 13 16 ∧
      additiveSelfContained 13 18 := by
  refine ⟨⟨2, 2, by decide, by decide, by decide, by decide, rfl⟩,
    ⟨3, 3, by decide, by decide, by decide, by decide, rfl⟩,
    ⟨3, 5, by decide, by decide, by decide, by decide, rfl⟩,
    ⟨3, 7, by decide, by decide, by decide, by decide, rfl⟩,
    ⟨5, 7, by decide, by decide, by decide, by decide, rfl⟩,
    ⟨3, 11, by decide, by decide, by decide, by decide, rfl⟩,
    ⟨3, 13, by decide, by decide, by decide, by decide, rfl⟩,
    ⟨5, 13, by decide, by decide, by decide, by decide, rfl⟩⟩

/-- The actual cascade step from anchor seven to thirteen adds all primes
through thirteen, including eleven, and covers the three new even targets
at the `r+3` edge: twelve, fourteen, and sixteen. This is a finite check. -/
theorem cascade_seven_to_thirteen_new_even_layer {n : ℕ}
    (hlo : 7 + 3 < n) (hhi : n ≤ 13 + 3) (heven : n % 2 = 0) :
    additiveSelfContained 13 n := by
  have hn : n = 12 ∨ n = 14 ∨ n = 16 := by omega
  obtain ⟨_, _, _, _, h12, h14, h16, _⟩ := cascade_startup_pairs
  rcases hn with h | h | h
  · rw [h]; exact h12
  · rw [h]; exact h14
  · rw [h]; exact h16

/-- A base with maximum seven cannot form sixteen from two of its primes:
both summands would be at most seven. -/
theorem sixteen_not_in_base_seven : ¬ additiveSelfContained 7 16 := by
  rintro ⟨p, q, hp, hq, _, _, hsum⟩
  omega

/-- The enlarged base at anchor thirteen already forms sixteen. -/
theorem sixteen_in_base_thirteen : additiveSelfContained 13 16 := by
  exact ⟨3, 13, by omega, by omega, by norm_num, by norm_num, by omega⟩

/-- Eighteen is prepared by the base at thirteen even though it is past
the immediate `13+3` necessity edge. -/
theorem eighteen_prepared_by_base_thirteen :
    additiveSelfContained 13 18 ∧ 13 + 3 < 18 ∧ 18 ≤ 2 * 13 := by
  refine ⟨⟨5, 13, by omega, by omega, by norm_num, by norm_num, by omega⟩,
    by omega, by omega⟩

end StructuralWindow.Goldbach
