module

public import StructuralWindow.Goldbach.CascadeStepSplit
public import StructuralWindow.Goldbach.Bridge
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# Scope of the legacy cascade base predicate

`CascadeOldBaseSufficiency` uses `buildableFromBase (top k) n`.
Here `top k = 2 * anchor k`, and `buildableFromBase` bounds only one
summand. Neither condition says that both primes of a pair belonged to
the complete old base `≤ anchor k`.

The actual `7 → 13` cascade step gives a concrete separation at target
sixteen. These are definitional scope facts, not a Goldbach failure.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- The Bertrand update stays within the previous multiplicative top.
This upper bound is used only to audit the legacy one-sided predicate. -/
theorem nextAnchor_le_double_audit {a : ℕ} (ha : 1 ≤ a) :
    nextAnchor a ≤ 2 * a := by
  obtain ⟨q, hqprime, hqlo, hqhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul a (by omega)
  set s := (Finset.Ico (a + 1) (2 * a + 1)).filter Nat.Prime with hs
  have hmem : q ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hqprime⟩
  have hne : s.Nonempty := ⟨q, hmem⟩
  have heq : nextAnchor a = s.max' hne := by
    show s.max.getD (2 * a) = s.max' hne
    rw [← Finset.coe_max' hne]
    rfl
  rw [heq]
  have hmaxmem : s.max' hne ∈ s := Finset.max'_mem s hne
  have hmaxlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmaxmem).1).2
  omega

/-- Every unrestricted prime pair with target at most the next cascade
top has some (smaller) summand below the previous top. This says nothing
about whether both summands were in the old anchor base. -/
theorem rep_iff_legacy_top_bound {k n : ℕ} (hn : n ≤ top (k + 1)) :
    hasGoldbachRep n ↔ buildableFromBase (top k) n := by
  have hk2 : 2 ≤ anchor k := anchor_ge_two k
  have hstep : anchor (k + 1) ≤ top k := by
    have h := nextAnchor_le_double_audit (a := anchor k) (by omega)
    unfold top
    exact h
  constructor
  · rintro ⟨p, q, hp, hq, hsum⟩
    by_cases hpq : p ≤ q
    · refine ⟨p, q, ?_, hp, hq, hsum⟩
      unfold top at hn
      omega
    · refine ⟨q, p, ?_, hq, hp, by omega⟩
      unfold top at hn
      omega
  · rintro ⟨p, q, _, hp, hq, hsum⟩
    exact ⟨p, q, hp, hq, hsum⟩

/-- The legacy cascade condition is exactly ordinary Goldbach coverage
on its top-defined segments, because its one-sided bound is automatic
for any representation in such a segment. It is not a stronger old-base
invariant. -/
theorem legacy_cascade_iff_rep_on_top_segments :
    CascadeOldBaseSufficiency ↔
      ∀ k n : ℕ, top k < n → n ≤ top (k + 1) → Even n → hasGoldbachRep n := by
  constructor
  · intro h k n hlo hhi heven
    exact (rep_iff_legacy_top_bound hhi).2 (h k n hlo hhi heven)
  · intro h k n hlo hhi heven
    exact (rep_iff_legacy_top_bound hhi).1 (h k n hlo hhi heven)

/-- The legacy cascade predicate is globally equivalent to the ordinary
Goldbach statement: its extra one-sided size condition follows from any
pair in the relevant segment. This is an equivalent reformulation, not
a proof of either statement. -/
theorem legacy_cascade_iff_goldbach :
    CascadeOldBaseSufficiency ↔ Goldbach := by
  rw [legacy_cascade_iff_rep_on_top_segments]
  constructor
  · intro h n hn4 heven
    by_cases hfour : n = 4
    · subst n
      exact ⟨2, 2, by decide, by decide, rfl⟩
    · have hn4gt : 4 < n := by omega
      obtain ⟨k, hlo, hhi⟩ := exists_step_containing hn4gt
      exact h k n hlo hhi heven
  · intro h k n hlo hhi heven
    have hkge : 4 ≤ top k := by
      have htop := top_ge k
      omega
    exact h n (by omega) heven

/-- At the cascade step whose anchor is seven, the old multiplicative
window top is fourteen, not the prime-base maximum seven. -/
theorem cascade_anchor_seven_top_fourteen :
    anchor 3 = 7 ∧ top 3 = 14 := by
  obtain ⟨_, _, _, h7, _, _⟩ := cascade_startup_anchors
  constructor
  · exact h7
  · unfold top
    omega

/-- Even with the numerical bound set to the old anchor seven,
`buildableFromBase` accepts `3+13=16` because it bounds only the
first summand. The complete old base does not contain this pair. -/
theorem one_sided_base_accepts_new_prime :
    buildableFromBase 7 16 ∧ ¬ additiveSelfContained 7 16 := by
  refine ⟨⟨3, 13, by omega, by norm_num, by norm_num, by omega⟩,
    sixteen_not_in_base_seven⟩

/-- The legacy `top k` version also accepts sixteen on the `7→13`
step, so it cannot be substituted for old complete-base coverage. -/
theorem legacy_top_base_not_old_complete_base :
    buildableFromBase (top 3) 16 ∧
      ¬ additiveSelfContained (anchor 3) 16 := by
  obtain ⟨h7, htop⟩ := cascade_anchor_seven_top_fourteen
  constructor
  · rw [htop]
    exact ⟨3, 13, by omega, by norm_num, by norm_num, by omega⟩
  · rw [h7]
    exact sixteen_not_in_base_seven

end StructuralWindow.Goldbach
