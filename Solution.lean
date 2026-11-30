module

public import StructuralWindow.Goldbach.AnchorGeometric
public import StructuralWindow.Goldbach.EdgePropagation
public import StructuralWindow.Goldbach.SmallGapPropagation

/-!
# Proved solutions

This module defines exactly the same objects as `Challenge.lean` and proves each advertised
statement as a thin wrapper around `StructuralWindow/`: `Submission.anchor` agrees with
`StructuralWindow.anchor` step by step, `Submission.edgeCovered` is
`StructuralWindow.Goldbach.primeEdgeCovered` with `Even` in place of `n % 2 = 0`, and the
statements follow from `StructuralWindow.Goldbach.smallWitness_of_stepBound`,
`StructuralWindow.Goldbach.goldbach_iff_forall_primeEdgeCovered`,
`StructuralWindow.Goldbach.primeEdgeCovered_next_iff` and
`StructuralWindow.Goldbach.small_gap_exposed_layer_covered`.
-/

/-! ## Definitions (verbatim from `Challenge.lean`) -/

/-- The next anchor of the Bertrand cascade: the largest prime in `(P, 2P]`, or `2P` if there is
none (there always is one, by Bertrand's postulate). -/
@[expose] public def Submission.nextAnchor (P : ℕ) : ℕ :=
  ((Finset.Ico (P + 1) (2 * P + 1)).filter Nat.Prime).max.getD (2 * P)

/-- The Bertrand cascade: `anchor 0 = 2` and `anchor (k + 1) = nextAnchor (anchor k)`, so
`2, 3, 5, 7, 13, 23, 43, 83, …`. -/
@[expose] public def Submission.anchor : ℕ → ℕ
  | 0 => 2
  | (k + 1) => Submission.nextAnchor (Submission.anchor k)

/-- The Goldbach edge of a base `B`: every even `n` with `4 ≤ n ≤ B + 3` is a sum of two primes,
both at most `B`. -/
@[expose] public def Submission.edgeCovered (B : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ B + 3 → Even n →
    ∃ p q : ℕ, p ≤ B ∧ q ≤ B ∧ p.Prime ∧ q.Prime ∧ p + q = n

/-- The step-indexed witness bound: on the `k`-th segment `(2·anchor k, 2·anchor (k+1)]` of the
cascade, every even target has a Goldbach representation with one summand at most
`D·(k + 1)^d`. -/
@[expose] public def Submission.WitnessStepBound : Prop :=
  ∃ D d : ℝ, 0 < D ∧ 0 < d ∧ ∀ k n : ℕ, 2 * Submission.anchor k < n →
    n ≤ 2 * Submission.anchor (k + 1) → Even n →
      ∃ p q : ℕ, (p : ℝ) ≤ D * ((k : ℝ) + 1) ^ d ∧ p.Prime ∧ q.Prime ∧ p + q = n

/-! ## Bridges to the development -/

open StructuralWindow StructuralWindow.Goldbach in
theorem Submission.anchor_eq (k : ℕ) : Submission.anchor k = StructuralWindow.anchor k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show Submission.nextAnchor (Submission.anchor k) = StructuralWindow.nextAnchor _
    rw [ih]; rfl

open StructuralWindow StructuralWindow.Goldbach in
theorem Submission.edgeCovered_iff (B : ℕ) :
    Submission.edgeCovered B ↔ primeEdgeCovered B :=
  ⟨fun h n h4 hn he => h n h4 hn (Nat.even_iff.mpr he),
    fun h n h4 hn he => h n h4 hn (Nat.even_iff.mp he)⟩

/-! ## Results -/

/-- **Moving ceiling.** A witness bound polynomial in the cascade step gives a witness bound
polylogarithmic in `n`. -/
public theorem Submission.smallWitness_of_witnessStepBound (h : Submission.WitnessStepBound) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ n : ℕ, 4 ≤ n → Even n →
      ∃ p q : ℕ, (p : ℝ) ≤ C * Real.log n ^ d ∧ p.Prime ∧ q.Prime ∧ p + q = n := by
  obtain ⟨D, d, hD, hd, hw⟩ := h
  have hstep : StructuralWindow.Goldbach.WitnessStepBound := by
    refine ⟨D, d, hD, hd, fun k n h1 h2 he => hw k n ?_ ?_ he⟩
    · rw [Submission.anchor_eq]; exact h1
    · rw [Submission.anchor_eq]; exact h2
  exact StructuralWindow.Goldbach.smallWitness_of_stepBound hstep

/-- **Goldbach as coverage of every Goldbach edge.** -/
public theorem Submission.goldbach_iff_forall_edgeCovered :
    (∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ↔
      ∀ B : ℕ, 2 ≤ B → Submission.edgeCovered B := by
  rw [show (∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ↔
      StructuralWindow.Goldbach.Goldbach from Iff.rfl,
    StructuralWindow.Goldbach.goldbach_iff_forall_primeEdgeCovered]
  exact ⟨fun h B hB => (Submission.edgeCovered_iff B).mpr (h B hB),
    fun h B hB => (Submission.edgeCovered_iff B).mp (h B hB)⟩

/-- **Edge propagation across consecutive primes.** -/
public theorem Submission.edgeCovered_next_iff {r s : ℕ} (hr : 3 ≤ r) (hs : s.Prime)
    (hrs : r < s) (hgap : ∀ t : ℕ, t.Prime → r < t → s ≤ t) :
    Submission.edgeCovered s ↔
      Submission.edgeCovered r ∧
        ∀ n : ℕ, r + 3 < n → n < s + 3 → Even n →
          ∃ p q : ℕ, p ≤ r ∧ q ≤ r ∧ p.Prime ∧ q.Prime ∧ p + q = n := by
  rw [Submission.edgeCovered_iff, Submission.edgeCovered_iff,
    StructuralWindow.Goldbach.primeEdgeCovered_next_iff hr hs hrs hgap]
  exact and_congr Iff.rfl
    ⟨fun h n h1 h2 he => h n h1 h2 (Nat.even_iff.mp he),
      fun h n h1 h2 he => h n h1 h2 (Nat.even_iff.mpr he)⟩

/-- **Small gaps propagate unconditionally.** -/
public theorem Submission.small_gap_layer_covered {r s n : ℕ} (hr : 3 ≤ r) (hrp : r.Prime)
    (hs : s.Prime) (hrs : r < s) (hgap : ∀ t : ℕ, t.Prime → r < t → s ≤ t)
    (hsmall : s ≤ r + 6) (hlow : r + 2 < n) (hhigh : n ≤ s + 2) (heven : Even n) :
    ∃ p q : ℕ, p ≤ r ∧ q ≤ r ∧ p.Prime ∧ q.Prime ∧ p + q = n := by
  have hr_odd : r % 2 = 1 := Nat.odd_iff.mp (hrp.eq_two_or_odd'.resolve_left (by omega))
  have hs_odd : s % 2 = 1 := Nat.odd_iff.mp (hs.eq_two_or_odd'.resolve_left (by omega))
  exact StructuralWindow.Goldbach.small_gap_exposed_layer_covered hr hrp hrs hr_odd hs_odd hgap
    hsmall hlow hhigh (Nat.even_iff.mp heven)
