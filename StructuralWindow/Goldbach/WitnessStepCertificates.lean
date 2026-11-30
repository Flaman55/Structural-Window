module

public import StructuralWindow.Goldbach.MovingCeiling

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# Incremental interfaces for `WitnessStepBound`

The numerical verifier tests concrete constants (`D = 3`, `d = 2`) over a
finite initial range. `WitnessStepBound`, by contrast, quantifies over every
cascade segment and every target in it. This file records that distinction in
the types themselves and proves the elementary bridges needed to accumulate
finite-range results without promoting any one of them to a universal theorem.

These definitions do not turn an external Python run into a Lean kernel
certificate. They provide the proposition such a certificate would have to
establish and show exactly which additional quantifier remains open.
-/

open StructuralWindow

namespace StructuralWindow.Goldbach

/-- `WitnessStepBound` with its two constants exposed as parameters. -/
def FixedWitnessStepBound (D d : ℝ) : Prop :=
  0 < D ∧ 0 < d ∧ ∀ k n : ℕ, top k < n → n ≤ top (k + 1) → Even n →
    ∃ p q : ℕ, (p : ℝ) ≤ D * ((k : ℝ) + 1) ^ d ∧ p.Prime ∧ q.Prime ∧ p + q = n

/-- The same fixed-constant statement restricted to targets at most `N`.

The cascade step `k` is deliberately left explicit: an external verifier must
check the same segment membership used by the universal Lean statement. -/
def FixedWitnessStepBoundUpTo (D d : ℝ) (N : ℕ) : Prop :=
  0 < D ∧ 0 < d ∧ ∀ k n : ℕ, n ≤ N → top k < n → n ≤ top (k + 1) → Even n →
    ∃ p q : ℕ, (p : ℝ) ≤ D * ((k : ℝ) + 1) ^ d ∧ p.Prime ∧ q.Prime ∧ p + q = n

/-- The original open estimate is exactly the existence of constants satisfying
the fixed-parameter version. -/
theorem witnessStepBound_iff_exists_fixed :
    WitnessStepBound ↔ ∃ D d : ℝ, FixedWitnessStepBound D d := by
  rfl

/-- A universal fixed-constant result yields the original existential estimate. -/
theorem witnessStepBound_of_fixed {D d : ℝ} (h : FixedWitnessStepBound D d) :
    WitnessStepBound := by
  exact ⟨D, d, h⟩

/-- A universal fixed-constant result restricts to every finite initial range. -/
theorem fixedWitnessStepBoundUpTo_of_fixed {D d : ℝ}
    (h : FixedWitnessStepBound D d) (N : ℕ) :
    FixedWitnessStepBoundUpTo D d N := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro k n _ hlow hhigh heven
  exact h.2.2 k n hlow hhigh heven

/-- Finite-range certificates are monotone when the verified endpoint is
lowered. -/
theorem fixedWitnessStepBoundUpTo_mono {D d : ℝ} {M N : ℕ}
    (hMN : M ≤ N) (h : FixedWitnessStepBoundUpTo D d N) :
    FixedWitnessStepBoundUpTo D d M := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro k n hnM hlow hhigh heven
  exact h.2.2 k n (hnM.trans hMN) hlow hhigh heven

/-- Exhausting all finite endpoints with the same constants closes the
universal fixed-constant statement. This is the quantifier that a single
finite computation does not supply. -/
theorem fixedWitnessStepBound_of_forall_upTo {D d : ℝ}
    (h : ∀ N : ℕ, FixedWitnessStepBoundUpTo D d N) :
    FixedWitnessStepBound D d := by
  have h0 := h 0
  refine ⟨h0.1, h0.2.1, ?_⟩
  intro k n hlow hhigh heven
  exact (h n).2.2 k n le_rfl hlow hhigh heven

/-- Consequently, a coherent family of finite-range results for fixed
constants proves `WitnessStepBound`; any bounded prefix alone does not. -/
theorem witnessStepBound_of_forall_upTo {D d : ℝ}
    (h : ∀ N : ℕ, FixedWitnessStepBoundUpTo D d N) :
    WitnessStepBound :=
  witnessStepBound_of_fixed (fixedWitnessStepBound_of_forall_upTo h)

end StructuralWindow.Goldbach
