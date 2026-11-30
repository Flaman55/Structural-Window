module

public import StructuralWindow.ShortInterval

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Huxley — Huxley's short-interval theorem (1972)

Huxley (1972) proved, unconditionally, a prime in `(x, x+x^θ]` for all sufficiently large `x`, at
`θ = 7/12`, via a sharper zero-density estimate than Ingham's. Third point on the scale
`StructuralWindow.Hoheisel` (1930, `32999/33000`) → `StructuralWindow.Ingham` (1937, `5/8`) →
Huxley (1972, `7/12`) → `StructuralWindow.BHP` (Baker–Harman–Pintz 2001 / Li 2024, `0.525`/`0.52`)
— the record held for essentially thirty years after Huxley before Baker–Harman–Pintz's 2001
improvement.
-/

open StructuralWindow

namespace StructuralWindow.Huxley

/-- Huxley's exponent, `θ = 7/12`. -/
noncomputable def θ : ℝ := 7 / 12

theorem θ_le_one : θ ≤ 1 := by unfold θ; norm_num
theorem θ_nonneg : 0 ≤ θ := by unfold θ; norm_num

/-- The Huxley width law, `⌈A^(7/12)⌉`. -/
noncomputable def huxleyLaw : WidthLaw := ShortInterval.law θ

theorem huxleyLaw_le_self {A : ℕ} (hA : 1 ≤ A) : huxleyLaw A ≤ A := by
  unfold huxleyLaw; exact ShortInterval.law_le_self θ_le_one hA

theorem huxleyLaw_pos {A : ℕ} (hA : 1 ≤ A) : 1 ≤ huxleyLaw A := by
  unfold huxleyLaw; exact ShortInterval.law_pos θ_nonneg hA

/-- **The cited certificate.** Huxley's 1972 theorem, not reproved here. -/
def GapCertificate_eventually : Prop := ShortInterval.GapCertificate_eventually θ

/-- Corollary (conditional on the citation): a prime in every sufficiently large Huxley window. -/
theorem exists_prime_of_huxley_eventually (h : GapCertificate_eventually) :
    ∃ A₀ : ℕ, 1 ≤ A₀ ∧ ∀ A, A₀ ≤ A → ∃ p, A < p ∧ p ≤ A + huxleyLaw A ∧ p.Prime := by
  unfold huxleyLaw; exact ShortInterval.exists_prime_of_certificate h

/-- **The slot, tested at Huxley's exponent.** -/
theorem generalLaw_partial_of_huxley_eventually (h : GapCertificate_eventually) :
    ∃ A₀ : ℕ, ∀ A W : ℕ, A₀ ≤ A → huxleyLaw A ≤ W → W ≤ A → windowHasVoid A W := by
  unfold huxleyLaw; exact ShortInterval.generalLaw_partial_of_certificate h

/-- **The concrete, forward-marching Huxley anchor family**, seeded at `2`, advancing by
    `huxleyLaw` at each step. Existence and strict growth are unconditional; mirrors
    `StructuralWindow.BHP.Anchor.anchor` at this exponent. -/
noncomputable def huxleyAnchor : ℕ → ℕ := ShortInterval.anchor θ

/-- **The cited certificate, read off along our own marching sequence.** -/
theorem exists_step_prime_of_huxley_eventually (h : GapCertificate_eventually) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      ∃ p, huxleyAnchor k < p ∧ p ≤ huxleyAnchor k + huxleyLaw (huxleyAnchor k) ∧ p.Prime := by
  unfold huxleyAnchor huxleyLaw
  exact ShortInterval.exists_step_prime_of_certificate θ_nonneg h

/-- **Huxley's window on Legendre's own square grid.** The idealized (pre-`Nat.ceil`)
    real-valued square top at anchor `k²`, an instance of `ShortInterval.sqTop`. -/
noncomputable def huxleySqTop : ℕ → ℝ := ShortInterval.sqTop θ

theorem huxleySqTop_sq (k : ℕ) :
    huxleySqTop k ^ 2 = (k : ℝ) ^ 2 + ((k : ℝ) ^ 2) ^ θ :=
  ShortInterval.sqTop_sq θ k

/-- **Huxley's own closed square-form width**: the smallest perfect square strictly exceeding
    `k² + huxleyLaw(k²)`, safely wider than the cited width, ready to sieve numerically
    alongside Legendre's and Bertrand's exact square forms. -/
noncomputable def huxleySquareLaw : ℕ → ℕ := ShortInterval.squareLaw θ

theorem huxleyLaw_le_huxleySquareLaw (k : ℕ) :
    huxleyLaw (k ^ 2) ≤ huxleySquareLaw k :=
  ShortInterval.law_le_squareLaw θ k

end StructuralWindow.Huxley
