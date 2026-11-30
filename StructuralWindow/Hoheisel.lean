module

public import StructuralWindow.ShortInterval

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Hoheisel — the first unconditional short-interval result (1930)

Hoheisel (1930) proved, unconditionally, a prime in `(x, x+x^θ]` for all sufficiently large `x`,
at `θ = 32999/33000` — barely below Bertrand's own `θ = 1`. This was the *first* result of this
kind ever proved, decades before zero-density methods reached anywhere near BHP's `0.52`, let
alone Legendre's open `0.5`. Historically the start of the exact sequence this project's
`StructuralWindow.ShortInterval` family now spans: Hoheisel (1930) → `StructuralWindow.Ingham`
(1937, `5/8`) → `StructuralWindow.Huxley` (1972, `7/12`) → `StructuralWindow.BHP`
(Baker–Harman–Pintz 2001 / Li 2024, `0.525`/`0.52`).
-/

open StructuralWindow

namespace StructuralWindow.Hoheisel

/-- Hoheisel's exponent, `θ = 32999/33000`. -/
noncomputable def θ : ℝ := 32999 / 33000

theorem θ_le_one : θ ≤ 1 := by unfold θ; norm_num
theorem θ_nonneg : 0 ≤ θ := by unfold θ; norm_num

/-- The Hoheisel width law, `⌈A^(32999/33000)⌉`. -/
noncomputable def hoheiselLaw : WidthLaw := ShortInterval.law θ

theorem hoheiselLaw_le_self {A : ℕ} (hA : 1 ≤ A) : hoheiselLaw A ≤ A := by
  unfold hoheiselLaw; exact ShortInterval.law_le_self θ_le_one hA

theorem hoheiselLaw_pos {A : ℕ} (hA : 1 ≤ A) : 1 ≤ hoheiselLaw A := by
  unfold hoheiselLaw; exact ShortInterval.law_pos θ_nonneg hA

/-- **The cited certificate.** Hoheisel's 1930 theorem, not reproved here. -/
def GapCertificate_eventually : Prop := ShortInterval.GapCertificate_eventually θ

/-- Corollary (conditional on the citation): a prime in every sufficiently large Hoheisel window. -/
theorem exists_prime_of_hoheisel_eventually (h : GapCertificate_eventually) :
    ∃ A₀ : ℕ, 1 ≤ A₀ ∧ ∀ A, A₀ ≤ A → ∃ p, A < p ∧ p ≤ A + hoheiselLaw A ∧ p.Prime := by
  unfold hoheiselLaw; exact ShortInterval.exists_prime_of_certificate h

/-- **The slot, tested at Hoheisel's exponent.** -/
theorem generalLaw_partial_of_hoheisel_eventually (h : GapCertificate_eventually) :
    ∃ A₀ : ℕ, ∀ A W : ℕ, A₀ ≤ A → hoheiselLaw A ≤ W → W ≤ A → windowHasVoid A W := by
  unfold hoheiselLaw; exact ShortInterval.generalLaw_partial_of_certificate h

/-- **The concrete, forward-marching Hoheisel anchor family**, seeded at `2`, advancing by
    `hoheiselLaw` at each step. Existence and strict growth are unconditional; mirrors
    `StructuralWindow.BHP.Anchor.anchor` at this exponent. -/
noncomputable def hoheiselAnchor : ℕ → ℕ := ShortInterval.anchor θ

/-- **The cited certificate, read off along our own marching sequence.** -/
theorem exists_step_prime_of_hoheisel_eventually (h : GapCertificate_eventually) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      ∃ p, hoheiselAnchor k < p ∧ p ≤ hoheiselAnchor k + hoheiselLaw (hoheiselAnchor k) ∧ p.Prime := by
  unfold hoheiselAnchor hoheiselLaw
  exact ShortInterval.exists_step_prime_of_certificate θ_nonneg h

/-- **Hoheisel's window on Legendre's own square grid.** The idealized (pre-`Nat.ceil`)
    real-valued square top at anchor `k²`, an instance of `ShortInterval.sqTop`. -/
noncomputable def hoheiselSqTop : ℕ → ℝ := ShortInterval.sqTop θ

theorem hoheiselSqTop_sq (k : ℕ) :
    hoheiselSqTop k ^ 2 = (k : ℝ) ^ 2 + ((k : ℝ) ^ 2) ^ θ :=
  ShortInterval.sqTop_sq θ k

/-- **Hoheisel's own closed square-form width**: the smallest perfect square strictly exceeding
    `k² + hoheiselLaw(k²)`, safely wider than the cited width, ready to sieve numerically
    alongside Legendre's and Bertrand's exact square forms. -/
noncomputable def hoheiselSquareLaw : ℕ → ℕ := ShortInterval.squareLaw θ

theorem hoheiselLaw_le_hoheiselSquareLaw (k : ℕ) :
    hoheiselLaw (k ^ 2) ≤ hoheiselSquareLaw k :=
  ShortInterval.law_le_squareLaw θ k

end StructuralWindow.Hoheisel
