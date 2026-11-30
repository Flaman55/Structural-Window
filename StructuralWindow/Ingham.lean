module

public import StructuralWindow.ShortInterval

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Ingham — Ingham's short-interval theorem (1937)

Ingham (1937) proved, unconditionally, a prime in `(x, x+x^θ]` for all sufficiently large `x`, at
`θ = 5/8`, via a zero-density estimate for `ζ(s)` — the first result in the sequence that goes
through the same kind of analytic machinery BHP eventually pushes to `0.52`. Second point on the
scale `StructuralWindow.Hoheisel` (1930, `32999/33000`) → Ingham (1937, `5/8`) →
`StructuralWindow.Huxley` (1972, `7/12`) → `StructuralWindow.BHP` (2001/2024, `0.525`/`0.52`).
-/

open StructuralWindow

namespace StructuralWindow.Ingham

/-- Ingham's exponent, `θ = 5/8`. -/
noncomputable def θ : ℝ := 5 / 8

theorem θ_le_one : θ ≤ 1 := by unfold θ; norm_num
theorem θ_nonneg : 0 ≤ θ := by unfold θ; norm_num

/-- The Ingham width law, `⌈A^(5/8)⌉`. -/
noncomputable def inghamLaw : WidthLaw := ShortInterval.law θ

theorem inghamLaw_le_self {A : ℕ} (hA : 1 ≤ A) : inghamLaw A ≤ A := by
  unfold inghamLaw; exact ShortInterval.law_le_self θ_le_one hA

theorem inghamLaw_pos {A : ℕ} (hA : 1 ≤ A) : 1 ≤ inghamLaw A := by
  unfold inghamLaw; exact ShortInterval.law_pos θ_nonneg hA

/-- **The cited certificate.** Ingham's 1937 theorem, not reproved here. -/
def GapCertificate_eventually : Prop := ShortInterval.GapCertificate_eventually θ

/-- Corollary (conditional on the citation): a prime in every sufficiently large Ingham window. -/
theorem exists_prime_of_ingham_eventually (h : GapCertificate_eventually) :
    ∃ A₀ : ℕ, 1 ≤ A₀ ∧ ∀ A, A₀ ≤ A → ∃ p, A < p ∧ p ≤ A + inghamLaw A ∧ p.Prime := by
  unfold inghamLaw; exact ShortInterval.exists_prime_of_certificate h

/-- **The slot, tested at Ingham's exponent.** -/
theorem generalLaw_partial_of_ingham_eventually (h : GapCertificate_eventually) :
    ∃ A₀ : ℕ, ∀ A W : ℕ, A₀ ≤ A → inghamLaw A ≤ W → W ≤ A → windowHasVoid A W := by
  unfold inghamLaw; exact ShortInterval.generalLaw_partial_of_certificate h

/-- **The concrete, forward-marching Ingham anchor family**, seeded at `2`, advancing by
    `inghamLaw` at each step. Existence and strict growth are unconditional; mirrors
    `StructuralWindow.BHP.Anchor.anchor` at this exponent. -/
noncomputable def inghamAnchor : ℕ → ℕ := ShortInterval.anchor θ

/-- **The cited certificate, read off along our own marching sequence.** -/
theorem exists_step_prime_of_ingham_eventually (h : GapCertificate_eventually) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      ∃ p, inghamAnchor k < p ∧ p ≤ inghamAnchor k + inghamLaw (inghamAnchor k) ∧ p.Prime := by
  unfold inghamAnchor inghamLaw
  exact ShortInterval.exists_step_prime_of_certificate θ_nonneg h

/-- **Ingham's window on Legendre's own square grid.** The idealized (pre-`Nat.ceil`)
    real-valued square top at anchor `k²`, an instance of `ShortInterval.sqTop`. -/
noncomputable def inghamSqTop : ℕ → ℝ := ShortInterval.sqTop θ

theorem inghamSqTop_sq (k : ℕ) :
    inghamSqTop k ^ 2 = (k : ℝ) ^ 2 + ((k : ℝ) ^ 2) ^ θ :=
  ShortInterval.sqTop_sq θ k

/-- **Ingham's own closed square-form width**: the smallest perfect square strictly exceeding
    `k² + inghamLaw(k²)`, safely wider than the cited width, ready to sieve numerically
    alongside Legendre's and Bertrand's exact square forms. -/
noncomputable def inghamSquareLaw : ℕ → ℕ := ShortInterval.squareLaw θ

theorem inghamLaw_le_inghamSquareLaw (k : ℕ) :
    inghamLaw (k ^ 2) ≤ inghamSquareLaw k :=
  ShortInterval.law_le_squareLaw θ k

end StructuralWindow.Ingham
