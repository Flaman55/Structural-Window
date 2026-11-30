module

public import StructuralWindow.Core
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.BHP.WidthLaw — the width law, and the cited certificate

Baker–Harman–Pintz (2001) proved, unconditionally, that for all sufficiently large `x` there is
a prime in `(x, x + x^θ]` for `θ = 0.525`; Runbo Li (2024) improved this to `θ = 0.52`. This
file states the width law `bhpLaw A = ⌈A^0.52⌉` and proves the one fact that is provable by
elementary means — `bhpLaw A ≤ A`, so this is genuinely a width law in the sense of
`StructuralWindow.Core` (a window no wider than Bertrand's). The certificate itself
(`BHP_GapCertificate_eventually`) is NOT proved here: it is the literature's theorem, cited, not
reproved — a deep analytic result (zero-density estimates for `ζ(s)`) with no elementary or
structural derivation, exactly the same honest treatment `StructuralWindow.Goldbach.SmallWitness` gives
its own open estimate.
-/

open StructuralWindow

namespace StructuralWindow.BHP

/-- **The Baker–Harman–Pintz-type width law.** `bhpLaw A = ⌈A^0.52⌉`, using the best currently
    known unconditional exponent (Li, 2024; the classical Baker–Harman–Pintz value is `0.525`). -/
noncomputable def bhpLaw : ℕ → ℕ := fun A => Nat.ceil ((A : ℝ) ^ (0.52 : ℝ))

/-- **`bhpLaw` is a genuine member of the family: it never exceeds Bertrand's width.**
    Elementary: `A^0.52 ≤ A^1 = A` since `0.52 ≤ 1` and `A ≥ 1`. -/
theorem bhpLaw_le_self {A : ℕ} (hA : 1 ≤ A) : bhpLaw A ≤ A := by
  unfold bhpLaw
  rw [Nat.ceil_le]
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  calc (A : ℝ) ^ (0.52 : ℝ) ≤ (A : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
    _ = (A : ℝ) := Real.rpow_one _

/-- **`bhpLaw` never vanishes on a nonempty base.** Elementary: `A ≥ 1` gives `A^0.52 ≥ 1^0.52 = 1`
    (base monotonicity of `rpow` at a nonnegative exponent), and `⌈·⌉` of something `≥ 1` is
    `≥ 1`. This is what lets `StructuralWindow.BHP.Anchor.nextAnchor` actually advance: it needs
    no certificate, only that the step size is positive. -/
theorem bhpLaw_pos {A : ℕ} (hA : 1 ≤ A) : 1 ≤ bhpLaw A := by
  unfold bhpLaw
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have h1 : (1 : ℝ) ≤ (A : ℝ) ^ (0.52 : ℝ) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (0.52 : ℝ) := (Real.one_rpow _).symm
      _ ≤ (A : ℝ) ^ (0.52 : ℝ) := Real.rpow_le_rpow (by norm_num) hA1 (by norm_num)
  have h2 : (1 : ℝ) ≤ (Nat.ceil ((A : ℝ) ^ (0.52 : ℝ)) : ℝ) := le_trans h1 (Nat.le_ceil _)
  exact_mod_cast h2

/-- **BHP's window on Legendre's own square grid.** The idealized (pre-`Nat.ceil`) real-valued
    square top at anchor `k²`: the nonnegative real number whose square is `k² + (k²)^0.52`.
    Self-contained at the literal `0.52`, matching `bhpLaw` itself rather than routing through
    `StructuralWindow.ShortInterval.sqTop` — the same intentional duplication `bhpLaw` already
    keeps relative to `ShortInterval.law`. -/
noncomputable def bhpSqTop (k : ℕ) : ℝ := Real.sqrt ((k : ℝ) ^ 2 + ((k : ℝ) ^ 2) ^ (0.52 : ℝ))

theorem bhpSqTop_sq (k : ℕ) : bhpSqTop k ^ 2 = (k : ℝ) ^ 2 + ((k : ℝ) ^ 2) ^ (0.52 : ℝ) := by
  unfold bhpSqTop
  exact Real.sq_sqrt (by positivity)

/-- **BHP's own closed square-form width**: the smallest perfect square strictly exceeding
    `k² + bhpLaw(k²)`, safely wider than the cited width, ready to sieve numerically alongside
    Legendre's and Bertrand's exact square forms. Self-contained at the literal `0.52`, matching
    `bhpLaw` and `bhpSqTop` above rather than routing through
    `StructuralWindow.ShortInterval.squareLaw`. -/
noncomputable def bhpSquareLaw (k : ℕ) : ℕ :=
  (Nat.sqrt (k ^ 2 + bhpLaw (k ^ 2)) + 1) ^ 2 - k ^ 2

theorem bhpLaw_le_bhpSquareLaw (k : ℕ) : bhpLaw (k ^ 2) ≤ bhpSquareLaw k := by
  unfold bhpSquareLaw
  have h : k ^ 2 + bhpLaw (k ^ 2) < (Nat.sqrt (k ^ 2 + bhpLaw (k ^ 2)) + 1) ^ 2 := by
    simpa using Nat.lt_succ_sqrt' (k ^ 2 + bhpLaw (k ^ 2))
  omega

/-- **The cited certificate.** For all sufficiently large `A`, the window `(A, A + bhpLaw A]`
    contains a prime. This is Baker–Harman–Pintz's theorem (2001, exponent `0.525`), sharpened
    by Li (2024, exponent `0.52`) — NOT reproved in this development. Named and stated exactly
    as `StructuralWindow.Goldbach.SmallWitness` names its own open estimate: nothing beyond
    `bhpLaw_le_self` is asserted as proved. -/
def BHP_GapCertificate_eventually : Prop :=
  ∃ A₀ : ℕ, ∀ A, A₀ ≤ A → windowHasVoid A (bhpLaw A)

/-- **Corollary (conditional on the citation).** Given the cited certificate, there is a
    threshold beyond which every window `(A, A + bhpLaw A]` contains a prime. -/
theorem exists_prime_of_bhp_eventually (h : BHP_GapCertificate_eventually) :
    ∃ A₀ : ℕ, 1 ≤ A₀ ∧ ∀ A, A₀ ≤ A → ∃ p, A < p ∧ p ≤ A + bhpLaw A ∧ p.Prime := by
  obtain ⟨A₀, hA₀⟩ := h
  refine ⟨max A₀ 1, le_max_right _ _, fun A hA => ?_⟩
  have hAA0 : A₀ ≤ A := le_trans (le_max_left _ _) hA
  have hA1 : 1 ≤ A := le_trans (le_max_right _ _) hA
  exact exists_prime_of_windowHasVoid hA1 (hA₀ A hAA0)

end StructuralWindow.BHP
