module

public import StructuralWindow.Core
public import StructuralWindow.Goldbach.PrimeWindow
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Chebyshev.WidthLaw — an elementary, UNCITED narrowing of Bertrand's window

`StructuralWindow.BHP.WidthLaw` sits at exponent `0.52` but is *cited*, not proved (Baker–Harman–
Pintz/Li's zero-density estimates for `ζ(s)` have no elementary derivation, here or anywhere).
This file supplies a genuinely different kind of family member: **not a smaller exponent** (no
purely elementary method is known to beat the exponent-`1` order at all — every improvement in
the literature from Hoheisel (1930) through Ingham, Huxley, and BHP/Li goes through zero-density
estimates), but **a smaller constant at the same exponent `1`**, proved outright from
`StructuralWindow.Goldbach.PrimeWindow.exists_prime_window` — itself built from nothing deeper
than the explicit Chebyshev-type bound `θ(N) ≥ A_ν2·N − (error)` (`PsiLowerBound`) and the crude
`θ(N) ≤ N·log 4` (Mathlib's `primorial_le_four_pow`), the same machinery `StructuralWindow.Bertrand`
itself is built on.

**What this closes.** `exists_prime_window` gives a prime in `(21j, 40j]` — i.e. at anchor
`A = 21j`, a window only `19j = (19/21)·A ≈ 0.905·A` wide, against Bertrand's full `A`. That
result is `j`-indexed (only anchors that are exact multiples of `21`); this file generalizes it to
*every* sufficiently large anchor `A`, the same `⌈A/21⌉`-rounding technique
`StructuralWindow.Goldbach.AnchorRatio.nextAnchor_ge_ratio` already used to generalize the same
underlying theorem for a different purpose (bounding the cascade's own `nextAnchor` below, not
narrowing the window itself) — the rounding slack there was absorbed into a *weaker ratio*
(`41/40` instead of the sharp `21/20`); here it is absorbed into a fixed *additive* constant
instead, since what is being bounded is a window width, not a growth ratio.

**Where this sits in the family.** Strictly between Legendre (`0.5`, open) and Bertrand (`1`,
closed): same exponent as Bertrand, but a real, elementary, non-cited narrowing of the constant —
nowhere near BHP's `0.52` asymptotically, but unlike BHP, entirely self-contained.
-/

open StructuralWindow

namespace StructuralWindow.Chebyshev

/-- **The Chebyshev-tight width law.** `chebyshevTightLaw A = ⌈(19/21)·A⌉ + 100`: a window
    `(A, A + chebyshevTightLaw A]` of width `≈ 0.905·A`, comfortably narrower than Bertrand's `A`
    once `A` is large enough to absorb the `+100` slack (see `chebyshevTightLaw_le_self_eventually`
    for the explicit threshold). The `+100` is deliberately generous, not tight — it exists purely
    to give slack for the `⌈A/21⌉`-rounding in the existence proof below, not because the
    underlying result needs it. -/
noncomputable def chebyshevTightLaw : ℕ → ℕ := fun A => Nat.ceil ((19 : ℝ) / 21 * A) + 100

/-- **Eventually narrower than Bertrand's own width**, i.e. a genuine member of the family in
    `StructuralWindow.Core.GeneralLaw`'s sense (`W ≤ A`) — for `A` large enough that the `+100`
    additive slack is dominated by the `2/21` of `A` the ratio itself gives up against `1`. -/
theorem chebyshevTightLaw_le_self_eventually :
    ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → chebyshevTightLaw A ≤ A := by
  refine ⟨2000, fun A hA => ?_⟩
  unfold chebyshevTightLaw
  have hA100 : (100 : ℕ) ≤ A := by omega
  suffices h : Nat.ceil ((19 : ℝ) / 21 * A) ≤ A - 100 by omega
  rw [Nat.ceil_le, Nat.cast_sub hA100]
  have hAR : (2000 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  push_cast
  linarith

/-- **The certificate — proved, not cited.** For `A` large enough, the window
    `(A, A + chebyshevTightLaw A]` contains a prime. Converts
    `StructuralWindow.Goldbach.exists_prime_window`'s `j`-indexed statement to an arbitrary anchor
    `A` via `j := ⌈A/21⌉` (Nat division form `(A + 20) / 21`), which satisfies `A ≤ 21j ≤ A + 20` —
    the `+100` slack in `chebyshevTightLaw` swallows this `≤ 20` rounding deficit with a large
    margin to spare. -/
theorem exists_prime_chebyshevTight :
    ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
      ∃ p : ℕ, p.Prime ∧ A < p ∧ p ≤ A + chebyshevTightLaw A := by
  obtain ⟨j₀, hj₀⟩ := Goldbach.exists_prime_window
  refine ⟨21 * j₀ + 21, fun A hA => ?_⟩
  set j : ℕ := (A + 20) / 21 with hjdef
  have hAle : A ≤ 21 * j := by rw [hjdef]; omega
  have hle21 : 21 * j ≤ A + 20 := by rw [hjdef]; omega
  have hjge : j₀ ≤ j := by omega
  obtain ⟨p, hp, hlo, hhi⟩ := hj₀ j hjge
  refine ⟨p, hp, by omega, ?_⟩
  -- p ≤ 40j ≤ A + chebyshevTightLaw A: the +100 slack swallows the ≤20 rounding deficit
  -- from `j := ⌈A/21⌉` with a large margin to spare (800/21 ≈ 38.1 < 100), unconditionally.
  have hjR : (21 : ℝ) * (j : ℝ) ≤ (A : ℝ) + 20 := by exact_mod_cast hle21
  have hceil : (19 : ℝ) / 21 * (A : ℝ) ≤ (Nat.ceil ((19 : ℝ) / 21 * A) : ℝ) := Nat.le_ceil _
  have hpR : (p : ℝ) ≤ 40 * (j : ℝ) := by exact_mod_cast hhi
  have hgoalR : (p : ℝ) ≤ (A : ℝ) + ((Nat.ceil ((19 : ℝ) / 21 * A) : ℝ) + 100) := by
    nlinarith [hjR, hceil, hpR]
  have hcast : ((A + chebyshevTightLaw A : ℕ) : ℝ)
      = (A : ℝ) + ((Nat.ceil ((19 : ℝ) / 21 * A) : ℝ) + 100) := by
    unfold chebyshevTightLaw; push_cast; ring
  have hfinal : (p : ℝ) ≤ ((A + chebyshevTightLaw A : ℕ) : ℝ) := by rw [hcast]; exact hgoalR
  exact_mod_cast hfinal

end StructuralWindow.Chebyshev
