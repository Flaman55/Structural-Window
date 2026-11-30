module

public import StructuralWindow.Cascade
public import StructuralWindow.Goldbach.PrimeWindow

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Goldbach.AnchorRatio — `nextAnchor(P) ≥ r·P` eventually

Converts `PrimeWindow.exists_prime_window`'s
`j`-indexed statement (a prime in `(21j, 40j]` for `j` large) into a `P`-indexed statement about
the cascade's own `nextAnchor`, whose window is `(P, 2P]` — not `(21j, 40j]` — so `P` and `j` need
matching via `j := P / 20` (`Nat` floor division), which loses an `O(1)` deficit against the exact
ratio `21/20`. The fix is the same one used elsewhere in this development (`PsiLowerBound.psi_ge_linear`'s
extension from multiples of `6`): absorb the deficit into a *slightly smaller* fixed ratio,
`r = 41/40` (`1.025`, comfortably inside the `21/20 = 1.05` window `PrimeWindow` proved), valid
once `P` is large enough that the additive deficit is negligible relative to `P`.

**Main result**: `nextAnchor_ge_ratio : ∃ r, 1 < r ∧ ∃ P₀, ∀ P ≥ P₀, r·P ≤ nextAnchor P`.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- **A prime inside `nextAnchor`'s window bounds `nextAnchor` from below.** Same proof shape as
    `Cascade.nextAnchor_gt` and `AnchorGrowth.anchor_prime`: `nextAnchor Pmax` is literally the
    maximum of the filtered prime-window Finset, so any member is `≤` it. -/
theorem le_nextAnchor_of_prime_in_window {Pmax p : ℕ} (h1 : 1 ≤ Pmax) (hp : p.Prime)
    (hlo : Pmax < p) (hhi : p ≤ 2 * Pmax) : p ≤ nextAnchor Pmax := by
  set s := (Finset.Ico (Pmax + 1) (2 * Pmax + 1)).filter Nat.Prime with hs
  have hmem : p ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hp⟩
  have hne : s.Nonempty := ⟨p, hmem⟩
  have heq : nextAnchor Pmax = s.max' hne := by
    show s.max.getD (2 * Pmax) = s.max' hne
    rw [← Finset.coe_max' hne]; rfl
  rw [heq]
  exact Finset.le_max' s p hmem

/-- **`nextAnchor(P) ≥ (41/40)·P`, for `P` large enough.** Converts `exists_prime_window` via
    `j := P / 20`: the floor loses at most `20` against `P/20`, an `O(1)` deficit swallowed by
    using `41/40` instead of the sharper `21/20` once `P ≥ 840`. -/
theorem nextAnchor_ge_41_40 :
    ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P → (41 / 40 : ℝ) * (P : ℝ) ≤ (nextAnchor P : ℝ) := by
  obtain ⟨j₀, hj₀⟩ := exists_prime_window
  refine ⟨max 840 (20 * j₀ + 20), fun P hP => ?_⟩
  have hP840 : 840 ≤ P := le_trans (le_max_left _ _) hP
  have hP20j0 : 20 * j₀ + 20 ≤ P := le_trans (le_max_right _ _) hP
  set j := P / 20 with hjdef
  have hj_ge : j₀ ≤ j := by rw [hjdef]; omega
  have hjP_lo : 20 * j ≤ P := by rw [hjdef]; omega
  have hjP_hi : P < 20 * j + 20 := by rw [hjdef]; omega
  obtain ⟨p, hp, hlo, hhi⟩ := hj₀ j hj_ge
  have hP1 : 1 ≤ P := by omega
  have hplo : P < p := by
    have hPlt21j : P < 21 * j := by omega
    omega
  have hphi : p ≤ 2 * P := by omega
  have hple : p ≤ nextAnchor P := le_nextAnchor_of_prime_in_window hP1 hp hplo hphi
  have hjR_hi : (P : ℝ) < 20 * (j : ℝ) + 20 := by exact_mod_cast hjP_hi
  have hPR840 : (840 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP840
  have h21j : (41 : ℝ) / 40 * (P : ℝ) ≤ 21 * (j : ℝ) := by nlinarith [hjR_hi, hPR840]
  have hpR : (21 : ℝ) * (j : ℝ) < (p : ℝ) := by exact_mod_cast hlo
  have hpleR : (p : ℝ) ≤ (nextAnchor P : ℝ) := by exact_mod_cast hple
  linarith [h21j, hpR, hpleR]

/-- The same bound with the ratio left existential, `1 < r ≤ 2`. -/
theorem nextAnchor_ge_ratio :
    ∃ r : ℝ, 1 < r ∧ r ≤ 2 ∧ ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P → r * (P : ℝ) ≤ (nextAnchor P : ℝ) :=
  ⟨41 / 40, by norm_num, by norm_num, nextAnchor_ge_41_40⟩

end StructuralWindow.Goldbach
