module

public import StructuralWindow.Goldbach.AnchorRatio
public import StructuralWindow.Goldbach.MovingCeiling

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Goldbach.AnchorGeometric — closing `AnchorGeometricRate`

Turns `AnchorRatio.nextAnchor_ge_ratio` (an *eventual*, `P`-indexed bound)
into a genuine `MovingCeiling.AnchorGeometricRate r` (a *global*, `k`-indexed bound over every
cascade step) — the shape the generalized bridge (`smallWitness_of_stepBound_and_geometricRate`)
needs — and composes the two into `smallWitness_of_stepBound`, the final (partial) closure of
`SmallWitness`.

**The gap between "eventually" and "always".** `nextAnchor_ge_ratio` only controls steps once
`anchor k ≥ P₀`; the finitely many steps before that threshold need a separate, elementary
argument. The fix: find `k₀` with `anchor k₀ ≥ P₀` (immediate from `anchor_ge_add_two`), prove
geometric growth by induction for `k ≥ k₀` (`anchor_ge_geom_from`), then set the global constant
`c` to the *minimum* of the (finitely many) ratios `anchor k / r^k` for `k ≤ k₀`
(`Finset.inf'` over `Finset.range (k₀+1)`) — the induction shows this ratio is non-decreasing
past `k₀`, so the finite-range minimum is a valid lower bound everywhere.

**Status.** `WitnessStepBound` remains a separate, *measured* (not proved) estimate — out of
scope for this effort, as recorded in `MovingCeiling.lean`'s own docstring; `smallWitness_of_stepBound`
below still takes it as a hypothesis. Everything downstream of it (`AnchorGeometricRate` itself)
is now unconditional.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- Cascade anchors are monotone (`≤` version of the already-proved `strictMono`). -/
theorem anchor_mono_le {a b : ℕ} (h : a ≤ b) : anchor a ≤ anchor b :=
  (strictMono_nat_of_lt_succ anchor_lt_succ).monotone h

/-- **Geometric growth from a threshold step onward.** If `anchor k₀ ≥ P₀` and `nextAnchor(P) ≥
    r·P` for every `P ≥ P₀`, then `anchor k ≥ anchor k₀ · r^(k - k₀)` for every `k ≥ k₀`. -/
theorem anchor_ge_geom_from {r : ℝ} (hr1 : 1 < r) {P₀ k₀ : ℕ}
    (hP₀ : ∀ P : ℕ, P₀ ≤ P → r * (P : ℝ) ≤ (nextAnchor P : ℝ)) (hk₀ : P₀ ≤ anchor k₀) :
    ∀ k : ℕ, k₀ ≤ k → (anchor k₀ : ℝ) * r ^ (k - k₀) ≤ (anchor k : ℝ) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hmono : P₀ ≤ anchor n := le_trans hk₀ (anchor_mono_le hn)
    have hstep : r * (anchor n : ℝ) ≤ (anchor (n + 1) : ℝ) := by
      have hb := hP₀ (anchor n) hmono
      have heq : anchor (n + 1) = nextAnchor (anchor n) := rfl
      rw [heq]; exact hb
    have hsub : n + 1 - k₀ = (n - k₀) + 1 := by omega
    rw [hsub, pow_succ]
    calc (anchor k₀ : ℝ) * (r ^ (n - k₀) * r)
        = r * ((anchor k₀ : ℝ) * r ^ (n - k₀)) := by ring
      _ ≤ r * (anchor n : ℝ) :=
          mul_le_mul_of_nonneg_left ih (le_of_lt (lt_trans one_pos hr1))
      _ ≤ (anchor (n + 1) : ℝ) := hstep

/-- **From an eventual ratio bound to a global geometric rate.** If `nextAnchor P ≥ r·P` for all
    large `P`, then `anchor k ≥ c·r^k` for every `k`, with `c > 0` the minimum of `anchor k / r^k`
    over the finitely many steps before the threshold. -/
theorem anchorGeometricRate_of_eventually {r : ℝ} (hr1 : 1 < r) {P₀ : ℕ}
    (hP₀ : ∀ P : ℕ, P₀ ≤ P → r * (P : ℝ) ≤ (nextAnchor P : ℝ)) : AnchorGeometricRate r := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, P₀ ≤ anchor k₀ := ⟨P₀, by have := anchor_ge_add_two P₀; omega⟩
  have hgeom := anchor_ge_geom_from hr1 hP₀ hk₀
  set f : ℕ → ℝ := fun k => (anchor k : ℝ) / r ^ k with hfdef
  have hrange_ne : (Finset.range (k₀ + 1)).Nonempty := ⟨0, by simp⟩
  set c := (Finset.range (k₀ + 1)).inf' hrange_ne f with hcdef
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨kstar, hkstar_mem, hkstar_eq⟩ := Finset.exists_mem_eq_inf' hrange_ne f
    rw [hcdef, hkstar_eq, hfdef]
    have hak_pos : (0 : ℝ) < (anchor kstar : ℝ) := by
      have h2 := anchor_ge_two kstar
      exact_mod_cast (by omega : 0 < anchor kstar)
    have hrk_pos : (0 : ℝ) < r ^ kstar := pow_pos (lt_trans one_pos hr1) kstar
    exact div_pos hak_pos hrk_pos
  · intro k
    rcases le_or_gt k k₀ with hle | hgt
    · have hmem : k ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (by omega)
      have hcle : c ≤ f k := Finset.inf'_le f hmem
      have hrk_pos : (0 : ℝ) < r ^ k := pow_pos (lt_trans one_pos hr1) k
      rw [hfdef] at hcle
      exact (le_div_iff₀ hrk_pos).mp hcle
    · have hk₀mem : k₀ ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (by omega)
      have hcle0 : c ≤ f k₀ := Finset.inf'_le f hk₀mem
      have hrk0_pos : (0 : ℝ) < r ^ k₀ := pow_pos (lt_trans one_pos hr1) k₀
      rw [hfdef] at hcle0
      have hc_le_ratio0 : c * r ^ k₀ ≤ (anchor k₀ : ℝ) := (le_div_iff₀ hrk0_pos).mp hcle0
      have hgk := hgeom k (le_of_lt hgt)
      have hexp : r ^ k₀ * r ^ (k - k₀) = r ^ k := by
        rw [← pow_add]; congr 1; omega
      have hstep2 : c * r ^ k₀ * r ^ (k - k₀) ≤ (anchor k₀ : ℝ) * r ^ (k - k₀) :=
        mul_le_mul_of_nonneg_right hc_le_ratio0
          (le_of_lt (pow_pos (lt_trans one_pos hr1) (k - k₀)))
      calc c * r ^ k = c * (r ^ k₀ * r ^ (k - k₀)) := by rw [hexp]
        _ = c * r ^ k₀ * r ^ (k - k₀) := by ring
        _ ≤ (anchor k₀ : ℝ) * r ^ (k - k₀) := hstep2
        _ ≤ (anchor k : ℝ) := hgk

/-- **Unconditional geometric growth of the Bertrand cascade, explicit ratio `41/40`.** -/
theorem anchorGeometricRate_41_40 : AnchorGeometricRate (41 / 40) := by
  obtain ⟨P₀, hP₀⟩ := nextAnchor_ge_41_40
  exact anchorGeometricRate_of_eventually (by norm_num) hP₀

/-- **A genuine `r` with `AnchorGeometricRate r`, `1 < r ≤ 2`, exists unconditionally.** -/
theorem anchorGeometricRate_exists : ∃ r : ℝ, 1 < r ∧ r ≤ 2 ∧ AnchorGeometricRate r :=
  ⟨41 / 40, by norm_num, by norm_num, anchorGeometricRate_41_40⟩

/-- **The (partial) closure of `SmallWitness`.** Combines the now-unconditional
    `AnchorGeometricRate` with the still-measured `WitnessStepBound`. -/
theorem smallWitness_of_stepBound (hstep : WitnessStepBound) : SmallWitness := by
  obtain ⟨r, hr1, hr2, hgeo⟩ := anchorGeometricRate_exists
  exact smallWitness_of_stepBound_and_geometricRate hr1 hr2 hstep hgeo

end StructuralWindow.Goldbach
