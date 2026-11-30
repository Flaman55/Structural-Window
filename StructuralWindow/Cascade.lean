module

public import StructuralWindow.Core
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Cascade — the forward-running generator

**The independent run.** A single, anchor-generating sequence — `anchor 0 = 2`,
`anchor (k+1) = nextAnchor (anchor k)`, `top k = 2 · anchor k` — that goes forward
unconditionally (proved from Bertrand's postulate alone, nothing borrowed from any method
file). It is the "database" every instance iterates: Bertrand/Legendre/BHP read off, at each
step, whether the window at that anchor holds a void of the width their own law demands;
Goldbach reads off, at each step, whether the new segment of even numbers is buildable from
the base already certified by the previous step. Every reader gets its own projection of the
same forward run; none of them alters it.

Ported, unchanged in content, from `StructuralWindow.Goldbach.Constructive`.
-/

namespace StructuralWindow

/-- Next anchor of the cascade: the largest prime in the window `(Pmax, 2·Pmax]`, or `2·Pmax`
    when that window is empty (never the case, by Bertrand's postulate — `nextAnchor_gt`). -/
def nextAnchor (Pmax : ℕ) : ℕ :=
  ((Finset.Ico (Pmax + 1) (2 * Pmax + 1)).filter Nat.Prime).max.getD (2 * Pmax)

/-- The cascade of anchors: `anchor 0 = 2`, `anchor (k+1) = nextAnchor (anchor k)`. -/
def anchor : ℕ → ℕ
  | 0 => 2
  | (k + 1) => nextAnchor (anchor k)

/-- The top of step `k`'s window: `top k = 2 · anchor k`. -/
def top (k : ℕ) : ℕ := 2 * anchor k

/-- `nextAnchor Pmax` lies in the window `(Pmax, 2·Pmax]` — in particular exceeds `Pmax`.
    Witnessed by Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`). -/
theorem nextAnchor_gt {Pmax : ℕ} (h : 1 ≤ Pmax) : Pmax < nextAnchor Pmax := by
  obtain ⟨q, hqp, hqlt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul Pmax (by omega)
  set s := (Finset.Ico (Pmax + 1) (2 * Pmax + 1)).filter Nat.Prime with hs
  have hmem : q ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hqp⟩
  have hne : s.Nonempty := ⟨q, hmem⟩
  have hqle' : q ≤ s.max' hne := Finset.le_max' s q hmem
  have heq : nextAnchor Pmax = s.max' hne := by
    show s.max.getD (2 * Pmax) = s.max' hne
    rw [← Finset.coe_max' hne]
    rfl
  rw [heq]
  omega

/-- `nextAnchor Pmax` is itself prime -- it is the `max'` of a set filtered by
    `Nat.Prime`, so membership in that set (via `Finset.max'_mem`) hands back primality
    directly. Needed to know that each new cascade step contributes a genuinely NEW
    prime to the base, not just a larger anchor value. -/
theorem nextAnchor_prime {Pmax : ℕ} (h : 1 ≤ Pmax) : Nat.Prime (nextAnchor Pmax) := by
  obtain ⟨q, hqp, hqlt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul Pmax (by omega)
  set s := (Finset.Ico (Pmax + 1) (2 * Pmax + 1)).filter Nat.Prime with hs
  have hmem : q ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hqp⟩
  have hne : s.Nonempty := ⟨q, hmem⟩
  have heq : nextAnchor Pmax = s.max' hne := by
    show s.max.getD (2 * Pmax) = s.max' hne
    rw [← Finset.coe_max' hne]
    rfl
  rw [heq]
  have hmaxmem : s.max' hne ∈ s := Finset.max'_mem s hne
  exact (Finset.mem_filter.mp hmaxmem).2

/-- All anchors are `≥ 2` (the starting base). -/
theorem anchor_ge_two (k : ℕ) : 2 ≤ anchor k := by
  induction k with
  | zero => simp [anchor]
  | succ n ih =>
    have h1 : 1 ≤ anchor n := by omega
    have hgt := nextAnchor_gt (Pmax := anchor n) h1
    have heq : anchor (n + 1) = nextAnchor (anchor n) := rfl
    omega

/-- Anchors are strictly increasing step by step. -/
theorem anchor_lt_succ (k : ℕ) : anchor k < anchor (k + 1) := by
  have h1 : 1 ≤ anchor k := by have := anchor_ge_two k; omega
  have hgt := nextAnchor_gt (Pmax := anchor k) h1
  have heq : anchor (k + 1) = nextAnchor (anchor k) := rfl
  omega

/-- A slow but free lower bound: `anchor k ≥ k + 2`. Strict growth alone gives unboundedness. -/
theorem anchor_ge_add_two (k : ℕ) : k + 2 ≤ anchor k := by
  induction k with
  | zero => simp [anchor]
  | succ n ih => have := anchor_lt_succ n; omega

theorem top_lt_succ (k : ℕ) : top k < top (k + 1) := by
  unfold top; have := anchor_lt_succ k; omega

theorem top_ge (k : ℕ) : 2 * k + 4 ≤ top k := by
  unfold top; have := anchor_ge_add_two k; omega

theorem top_zero : top 0 = 4 := by unfold top; simp [anchor]

/-- **Existence of the cascade step containing `n`.** For every `n > 4` there is `k` with
    `top k < n ≤ top (k+1)` — a pure consequence of monotonicity and unboundedness of `top`,
    needing no growth-rate estimate. -/
theorem exists_step_containing {n : ℕ} (hn : 4 < n) :
    ∃ k, top k < n ∧ n ≤ top (k + 1) := by
  have hunbounded : ∃ k, n ≤ top (k + 1) := by
    refine ⟨n, ?_⟩; have := top_ge (n + 1); omega
  classical
  let k0 := Nat.find hunbounded
  have hk0 : n ≤ top (k0 + 1) := Nat.find_spec hunbounded
  refine ⟨k0, ?_, hk0⟩
  rcases Nat.eq_zero_or_pos k0 with hz | hpos
  · have : top k0 = 4 := by rw [hz]; exact top_zero
    omega
  · have hnotmin : ¬ n ≤ top (k0 - 1 + 1) := Nat.find_min hunbounded (by omega)
    have heq : k0 - 1 + 1 = k0 := by omega
    rw [heq] at hnotmin
    omega

/-! ## Additive readout of the cascade: old-base sufficiency -/

/-- **Cascade old-base sufficiency.** For every step `k`, every even `n` in the new segment
    `(top k, top (k+1)]` is buildable from the base already certified at the *previous* step
    (`≤ top k`) — the additive readout of the same forward run, needing no new prime from the
    current window. -/
def CascadeOldBaseSufficiency : Prop :=
  ∀ k n : ℕ, top k < n → n ≤ top (k + 1) → Even n → buildableFromBase (top k) n

theorem hasRep_of_cascadeOldBaseSufficiency (h : CascadeOldBaseSufficiency)
    {k n : ℕ} (hlo : top k < n) (hhi : n ≤ top (k + 1)) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n :=
  hasRep_of_buildableFromBase (h k n hlo hhi he)

end StructuralWindow
