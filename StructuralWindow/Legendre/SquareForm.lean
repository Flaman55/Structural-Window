module

public import StructuralWindow.Core
public import StructuralWindow.Legendre.Basic
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Legendre.SquareForm — Bertrand's window on the square grid

Legendre's window is defined directly on the square grid: anchor `k²`, top `(k+1)²`
(`legendreWindow_eq` in `Reframing.lean`). Bertrand's window is defined on the linear grid:
anchor `n`, top `2n`. To compare the two on equal footing — and, later, to place every other
width law (BHP, Hoheisel, Ingham, Huxley) on the *same* grid Legendre already uses — this file
re-expresses Bertrand's window at the square anchor `n = k²`, and identifies its real-valued
square top exactly: `2k² = (k·√2)²`.

This is **step one of a staged, Lean-checked derivation, not a claim on its own**: it exists to
verify that the informal derivation ("Bertrand's window at anchor `k²` is `(k², (k√2)²]`,
the multiplicative analogue of Legendre's additive `(k², (k+1)²]`") was done correctly, before any
attempt to generalize it to the rest of the family.

## The pattern

Both windows are instances of the same shape: a width law `W`, anchored at `k²`, has a real-valued
square top `m(k)` satisfying `m(k)² = k² + W(k²)`.

* **Legendre** (`W(A) = 2·⌊√A⌋+1`, giving `W(k²) = 2k+1`): `m(k) = k+1` exactly — no approximation,
  because the width was *defined* as `(k+1)² − k²`. See `legendreWindow_eq`.
* **Bertrand** (`W(A) = A`, giving `W(k²) = k²`): `m(k) = k·√2` exactly — `bertrandTop_sq` below.

Legendre's step `k ↦ k+1` is additive and constant; Bertrand's step `k ↦ k·√2` is multiplicative
and constant. Both are "constant step" special cases of the same general pattern; the rest of the
family (BHP, Hoheisel, Ingham, Huxley) does *not* reduce to a constant step of either kind — see
`StructuralWindow.ShortInterval.sqTop`/`sqTop_sq` for the general (idealized, pre-`Nat.ceil`)
formula, and each family member's own `*SqTop`/`*SqTop_sq` (in `Hoheisel.lean`, `Ingham.lean`,
`Huxley.lean`, `BHP/WidthLaw.lean`) for its instance. `legendreTop_sq` below restates Legendre's
own exact identity in the same shape as `bertrandTop_sq`, for direct side-by-side comparison.
-/

open StructuralWindow

namespace StructuralWindow.Legendre

/-- Bertrand's window, anchored at the square `k²`: `(k², 2k²]`. Purely combinatorial — no reals
    involved yet, just `coupledWindow` unfolded at the square anchor. -/
theorem bertrandWindow_sq (k : ℕ) :
    bertrandWindow (k ^ 2) = Finset.Ioc (k ^ 2) (2 * k ^ 2) := by
  unfold bertrandWindow coupledWindow
  rw [show k ^ 2 + k ^ 2 = 2 * k ^ 2 from by ring]

/-- **The real-valued square-top identity for Bertrand.** `(k·√2)² = 2k²` exactly. This is the
    Lean-checked version of the claim "Bertrand's window at anchor `k²`, written as a
    square, is `(k√2)²`" — the multiplicative analogue of Legendre's additive `(k+1)²`. -/
theorem bertrandTop_sq (k : ℕ) :
    ((k : ℝ) * Real.sqrt 2) ^ 2 = 2 * (k : ℝ) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- **The bridge:** Bertrand's actual (natural-number) window top at anchor `k²`, cast to `ℝ`,
    equals the real-valued square `(k·√2)²`. This is what makes `bertrandWindow_sq` and
    `bertrandTop_sq` the same statement about the same window, not two unrelated facts about `2k²`. -/
theorem bertrandWindow_top_eq_sq (k : ℕ) :
    ((2 * k ^ 2 : ℕ) : ℝ) = ((k : ℝ) * Real.sqrt 2) ^ 2 := by
  rw [bertrandTop_sq]
  push_cast
  ring

/-- **Sanity check: the square-root scaling factor is genuinely `√2`, not `2`.** A guard against
    the easy mistake of writing `n² − (2n)²` or `(n−2n)²` instead of anchoring at `n = k²` first —
    those do not produce a meaningful window at all (`(n−2n)² = n²`, collapsing the width to
    nothing). Recorded here as an explicit non-theorem: `(k·2)² ≠ 2·k²` for `k ≥ 1`, i.e. the
    naive doubled-side-length square is *not* the same object as Bertrand's actual doubled window. -/
example (k : ℕ) (hk : 1 ≤ k) : ((k : ℝ) * 2) ^ 2 ≠ 2 * (k : ℝ) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-- **The real-valued square-top identity for Legendre**, stated in the same shape as
    `bertrandTop_sq` for direct comparison: `(k+1)² = k² + (2k+1)` exactly. Legendre's own literal
    width law, cast to `ℝ`, recovers the classical next-square identity with no rounding or
    approximation at all — unlike the general `StructuralWindow.ShortInterval.sqTop`, which is
    only exact before `Nat.ceil` is applied to the width. -/
theorem legendreTop_sq (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 = (k : ℝ) ^ 2 + (2 * (k : ℝ) + 1) := by
  ring

/-- **Legendre and Bertrand, side by side, on the identical square grid.** Legendre's step
    `k ↦ k+1` is additive and constant (`legendreTop_sq`); Bertrand's step `k ↦ k·√2` is
    multiplicative and constant (`bertrandTop_sq`). Both are exact — no `Nat.ceil` gap — because
    both width laws were *defined* to land exactly on a square: `(k+1)² − k² = 2k+1` for Legendre,
    and `2k² = (k·√2)²` for Bertrand, by definition of `√2`. This is what makes them the two
    "clean" endpoints of `ShortInterval.sqTop`'s general family; every exponent strictly between
    them (Hoheisel, Ingham, Huxley, BHP — see their own `*SqTop_sq` lemmas) has a well-defined
    square top too, but not a constant additive or multiplicative step. -/
theorem legendre_bertrand_square_grid_comparison (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 = (k : ℝ) ^ 2 + (2 * (k : ℝ) + 1) ∧
      ((k : ℝ) * Real.sqrt 2) ^ 2 = 2 * (k : ℝ) ^ 2 :=
  ⟨legendreTop_sq k, bertrandTop_sq k⟩

end StructuralWindow.Legendre
