module

public import StructuralWindow.Core
public import StructuralWindow.Cascade
public import StructuralWindow.Goldbach.Structural

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Goldbach — Constructive (readout of the shared cascade)

The cascade itself — `nextAnchor`, `anchor`, `top`, its growth lemmas, and the additive readout
`CascadeOldBaseSufficiency` — now lives in `StructuralWindow.Cascade` (the one forward-running
generator every method reads from; `buildableFromBase` lives in `StructuralWindow.Core`). This
file supplies only what is Goldbach-specific: the decidable finite witness form used for
`decide +kernel`, and the two trivial bridges from the class-level statements to `hasGoldbachRep`
(`Basic.lean`'s additive-void vocabulary).

Verified computationally (Python, `structural_goldbach_cascade.py`, up to N = 3 000 000, cascade
starting at `Pmax = 2`): every new even number in a cascade segment is buildable from the OLD
base alone (primes `≤` the previous anchor), without exception past the starting point `n = 4`.
-/

open StructuralWindow

namespace StructuralWindow.Goldbach

open Finset

/-- Decidable finite form of `buildableFromBase` (for `decide` / `decide +kernel`). -/
abbrev buildableFromBaseDec (B n : ℕ) : Prop :=
  ∃ p ∈ range (B + 1), ∃ q ∈ range (n + 1), p.Prime ∧ q.Prime ∧ p + q = n

/-- A witness of old-base constructibility is in particular a witness of an ordinary Goldbach
    representation. -/
theorem hasGoldbachRep_of_buildableFromBase {B n : ℕ} (h : buildableFromBase B n) :
    hasGoldbachRep n :=
  hasRep_of_buildableFromBase h

/-- **Bridge:** `CascadeOldBaseSufficiency` at step `k` covers the segment `(top k, top (k+1)]`
    with ordinary Goldbach representations (a witness from the old base is a witness at all). -/
theorem hasGoldbachRep_of_cascadeOldBaseSufficiency (h : CascadeOldBaseSufficiency)
    {k n : ℕ} (hlo : top k < n) (hhi : n ≤ top (k + 1)) (he : Even n) :
    hasGoldbachRep n :=
  hasRep_of_cascadeOldBaseSufficiency h hlo hhi he

/-! ## Live verification of concrete cascade steps (matching the Python output)

`anchor 0 = 2, top 0 = 4` · `anchor 1 = 3, top 1 = 6` · `anchor 2 = 5, top 2 = 10` ·
`anchor 3 = 7, top 3 = 14` · `anchor 4 = 13, top 4 = 26` — matching the anchors 2, 3, 5, 7, 13,
23, 43, 83, … produced by `structural_goldbach_cascade.py`. -/

example : anchor 0 = 2 := by decide +kernel
example : anchor 1 = 3 := by decide +kernel
example : anchor 2 = 5 := by decide +kernel
example : anchor 3 = 7 := by decide +kernel
example : anchor 4 = 13 := by decide +kernel

/-- Segment `(4, 6]`: `6` is buildable from the old base `≤ 4` (i.e. from `{2, 3}`; `6 = 3 + 3`). -/
example : buildableFromBaseDec (top 0) 6 := by decide +kernel

/-- Segment `(6, 10]`: `8, 10` are buildable from the old base `≤ 6` (`{2, 3, 5}`). -/
example : ∀ n ∈ ({8, 10} : Finset ℕ), buildableFromBaseDec (top 1) n := by decide +kernel

/-- Segment `(10, 14]`: `12, 14` are buildable from the old base `≤ 10` (`{2, 3, 5, 7}`). -/
example : ∀ n ∈ ({12, 14} : Finset ℕ), buildableFromBaseDec (top 2) n := by decide +kernel

/-- Segment `(14, 26]`: every new even number is buildable from the old base `≤ 14`. -/
example : ∀ n ∈ (Finset.Ico 16 27).filter (· % 2 = 0),
    buildableFromBaseDec (top 3) n := by decide +kernel

end StructuralWindow.Goldbach
