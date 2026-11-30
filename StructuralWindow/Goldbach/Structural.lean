module

public import StructuralWindow.Goldbach.Bridge

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Goldbach — Structural (deterministic window)

The proper statement of the structural sieve, in analogy with the multiplicative
development:

* Anchor `Pmax`. The deterministic window `(Pmax, 2·Pmax]` supplies new primes.
* The coverage of sums lives on the interval of evens `[2·Pmin, 2·Pmax] = [4, 2·Pmax]`
  (since `Pmin = 2`).
* `windowCovered Pmax`: every even number in `[4, 2·Pmax]` is a sum of two primes.

`Goldbach` is exactly "every anchor window is covered" — a cascade to infinity
`Pmax → 2·Pmax → 4·Pmax → …`.
-/

namespace StructuralWindow.Goldbach

open Finset

/-- The deterministic window of anchor `Pmax`: every even `n ∈ [2·Pmin, 2·Pmax] = [4, 2·Pmax]`
    is a sum of two primes (`Pmin = 2`, so `2·Pmin = 4`). -/
def windowCovered (Pmax : ℕ) : Prop :=
  ∀ n, 4 ≤ n → n ≤ 2 * Pmax → Even n → hasGoldbachRep n

/-- Decidable finite form: no additive void in the window `[4, 2·Pmax]`. -/
abbrev windowCoveredDec (Pmax : ℕ) : Prop :=
  ∀ n < 2 * Pmax + 1, ¬ (4 ≤ n ∧ n % 2 = 0 ∧ repCount n = 0)

/-- A live verification of one concrete window (extend `Pmax` via `decide +kernel`). -/
example : windowCoveredDec 100 := by decide +kernel

/-- **The theory, recorded:** Goldbach ⟺ every deterministic anchor window is covered.
    The cascade `Pmax → 2·Pmax → …` sweeps through all evens; conversely every even `n`
    lies in the window of the anchor `Pmax = n`. -/
theorem goldbach_iff_all_windows : Goldbach ↔ ∀ Pmax, windowCovered Pmax := by
  constructor
  · intro h Pmax n hn _ he
    exact h n hn he
  · intro h n hn he
    exact h n n hn (by omega) he

end StructuralWindow.Goldbach
