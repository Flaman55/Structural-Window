module

public import StructuralWindow.Goldbach.Constructive

/-! Finite certificates for `StructuralWindow.Goldbach.Constructive`, checked by kernel evaluation. They are kept out of the
library build because the kernel evaluation is slow and memory-hungry. -/

open StructuralWindow
open Finset

namespace StructuralWindow.Goldbach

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
