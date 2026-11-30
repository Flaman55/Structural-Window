module

public import StructuralWindow.Goldbach.Structural

/-! Finite certificates for `StructuralWindow.Goldbach.Structural`, checked by kernel evaluation. They are kept out of the
library build because the kernel evaluation is slow and memory-hungry. -/

open Finset

namespace StructuralWindow.Goldbach

/-- A live verification of one concrete window (extend `Pmax` via `decide +kernel`). -/
example : windowCoveredDec 100 := by decide +kernel

end StructuralWindow.Goldbach
