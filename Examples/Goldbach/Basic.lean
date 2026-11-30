module

public import StructuralWindow.Goldbach.Basic

/-! Finite certificates for `StructuralWindow.Goldbach.Basic`, checked by kernel evaluation. They are kept out of the
library build because the kernel evaluation is slow and memory-hungry. -/

open Finset

namespace StructuralWindow.Goldbach

/-- Finite verification of additive self-containment (extend `N` with `decide +kernel`). -/
example : noVoidUpTo 200 := by decide +kernel

end StructuralWindow.Goldbach
