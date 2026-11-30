module

public import StructuralWindow.Legendre.Legendre

/-! Finite certificates for `StructuralWindow.Legendre.Legendre`, checked by kernel evaluation. They are kept out of the
library build because the kernel evaluation is slow and memory-hungry. -/

open StructuralWindow

namespace StructuralWindow.Legendre

-- Concrete Legendre windows carry a void, including the crossover and beyond.
example : LegendreVoid 7 := by decide +kernel          -- (49, 64]

-- Bertrand windows likewise (the near-edge end of the same object).
example : windowHasVoid 7 7 := by decide +kernel         -- (7, 14]

example : windowHasVoid 97 97 := by decide +kernel       -- (97, 194]

end StructuralWindow.Legendre
