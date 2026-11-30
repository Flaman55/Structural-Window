module

public import StructuralWindow.Legendre.Covering

/-! Finite certificates for `StructuralWindow.Legendre.Covering`, checked by kernel evaluation. They are kept out of the
library build because the kernel evaluation is slow and memory-hungry. -/

open StructuralWindow

namespace StructuralWindow.Legendre

/-- Both sides are decidable, so concrete windows are settled by evaluation. -/
example : windowHasVoid 30 7 := by decide +kernel      -- (30,37], base {2,3,5}; voids 31, 37

example : windowHasVoid 97 97 := by decide +kernel      -- Bertrand window (97,194]

example : ¬ windowCovered 30 7 := by decide +kernel     -- the complement, same window

end StructuralWindow.Legendre
