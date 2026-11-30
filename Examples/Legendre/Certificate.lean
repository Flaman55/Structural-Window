module

public import StructuralWindow.Legendre.Certificate

/-! Finite certificates for `StructuralWindow.Legendre.Certificate`, checked by kernel evaluation. They are kept out of the
library build because the kernel evaluation is slow and memory-hungry. -/

open StructuralWindow

namespace StructuralWindow.Legendre

/-- Bertrand is one evaluation of the mechanism — sparse rings, forced. -/
example : WindowForcing 7 7 := (windowHasVoid_iff_windowForcing 7 7).mp (by decide +kernel)

example : WindowForcing (7 ^ 2) (2 * 7 + 1) :=
  (windowHasVoid_iff_windowForcing _ _).mp (by decide +kernel)

end StructuralWindow.Legendre
