module

public import StructuralWindow.Legendre.CoveredRun

/-! Finite certificates for `StructuralWindow.Legendre.CoveredRun`, checked by kernel evaluation. They are kept out of the
library build because the kernel evaluation is slow and memory-hungry. -/

open StructuralWindow

namespace StructuralWindow.Legendre

-- The in-window run: small, and growing far slower than the width.
example : coveredRun (13 ^ 2) (2 * 13 + 1) = 9 := by decide +kernel

-- Both ends of the mechanism obey the same inequality `run < width`.
example : coveredRun 97 97 < 97 := by decide +kernel                        -- Bertrand, θ = 1

end StructuralWindow.Legendre
