module

public import StructuralWindow.Legendre.SmallAnchors

/-! Finite certificates for `StructuralWindow.Legendre.SmallAnchors`, checked by kernel evaluation. They are kept out of the
library build because the kernel evaluation is slow and memory-hungry. -/

open StructuralWindow

namespace StructuralWindow.Legendre

/-- End-to-end via the structural route (not a direct decision): the window `(30, 36]` has active
    base `{2,3,5}`, so `force_30` supplies a void. -/
example : windowHasVoid 30 6 := windowHasVoid_anchor5 (by decide +kernel)

end StructuralWindow.Legendre
