module

public import StructuralWindow.Bertrand.Rings

/-! Finite certificates for `StructuralWindow.Bertrand.Rings`, checked by kernel evaluation. They are kept out of the
library build because the kernel evaluation is slow and memory-hungry. -/



namespace StructuralWindow.Bertrand

/-- Consistency with the kernel: at `Pmin = 2` the family atom coincides with the Bertrand atom
    (`gtruncPrimorial 2 Pk = truncPrimorial Pk` by definition, via `2 * Pk = Pk * 2`; here in
    theorem form for a concrete case). -/
example : gwindowHasVoid 2 17 :=
  gwindowHasVoid_of_trunc_gap (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) jacobsthal_thirty

end StructuralWindow.Bertrand
