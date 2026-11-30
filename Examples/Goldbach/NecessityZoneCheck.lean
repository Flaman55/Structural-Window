module

public import StructuralWindow.Goldbach.NecessityZoneCheck

/-! Finite certificates for `StructuralWindow.Goldbach.NecessityZoneCheck`, checked by kernel evaluation. They are kept out of the
library build because the kernel evaluation is slow and memory-hungry. -/

open StructuralWindow

namespace StructuralWindow.Goldbach

example : NecessityZoneCovered (primeBase 3) 2 3 := by decide +kernel

example : NecessityZoneCovered (primeBase 5) 2 5 := by decide +kernel

example : NecessityZoneCovered (primeBase 7) 2 7 := by decide +kernel

example : NecessityZoneCovered (primeBase 13) 2 13 := by decide +kernel

example : NecessityZoneCovered (primeBase 23) 2 23 := by decide +kernel

example : NecessityZoneCovered (primeBase 43) 2 43 := by decide +kernel

example : NecessityZoneCovered (primeBase 83) 2 83 := by decide +kernel

example : NecessityZoneCovered (primeBase 163) 2 163 := by decide +kernel

example : NecessityZoneCovered (primeBase 317) 2 317 := by decide +kernel

example : ¬ NecessityZoneCovered (primeBase 23) 2 43 := by decide +kernel

end StructuralWindow.Goldbach
