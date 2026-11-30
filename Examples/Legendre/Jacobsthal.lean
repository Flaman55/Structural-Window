module

public import StructuralWindow.Legendre.Jacobsthal

/-! Finite certificates for `StructuralWindow.Legendre.Jacobsthal`, checked by kernel evaluation. They are kept out of the
library build because the kernel evaluation is slow and memory-hungry. -/



namespace StructuralWindow.Legendre

-- Small active-ring sets (the anchor experiment); values match `structural_bertrand`.
example : jacobsthal 6 = 4 := by decide +kernel       -- anchor 3: rings {2,3}

example : jacobsthal 30 = 6 := by decide +kernel       -- anchor 5: rings {2,3,5}

example : jacobsthal 210 = 10 := by decide +kernel      -- anchor 7: rings {2,3,5,7}

example : jacobsthal 2310 = 14 := by decide +kernel     -- anchor 11: rings {2,3,5,7,11}

example : activePrimorial 7 = 210 := by decide +kernel

end StructuralWindow.Legendre
