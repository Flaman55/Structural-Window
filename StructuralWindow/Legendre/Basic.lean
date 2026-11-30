module

public import StructuralWindow.Core

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Legendre.Basic — anchor-agnostic core

The window/void mechanism (`coupledWindow`, `activeBase`, `isVoid`, `windowHasVoid`,
`prime_of_isVoid`, ...) now lives in `StructuralWindow.Core` — the shared class every method
runs. This file keeps only the two concrete window instances specific to this method.
-/

open StructuralWindow

namespace StructuralWindow.Legendre

/-- Bertrand's window: anchor `n`, width `n` (so the top is `2n`). -/
def bertrandWindow (n : ℕ) : Finset ℕ := coupledWindow n n

/-- Legendre's window: anchor `n²`, width `2n+1` (so the top is `(n+1)²`). -/
def legendreWindow (n : ℕ) : Finset ℕ := coupledWindow (n ^ 2) (2 * n + 1)

end StructuralWindow.Legendre
