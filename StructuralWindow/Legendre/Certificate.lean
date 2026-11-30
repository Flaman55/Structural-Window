module

public import StructuralWindow.Core
public import StructuralWindow.Legendre.Legendre

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Legendre.Certificate — Legendre as a by-product of the mechanism

The generalized forcing condition `StructuralWindow.WindowForcing` (free position `A` and width
`W`) is the mechanism itself; Bertrand (`A=P, W=P`) and Legendre (`A=n², W=2n+1`) are two
evaluations of it. Legendre is at most a by-product, never the aim.

Where the rings are sparse against the width (`g < W`, the Bertrand end) the void is forced. Where
they are dense (`g ≥ W`, the Legendre end) the mechanism localizes an open frontier — and it does
so without ever being aimed at Legendre.
-/

open StructuralWindow

namespace StructuralWindow.Legendre

/-- Bertrand is one evaluation of the mechanism — sparse rings, forced. -/
example : WindowForcing 7 7 := (windowHasVoid_iff_windowForcing 7 7).mp (by decide +kernel)

/-- Legendre is another evaluation — the by-product. For any scale where the mechanism supplies a
    void, a prime lies between the squares (`exists_prime_between_squares`); the general such
    supply is the open frontier, reached here only as a consequence, never as the aim. -/
theorem legendre_of_windowForcing (h : ∀ n, 0 < n → WindowForcing (n ^ 2) (2 * n + 1)) :
    LegendreConjecture := by
  intro n hn
  show windowHasVoid (n ^ 2) (2 * n + 1)
  rw [windowHasVoid_iff_windowForcing]
  exact h n hn

example : WindowForcing (7 ^ 2) (2 * 7 + 1) :=
  (windowHasVoid_iff_windowForcing _ _).mp (by decide +kernel)

end StructuralWindow.Legendre
