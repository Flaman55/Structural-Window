module

public import StructuralWindow.Chebyshev.WidthLaw

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Chebyshev — an elementary, uncited narrowing of Bertrand's window

Fifth instance of the multiplicative readout, alongside `StructuralWindow.Bertrand`,
`StructuralWindow.Legendre`, and `StructuralWindow.BHP`: the width law
`chebyshevTightLaw A = ⌈(19/21)·A⌉ + 100`, giving a window `(A, A + chebyshevTightLaw A]` of
width `≈ 0.905·A` — strictly narrower than Bertrand's own `A`, for `A` large enough.

**What distinguishes this instance from `StructuralWindow.BHP`.** BHP sits at exponent `0.52`, but
its certificate is *cited*, not proved: Baker–Harman–Pintz/Li's result rests on zero-density
estimates for `ζ(s)`, analytic machinery with no known elementary derivation. This instance proves
no smaller exponent at all — as far as the literature record goes, *no* purely elementary method
is known to beat exponent `1` (every improvement from Hoheisel (1930) onward goes through
zero-density estimates) — but it proves a genuinely smaller *constant* at exponent `1`, from
nothing beyond the explicit Chebyshev-type bound already built for
`StructuralWindow.Goldbach.MovingCeiling` (`θ(N) ≥ A_ν2·N − error`, `PsiLowerBound`) and the crude
`θ(N) ≤ N·log 4` Bertrand itself uses. `exists_prime_chebyshevTight` is a full, uncited proof:
`Goldbach.PrimeWindow.exists_prime_window`'s prime in `(21j, 40j]`, generalized from anchors that
are exact multiples of `21` to every sufficiently large anchor `A` via `j := ⌈A/21⌉` — the same
rounding technique `Goldbach.AnchorRatio.nextAnchor_ge_ratio` already used for a different purpose
(bounding the cascade's own growth rate, not narrowing a window), here absorbing the `O(1)`
rounding deficit into a fixed additive slack (`+100`) instead of a weaker ratio.

**Where this sits in the family.** `StructuralWindow.Core.GeneralLaw` covers width exponents
`[0.5, 1]` at every anchor. Exponent `1` (Bertrand) was already closed unconditionally before this
file; what this file adds is not new territory on the exponent scale, but a second, independent,
fully elementary proof that the exponent-`1` end can be tightened at all without leaving elementary
methods — filling in *underneath* Bertrand's own width, not reaching toward BHP or Legendre. The
gap `[0.5, 0.52)` (between Legendre's conjecture and the best currently known short-interval
result) remains exactly as open as `StructuralWindow.BHP.lean` already reports.
-/
