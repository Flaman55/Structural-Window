# Structural Window

A Lean 4 / Mathlib formalization of one object read in two ways. Fix a prime base and a window
over it. The **multiplicative readout** asks which positions of the window survive the base
(primes in `(A, A + W]`). The **additive readout** asks which even positions are sums of two
primes of the base (Goldbach). The two readouts give two self-containment edges:

- multiplicative: `2·P` (if `n = q·m` with `m ≥ 2`, then `q ≤ n/2`);
- additive: `B + 3` (an even `n ≤ B + 3` never needs a summand above `B`).

The bases are advanced by the Bertrand cascade, where `anchor (k + 1)` is the largest prime in
`(anchor k, 2·anchor k]`. This gives `2, 3, 5, 7, 13, 23, 43, 83, …` (OEIS A006992).

## Advertised statements (`Challenge.lean`)

`Challenge.lean` imports only Mathlib and defines everything it uses. `Solution.lean` proves the
statements. They depend only on `propext`, `Classical.choice` and `Quot.sound`.

1. `Submission.smallWitness_of_witnessStepBound`. Suppose every even target on the `k`-th
   cascade segment `(2·anchor k, 2·anchor (k+1)]` has a Goldbach representation with one summand
   at most `D·(k+1)^d`. Then every even `n ≥ 4` has one with a summand at most `C·(log n)^d`.
   - The hypothesis itself asserts Goldbach representations. The content is the transfer from a
     step-indexed bound to a size-indexed bound.
   - The transfer uses an unconditional geometric lower bound on the cascade,
     `anchor k ≥ c·(41/40)^k` (`StructuralWindow.Goldbach.anchorGeometricRate_41_40`). This bound
     is proved from Sylvester's Chebyshev-type scheme `ν₂`.
2. `Submission.goldbach_iff_forall_edgeCovered`. Goldbach's conjecture holds if and only if, for
   every `B ≥ 2`, every even `n ∈ [4, B + 3]` is a sum of two primes both at most `B`.
3. `Submission.edgeCovered_next_iff`. For consecutive primes `r < s`, the edge of `s` is covered
   if and only if two things hold: the edge of `r` is covered, and every even target strictly
   between `r + 3` and `s + 3` is a sum of two primes `≤ r`.
4. `Submission.small_gap_layer_covered`. If `s - r ≤ 6`, the newly exposed targets are covered
   unconditionally, because the offsets `3, 5, 7` are prime.

Statements 2–4 reduce Goldbach to the layers opened by prime gaps of at least `8`. At gap `8`
the first composite offset (`9`) appears. `GapEightResidues` formalizes the residue condition
mod `3` that it forces. Neither Goldbach's conjecture nor any witness bound is proved here.

## The development (`StructuralWindow/`)

- `Core.lean`, `Cascade.lean`: the window `(A, A + W]`, its active base `{p : p² ≤ A + W}`,
  voids (positions no base prime divides, hence prime), width laws, the general law, and the
  cascade.
- `Bertrand/`: the window form of Bertrand's postulate. Its import closure does not contain
  Mathlib's Bertrand theorem.
- `Chebyshev/`: a width `⌈19A/21⌉ + 100`, proved.
- `Legendre/`: Legendre's window `(n², (n+1)²]` as the open bottom of the width family.
- `ShortInterval.lean`, `Hoheisel.lean`, `Ingham.lean`, `Huxley.lean`, `BHP/`: the exponent
  family `⌈A^θ⌉`. The cited exponents enter as hypotheses, not as theorems.
- `Goldbach/`: the additive readout. This covers the moving ceiling (`MovingCeiling`,
  `AnchorGeometric` and the `ψ` machinery `StirlingBounds`, `Psi`, `SchemeV`, `PsiLowerBound`,
  `PrimePowerGap`, `PrimeWindow`, `AnchorRatio`) and edge propagation (`Microstep`,
  `ExposedLayerReach`, `SmallGapPropagation`, `EdgePropagation`, `GapEightResidues`, `Cascade*`).
  It also includes finite certificates and obstructions.

The RH end of the exponent family appears in the companion repository
<https://github.com/Flaman55/RHShortIntervals> (`Applications/StructuralWindow.lean`). It shows
that under Mathlib's `RiemannHypothesis`, every exponent `θ > 1/2` is a certificate.

## Paper and scripts

- `LaTex/A Structural Window.tex`: the accompanying paper, on Zenodo as
  [doi:10.5281/zenodo.24683322](https://doi.org/10.5281/zenodo.24683322). It states all four advertised
  theorems (edge propagation in the subsection of that name, the moving ceiling in the subsection
  on the reduction to a single remaining estimate).
- `python/`: the scans behind the measurements reported in the paper, such as witness sizes and
  cascade windows.

## Build

Lean v4.35.0 (`lean-toolchain`), Mathlib `56a0058`. Run `lake exe cache get`, then `lake build` (the
advertised surface, `Challenge` and `Solution`, and what they import). `lake build StructuralWindow`
builds the whole development, and `lake build Examples` the finite certificates checked by kernel
evaluation (slow, several GB of memory).

## License

Apache-2.0 (`LICENSE`). See `NOTICE` for the parts adapted from Mathlib.
