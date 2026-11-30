module

public import StructuralWindow.Core
public import StructuralWindow.Cascade
public import StructuralWindow.Bertrand
public import StructuralWindow.Legendre
public import StructuralWindow.Goldbach
public import StructuralWindow.BHP
public import StructuralWindow.Chebyshev
public import StructuralWindow.ShortInterval
public import StructuralWindow.Hoheisel
public import StructuralWindow.Ingham
public import StructuralWindow.Huxley

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow — the unified structural sieve theory

**One class, several methods.** `StructuralWindow.Core` is the sieve itself: a base, a window
`(A, A+W]`, and the one engine theorem `prime_of_isVoid` — a survivor of the base inside the
window is a new prime. `StructuralWindow.Cascade` is the one forward-running generator built on
it (`anchor`/`top`, unconditional from Bertrand's postulate alone). Every instance below runs
this *same* sieve and reads a different projection of it; none of them is a separate sieve.

* **Multiplicative readout** (`windowHasVoid`, `WidthLaw`, `GapCertificate`, `GeneralLaw`, all in
  `Core`): which positions in the window *survive* elimination, at a width law `L : ℕ → ℕ`
  specific to each method.
  - `StructuralWindow.Bertrand` — `L A = A`. Closed unconditionally on the central binomial
    coefficient; its main theorem's import closure contains no appeal to Mathlib's own Bertrand
    theorem. See the companion paper, *A Structural Sieve for Bertrand's Postulate*.
  - `StructuralWindow.Legendre` — `L A = 2⌊√A⌋+1`. Open (`LegendreConjecture`); also currently supplies
    a *second*, independent closure of the Bertrand method's slot, `gapCertificate_bertrandLaw`,
    by directly citing Mathlib's Bertrand theorem — deliberately kept alongside
    `StructuralWindow.Bertrand`'s from-scratch closure, not merged into it (two independent slots for
    the same certificate, so that trusting the result never requires trusting the novel method).
  - `StructuralWindow.BHP` — `L A = ⌈A^0.52⌉` (Li 2024, improving the classical Baker–Harman–Pintz
    0.525). `bhpLaw_le_self` (a genuine member of the family) is proved elementarily; the
    certificate itself is cited from the literature, not reproved — a deep analytic result with
    no structural derivation, named exactly as `StructuralWindow.Goldbach.SmallWitness` names its own
    open estimate. `Anchor.lean` supplies its own concrete window family — a forward-running
    sequence advancing by `bhpLaw` itself, unconditional in its existence and growth, exactly as
    Bertrand's `(A, 2A]` and Legendre's `(n², (n+1)²]` are each a chosen family, not a theorem.
  - `StructuralWindow.Chebyshev` — `L A = ⌈(19/21)·A⌉ + 100`, width `≈0.905·A`. Unlike BHP, this
    certificate is proved outright, not cited: no smaller exponent than Bertrand's (no purely
    elementary method is known to reach one), but a genuinely smaller *constant* at the same
    exponent, from the same explicit Chebyshev-type `θ(N)` bound already built for Goldbach's
    `MovingCeiling`, generalized from `StructuralWindow.Goldbach.PrimeWindow.exists_prime_window`'s
    `j`-indexed anchors to every sufficiently large `A`.
  - `StructuralWindow.ShortInterval` — the genericized exponent-`θ` family `BHP` sits in:
    `Hoheisel` (1930, `θ=32999/33000`), `Ingham` (1937, `θ=5/8`), `Huxley` (1972, `θ=7/12`), each
    a cited certificate, each independently pushed through `Core.windowHasVoid_mono` to close
    `GeneralLaw` on its own sub-range `[law θ A, A]` — the same slot test `BHP.GeneralLaw` ran
    once, now run four times independently across the entire historical record.

* **Additive readout** (`buildableFromBase`, `CascadeOldBaseSufficiency`, both anchored in
  `Core`/`Cascade`): which even positions are a *sum* of two elements of the same base — not a
  different sieve, a different query against it.
  - `StructuralWindow.Goldbach` — two routes from the same base. (i) The moving ceiling:
    a witness bound polynomial in the cascade step (`WitnessStepBound`, a named hypothesis that
    itself contains Goldbach) gives a witness bound polylogarithmic in `n`
    (`smallWitness_of_stepBound`), using the unconditional geometric growth of the cascade with
    ratio `41/40` (`anchorGeometricRate_41_40`). (ii) Edge propagation: Goldbach is coverage of
    every edge `[4, B + 3]` (`goldbach_iff_forall_primeEdgeCovered`), the edge propagates across
    consecutive primes exactly when the new interior layer is covered by the old base
    (`primeEdgeCovered_next_iff`), and gaps `≤ 6` propagate unconditionally
    (`small_gap_exposed_layer_covered`).

**Assembly status.** `Core` and `Cascade` are the shared mechanism, extracted verbatim from
already-proven content (`StructuralWindow.Legendre`'s engine, `StructuralWindow.Goldbach`'s cascade) — no new
proof obligations. `StructuralWindow.Legendre` and `StructuralWindow.Goldbach` are now repointed onto `Core`/
`Cascade`: each kept only its method-specific content (window instances, covering/counting/run/
Jacobsthal apparatus and the two corollary extractions for Legendre; the reduction chain and
`AnchorGrowth` for Goldbach) and dropped its own copy of the shared window/void/cascade engine.
`StructuralWindow.Bertrand` is **deliberately left independent** — see the "Relationship to
`StructuralWindow.Core`" section of its own root file: its duplication of the window mechanism
is the point, not debt, since it exists precisely to be checkable without trusting `Core`.
`StructuralWindow.BHP` is now added as the fourth instance, built directly on `Core` from the start
(nothing to repoint). All four method files are wired in; the additive branch's "ready interface
for further branching" remains the next open design question.
-/
