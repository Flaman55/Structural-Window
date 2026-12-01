module

public import StructuralWindow.Core
public import StructuralWindow.Cascade
public import StructuralWindow.Goldbach.Basic
public import StructuralWindow.Goldbach.Bridge
public import StructuralWindow.Goldbach.Structural
public import StructuralWindow.Goldbach.Constructive
public import StructuralWindow.Goldbach.SmallWitness
public import StructuralWindow.Goldbach.MovingCeiling
public import StructuralWindow.Goldbach.AnchorGrowth
public import StructuralWindow.Goldbach.StirlingBounds
public import StructuralWindow.Goldbach.Psi
public import StructuralWindow.Goldbach.SchemeV
public import StructuralWindow.Goldbach.PsiLowerBound
public import StructuralWindow.Goldbach.PrimePowerGap
public import StructuralWindow.Goldbach.PrimeWindow
public import StructuralWindow.Goldbach.AnchorRatio
public import StructuralWindow.Goldbach.AnchorGeometric
public import StructuralWindow.Goldbach.SelfContainment
public import StructuralWindow.Goldbach.WitnessModular
public import StructuralWindow.Goldbach.MonotoneReach
public import StructuralWindow.Goldbach.PairGrowth
public import StructuralWindow.Goldbach.NecessityZoneCheck
public import StructuralWindow.Goldbach.PrimeCountingBound
public import StructuralWindow.Goldbach.DiagonalSplit
public import StructuralWindow.Goldbach.WitnessStepCertificates
public import StructuralWindow.Goldbach.ReflectedWindow
public import StructuralWindow.Goldbach.ShiftedWindowBound
public import StructuralWindow.Goldbach.ShiftedWindowStructure
public import StructuralWindow.Goldbach.CascadeAggregateCollision
public import StructuralWindow.Goldbach.OverlapNewPrimeExample
public import StructuralWindow.Goldbach.EdgePropagation
public import StructuralWindow.Goldbach.CascadeBeyondReach
public import StructuralWindow.Goldbach.CascadeBaseScope
public import StructuralWindow.Goldbach.CascadeAnchorContribution
public import StructuralWindow.Goldbach.CascadeStepSplit
public import StructuralWindow.Goldbach.CascadeStartup
public import StructuralWindow.Goldbach.BertrandOverlap
public import StructuralWindow.Goldbach.GapEightResidues
public import StructuralWindow.Goldbach.SmallGapPropagation
public import StructuralWindow.Goldbach.ExposedLayerReach
public import StructuralWindow.Goldbach.Microstep

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Goldbach — the additive readout (method file)

Additive counterpart of `StructuralWindow.Bertrand` / `StructuralWindow.Legendre`. The multiplicative
development asks "is there a **prime** in the window" and reduces it, via base self-containment
(`void ⟺ prime`), to a covering estimate. Here the same shape is transported from multiplication
to addition, running the *same* cascade (`StructuralWindow.Cascade`) and reading a different
projection of it:

* **Multiplicative void** (Bertrand/Legendre): a number not built from the base by a *multiple*
  = prime. Provable self-containment, because "composite ⟹ factor ≤ √n" is a guaranteed small
  witness (`StructuralWindow.prime_of_isVoid`).
* **Additive void** (Goldbach): an even number not built from the base by a *sum of two primes*
  = a Goldbach counterexample. Addition has **no** guaranteed small witness — which is precisely
  where the difficulty lives.

**The cascade itself — `nextAnchor`, `anchor`, `top`, `CascadeOldBaseSufficiency`,
`buildableFromBase` — now lives in `StructuralWindow.Cascade`/`.Core`, the shared forward-running
generator every method reads from.** This project supplies only Goldbach's method-specific
content: the counting vocabulary (`Basic`), the reduction chain from counting to constructibility
to a named open estimate (`Bridge`, `Constructive`, `SmallWitness`, `MovingCeiling`), and the one
piece of unconditional, if qualitative, progress on that estimate (`AnchorGrowth`).

## Modules

* `Basic`  — `hasGoldbachRep`, the margin `repCount`, `isAdditiveVoid`, and the decidable
             finite self-containment `noVoidUpTo` (verified for a concrete range by evaluation).
* `Bridge` — the reduction: `Goldbach ← PositiveMargin` (margin `> 0` everywhere), mirroring the
             Bertrand bridge. No proof of Goldbach is asserted; the open content is the jump from
             a *finite* verified range to *all* `N`.
* `Structural` — the deterministic-window statement in Goldbach's own vocabulary
             (`windowCovered`, `goldbach_iff_all_windows`), the additive analogue of the
             multiplicative window.
* `Constructive` — the corrected object of proof: not *counting* (`repCount`, `PositiveMargin`)
             but *constructibility* — what CAN be built from the already-established old base
             (`StructuralWindow.buildableFromBase`/`.CascadeOldBaseSufficiency`), before any new
             prime from the current window is needed.
* `SelfContainment` — the necessity side of additive self-containment, proved unconditionally
             (zero `decide +kernel`): if a Goldbach representation of `n` exists and `n ≤ B+2`,
             it is forced into the base `≤ B` on *both* sides (`additiveSelfContained_of_hasGoldbachRep`)
             — the additive mirror of the multiplicative self-containment argument
             (`n=q·m, m≥2 ⟹ n≥2q`), transposed to addition (`p,q≥2 ⟹ n=p+q≥p+2`). Complements,
             not replaces, `windowCovered`'s existence claim on `[4,2·Pmax]`: necessity vs.
             existence are different theorems, and `B+2` is shown sharp by an explicit example.
* `WitnessModular` — an elementary, empirically-motivated refinement of the witness search:
             `not_prime_of_modL_forced`, for any prime `L`, a candidate `p ≡ n (mod L)` can
             never be a witness once its partner exceeds `L` (forces the partner divisible
             by, and larger than, `L`). Found at `L=3` via `witness_scan.py`/`witness_scan2.py`'s
             statistical mining of the actual witness data (a mod-3 residual effect of
             hundreds of standard errors at N=2×10⁷, mechanistically explained, not just
             observed), then generalized to arbitrary `L`, then to a finite **list** of moduli
             combined via CRT (`witness_avoids_all_moduli`, `not_prime_of_someModL_forced`) —
             the exact mechanism `witness_scan3.py`/`witness_scan4_parallel.py` measure as
             `d_theory`/`d_actual`: correlation with the (detrended) witness size grows
             monotonically from `r≈−0.14` (4 moduli) to `r≈−0.22` (40 moduli) at N=5×10⁸, with
             diminishing but still-nonzero marginal gains (a converging, not flat, series).
             Narrows the search space and explains the measured asymmetry; does not by itself
             supply existence (`WitnessStepBound` remains open).
* `MonotoneReach` — generalizes `SelfContainment`'s scalar bound `B` to an arbitrary
             finite subset `S : Finset ℕ` of primes (the object `base_puncture_scan.py`/
             `base_puncture_scan2.py` actually punctures): `min_add_le_min_add_max` /
             `min_add_max_le_max_add` show any sum touching `min(S)` lands at or below
             `min(S)+max(S)`, any sum touching `max(S)` lands at or above it — a pure
             order fact (zero analytic content) that rigorously explains, rather than
             merely observes, the puncture-scan finding that small primes build densely
             near the necessity zone while large primes build only near/beyond it.
             `sublevel_isLowerSet` generalizes the two corner facts to the addition
             table's full geometry: for monotone `p : Fin k → ℕ` (index ↦ value) and any
             threshold `T`, the index-pairs landing below `T` form a lower set (staircase)
             in the index order — a fact using only monotonicity, not the actual gap
             sizes, formalizing the index/value separation: `reachableSums`
             makes the two-stage build (pick an index pair, then substitute values)
             an explicit definition. Says nothing about existence, and is explicitly not
             a shortcut to new primes (`reachableSums` presupposes the full base `p`).
* `PairGrowth` — ties the exact combinatorial growth in available prime-pairs
             (`Δpairs = Δm·m + Δm(Δm+1)/2`, measured in `comb_growth.py`) directly and
             unconditionally to Bertrand's postulate: `Cascade.nextAnchor_prime` shows
             each new cascade anchor is itself a genuine new prime, so
             `primeCountUpTo (anchor k)` is strictly increasing (`primeCountUpTo_strictMono`)
             at *every* step, forever (`primeCountUpTo_anchor_ge`) — hence
             `twicePairCapacity`, the base's total representation-pair count, is also
             strictly increasing without bound (`twicePairCapacity_strictMono`). Zero PNT,
             zero density estimates — Bertrand's postulate used as an active ingredient of
             the proof, not merely cited.
* `PrimeCountingBound` — the second of two "surplus" estimates needed toward Point 4 (full
             necessity-zone coverage, still open): `primeCountUpTo_ge_linear` converts the
             existing elementary `θ(N) ≥ A_ν2·N − O(log N)` bound (`PrimeWindow.theta_ge_linear`)
             into a super-linear-in-`N` lower bound on the base's own size, `primeCountUpTo(N) ≥
             (A_ν2·N − O(log N))/log N` — the missing ingredient `PairGrowth.primeCountUpTo_anchor_ge`
             (linear-in-`k` only) could not supply, since the necessity zone's width grows
             exponentially in `k`, not linearly. Composed with `MonotoneReach.card_newIndexPairs`
             (`|newIndexPairs I I'| = |I'|² − |I|²`, pure Finset combinatorics), this supplies the
             first of the two counting estimates (abundance of new pairs vs. new targets); the
             second (no target is ever missed, not just outnumbered) remains open.
* `DiagonalSplit` — formalizes the diagonal/non-diagonal split observed in
             `diagonal_split.py`'s output: an even `n` in the necessity zone is "diagonal"
             (`n = p+p`) iff `n/2` itself is prime. `diagonalEvens_card` shows the count of
             diagonal evens is exactly `primeCountUpTo((Pmax+2)/2)` — a cumulative prime
             count, via an explicit bijection `n ↦ n/2` with `primeBase((Pmax+2)/2)`, zero
             estimation. `nondiagonalEvens_card` gives the complement in closed form. This
             *explains* (not just observes) the trend in the printout: the diagonal
             fraction is a prime-density ratio, decreasing as primes thin out — the
             crossover where non-diagonal overtakes diagonal is exactly where that density
             drops below 1/2, not a newly discovered law.
* `NecessityZoneCheck` — not a universal proof, but the mechanism itself, verified on
             concrete steps. `NecessityZoneCovered base Pmin Pmax` is
             a decidable `Prop` (a finite Finset conjunction/disjunction) stating every even `n
             ∈ [2·Pmin, Pmin+Pmax]` has a representation from `base`. Checked by `decide +kernel`
             for every step of the actual cascade (`anchor =
             2,3,5,7,13,23,43,83,163,317`, `Pmin=2`) — the same epistemic status as
             `windowHasVoid_3`..`windowHasVoid_13` in `StructuralBertrand/Rings.lean`: a
             computational certificate for concrete instances, not a theorem "for all k". What
             IS proved for all `k` without exception is the corner geometry and pair-count
             growth (`MonotoneReach`, `PairGrowth`) — a different, stronger kind of guarantee
             than the finite checks here.
* `SmallWitness` — the sharpest reduction so far: computation shows the worst-case witness in
             the old-base cascade grows polylogarithmically (`p ≈ C·(log n)^k`, k≈2.3–2.7,
             not yet pinned down asymptotically), not linearly in `n`. `SmallWitness` states
             exactly this as the single missing estimate; `goldbach_of_smallWitness` shows it
             suffices. Unlike `prime_of_isVoid`'s `minFac ≤ √n`, this bound is not yet an
             elementary arithmetic fact — it is the open content, isolated and named.
* `MovingCeiling` — splits `SmallWitness` into two independently measurable pieces:
             `WitnessStepBound` (a moving ceiling by cascade step) and `AnchorDoublingRate`
             (a lower bound on anchor growth) — both measured, neither proved.
* `AnchorGrowth` — unconditional, elementary progress on `AnchorDoublingRate`'s spirit:
             `anchorSuperlinear`, proved from Bertrand's postulate and Erdős's divergence of
             `∑ 1/p` alone (weaker than the measured doubling rate, but genuinely closed).
* `StirlingBounds`, `Psi`, `SchemeV`, `PsiLowerBound`, `PrimePowerGap` — the elementary
             (Chebyshev–Sylvester-style, no PNT) machinery this closure is built from: explicit
             two-sided bounds on `log(N!)` reused directly from Mathlib's own `Stirling.lean`
             (`StirlingBounds`), Chebyshev's `ψ` function built from scratch from
             `ArithmeticFunction.vonMangoldt`, together with the divisor-sum identity
             `T(N) = Σ_d Λ(d)·(N/d)` (`Psi`); the Chebyshev–Sylvester scheme
             `ν₂ = δ₁−δ₂−2δ₃+δ₆` and `V(N) ≤ ψ(N)` (`SchemeV`); the explicit lower bound
             `ψ(N) ≥ A·N − O(log N)`, `A = (log2)/3+(log3)/2` (`PsiLowerBound`); and the
             prime-power correction `ψ(N) − θ(N) ≤ √N·log N`, needed so that a `ψ`-jump forces a
             genuine new prime, not just a prime power (`PrimePowerGap`).
* `PrimeWindow` — composes the above into `exists_prime_window`: a prime exists in `(21j, 40j]`
             for all `j` large enough — an unconditional, unconditional-of-PNT existence result
             (`A_ν2`'s Chebyshev–Sylvester margin, not PNT, drives it).
* `AnchorRatio` — converts `exists_prime_window`'s `j`-indexed statement into a `P`-indexed one
             about the cascade's own `nextAnchor`: `nextAnchor_ge_ratio`, `∃ r ∈ (1,2], P₀, ∀ P ≥
             P₀, r·P ≤ nextAnchor P`.
* `AnchorGeometric` — **closes `MovingCeiling.AnchorGeometricRate r`** (see below) for
             `r = 41/40`, unconditionally: `anchorGeometricRate_41_40`, then
             `smallWitness_of_stepBound`, reducing `SmallWitness` to the single remaining
             hypothesis `WitnessStepBound` (still measured, not proved).

## Edge propagation (the second route)

The additive base `≤ B` is self-contained up to `B + 3`: an even `n ≤ B + 3` never needs a summand
above `B` (`SelfContainment`, `goldbach_iff_forall_primeEdgeCovered`). Growing the base one prime
at a time gives an exact induction:

* `Microstep` — between consecutive primes `r < s`, every representation of a newly admitted
             target in `(r+2, s+2]` already uses primes `≤ r`; `s` arrives too late.
* `ExposedLayerReach` — the exposed offsets lie inside the old base's additive reach `2r`.
* `SmallGapPropagation` — **gaps `s − r ≤ 6` are covered unconditionally**
             (`small_gap_exposed_layer_covered`): the offsets `3, 5, 7` are prime.
* `GapEightResidues` — the first composite offset (gap `8`, offset `9`) forces a residue condition
             mod `3` on every old-base pair; this is where the open part begins.
* `EdgePropagation` — the exact identities `primeEdgeCovered_next_iff` (consecutive primes) and
             `cascadeEdgeCovered_succ_iff` (one cascade step), and
             `goldbach_iff_forall_primeEdgeCovered`.
* `CascadeStepSplit`, `CascadeAnchorContribution`, `CascadeBeyondReach`, `CascadeStartup`,
  `BertrandOverlap` — the old/new split of representations on an actual cascade step.
* `CascadeAggregateCollision`, `OverlapNewPrimeExample` — finite obstructions: on the step
             `23 → 43` the old base has 14 pairs landing in a layer of 10 targets, yet `44` is not
             among their sums, so counting pairs cannot replace coverage.
* `CascadeBaseScope` — `CascadeOldBaseSufficiency` (from `Cascade`) is equivalent to Goldbach
             (`legacy_cascade_iff_goldbach`); it is a reformulation, not a reduction.
* `WitnessStepCertificates` — finite-range interfaces for `WitnessStepBound`.

**Note on scope**: literal `AnchorDoublingRate` (ratio exactly `2`) would require Prime-Number-
Theorem–strength input (or an explicit prime-gap theorem), which Mathlib does not provide. `MovingCeiling.AnchorGeometricRate r` generalizes the
target to a fixed, concretely achievable ratio `r ∈ (1,2]` — everything the bridge proof
(`smallWitness_of_stepBound_and_geometricRate`) actually needs — and `AnchorRatio`/
`AnchorGeometric` close it for `r = 41/40`, entirely from elementary (non-PNT) estimates.

The Python tool `structural_goldbach_cascade.py` (parent folder) verifies `noVoidUpTo` and plots the
margin `min repCount` on the working window (empirically `~ n / ln² n`), i.e. the quantity that
`PositiveMargin` must keep off zero.
-/
