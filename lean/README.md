# StructuralWindow — a unified structural sieve

Machine-checked formalization (Lean 4 / Mathlib4) unifying four results on primes in a moving
window under one shared mechanism: **one class, several methods.**

`StructuralWindow.Core` is the sieve itself — a base, a window `(A, A+W]`, and the one engine
theorem `prime_of_isVoid`: a survivor of the base inside the window is a new prime.
`StructuralWindow.Cascade` is the one forward-running generator built on it (`anchor`/`top`,
unconditional from Bertrand's postulate alone). Every instance below runs this *same* sieve and
reads a different projection of it; none of them is a separate sieve.

```
StructuralWindow.lean          ← main: imports the engine, then every instance
StructuralWindow/
├── Core.lean                  ← the engine: window, active base, void ⟹ prime, windowHasVoid_mono
├── Cascade.lean                ← the engine: the one forward-running anchor generator
├── Bertrand.lean + Bertrand/    ← instance: θ = 1, closed from scratch
├── Chebyshev.lean + Chebyshev/  ← instance: θ = 1, tighter constant, closed from scratch
├── Legendre.lean + Legendre/    ← instance: θ ∈ [0.5, 1], general law, θ = 0.5 open
├── BHP.lean       + BHP/        ← instance: θ = 0.52, cited (Baker–Harman–Pintz/Li)
├── ShortInterval.lean           ← generic exponent-θ law + slot bridge, reused by the four below
├── Hoheisel.lean                ← instance: θ ≈ 0.99997 (1930), cited
├── Ingham.lean                  ← instance: θ = 5/8 (1937), cited
├── Huxley.lean                  ← instance: θ = 7/12 (1972), cited
└── Goldbach.lean  + Goldbach/   ← instance: additive readout, reduced to two named estimates
```

## The shared mechanism

Fix an anchor `A` and a width `W`. The **window** is `(A, A+W]`; its **active-covering base** is
the primes `p` with `p² ≤ A+W` (a composite `≤ A+W` has a least prime factor `≤ √(A+W)`, so only
these primes can cover the window). A position not divisible by any active-covering prime is a
**void**; `prime_of_isVoid` (the one shared engine theorem) shows a void in the window is prime —
by the least-prime-factor argument, valid for *any* width, no hardcoded reach.

`StructuralWindow.Cascade` runs the window forward: `anchor 0 = 2`, `anchor (k+1) = nextAnchor
(anchor k)` (the largest prime in `(anchor k, 2·anchor k]`, which Bertrand's postulate guarantees
exists), `top k = 2 · anchor k`. This is the **one** forward-running generator every instance
below reads from — `anchor`/`top`'s monotonicity and unboundedness are proved unconditionally,
independent of any instance.

* **Multiplicative readout** (`windowHasVoid`, `WidthLaw`, `GapCertificate`, `GeneralLaw`, all in
  `Core`): which positions in the window *survive* elimination, at a width law `L : ℕ → ℕ`
  specific to each method — Bertrand, Legendre, and BHP below are three settings of this one
  family.
* **Additive readout** (`buildableFromBase`, `CascadeOldBaseSufficiency`, anchored in
  `Core`/`Cascade`): which even positions are a *sum* of two elements of the same base — not a
  different sieve, a different query against the identical base and window. Goldbach below is
  this readout.

`Core.windowHasVoid_mono`: a void at width `W₁` propagates to every wider window `W₂ ≤ A` at the
same anchor — not free monotonicity of a fixed predicate (growing `W` also grows the active base,
so the void condition gets *stronger*, not weaker), but true here because the witness is already
forced prime, and a prime past `A` never re-enters its own active base while `W₂ ≤ A`. This is the
load-bearing lemma behind every attempt below to push a single-width literature citation through
`GeneralLaw`: a certificate proved at one width propagates to the whole range above it for free.

## The instances

### `StructuralWindow.Bertrand` — closed, `L A = A`

**Status: fully verified — zero `sorry`, no extra axioms beyond Mathlib.** The main theorem's
import closure does **not** contain `Mathlib.NumberTheory.Bertrand` at all: the quantitative atom
is closed by a self-contained binomial certificate.

The starting observation involves two distinct determinisms that must not be conflated. **Base
determinism (self-containment):** the base `𝒫 = {2, …, P_max}` builds every composite exactly up
to `2·P_max` — beyond that, the first composite requiring a prime outside the base appears, so a
new prime becomes *necessary*. **Generative determinism** (the sieve's decision, uncovered ⟺
prime) reaches further, throughout `(P_max, P_max²)`, and breaks only at the square of the
anchor. The window is therefore not borrowed from Bertrand's statement — it is *derived* as the
maximal self-contained territory of the base. From this the postulate reduces to one atom: *the
sieve of the base never covers its own window completely*.

The reduction chain (all sorry-free):

```
bertrand_chebyshev  ←  prime_in_window  ←  structural_sieve_survivor
                     ←  dense_sieve_survivor  ←  binomial_contradiction
```

The atom is closed on the central binomial coefficient `C(2n,n)`: `4^n = (1+1)^{2n}` is the sum
of the `2n+1` binomial coefficients of order `2n`. A new source `q ∈ (n, 2n]` divides `C(2n,n)`
exactly once (its first multiple `2q` exceeds `2n` — the S1 purity law), so an empty window
forces every prime factor of `C(2n,n)` to be `≤ n`. Combined with the lower bound `4^n ≤ n ·
C(2n,n)` (Mathlib) and an upper bound `window_centralBinom_le` reproved in-project from
Legendre/Kummer and primorial primitives (**no** `Mathlib.NumberTheory.Bertrand` import), the two
bounds on the same integer contradict for `n ≥ 512`; small windows `2 < n < 512` are closed by a
local `native_decide` oracle.

**Modularity is a theorem, not a claim** (`Certificate.lean`): the atom's closure is abstracted
as `WindowCertificate`, and two independent instances plug into the identical slot —
`erdos_certificate` (via Mathlib's `C(2n,n)` inequalities) and the self-contained
`binomial_certificate`. Neither depends on the other; this is the project's own two-slot design
(see below).

**Deliberately independent of `StructuralWindow.Core`.** Unlike Legendre and Goldbach, this
project's window/void engine (`Rings.lean`) is *not* repointed onto `Core` — its duplication of
that mechanism is the point, not debt: it must remain checkable without trusting `Core`'s
correctness. `Certificate.lean`'s two instances plus `StructuralWindow.Legendre`'s
`gapCertificate_bertrandLaw` (a third, independent closure citing Mathlib's Bertrand theorem
directly) give Bertrand's postulate three separately-closed proofs, none built from a shared
mechanism — so trusting the result never requires trusting any one novel method or `Core` itself.

**A second, orthogonal generalization** also lives in `Rings.lean` (ported from the companion
paper *A Structural Sieve for Bertrand's Postulate*, §4–§7): the window family `gwindow Pmin
Pmax := (Pmax, Pmin*Pmax]`, of which Bertrand's own window is the tightest member `Pmin = 2`;
widening `Pmin` only ever widens the window, so Bertrand's own kernel generates a void in every
member of the family at once (`gwindowHasVoid_of_bertrand`), while the wide end is separately
free once `Pmin*Pmax` passes the primorial (a bare Euclid witness, no atom). The same
void/coprimality reduction used for Bertrand's own window (`truncPrimorial`, a Jacobsthal-gap
closure) generalizes to the whole family via `gtruncPrimorial`, closing several `Pmin` at once
from a single gap law (`g(30)=6`, `g(210)=10`). See `StructuralWindow/Bertrand.lean`'s own
docstring for the full breakdown and exact Lean names, and `A Structural Window.tex` §3.2 for the
paper-level treatment, including the explicit multiplicative/additive parallel with Goldbach's
necessity zone `[2Pmin, Pmin+Pmax]` (§4.2 there).

### `StructuralWindow.Chebyshev` — closed from scratch, `L A = ⌈(19/21)·A⌉+100`

Second independent closure at exponent `θ = 1`: not a smaller exponent (no purely elementary
method is known to reach below `θ = 1` at all — every improvement from Hoheisel (1930) onward
goes through zero-density estimates for `ζ(s)`) but a genuinely smaller *constant* at the same
exponent, proved outright, no citation. Built from the same explicit Chebyshev-type `θ(N)` bound
already used for Goldbach's `MovingCeiling` (`PsiLowerBound.psi_ge_linear`, `θ(N) ≤ N·log4`):
`Goldbach.PrimeWindow.exists_prime_window` gives a prime in `(21j, 40j]` for `j` large, generalized
here from anchors that are exact multiples of `21` to every sufficiently large anchor `A` via
`j := ⌈A/21⌉`, the `+100` slack absorbing the rounding deficit. `chebyshevTightLaw_le_self_eventually`
confirms it is a genuine, narrower member of the family (`A ≥ 2000`); `exists_prime_chebyshevTight`
is the full, uncited certificate.

### `StructuralWindow.Legendre` — open, `L A = 2⌊√A⌋+1`, and the general law

**Goal:** not to prove Legendre's conjecture (open — one of Landau's four problems), but to
generalize the mechanism behind "there is a prime in a moving window" into a relation coupling
the window's **position/speed** and its **width**. Legendre is then read off as one special case.

Every "prime in every window `(A_k, A_k+W_k]`" statement is governed by two coupled sliders:
how fast the anchor `A_k` advances, and the width `W_k`. Bertrand (`A_k=k`, `W_k=k`) is a slow
slide with a wide window; Legendre (`A_k=k²`, `W_k=2k+1`) is a fast slide with a narrow window —
the same object, read at two positions. Fixing the window's **top** `T` (hence base `≤ √T`),
Legendre is exactly Bertrand's window narrowed from the left: Bertrand is `(T/2, T]`, Legendre is
`(T−2√T, T]` — the right sliver.

Writing the width as `W(A) ~ A^θ`, the honest state of the art:

| `θ` | Status |
|---|---|
| `1` (Bertrand) | **proven**, elementarily (Chebyshev-strength) |
| `0.52 ≤ θ < 1` | **proven** by short-interval prime-gap results (Li 2024, sharpening Baker–Harman–Pintz 2001) |
| `θ = 1/2` (Legendre) | **open** — not implied even by RH |
| `θ → 0` | **false** for some windows (Cramér: gaps outrun the width) |

The formal target is `GeneralLaw`: at every anchor `A`, every window whose width lies between
`2⌊√A⌋+1` and `A` contains a new prime. Bertrand and Legendre are corollaries of this single law
(`bertrand_of_generalLaw`, `legendreConjecture_of_generalLaw`), and the Bertrand end is closed to
infinity in-project (`gapCertificate_bertrandLaw`, via Mathlib's Bertrand). `GeneralLaw` itself
remains open because it contains its narrowest member, Legendre — the mechanism does not remove
that gap, it isolates it as the one missing inequality.

Machine-checked without exception: the covering/void duality, the atom in counting form, the
local forcing quantity (the in-window covered run, which corrects the misleading global
Jacobsthal bound `g(M)`), the small-anchor closures (`g(6)=4, g(30)=6, g(210)=10, g(2310)=14`,
decidable core + periodic lift), and the interval identities of the Bertrand-narrowing reframing.

**`Legendre/SquareForm.lean` — the same reframing, second grid.** The top-fixing reframing above
narrows from the right; this one fixes the **anchor** instead, at `k²` — Legendre's own native
grid — and puts Bertrand on it too: `bertrandWindow_sq` (`(k², 2k²]`, purely combinatorial) plus
`bertrandTop_sq` (`(k·√2)² = 2k²`, the real-valued square top, exact). `legendreTop_sq` restates
Legendre's own `(k+1)² = k² + (2k+1)` in the same shape for direct comparison
(`legendre_bertrand_square_grid_comparison`). `ShortInterval.sqTop`/`sqTop_sq` generalize this to
every exponent `θ` at once (`sqTop θ k := √(k² + (k²)^θ)`), with `sqTop_one` confirming the
general formula recovers Bertrand's independently-derived case by value — the check this
generalization was staged on before extending it to `Hoheisel.hoheiselSqTop`,
`Ingham.inghamSqTop`, `Huxley.huxleySqTop`, and `BHP.WidthLaw.bhpSqTop` (the last kept
self-contained at the literal `0.52`, mirroring `bhpLaw`'s own intentional duplication relative to
`ShortInterval.law`). Only Bertrand and Legendre land on an *exact* integer square — because their
own citations assert an exact width formula; Hoheisel/Ingham/Huxley/BHP assert only an asymptotic
existence threshold, so `sqTop` gives each a well-defined but only idealized (pre-`Nat.ceil`) real
number, not a closed integer formula.

**`ShortInterval.squareLaw` — closing the gap `sqTop` leaves open.** `sqTop` is real-valued and
idealized; `squareLaw θ k := (Nat.sqrt(k² + law θ (k²)) + 1)² − k²` is its integer, closed-form
counterpart: the smallest perfect square strictly exceeding the true, already-`⌈·⌉`'d top
`k² + law θ (k²)`, proved (`law_le_squareLaw`, via Mathlib's `Nat.lt_succ_sqrt'`) to never be
narrower than the cited width, for *any* `θ`. This gives every family member — including
Hoheisel/Ingham/Huxley/BHP, which have no exact square top at all — a genuine closed square-form
window, safely wider than what the citation proves, ready to sieve numerically side by side with
Legendre's and Bertrand's own exact forms (`window_squarelaw_experiment.py`, project root
`python/`). Instantiated per file as `hoheiselSquareLaw`/`inghamSquareLaw`/`huxleySquareLaw`
(`ShortInterval.squareLaw θ`) and, self-contained at the literal `0.52` like `bhpLaw`/`bhpSqTop`
above it, `BHP.WidthLaw.bhpSquareLaw`. **Not proved**: that `squareLaw θ k ≤ k²` in general (needed
to push the cited certificate through `Core.windowHasVoid_mono` onto this padded window) — checked
numerically instead (`window_squarelaw_experiment.py`'s "coupled-range check") and found to be
**false** for Hoheisel at `k=10,100,1000` (the padding overshoots `k²` there, an expected
finite-precision artifact at an exponent `0.99997` almost indistinguishable from Bertrand's `1`;
see `python/window_grid_degree_experiment.py` for why a higher-degree grid does not fix this
either), true for BHP/Ingham/Huxley at the same `k`. No blanket Lean theorem is stated here because
it would be false as a general claim.

**`squareLawSlack`/`squareLaw_le_self_of_lt_slack` — the precise conditional version.** `k²`
itself sits exactly on the doubling boundary `2k²`; `squareLawSlack k :=
Nat.sqrt(2k²)² − k²` is the room between the anchor and the largest perfect square not
exceeding that boundary — the most a width law's true top can add before rounding to the next
perfect square is forced to overshoot `k²`. `squareLaw_le_self_of_lt_slack` proves: whenever
`law θ (k²) < squareLawSlack k`, `squareLaw θ k ≤ k²` unconditionally, for any `θ` — closed
entirely in `ℕ` (`Nat.sqrt_lt'`, `Nat.pow_le_pow_left`), no real-analysis approximation. This is
the Lean-checked form of "the anchor falls between the smallest units of precision the square grid
can resolve": a genuine, checked sufficient condition, not the false blanket claim above. Verified
against 1,199,988 `(θ,k)` pairs before being proved (`window_squarelaw_experiment.py`'s slack
check, zero counterexamples); the hypothesis itself is non-monotone at small `k` (isolated clears
amid noise, e.g. Hoheisel `k=169`) and only becomes permanently true past the same crossover
`k≈5000` `window_grid_degree_experiment.py` found independently — convergent evidence this is a
finite-precision artifact of the rounding construction, not a flaw in Hoheisel's theorem.

### `StructuralWindow.ShortInterval` + `Hoheisel`/`Ingham`/`Huxley`/`BHP` — cited, one family across `θ ∈ [0.52, 1)`

Every unconditional "prime in `(x,x+x^θ]` for large `x`" result in the literature is one point on
the same one-parameter scale: Hoheisel (1930, `θ=32999/33000`) → Ingham (1937, `θ=5/8`) → Huxley
(1972, `θ=7/12`) → Baker–Harman–Pintz (2001, `θ=0.525`) → Li (2024, `θ=0.52`, the sharpest
currently published). `ShortInterval.lean` extracts the shape they all share instead of wiring in
the sharpest by hand:

* `law θ A := ⌈A^θ⌉` — the width law, generic in `θ`.
* `law_le_self`, `law_pos` — elementary, for every `θ ≤ 1` / `θ ≥ 0` respectively, proved once.
* `GapCertificate_eventually θ` — the cited-fact shape, instantiated per historical exponent.
* `generalLaw_partial_of_certificate` — **the slot, genericized**: any cited exponent-`θ`
  certificate, pushed through `Core.windowHasVoid_mono`, closes `GeneralLaw` on `W ∈ [law θ A, A]`.
  This is the mechanized answer to "does the slot actually accept each citation cleanly, or only
  the one first tried" — run independently at four historically separate exponents, not asserted
  once and assumed to generalize.
* `nextAnchor`/`anchor θ` — the marching anchor family, generic in `θ`, mirroring
  `StructuralWindow.Cascade`'s own construction but advancing by `law θ` instead of doubling;
  strict growth is unconditional from `law_pos` alone, no citation needed to *define* the sequence.

`Hoheisel.lean`, `Ingham.lean`, `Huxley.lean` are each a few lines: a named exponent plus
`ShortInterval`'s generic theorems instantiated at it (`hoheiselLaw`/`inghamLaw`/`huxleyLaw`,
`GapCertificate_eventually`, `generalLaw_partial_of_*_eventually`, `*Anchor`,
`exists_step_prime_of_*_eventually`). `BHP/WidthLaw.lean` keeps its own hand-written `bhpLaw` (the
project's original, most-used instance); `BHP/GeneralLaw.lean` adds the same
`generalLaw_partial_of_bhp_eventually` closure via `windowHasVoid_mono`, and `BHP/Anchor.lean`
keeps its own concrete anchor sequence.

Citing the sharpest of these (BHP/Li, `θ=0.52`) narrows `GeneralLaw`'s genuinely open frontier
from `[0.5, 1)` to `[0.5, 0.52)`; citing the weaker, earlier exponents adds nothing further to
that narrowing (each is strictly dominated by BHP/Li's own closure) but each independently
exercises the same bridge. The `0.02` gap between BHP/Li's exponent and Legendre's own `0.5` is
why the gap resists: the two width curves `2√A` and `A^0.52` cross only near `A ≈ 2^50 ≈
1.13×10^15`, roughly two hundred times past this project's own Goldbach computations
(`N ≈ 6×10^12`) — the crossover distance scales as `2^(1/gap)`, so it is the exponent's distance
from `0.5`, not its absolute value, that determines how far the numerics must reach before an
improved exponent visibly beats Legendre's constant-`2` coefficient.

### `StructuralWindow.Goldbach` — the additive readout

Transports the identical mechanism from multiplication to addition. **Multiplicative void**
(Bertrand/Legendre): a number not built from the base by a *multiple* = prime — provable, because
"composite ⟹ factor `≤ √n`" is a guaranteed small witness. **Additive void** (Goldbach): an even
number not built from the base by a *sum of two primes* = a counterexample — addition has **no**
guaranteed small witness, which is precisely where the difficulty lives. Stated plainly: the
binary Goldbach conjecture has no accepted structural theory; sieve methods are structurally
blind to the parity of the number of prime factors (Selberg's parity problem), so no unconditional
sieve bound on `r(n) = #\{(p,q)\}` reaches positivity.

**Constructibility, not counting.** The classical framing asks "how many representations" —
`repCount`, kept in `Basic.lean`/`Bridge.lean` for comparison, not the active line of proof. The
structural framing asks instead what can be *built* from the already-established old base, before
any new prime from the current window is needed: `CascadeOldBaseSufficiency`, now anchored
directly in `StructuralWindow.Cascade`. `nextAnchor_gt`, `anchor_lt_succ`, `exists_step_containing`
are proved unconditionally from Bertrand's postulate alone.

The reduction chain — now down to a **single** remaining open estimate:

```
Goldbach  ←  SmallWitness  ←  WitnessStepBound  ∧  AnchorGeometricRate(r)
                                                     └─ proved unconditionally, r = 41/40
```

`SmallWitness` (`p ≤ C·(log n)^k`) is the additive analogue of "every composite has a prime
factor `≤ √n`" — attempted directly via a Brun–Titchmarsh-type sieve and found to fail exactly at
the parity problem (an unconditional lower sieve of dimension 2 needs threshold exponent `s >
~4.8`; a controllable leak needs `s < ~2.1` — the thresholds do not meet). It is instead *derived*
from two independent estimates via a generalized moving-ceiling argument,
`smallWitness_of_stepBound_and_geometricRate` (fully proved, zero `sorry`) — adapted from
`RamanujanNested/PrimeChain.lean` (a fixed ceiling fails an unbounded sequence; a ceiling moving
with recursion depth, anchored by Bertrand, closes where a flat bound cannot).

The original bridge needed literal doubling, `anchor(k) ≥ c·2^k` (`AnchorDoublingRate`) — matching
Bertrand's own window ratio. This is **not available** from any fixed Chebyshev–Sylvester scheme:
a fixed scheme only ever yields a fixed ratio `r < 2`, and `r^k/2^k → 0` for every such `r`
however close to `2` — reaching literal rate `2` needs Prime-Number-Theorem strength (or an
explicit prime-gap theorem), and Mathlib `v4.14.0` has neither (checked directly against the
pinned commit and against current `master`: no `PrimeNumberTheorem`-shaped file exists at either).
The bridge was accordingly generalized, `AnchorGeometricRate(r) := ∃c>0, ∀k, anchor(k) ≥ c·r^k`
for a fixed `1 < r ≤ 2` — the *only* thing the bridge's proof actually uses — and **this weaker
target is closed unconditionally**, entirely from elementary (non-PNT) estimates:

* **`StirlingBounds`, `Psi`, `SchemeV`, `PsiLowerBound`, `PrimePowerGap`** — explicit two-sided
  bounds on `log(N!)` (reused from Mathlib's `Stirling.lean`), Chebyshev's `ψ` built from scratch
  on `ArithmeticFunction.vonMangoldt` (not present as `Mathlib.NumberTheory.Chebyshev` at the
  pinned version) together with the divisor-sum identity `T(N) = Σ_d Λ(d)·(N/d)`, the
  Chebyshev–Sylvester scheme `ν₂ = δ₁−δ₂−2δ₃+δ₆` giving `ψ(N) ≥ A·N − O(log N)`, and the
  prime-power correction `ψ(N) − θ(N) ≤ √N·log N` (so a `ψ`-jump forces a genuine new prime, not
  just a prime power).
* **`PrimeWindow`** — composes the above into `exists_prime_window`: a prime exists in
  `(21j, 40j]` for all `j` large enough, entirely from the `ν₂` margin, no PNT.
* **`AnchorRatio`** — converts the `j`-indexed window result into a `P`-indexed one about the
  cascade's own `nextAnchor`: `nextAnchor_ge_ratio`, `nextAnchor(P) ≥ (41/40)·P` once `P` is large
  enough (the ratio `41/40` — safely smaller than the `21/40` window's `21/20` — absorbs the
  `O(1)` deficit from `Nat` floor division converting `P` to `j := P/20`).
* **`AnchorGeometric`** — bridges "eventually" to "always": induction gives geometric growth from
  the threshold step `k₀` onward (`anchor_ge_geom_from`), and a `Finset.inf'` over the finitely
  many steps `< k₀` supplies a single global constant, closing `anchorGeometricRate_exists`
  unconditionally. `smallWitness_of_stepBound` composes this with the generalized bridge, reducing
  `SmallWitness` to the *single* remaining hypothesis `WitnessStepBound`.

**The one remaining open estimate**, not a restatement of Goldbach itself:

* **`WitnessStepBound`** — the worst-case witness in cascade step `k` is bounded polynomially in
  `k` (measured: degree `~2`, constant `~3`, cascade base up to `~81.6M`, no exception).

**Partial, unconditional progress (`AnchorGrowth.lean`).** Kept for its independence: before the
`ν₂`-scheme route above existed, this file built a weaker, qualitative substitute from Bertrand's
postulate plus Erdős's proof that `∑ 1/p` diverges alone — `anchorSuperlinear`, the cascade's
anchors grow strictly faster than linearly in the step count, zero `sorry`. Superseded in strength
by `AnchorGeometric`'s explicit rate, but standing on strictly weaker/different inputs and left in
place as a second, independent witness that the cascade's anchors do grow.

## Trust base

Beyond the Lean kernel and Mathlib, `native_decide` (compiled evaluation) discharges finite
checks: Bertrand's small-window oracle (`n < 512`), Legendre's small-anchor Jacobsthal cores,
Goldbach's finite cascade/window verifications. Each is a bounded, externally re-checkable
computation; auditors who reject `native_decide` can re-verify any of them independently.

```sh
grep -rn "sorry" StructuralWindow/            # no matches anywhere in the development
grep -rn "Nat.bertrand[^_]\|exists_prime_lt" StructuralWindow/Bertrand
# matches only in comments/documentation inside StructuralWindow/Bertrand; never applied there
```

`StructuralWindow.Bertrand`'s main theorem does not depend on Mathlib's Bertrand theorem — that
import is confined to `Erdos.lean` (instance A, off the main path, kept only for the modularity
comparison in `Certificate.lean`).

## Exact versions (required for reproduction)

| Component | Pin |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.14.0` (file `lean-toolchain`) |
| Mathlib | tag `v4.14.0`, commit `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84` |

Transitive dependencies (from `lake-manifest.json`, manifest format `1.1.0`):

| Package | Commit |
|---|---|
| batteries | `8d6c853f11a5172efa0e96b9f2be1a83d861cdd9` |
| aesop | `5a0ec8588855265ade536f35bcdcf0fb24fd6030` |
| proofwidgets | `68280daef58803f68368eb2e53046dabcd270c9d` |
| Qq | `303b23fbcea94ac4f96e590c1cad6618fd4f5f41` |
| importGraph | `519e509a28864af5bed98033dd33b95cf08e9aa7` |
| LeanSearchClient | `d7caecce0d0f003fd5e9cce9a61f1dd6ba83142b` |
| plausible | `42dc02bdbc5d0c2f395718462a76c3d87318f7fa` |
| Cli | `726b3c9ad13acca724d4651f14afc4804a7b0e4d` |

The pinned commits are recorded in `lake-manifest.json`; keep that file under version control so
the exact dependency graph is reproducible.

## Build

The toolchain is selected automatically by `elan` from `lean-toolchain`.

```sh
lake exe cache get      # download prebuilt Mathlib oleans for the pinned commit
lake build              # build the StructuralWindow library (single lean_lib target)
```

`lake exe cache get` is essential: without it, `lake build` would attempt to compile all of
Mathlib from source. A successful `lake build` reports **no errors, no `sorry`, and no warnings
in project files** (doc-string lint notices replayed from Mathlib's own files are expected and
harmless).

## File map

| File | Content |
|---|---|
| `StructuralWindow/Core.lean` | The shared engine: `coupledWindow`, `activeBase`, `isVoid`, `windowHasVoid`, `prime_of_isVoid`, `windowHasVoid_mono`, `WidthLaw`, `GapCertificate`, `GeneralLaw`, `buildableFromBase` |
| `StructuralWindow/Cascade.lean` | The shared forward-running generator: `anchor`, `top`, `CascadeOldBaseSufficiency`, `nextAnchor_prime` (each new anchor is itself a genuine prime, not just a larger value) |
| `StructuralWindow/Bertrand/*.lean` | Deliberately independent closure of Bertrand's postulate — see `StructuralWindow/Bertrand.lean`'s own file map for the 14-file breakdown |
| `StructuralWindow/Chebyshev.lean` + `Chebyshev/WidthLaw.lean` | Second, independent, uncited closure at `θ=1`: `chebyshevTightLaw`, `exists_prime_chebyshevTight` |
| `StructuralWindow/Legendre/*.lean` | The width-law family, the general law, Legendre's instances and open frontier |
| `StructuralWindow/Legendre/SquareForm.lean` | Bertrand and Legendre on the same square grid: `bertrandWindow_sq`, `bertrandTop_sq`, `legendreTop_sq`, `legendre_bertrand_square_grid_comparison` |
| `StructuralWindow/BHP/WidthLaw.lean` | The BHP-type width law and its cited certificate, plus `bhpSqTop`/`bhpSqTop_sq` and the closed `bhpSquareLaw`/`bhpLaw_le_bhpSquareLaw` |
| `StructuralWindow/BHP/Anchor.lean` | BHP's own concrete marching anchor sequence |
| `StructuralWindow/BHP/GeneralLaw.lean` | `generalLaw_partial_of_bhp_eventually` — BHP's citation pushed through `windowHasVoid_mono` |
| `StructuralWindow/ShortInterval.lean` | The generic exponent-`θ` law, slot bridge (`generalLaw_partial_of_certificate`), marching anchor family, the idealized real square top `sqTop`/`sqTop_sq`/`sqTop_one`, the closed square-form width `squareLaw`/`law_le_squareLaw`, and the precise rounding-slack condition `squareLawSlack`/`squareLaw_le_self_of_lt_slack`, shared by the four files below |
| `StructuralWindow/Hoheisel.lean`, `Ingham.lean`, `Huxley.lean` | Three more historical short-interval citations (1930/1937/1972), each a thin instance of `ShortInterval` — including its own `*SqTop`/`*SqTop_sq` and `*SquareLaw`/`*Law_le_*SquareLaw` |
| `StructuralWindow/Goldbach/*.lean` | The additive reduction chain, now down to the single open estimate `WitnessStepBound`: `AnchorGeometricRate(41/40)` is proved unconditionally (`StirlingBounds`→`Psi`→`SchemeV`→`PsiLowerBound`→`PrimePowerGap`→`PrimeWindow`→`AnchorRatio`→`AnchorGeometric`), plus `AnchorGrowth`'s independent, weaker unconditional progress, plus `SelfContainment`'s unconditional necessity-side bound (`additiveSelfContained_of_hasGoldbachRep`, `n≤B+2`), plus `WitnessModular`'s elementary mod-`L`/CRT-list witness exclusion (`not_prime_of_modL_forced`, `witness_avoids_all_moduli`), empirically the strongest measured predictor of witness size found so far (`r≈−0.22` at 40 CRT moduli, N=5×10⁸), plus `MonotoneReach`'s order-only necessity/extension geometry for arbitrary finite subsets (`min_add_le_min_add_max`, `sublevel_isLowerSet`, `reachableSums`, `card_newIndexPairs`) and `PairGrowth`'s proof that the base's representation-pair count grows without bound at every cascade step, driven entirely by Bertrand's postulate (`primeCountUpTo_strictMono`, `twicePairCapacity_strictMono`), plus `PrimeCountingBound`'s elementary super-linear lower bound on `primeCountUpTo` (from the existing non-PNT `PrimeWindow.theta_ge_linear` machinery, via `θ(N) ≤ primeCountUpTo(N)·log N`), plus `DiagonalSplit`'s exact closed-form split of every necessity-zone even into "diagonal" (`n=p+p`) and "non-diagonal" representations via a bijection with `primeBase`, and `NecessityZoneCheck`'s `native_decide` certificates (anchors up to `5003`) together with `necessityZoneCovered_primeBase_iff_goldbach_on_zone` — the finding that coverage of the necessity zone for a fixed `Pmax` is logically identical to unrestricted Goldbach on `[4,Pmax+2]`, not a weaker sieve-specific statement |

## License / citation

`StructuralWindow.Bertrand` is licensed under the **Apache License, Version 2.0** — see
[`Bertrand_LICENSE`](Bertrand_LICENSE); this overrides the repository-root license for that
subtree, since the project adapts Mathlib (Apache-2.0). `StructuralWindow/Bertrand/Threshold.lean`
adapts a prime-free size inequality from Mathlib (authors Patrick Stevens and Bolton Bailey),
attributed in [`Bertrand_NOTICE`](Bertrand_NOTICE). Cite the accompanying papers — *A Structural
Sieve for Bertrand's Postulate* (see [`Bertrand_CITATION.cff`](Bertrand_CITATION.cff)) and *A
Structural Sieve for Goldbach's Conjecture*. No claim of a proof of Legendre's conjecture,
Goldbach's conjecture, or any exponent improvement to Baker–Harman–Pintz/Li is made or implied
anywhere in this repository: the formalization's value is making the logical status of each
result — closed, open, cited, or reduced to a named estimate — unambiguous and machine-checked
up to exactly that boundary.
