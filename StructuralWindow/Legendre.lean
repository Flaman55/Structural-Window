module

public import StructuralWindow.Core
public import StructuralWindow.Legendre.Basic
public import StructuralWindow.Legendre.Reframing
public import StructuralWindow.Legendre.SquareForm
public import StructuralWindow.Legendre.Covering
public import StructuralWindow.Legendre.Counting
public import StructuralWindow.Legendre.CoveredRun
public import StructuralWindow.Legendre.Jacobsthal
public import StructuralWindow.Legendre.SmallAnchors
public import StructuralWindow.Legendre.WidthLaw
public import StructuralWindow.Legendre.Legendre
public import StructuralWindow.Legendre.GeneralLaw
public import StructuralWindow.Legendre.Certificate
public import StructuralWindow.Legendre.Bridge

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Legendre — the coupled-window mechanism (method file)

Companion development to `structural_bertrand`. The aim is NOT to prove Legendre's conjecture
(open), but to formalize the *generalized* structural mechanism behind "there is a prime in
`(A, A+W]`", and to make the coupling between the window's **position/speed** and its **width**
explicit. Bertrand (`A=k`, `W=k`, `(n,2n]`) and Legendre (`A=k²`, `W=2k+1`, `(n²,(n+1)²]`) are
two settings of these coupled sliders.

**The mechanism itself — `coupledWindow`, `activeBase`, `isVoid`, `windowHasVoid`,
`prime_of_isVoid`, `activeBaseProd`, `WindowForcing`, `WidthLaw`, `GapCertificate`, `GeneralLaw`
— now lives in `StructuralWindow.Core`, the shared class every method (Bertrand, Legendre,
Baker–Harman–Pintz, Goldbach) runs.** This project supplies only Legendre's method-specific
content: the two window instances, the covering/counting/run/Jacobsthal apparatus that measures
them, the small-anchor closure, and the two corollary extractions (`bertrandLaw`/`legendreLaw`
in `WidthLaw`, `bertrand_of_generalLaw`/`legendreConjecture_of_generalLaw` in `GeneralLaw`) that
read Bertrand and Legendre off the class-level `GeneralLaw`.

## Two determinisms

* **Base determinism (self-containment):** every composite in the window is built entirely from
  the base; reach `2·Pmax`. Marks the window.
* **Generative determinism (void ⟺ prime):** the sieve decides primality; reach the square
  scale `(Pmax, Pmax²)`. Inside it, a void is prime. (`StructuralWindow.prime_of_isVoid`.)

## Modules

* `Basic`      — the two window instances specific to this method: `bertrandWindow`,
                 `legendreWindow` (both built from `StructuralWindow.coupledWindow`).
* `Reframing`  — Legendre as Bertrand narrowed from the left: `legendreWindow_narrowed`,
                 `legendreWindow_subset_doubling` (Legendre ⊆ same-top doubling window).
* `Covering`   — the covering / void duality (`windowHasVoid ↔ ¬ windowCovered`), decidable, so
                 concrete windows are settled by evaluation.
* `Counting`   — the atom in counting form: `windowHasVoid ↔ coveredCount < W`.
* `CoveredRun` — the *local* forcing quantity: longest covered run inside the window; stays small
                 while the width grows (the coupled window loosens). Corrects the global-`g` picture.
* `Jacobsthal` — the structural floor `g(M)` (computable); small active-ring values `g(6)=4`,
                 `g(30)=6`, `g(210)=10`, `g(2310)=14`, matching `structural_bertrand`.
* `SmallAnchors` — the anchor experiment closed: every window of width `g(M)` contains an
                 `M`-coprime, for anchors `3,5,7,11` (decidable core + periodic lift).
* `WidthLaw`   — Bertrand's and Legendre's width laws, evaluated against the class-level
                 `GapCertificate`. Bertrand's law closed to infinity (via Mathlib); Legendre's is
                 open.
* `Legendre`   — the instances: `LegendreVoid n`, `LegendreConjecture` (target, open),
                 `exists_prime_between_squares` (void ⟹ prime between squares), and the concrete
                 windows including the crossover `n = 42`.
* `GeneralLaw` — the two corollary extractions from the class-level `GeneralLaw`:
                 `legendreConjecture_of_generalLaw`, `bertrand_of_generalLaw`.
* `Certificate` — Legendre and Bertrand as two evaluations of the class-level `WindowForcing`;
                 Legendre is a by-product, not the aim.
* `Bridge`     — the existential entry point: `prime ⟹ void` and `generalLaw_of_shortInterval`.
                 Plug in any short-interval prime-existence result and the whole mechanism closes.

## Structure of the development

1. **Structural forcing (Jacobsthal floor).** `W > g(M)` for `M = ∏(active rings ≤ √top)`
   forces a void — via CRT, no analytic input.
2. **Small active-ring sets** by `decide +kernel` (anchor `3,5,7` → `g = 4,6,10`): the pattern
   `windowHasVoid ⟺ W > g(active primorial)` (the same `g(30),g(210),g(2310)` as Bertrand).
3. **Instances and the crossover.** Bertrand forced at all scales; Legendre forced for `n ≤ 41`,
   first failure `n = 42`, window `(1764, 1849]`, where `g(M)` overtakes the width `2n+1`.
4. **The certificate.** The swappable inequality `g(∏ p≤√T) < 2√T` for all `T` — OPEN, since the
   Jacobsthal floor outgrows the width; this is the frontier the mechanism localizes.
-/
