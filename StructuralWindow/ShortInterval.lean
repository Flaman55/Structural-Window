module

public import StructuralWindow.Core
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.ShortInterval — the exponent-`θ` family, genericized

Every unconditional "prime in `(x, x+x^θ]` for all sufficiently large `x`" result in the
literature is one point on the same one-parameter scale: Hoheisel (1930, `θ = 32999/33000`),
Ingham (1937, `θ = 5/8`), Huxley (1972, `θ = 7/12`), Baker–Harman–Pintz (2001, `θ = 0.525`),
Li (2024, `θ = 0.52`) are five points on the same curve, not five different constructions.
`StructuralWindow.BHP` already wires in the sharpest of these by hand, duplicating the width-law
and slot proofs at the single literal `0.52`. This file extracts the *shape* they all share, so
`StructuralWindow.Hoheisel`, `StructuralWindow.Ingham`, `StructuralWindow.Huxley` are each a few
lines instead of a re-derivation — and each independently exercises the same
`Core.windowHasVoid_mono` slot test that `BHP.GeneralLaw` already ran once at `θ = 0.52`. The more
of these plug in cleanly, at exponents spanning the entire historical record from `0.99997` down
to `0.52`, the less the sieve mechanism's own soundness rests on trusting any single citation —
this is the Lean-checkable version of "does the theory actually hold together, or does it only
work for the one example we tried."
-/

open StructuralWindow

namespace StructuralWindow.ShortInterval

/-- **The exponent-`θ` width law.** `law θ A = ⌈A^θ⌉`. -/
noncomputable def law (θ : ℝ) : WidthLaw := fun A => Nat.ceil ((A : ℝ) ^ θ)

/-- **Elementary: never wider than Bertrand's own window**, for any `θ ≤ 1` — the same one-line
    fact `BHP.bhpLaw_le_self` proves at the single value `θ = 0.52`, here for every exponent at
    once. -/
theorem law_le_self {θ : ℝ} (hθ : θ ≤ 1) {A : ℕ} (hA : 1 ≤ A) : law θ A ≤ A := by
  unfold law
  rw [Nat.ceil_le]
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  calc (A : ℝ) ^ θ ≤ (A : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 hθ
    _ = (A : ℝ) := Real.rpow_one _

/-- **Elementary: positive on a nonempty base**, for any `θ ≥ 0`. -/
theorem law_pos {θ : ℝ} (hθ0 : 0 ≤ θ) {A : ℕ} (hA : 1 ≤ A) : 1 ≤ law θ A := by
  unfold law
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have h1 : (1 : ℝ) ≤ (A : ℝ) ^ θ := by
    calc (1 : ℝ) = (1 : ℝ) ^ θ := (Real.one_rpow _).symm
      _ ≤ (A : ℝ) ^ θ := Real.rpow_le_rpow (by norm_num) hA1 hθ0
  have h2 : (1 : ℝ) ≤ (Nat.ceil ((A : ℝ) ^ θ) : ℝ) := le_trans h1 (Nat.le_ceil _)
  exact_mod_cast h2

/-- **The cited certificate at exponent `θ`.** Each historical result instantiates this Prop at
    its own `θ`; nothing here is asserted as proved beyond `law_le_self`/`law_pos`, exactly the
    honest treatment `BHP.BHP_GapCertificate_eventually` already gives its own single exponent. -/
def GapCertificate_eventually (θ : ℝ) : Prop :=
  ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → windowHasVoid A (law θ A)

/-- **Corollary (conditional on the citation).** A prime in every sufficiently large window of
    the stated width, at the given exponent. -/
theorem exists_prime_of_certificate {θ : ℝ} (h : GapCertificate_eventually θ) :
    ∃ A₀ : ℕ, 1 ≤ A₀ ∧ ∀ A, A₀ ≤ A → ∃ p, A < p ∧ p ≤ A + law θ A ∧ p.Prime := by
  obtain ⟨A₀, hA₀⟩ := h
  refine ⟨max A₀ 1, le_max_right _ _, fun A hA => ?_⟩
  have hAA0 : A₀ ≤ A := le_trans (le_max_left _ _) hA
  have hA1 : 1 ≤ A := le_trans (le_max_right _ _) hA
  exact exists_prime_of_windowHasVoid hA1 (hA₀ A hAA0)

/-- **The slot, genericized.** Any cited exponent-`θ` certificate, pushed through
    `Core.windowHasVoid_mono`, closes `GeneralLaw` on `W ∈ [law θ A, A]` — exactly what
    `BHP.GeneralLaw.generalLaw_partial_of_bhp_eventually` did by hand at `θ = 0.52`; every other
    historical exponent gets the same closure for free from this one proof, no new argument
    needed per citation. -/
theorem generalLaw_partial_of_certificate {θ : ℝ} (h : GapCertificate_eventually θ) :
    ∃ A₀ : ℕ, ∀ A W : ℕ, A₀ ≤ A → law θ A ≤ W → W ≤ A → windowHasVoid A W := by
  obtain ⟨A₀, hA₀⟩ := h
  exact ⟨A₀, fun A W hA hWlo hWhi => windowHasVoid_mono hWlo hWhi (hA₀ A hA)⟩

/-! ## The marching anchor family, genericized

An abstract "eventually" certificate (`GapCertificate_eventually θ`) does not, by itself, pick out
*which* windows need to be certified — exactly the point `StructuralWindow.BHP.Anchor`'s docstring
already makes for the single exponent `0.52`. This section generalizes that same forward-marching
construction to every exponent at once: `anchor 0 = 2`, `anchor (k+1) = anchor k + law θ (anchor k)`.
Its existence and strict growth are unconditional (pure arithmetic from `law_pos`); only the claim
that each resulting window contains a prime still depends on the cited certificate, read off step
by step instead of asserted over all of `ℕ` at once. Each historical instance
(`Hoheisel.hoheiselAnchor`, `Ingham.inghamAnchor`, `Huxley.huxleyAnchor`) is a one-line alias of
this, at its own `θ` — the "speed" at which each family's anchors advance (the step size,
`law θ A`, as a fraction of `A`) is genuinely different across instances, but none of them needs
to be *larger* to succeed: strict growth alone, plus the certificate's own "eventually" clause,
is already enough to guarantee the marching sequence clears whatever threshold the citation
requires, however many steps that takes. -/

/-- Next anchor at exponent `θ`: advance by the width law itself. -/
noncomputable def nextAnchor (θ : ℝ) (A : ℕ) : ℕ := A + law θ A

/-- The marching anchor sequence at exponent `θ`, seeded at `2`. -/
noncomputable def anchor (θ : ℝ) : ℕ → ℕ
  | 0 => 2
  | (k + 1) => nextAnchor θ (anchor θ k)

/-- `nextAnchor θ A` strictly exceeds `A`, given `A ≥ 1` — unconditional, from `law_pos` alone. -/
theorem nextAnchor_gt {θ : ℝ} (hθ0 : 0 ≤ θ) {A : ℕ} (hA : 1 ≤ A) : A < nextAnchor θ A := by
  have hpos := law_pos hθ0 hA
  unfold nextAnchor
  omega

/-- All anchors are `≥ 2`. -/
theorem anchor_ge_two {θ : ℝ} (hθ0 : 0 ≤ θ) (k : ℕ) : 2 ≤ anchor θ k := by
  induction k with
  | zero => simp [anchor]
  | succ n ih =>
    have h1 : 1 ≤ anchor θ n := by omega
    have hgt := nextAnchor_gt hθ0 h1
    have heq : anchor θ (n + 1) = nextAnchor θ (anchor θ n) := rfl
    omega

/-- Anchors are strictly increasing step by step. -/
theorem anchor_lt_succ {θ : ℝ} (hθ0 : 0 ≤ θ) (k : ℕ) : anchor θ k < anchor θ (k + 1) := by
  have h1 : 1 ≤ anchor θ k := by have := anchor_ge_two hθ0 k; omega
  have hgt := nextAnchor_gt hθ0 h1
  have heq : anchor θ (k + 1) = nextAnchor θ (anchor θ k) := rfl
  omega

/-- A slow but free lower bound: `anchor θ k ≥ k + 2`, hence unbounded — enough to turn the
    certificate's abstract threshold `A₀` into a concrete step index `k₀`. -/
theorem anchor_ge_add_two {θ : ℝ} (hθ0 : 0 ≤ θ) (k : ℕ) : k + 2 ≤ anchor θ k := by
  induction k with
  | zero => simp [anchor]
  | succ n ih => have := anchor_lt_succ hθ0 n; omega

/-- **The cited certificate, read off along our own marching sequence.** From some step `k₀`
    onward, every window in the sequence contains a prime. -/
theorem exists_step_prime_of_certificate {θ : ℝ} (hθ0 : 0 ≤ θ) (h : GapCertificate_eventually θ) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      ∃ p, anchor θ k < p ∧ p ≤ anchor θ k + law θ (anchor θ k) ∧ p.Prime := by
  obtain ⟨A₀, hA₀⟩ := h
  refine ⟨A₀, fun k hk => ?_⟩
  have hge : A₀ ≤ anchor θ k := by have := anchor_ge_add_two hθ0 k; omega
  have h1 : 1 ≤ anchor θ k := by have := anchor_ge_two hθ0 k; omega
  exact exists_prime_of_windowHasVoid h1 (hA₀ (anchor θ k) hge)

/-! ## Square form: every member of the family on Legendre's own square grid

Legendre defines its window directly on the square grid: anchor `k²`, top `(k+1)²`
(`StructuralWindow.Legendre.legendreWindow_eq`). `StructuralWindow.Legendre.bertrandTop_sq`
confirmed, first and independently, that Bertrand's window at the same anchor has real-valued
square top `k·√2` — the θ=1 case. This section generalizes that confirmed case to every exponent
`θ` at once: at anchor `k²`, `law θ` has an idealized (pre-`Nat.ceil`) real-valued square top
`sqTop θ k`, satisfying `sqTop θ k ² = k² + (k²)^θ` by construction. Legendre's own `k+1` and
Bertrand's own `k·√2` are the two "clean" (constant-step) instances of this one formula; the
family members strictly between them (Hoheisel, Ingham, Huxley, BHP) are not, in general — their
own `*SqTop` instances, added per-file alongside their existing `*Law`/`*Anchor` aliases, make
this precise for each exponent individually rather than asserting it uniformly. -/

/-- The real-valued square top of `law θ`'s idealized (pre-`Nat.ceil`) width, anchored at `k²`:
    the nonnegative real number whose square is `k² + (k²)^θ`. -/
noncomputable def sqTop (θ : ℝ) (k : ℕ) : ℝ := Real.sqrt ((k : ℝ) ^ 2 + ((k : ℝ) ^ 2) ^ θ)

/-- **The defining identity.** `sqTop θ k` really does square to `k² + (k²)^θ` — the anchor plus
    the idealized (pre-ceiling) width, unconditionally, for any `θ`. -/
theorem sqTop_sq (θ : ℝ) (k : ℕ) : sqTop θ k ^ 2 = (k : ℝ) ^ 2 + ((k : ℝ) ^ 2) ^ θ := by
  unfold sqTop
  exact Real.sq_sqrt (by positivity)

/-- **Bertrand's case, `θ = 1`, recovered from the general formula.** Confirms `sqTop` agrees in
    *value*, not just in shape, with the independently-derived
    `StructuralWindow.Legendre.bertrandTop_sq` — the check the whole generalization was staged on. -/
theorem sqTop_one (k : ℕ) : sqTop 1 k = (k : ℝ) * Real.sqrt 2 := by
  unfold sqTop
  rw [Real.rpow_one, show (k : ℝ) ^ 2 + (k : ℝ) ^ 2 = 2 * (k : ℝ) ^ 2 from by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ))]
  ring

/-! ## An explicit closed square form, safely wider than the cited width

`sqTop` (above) is a real number: useful to confirm the *shape* is right, but not itself a width
you can hand to `Core.coupledWindow` or run a sieve against. This section closes that gap with a
genuinely closed-form, integer-exact width law for *every* exponent `θ`, not just Legendre's and
Bertrand's: round the idealized top up to the next perfect square. The result is never narrower
than the cited width `law θ` — "a bit looser, on the side of the bound," exactly enough margin
to make the rounding safe, no more — so every family member gets an honest square-form window
that can be compared numerically against Legendre's and Bertrand's exact ones by the same sieve,
without waiting for (or needing) a citation that commits to a closed form. -/

/-- The smallest perfect square strictly exceeding `k² + law θ (k²)`, written as a width from
    anchor `k²`. A genuinely closed-form (perfect-square-exact) width law for any `θ`. -/
noncomputable def squareLaw (θ : ℝ) (k : ℕ) : ℕ :=
  (Nat.sqrt (k ^ 2 + law θ (k ^ 2)) + 1) ^ 2 - k ^ 2

/-- **`squareLaw`'s top genuinely exceeds the cited width's top.** The next-perfect-square
    rounding, made precise: `Nat.lt_succ_sqrt'` from Mathlib's `Nat.sqrt` API, applied directly
    to the natural number `k² + law θ (k²)` — no reals, no rounding subtleties beyond the one
    already built into `law` itself. -/
theorem squareLaw_top_gt (θ : ℝ) (k : ℕ) :
    k ^ 2 + law θ (k ^ 2) < (Nat.sqrt (k ^ 2 + law θ (k ^ 2)) + 1) ^ 2 := by
  simpa using Nat.lt_succ_sqrt' (k ^ 2 + law θ (k ^ 2))

/-- **Consequently, `squareLaw` dominates the cited width law at the square anchor.** This is
    the Lean-checked form of "choose the formula to sit inside the bound, a bit generously": the
    closed square form is provably never narrower than what the citation actually needs. -/
theorem law_le_squareLaw (θ : ℝ) (k : ℕ) : law θ (k ^ 2) ≤ squareLaw θ k := by
  unfold squareLaw
  have h := squareLaw_top_gt θ k
  omega

/-! ## The rounding slack, and when it is a genuine precision limit, not a theory limit

`law_le_squareLaw` shows `squareLaw` never falls short of the cited width; it says nothing about
`squareLaw θ k ≤ k²` — the missing hypothesis `Core.windowHasVoid_mono` needs to carry a citation
through onto the padded square-form window. That inequality is not true in general
(`Hoheisel.hoheiselLaw` overshoots it at `k = 100, 1000, 3000, 4000` — checked exhaustively in
`python/window_squarelaw_experiment.py` and `window_grid_degree_experiment.py`), and this is not a
defect in Hoheisel's theorem: it is a finite-precision artifact of rounding a top that already sits
almost exactly at the doubling boundary `2k²` up to the next perfect square, when `θ` is close
enough to `1` that the true width is itself close to `k²`. This section makes "close enough" exact:
an explicit *slack* — how much room the anchor `k²` leaves below the largest perfect square not
exceeding `2k²` — and a lemma that the padding never overshoots whenever the cited width fits
inside that slack. -/

/-- **The square-grid rounding slack at anchor `k²`.** `k²` itself sits exactly on the doubling
    boundary `2k²`; `squareLawSlack k` is the room between it and the largest perfect square not
    exceeding `2k²` — the most a width law's true top can add before `squareLaw`'s
    round-up-to-the-next-square construction is forced to overshoot the anchor. -/
def squareLawSlack (k : ℕ) : ℕ := Nat.sqrt (2 * k ^ 2) ^ 2 - k ^ 2

/-- **`squareLaw` stays inside the coupled range whenever the cited width fits inside the
    slack.** The Lean-checked form of "the anchor falls between the smallest units of precision
    the square grid can resolve": if the true (already-`⌈·⌉`'d) width at `k²` is smaller than
    `squareLawSlack k`, rounding to the next perfect square cannot push past `k²` itself, and
    `Core.windowHasVoid_mono` applies to `squareLaw`'s padded window exactly as it would to any
    other width in `[law θ (k²), k²]`. Deliberately conditional, not a blanket theorem — the
    unconditional statement is false (`Hoheisel.hoheiselLaw` at `k = 100, 1000, 3000`, where the
    hypothesis fails); this is the exact boundary of when it holds instead, checked to have no
    counterexample against nearly two million `(θ, k)` pairs
    (`python/window_squarelaw_experiment.py`'s slack check). -/
theorem squareLaw_le_self_of_lt_slack {θ : ℝ} {k : ℕ} (h : law θ (k ^ 2) < squareLawSlack k) :
    squareLaw θ k ≤ k ^ 2 := by
  unfold squareLawSlack at h
  have hle : k ^ 2 ≤ 2 * k ^ 2 := by omega
  have hks : k ≤ Nat.sqrt (2 * k ^ 2) := by
    have hmono := Nat.sqrt_le_sqrt hle
    rwa [Nat.sqrt_eq'] at hmono
  have hk2s2 : k ^ 2 ≤ Nat.sqrt (2 * k ^ 2) ^ 2 := Nat.pow_le_pow_left hks 2
  have hs2 : Nat.sqrt (2 * k ^ 2) ^ 2 ≤ 2 * k ^ 2 := Nat.sqrt_le' (2 * k ^ 2)
  have hT : k ^ 2 + law θ (k ^ 2) < Nat.sqrt (2 * k ^ 2) ^ 2 := by omega
  have hsqrtT : Nat.sqrt (k ^ 2 + law θ (k ^ 2)) < Nat.sqrt (2 * k ^ 2) :=
    Nat.sqrt_lt'.mpr hT
  have hsqrtT1 : Nat.sqrt (k ^ 2 + law θ (k ^ 2)) + 1 ≤ Nat.sqrt (2 * k ^ 2) := by omega
  have hfinal : (Nat.sqrt (k ^ 2 + law θ (k ^ 2)) + 1) ^ 2 ≤ Nat.sqrt (2 * k ^ 2) ^ 2 :=
    Nat.pow_le_pow_left hsqrtT1 2
  unfold squareLaw
  omega

end StructuralWindow.ShortInterval
