module

public import Mathlib

/-!
# Advertised statements

This file is the small, trusted surface a reader should audit. It imports only Mathlib, defines
every object it uses, and leaves each proof as `sorry`; `Solution.lean` repeats the definitions
verbatim and proves the statements.

## What the work is

The Structural Window reads a prime in an interval `(A, A + W]` and a Goldbach representation of
an even number as two readouts of one object: a window over the prime base below it. The
multiplicative readout asks which positions of the window survive the base; the additive readout
asks which even positions are sums of two elements of the base. On the additive side the base is
self-contained exactly up to `B + 3` (an even `n ≤ B + 3` never needs a summand above `B`), and
the bases are advanced by the Bertrand cascade `anchor (k + 1) = largest prime in
(anchor k, 2·anchor k]`. The statements below are the parts of this program that are proved; the
open estimates are named as hypotheses or left as the explicit right-hand sides of
equivalences.

## Statements

1. `Submission.smallWitness_of_witnessStepBound` (conditional on the named hypothesis
   `Submission.WitnessStepBound`): a Goldbach witness bounded polynomially in the cascade step
   `k` is bounded by `C · (log n)^d` in the size of `n`. The hypothesis itself asserts the
   existence of Goldbach representations, so Goldbach is not deduced from anything weaker; the
   content is the transfer from step-indexed to size-indexed bounds. It needs a geometric lower
   bound on the cascade, which is proved here unconditionally with the explicit ratio `41/40`
   (`StructuralWindow.Goldbach.anchorGeometricRate_41_40`) from an elementary Chebyshev-type
   estimate `θ(40j) - θ(21j) > 0` for large `j`. That bound is not advertised: the cascade is
   OEIS A006992 (Bertrand primes), sharper classical estimates give larger ratios, and with the
   Prime Number Theorem the ratio tends to `2`. Any ratio `> 1` suffices here. Neither
   witness bound is proved.
2. `Submission.goldbach_iff_forall_edgeCovered`: Goldbach's conjecture is equivalent to the
   coverage of every Goldbach edge `[4, B + 3]` by the base `≤ B`.
3. `Submission.edgeCovered_next_iff`: across consecutive primes `r < s` the edge propagates if
   and only if the even targets strictly between `r + 3` and `s + 3` are sums of two primes
   `≤ r`. The prime `s` arrives too late to help any of them, and the pair `s + 3` covers the
   new edge itself.
4. `Submission.small_gap_layer_covered` (unconditional): if the gap `s - r` is at most `6`, the
   newly exposed targets are covered, since the offsets `3, 5, 7` are prime. Statements 2–4
   together reduce Goldbach to the layers opened by gaps of at least `8`.
5. `Submission.goldbach_of_shiftedWindowBound` (conditional on the named hypothesis
   `Submission.ShiftedWindowBound C`): on a layer, a target `r + c` is reached by a step `k` down
   the base with `r - k` and `c + k` both prime. If every such target has a step `k ≤ C·(log r)²`,
   Goldbach's conjecture follows. Because the hypothesis gives every layer target a
   representation, it contains Goldbach; the theorem shows that one local, measurable bound per
   prime gap is enough, with no cascade.
6. `Submission.gap_below_le_of_shiftedWindowBound`: the hypothesis of statement 5 also bounds
   every prime gap `r - r'` below a prime `r` whose next gap is at least `8` by `C·(log r)²`,
   a bound of Cramér's order. This records how strong the open estimate is.
7. `Submission.no_uniform_depth` (unconditional): for every `K` there are arbitrarily large primes
   `r`, followed by a gap of at least `8`, whose layer target `r + 9` has no step `k ≤ K`. Any
   bound on the first step must therefore grow with `r`. The proof assigns each position its own
   prime modulus, combines the conditions by the Chinese remainder theorem, and takes primes in the
   resulting class by Dirichlet's theorem (as proved in Mathlib).
8. `Submission.goldbach_rep_iff_residue`: past the midpoint the partner of a prime `q` is the
   remainder `n % q`; an even `n` is a sum of two primes exactly when `n / 2` is prime or some prime
   `q` with `q ≤ n < 2q` leaves a prime remainder `n % q`.

The window form of Bertrand's postulate, the Legendre and short-interval width laws (with the
Baker–Harman–Pintz, Huxley, Ingham and Hoheisel exponents as cited hypotheses) and further
finite and structural results are formalized in `StructuralWindow/`; they are not advertised.

## Fidelity

`Submission.nextAnchor` returns `2P` on an empty window; the window `(P, 2P]` is nonempty for
`P ≥ 1` by Bertrand's postulate, so the default is never used along the cascade. In statement 1,
`Real.log n ^ d` is a real power of `log n ≥ log 4 > 0`. Evenness is Mathlib's `Even`. In
`Submission.ShiftedWindowBound` and statements 6 and 7, consecutive primes `r < s` are expressed by
the hypothesis that every prime above `r` is at least `s`, and oddness of the offset `c` by
`c % 2 = 1`; `Real.log r ^ 2` is a natural-number power.
-/

/-! ## Definitions -/

/-- The next anchor of the Bertrand cascade: the largest prime in `(P, 2P]`, or `2P` if there is
none (there always is one, by Bertrand's postulate). -/
@[expose] public def Submission.nextAnchor (P : ℕ) : ℕ :=
  ((Finset.Ico (P + 1) (2 * P + 1)).filter Nat.Prime).max.getD (2 * P)

/-- The Bertrand cascade: `anchor 0 = 2` and `anchor (k + 1) = nextAnchor (anchor k)`, so
`2, 3, 5, 7, 13, 23, 43, 83, …`. -/
@[expose] public def Submission.anchor : ℕ → ℕ
  | 0 => 2
  | (k + 1) => Submission.nextAnchor (Submission.anchor k)

/-- The Goldbach edge of a base `B`: every even `n` with `4 ≤ n ≤ B + 3` is a sum of two primes,
both at most `B`. -/
@[expose] public def Submission.edgeCovered (B : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ B + 3 → Even n →
    ∃ p q : ℕ, p ≤ B ∧ q ≤ B ∧ p.Prime ∧ q.Prime ∧ p + q = n

/-- The step-indexed witness bound: on the `k`-th segment `(2·anchor k, 2·anchor (k+1)]` of the
cascade, every even target has a Goldbach representation with one summand at most
`D·(k + 1)^d`. -/
@[expose] public def Submission.WitnessStepBound : Prop :=
  ∃ D d : ℝ, 0 < D ∧ 0 < d ∧ ∀ k n : ℕ, 2 * Submission.anchor k < n →
    n ≤ 2 * Submission.anchor (k + 1) → Even n →
      ∃ p q : ℕ, (p : ℝ) ≤ D * ((k : ℝ) + 1) ^ d ∧ p.Prime ∧ q.Prime ∧ p + q = n

/-- The shifted-window bound with constant `C`: for consecutive primes `3 ≤ r < s` and every odd
offset `3 ≤ c ≤ s - r + 1` of the layer they expose, some step `k ≤ C · (log r)²` with
`k ≤ r - c` makes both `r - k` and `c + k` prime. -/
@[expose] public def Submission.ShiftedWindowBound (C : ℝ) : Prop :=
  ∀ r s c : ℕ, 3 ≤ r → r.Prime → s.Prime → r < s → (∀ t : ℕ, t.Prime → r < t → s ≤ t) →
    3 ≤ c → c ≤ s - r + 1 → c % 2 = 1 →
      ∃ k : ℕ, (k : ℝ) ≤ C * Real.log r ^ 2 ∧ k ≤ r - c ∧ (r - k).Prime ∧ (c + k).Prime

/-! ## Results -/

/-- **Moving ceiling.** A witness bound polynomial in the cascade step gives a witness bound
polylogarithmic in `n`. -/
public theorem Submission.smallWitness_of_witnessStepBound (h : Submission.WitnessStepBound) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ n : ℕ, 4 ≤ n → Even n →
      ∃ p q : ℕ, (p : ℝ) ≤ C * Real.log n ^ d ∧ p.Prime ∧ q.Prime ∧ p + q = n := by
  sorry

/-- **Goldbach as coverage of every Goldbach edge.** -/
public theorem Submission.goldbach_iff_forall_edgeCovered :
    (∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ↔
      ∀ B : ℕ, 2 ≤ B → Submission.edgeCovered B := by
  sorry

/-- **Edge propagation across consecutive primes.** -/
public theorem Submission.edgeCovered_next_iff {r s : ℕ} (hr : 3 ≤ r) (hs : s.Prime)
    (hrs : r < s) (hgap : ∀ t : ℕ, t.Prime → r < t → s ≤ t) :
    Submission.edgeCovered s ↔
      Submission.edgeCovered r ∧
        ∀ n : ℕ, r + 3 < n → n < s + 3 → Even n →
          ∃ p q : ℕ, p ≤ r ∧ q ≤ r ∧ p.Prime ∧ q.Prime ∧ p + q = n := by
  sorry

/-- **Small gaps propagate unconditionally.** -/
public theorem Submission.small_gap_layer_covered {r s n : ℕ} (hr : 3 ≤ r) (hrp : r.Prime)
    (hs : s.Prime) (hrs : r < s) (hgap : ∀ t : ℕ, t.Prime → r < t → s ≤ t)
    (hsmall : s ≤ r + 6) (hlow : r + 2 < n) (hhigh : n ≤ s + 2) (heven : Even n) :
    ∃ p q : ℕ, p ≤ r ∧ q ≤ r ∧ p.Prime ∧ q.Prime ∧ p + q = n := by
  sorry

/-- **The shifted-window bound implies Goldbach.** -/
public theorem Submission.goldbach_of_shiftedWindowBound {C : ℝ}
    (h : Submission.ShiftedWindowBound C) :
    ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  sorry

/-- **The shifted-window bound contains a gap bound.** -/
public theorem Submission.gap_below_le_of_shiftedWindowBound {C : ℝ}
    (h : Submission.ShiftedWindowBound C) {r' r s : ℕ} (hr : 3 ≤ r) (hrp : r.Prime)
    (hs : s.Prime) (hr' : r' < r) (hgap' : ∀ t : ℕ, t.Prime → r' < t → r ≤ t) (hrs : r < s)
    (hgap : ∀ t : ℕ, t.Prime → r < t → s ≤ t) (h8 : r + 8 ≤ s) :
    ((r - r' : ℕ) : ℝ) ≤ C * Real.log r ^ 2 := by
  sorry

/-- **No uniform depth.** -/
public theorem Submission.no_uniform_depth (K n : ℕ) :
    ∃ r : ℕ, n < r ∧ r.Prime ∧ (∀ t : ℕ, t.Prime → r < t → r + 8 ≤ t) ∧
      ∀ k : ℕ, k ≤ K → ¬ ((r - k).Prime ∧ (9 + k).Prime) := by
  sorry

/-- **Goldbach in residue form.** -/
public theorem Submission.goldbach_rep_iff_residue (n : ℕ) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ↔
      (∃ q : ℕ, q.Prime ∧ q ≤ n ∧ n < 2 * q ∧ (n % q).Prime) ∨
        (∃ q : ℕ, q.Prime ∧ 2 * q = n) := by
  sorry
