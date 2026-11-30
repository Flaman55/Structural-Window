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

The window form of Bertrand's postulate, the Legendre and short-interval width laws (with the
Baker–Harman–Pintz, Huxley, Ingham and Hoheisel exponents as cited hypotheses) and further
finite and structural results are formalized in `StructuralWindow/`; they are not advertised.

## Fidelity

`Submission.nextAnchor` returns `2P` on an empty window; the window `(P, 2P]` is nonempty for
`P ≥ 1` by Bertrand's postulate, so the default is never used along the cascade. In statement 1,
`Real.log n ^ d` is a real power of `log n ≥ log 4 > 0`. Evenness is Mathlib's `Even`.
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
