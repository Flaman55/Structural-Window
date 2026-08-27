import StructuralWindow.Cascade
import StructuralWindow.Goldbach.SmallWitness

/-!
# StructuralWindow.Goldbach — MovingCeiling (technique from `RamanujanNested/PrimeChain.lean`)

A correction of the frame (Artur, after showing `PrimeChain.lean` from the Ramanujan
project): `SmallWitness` was trying a single GLOBAL `(C, k)` for all `n` at once — this is
exactly the same mistake that `Bounds.lean`'s FIXED ceiling `A` made for an unbounded
sequence of coefficients. `PrimeChain.lean` fixed this by replacing the fixed ceiling with a
MOVING ceiling `A·rⁱ`, depending on the recursion depth `i`, and closing to a constant only
at the top (`i = 0`).

This file does the same thing for the Goldbach witness, splitting `SmallWitness` into two
independent, separately measurable pieces — exactly like `PrimeChain.lean` (Step 1: base
growth via Bertrand; Steps 3-4: the moving ceiling that closes the recursion):

1. `WitnessStepBound` — a moving ceiling indexed by the CASCADE STEP NUMBER `k` (not
   directly by `n`): the witness within window segment `k` is bounded polynomially in `k`.
   Measured (Python, `witness_scan.py`): degree ~2, constant `D ≈ 3`, no exception up to
   `k = 26` (base ≈ 81,600,000).

2. `AnchorDoublingRate` — a lower bound on the anchors' growth rate: `anchor(k) ≥ c·2^k`.
   Bertrand only gives an UPPER bound (`anchor(k+1) ≤ 2·anchor(k)`) — which works in the
   WRONG direction for translating "step k" → "log n". A lower bound is needed. Measured:
   the ratio `anchor(k+1)/anchor(k)` converges EXACTLY to `2.000` (not to `1`) from k≈16
   onward — a strong signal that `anchor(k) ~ c·2^k`. This is a fact about gaps between
   primes (the largest prime in `(x, 2x]` is asymptotically close to `2x`, because the gaps
   are `o(x)`) — a consequence of the Prime Number Theorem, NOT of Bertrand alone. A much
   weaker and more standard tool than the original Goldbach density problem -- not even
   Baker-Harman-Pintz-grade results are needed, the classical `o(x)` suffices.

**Direction of the translation (important, because it is easy to mix up):** from
`top k < n` (a lower bound on `n` from being in the segment) and `AnchorDoublingRate`
applied at INDEX `k` (not `k+1`) we get `n > 2·anchor(k) ≥ 2c·2^k`, i.e. `2^k < n/(2c)`,
i.e. an **upper** bound on `k` in terms of `log n`. This is the opposite direction from
what Bertrand's upper bound gives — which is why a separate, LOWER bound on anchor growth
is needed.

## Status

`WitnessStepBound` and `AnchorDoublingRate` are measured computationally, NOT proved — these
are precisely named, narrowed-down statements replacing the nebulous `SmallWitness`. The
bridge (`smallWitness_of_stepBound_and_doublingRate`) HAS a full proof attempt (not
`sorry`) — pure real analysis: `exists_step_containing` (in `Constructive.lean`, proved
without `sorry` directly from the definition of `nextAnchor` via Bertrand) gives the step
`k` containing `n`; then `n > top k` and `AnchorDoublingRate` at index `k` give
`2^(k+1) < n/c`, the logarithm turns this into the upper bound `k+1 < C₃·log n`, and raising
to the power `d` closes `SmallWitness`.

**Honestly about certainty:** this is the only file in the project written WITHOUT access
to the Lean compiler in this session (no `lake` in the Cowork sandbox) — unlike
`Constructive.lean` and `SmallWitness.lean` (simple definitions, built cleanly on the first
try), this is a multi-step real analysis (`Real.log`, `Real.rpow`, `Finset.max'`/`WithBot`)
with a real risk of small mismatches in Mathlib lemma names. Run `lake build` and paste the
FULL error if something fails to build — I will fix it precisely, not blindly.
-/

open StructuralWindow

namespace StructuralWindow.Goldbach

/-- **Step 1 (moving ceiling indexed by cascade step number).** The witness within window
    segment `k` bounded polynomially in `k` — measured: degree `d ≈ 2`, constant `D ≈ 3`, no
    exception up to `k = 26`. The analogue of `rollUp_geomBounded`'s moving ceiling `A·rⁱ`,
    here with a polynomial instead of an exponent (because this is a discrete existence
    problem, not a continuous analytic recursion). -/
def WitnessStepBound : Prop :=
  ∃ D d : ℝ, 0 < D ∧ 0 < d ∧ ∀ k n : ℕ, top k < n → n ≤ top (k + 1) → Even n →
    ∃ p q : ℕ, (p : ℝ) ≤ D * ((k : ℝ) + 1) ^ d ∧ p.Prime ∧ q.Prime ∧ p + q = n

/-- **Step 2 (lower anchor-doubling rate).** `anchor(k) ≥ c·2^k` — a lower bound, the
    analogue of `nth_prime_le_four_pow` but in the OPPOSITE direction (here a lower bound is
    needed, not an upper one). Measured: the ratio of consecutive anchors converges to
    exactly `2.000`. A fact about gaps between primes (a consequence of PNT), NOT of
    Bertrand alone. -/
def AnchorDoublingRate : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * 2 ^ k ≤ (anchor k : ℝ)

/-- **Bridge (to be closed).** Both steps together turn a "ceiling by cascade depth" into a
    "ceiling by the log of the number's size" — exactly the same maneuver as in
    `PrimeChain.lean`, except there the result concerned a sequence's convergence, here it
    concerns the existence of a witness. Sketch: for a given `n`, find the step `k` with
    `top k < n ≤ top (k+1)` (it exists because `top` is unbounded -- from
    `AnchorDoublingRate`); from `top k < n` and `AnchorDoublingRate` at index `k` obtain
    `k < log₂(n) + O(1)`; substitute into `WitnessStepBound`. -/
theorem smallWitness_of_stepBound_and_doublingRate
    (hstep : WitnessStepBound) (hdouble : AnchorDoublingRate) : SmallWitness := by
  obtain ⟨D, d, hD, hd, hw⟩ := hstep
  obtain ⟨c, hc, hlb⟩ := hdouble
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6 : (0 : ℝ) < Real.log 6 := Real.log_pos (by norm_num)
  set K : ℝ := -Real.log c / Real.log 2 with hK
  set C3 : ℝ := 1 / Real.log 2 + max K 0 / Real.log 6 with hC3
  have hC3pos : 0 < C3 := by
    rw [hC3]
    have h1 : 0 < 1 / Real.log 2 := div_pos one_pos hlog2
    have h2 : 0 ≤ max K 0 / Real.log 6 := div_nonneg (le_max_right _ _) (le_of_lt hlog6)
    linarith
  set C : ℝ := max (D * C3 ^ d) (2 / (Real.log 4) ^ d) with hC
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hCpos : 0 < C := by
    have h1 : 0 < D * C3 ^ d := mul_pos hD (Real.rpow_pos_of_pos hC3pos d)
    exact lt_max_of_lt_left h1
  refine ⟨C, d, hCpos, hd, ?_⟩
  intro n hn4 hne
  rcases eq_or_lt_of_le hn4 with heq | hgt
  · -- n = 4: witness 2 + 2, covered by the second term of the maximum in C
    refine ⟨2, 2, ?_, Nat.prime_two, Nat.prime_two, by omega⟩
    have hCge : 2 / (Real.log 4) ^ d ≤ C := le_max_right _ _
    have h4 : (n : ℝ) = 4 := by exact_mod_cast heq.symm
    rw [h4]
    have hlog4d : 0 < (Real.log 4) ^ d := Real.rpow_pos_of_pos hlog4 d
    calc (2 : ℝ) = (2 / (Real.log 4) ^ d) * (Real.log 4) ^ d := by field_simp
      _ ≤ C * (Real.log 4) ^ d := by
          apply mul_le_mul_of_nonneg_right hCge (le_of_lt hlog4d)
  · -- n > 4: cascade step + log conversion
    obtain ⟨k, hlo, hhi⟩ := exists_step_containing hgt
    obtain ⟨p, q, hple, hp, hq, hpq⟩ := hw k n hlo hhi hne
    have hn6 : (6 : ℕ) ≤ n := by
      have hmod := Nat.even_iff.mp hne
      omega
    -- Step A: n > 2·c·2^k, i.e. 2^(k+1) < n / c
    have htopk : (top k : ℝ) < (n : ℝ) := by exact_mod_cast hlo
    have htopeq : (top k : ℝ) = 2 * (anchor k : ℝ) := by
      unfold top; push_cast; ring
    have hlbk := hlb k
    have hstep1 : c * 2 ^ (k + 1) < (n : ℝ) := by
      have : c * 2 ^ (k + 1) = 2 * (c * 2 ^ k) := by ring
      rw [this]
      calc 2 * (c * 2 ^ k) ≤ 2 * (anchor k : ℝ) := by linarith [hlbk]
        _ = (top k : ℝ) := htopeq.symm
        _ < (n : ℝ) := htopk
    have hcpow_pos : (0:ℝ) < c * 2 ^ (k+1) := by positivity
    have hn_pos : (0:ℝ) < (n:ℝ) := by
      have : (0:ℕ) < n := by omega
      exact_mod_cast this
    -- Step B: transition to logarithms
    have hlogstep : Real.log (c * 2 ^ (k + 1)) < Real.log n :=
      Real.log_lt_log hcpow_pos hstep1
    have hlogexpand : Real.log (c * 2 ^ (k + 1)) = Real.log c + (k + 1) * Real.log 2 := by
      rw [Real.log_mul (ne_of_gt hc) (by positivity), Real.log_pow]
      push_cast; ring
    have hkbound : ((k : ℝ) + 1) * Real.log 2 < Real.log n - Real.log c := by
      rw [hlogexpand] at hlogstep; linarith
    have hkbound' : (k : ℝ) + 1 < Real.log n / Real.log 2 + K := by
      have heq : Real.log n / Real.log 2 + K = (Real.log n - Real.log c) / Real.log 2 := by
        rw [hK]; ring
      rw [heq, lt_div_iff₀ hlog2]
      linarith [hkbound]
    -- Step C: log n / log 2 + K ≤ C3 * log n for n ≥ 6
    have hlogn6 : Real.log 6 ≤ Real.log n := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hn6
    have hlognpos : 0 < Real.log n := lt_of_lt_of_le hlog6 hlogn6
    have hKterm : K ≤ (max K 0 / Real.log 6) * Real.log n := by
      rcases le_or_lt K 0 with hK0 | hK0
      · have h1 : (0:ℝ) ≤ (max K 0 / Real.log 6) * Real.log n := by positivity
        linarith
      · have hmaxK : max K 0 = K := max_eq_left (le_of_lt hK0)
        rw [hmaxK]
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog6]
        nlinarith [hlogn6]
    have hC3bound : Real.log n / Real.log 2 + K ≤ C3 * Real.log n := by
      have hexpand : C3 * Real.log n
          = Real.log n / Real.log 2 + (max K 0 / Real.log 6) * Real.log n := by
        rw [hC3]; ring
      rw [hexpand]
      linarith [hKterm]
    have hkfinal : (k : ℝ) + 1 < C3 * Real.log n := lt_of_lt_of_le hkbound' hC3bound
    have hkfinal' : (k : ℝ) + 1 ≤ C3 * Real.log n := le_of_lt hkfinal
    -- Step D: raise to the power d and return to the witness
    have hCln_nonneg : 0 ≤ C3 * Real.log n := by positivity
    have hpowbound : ((k : ℝ) + 1) ^ d ≤ (C3 * Real.log n) ^ d :=
      Real.rpow_le_rpow (by positivity) hkfinal' (le_of_lt hd)
    have hmulrpow : (C3 * Real.log n) ^ d = C3 ^ d * (Real.log n) ^ d :=
      Real.mul_rpow (le_of_lt hC3pos) (le_of_lt hlognpos)
    have hCbound : D * C3 ^ d ≤ C := le_max_left _ _
    refine ⟨p, q, ?_, hp, hq, hpq⟩
    calc (p : ℝ) ≤ D * ((k : ℝ) + 1) ^ d := hple
      _ ≤ D * (C3 * Real.log n) ^ d := by
          apply mul_le_mul_of_nonneg_left hpowbound (le_of_lt hD)
      _ = D * C3 ^ d * (Real.log n) ^ d := by rw [hmulrpow]; ring
      _ ≤ C * (Real.log n) ^ d := by
          apply mul_le_mul_of_nonneg_right hCbound
          positivity

/-! ## Generalized bridge: any fixed rate `r ∈ (1, 2]`, not just `r = 2`

Investigation (this session) found that the literal `AnchorDoublingRate` (`c·2^k`) needs
`nextAnchor(P)` to approach `2P` *additively* (prime-gap `o(P)`), i.e. Prime-Number-Theorem-level
input — not available in Mathlib at the pinned `v4.14.0` (checked directly: no
`PrimeNumberTheorem`-shaped file, even at current `master`). No amount of refining a *fixed*
elementary Chebyshev–Sylvester scheme closes that gap: a fixed scheme always yields a fixed ratio
`r < 2` forever, and `r^k / 2^k → 0` for any such fixed `r`, however close to `2`.

What the bridge's proof actually uses about the rate is only that `top k < n` plus a lower bound
on `anchor k` converts into an upper bound on `k` in terms of `log n` — this works for *any* fixed
`r ∈ (1, 2]`, not just `r = 2` (the `≤ 2` side is needed once, to bound `r · anchor k ≤ top k`).
`AnchorRatio.nextAnchor_ge_ratio` supplies exactly such an `r` (`41/40`), built unconditionally
from the ν₂ Chebyshev–Sylvester scheme (`PsiLowerBound`, `PrimePowerGap`, `PrimeWindow`) — this is
the version of the bridge that closes with work already done in this project. -/

/-- **Generalized Krok 2**: `anchor(k) ≥ c·r^k` for a *fixed* `r ∈ (1, 2]` — the achievable
    substitute for `AnchorDoublingRate` (`r = 2` exactly, which needs PNT-strength input). -/
def AnchorGeometricRate (r : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * r ^ k ≤ (anchor k : ℝ)

/-- **Generalized bridge.** Identical proof shape to `smallWitness_of_stepBound_and_doublingRate`,
    with `Real.log 2` → `Real.log r` and `2^k` → `r^k` at every rate-related spot; the window
    identity `top k = 2 · anchor k` and the `n = 4` base case are untouched (structural, not
    rate-related). The one genuinely new ingredient is `hr2 : r ≤ 2`, used once to bound
    `r · anchor k ≤ 2 · anchor k = top k` (exact equality when `r = 2`, the case this generalizes
    from). -/
theorem smallWitness_of_stepBound_and_geometricRate {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hstep : WitnessStepBound) (hgeo : AnchorGeometricRate r) : SmallWitness := by
  obtain ⟨D, d, hD, hd, hw⟩ := hstep
  obtain ⟨c, hc, hlb⟩ := hgeo
  have hrpos : (0 : ℝ) < r := by linarith
  have hlogr : (0 : ℝ) < Real.log r := Real.log_pos hr1
  have hlog6 : (0 : ℝ) < Real.log 6 := Real.log_pos (by norm_num)
  set K : ℝ := -Real.log c / Real.log r with hK
  set C3 : ℝ := 1 / Real.log r + max K 0 / Real.log 6 with hC3
  have hC3pos : 0 < C3 := by
    rw [hC3]
    have h1 : 0 < 1 / Real.log r := div_pos one_pos hlogr
    have h2 : 0 ≤ max K 0 / Real.log 6 := div_nonneg (le_max_right _ _) (le_of_lt hlog6)
    linarith
  set C : ℝ := max (D * C3 ^ d) (2 / (Real.log 4) ^ d) with hC
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hCpos : 0 < C := by
    have h1 : 0 < D * C3 ^ d := mul_pos hD (Real.rpow_pos_of_pos hC3pos d)
    exact lt_max_of_lt_left h1
  refine ⟨C, d, hCpos, hd, ?_⟩
  intro n hn4 hne
  rcases eq_or_lt_of_le hn4 with heq | hgt
  · -- n = 4: witness 2 + 2, covered by the second term of the maximum in C (independent of r)
    refine ⟨2, 2, ?_, Nat.prime_two, Nat.prime_two, by omega⟩
    have hCge : 2 / (Real.log 4) ^ d ≤ C := le_max_right _ _
    have h4 : (n : ℝ) = 4 := by exact_mod_cast heq.symm
    rw [h4]
    have hlog4d : 0 < (Real.log 4) ^ d := Real.rpow_pos_of_pos hlog4 d
    calc (2 : ℝ) = (2 / (Real.log 4) ^ d) * (Real.log 4) ^ d := by field_simp
      _ ≤ C * (Real.log 4) ^ d := by
          apply mul_le_mul_of_nonneg_right hCge (le_of_lt hlog4d)
  · -- n > 4: cascade step + log conversion
    obtain ⟨k, hlo, hhi⟩ := exists_step_containing hgt
    obtain ⟨p, q, hple, hp, hq, hpq⟩ := hw k n hlo hhi hne
    have hn6 : (6 : ℕ) ≤ n := by
      have hmod := Nat.even_iff.mp hne
      omega
    -- Step A: n > r·anchor(k) via top k = 2·anchor k ≥ r·anchor k (using r ≤ 2)
    have htopk : (top k : ℝ) < (n : ℝ) := by exact_mod_cast hlo
    have htopeq : (top k : ℝ) = 2 * (anchor k : ℝ) := by
      unfold top; push_cast; ring
    have hlbk := hlb k
    have hanchor_nonneg : (0 : ℝ) ≤ (anchor k : ℝ) := Nat.cast_nonneg _
    have hstep1 : c * r ^ (k + 1) < (n : ℝ) := by
      have hre : c * r ^ (k + 1) = r * (c * r ^ k) := by ring
      rw [hre]
      calc r * (c * r ^ k) ≤ r * (anchor k : ℝ) :=
            mul_le_mul_of_nonneg_left hlbk (le_of_lt hrpos)
        _ ≤ 2 * (anchor k : ℝ) := mul_le_mul_of_nonneg_right hr2 hanchor_nonneg
        _ = (top k : ℝ) := htopeq.symm
        _ < (n : ℝ) := htopk
    have hcpow_pos : (0 : ℝ) < c * r ^ (k + 1) := mul_pos hc (pow_pos hrpos (k + 1))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (0 : ℕ) < n := by omega
      exact_mod_cast this
    -- Step B: transition to logarithms
    have hlogstep : Real.log (c * r ^ (k + 1)) < Real.log n :=
      Real.log_lt_log hcpow_pos hstep1
    have hlogexpand : Real.log (c * r ^ (k + 1)) = Real.log c + (k + 1) * Real.log r := by
      rw [Real.log_mul (ne_of_gt hc) (pow_pos hrpos (k + 1)).ne', Real.log_pow]
      push_cast; ring
    have hkbound : ((k : ℝ) + 1) * Real.log r < Real.log n - Real.log c := by
      rw [hlogexpand] at hlogstep; linarith
    have hkbound' : (k : ℝ) + 1 < Real.log n / Real.log r + K := by
      have heq : Real.log n / Real.log r + K = (Real.log n - Real.log c) / Real.log r := by
        rw [hK]; ring
      rw [heq, lt_div_iff₀ hlogr]
      linarith [hkbound]
    -- Step C: log n / log r + K ≤ C3 * log n for n ≥ 6
    have hlogn6 : Real.log 6 ≤ Real.log n := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hn6
    have hlognpos : 0 < Real.log n := lt_of_lt_of_le hlog6 hlogn6
    have hKterm : K ≤ (max K 0 / Real.log 6) * Real.log n := by
      rcases le_or_lt K 0 with hK0 | hK0
      · have h1 : (0:ℝ) ≤ (max K 0 / Real.log 6) * Real.log n := by positivity
        linarith
      · have hmaxK : max K 0 = K := max_eq_left (le_of_lt hK0)
        rw [hmaxK]
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog6]
        nlinarith [hlogn6]
    have hC3bound : Real.log n / Real.log r + K ≤ C3 * Real.log n := by
      have hexpand : C3 * Real.log n
          = Real.log n / Real.log r + (max K 0 / Real.log 6) * Real.log n := by
        rw [hC3]; ring
      rw [hexpand]
      linarith [hKterm]
    have hkfinal : (k : ℝ) + 1 < C3 * Real.log n := lt_of_lt_of_le hkbound' hC3bound
    have hkfinal' : (k : ℝ) + 1 ≤ C3 * Real.log n := le_of_lt hkfinal
    -- Step D: raise to the power d and return to the witness
    have hCln_nonneg : 0 ≤ C3 * Real.log n := by positivity
    have hpowbound : ((k : ℝ) + 1) ^ d ≤ (C3 * Real.log n) ^ d :=
      Real.rpow_le_rpow (by positivity) hkfinal' (le_of_lt hd)
    have hmulrpow : (C3 * Real.log n) ^ d = C3 ^ d * (Real.log n) ^ d :=
      Real.mul_rpow (le_of_lt hC3pos) (le_of_lt hlognpos)
    have hCbound : D * C3 ^ d ≤ C := le_max_left _ _
    refine ⟨p, q, ?_, hp, hq, hpq⟩
    calc (p : ℝ) ≤ D * ((k : ℝ) + 1) ^ d := hple
      _ ≤ D * (C3 * Real.log n) ^ d := by
          apply mul_le_mul_of_nonneg_left hpowbound (le_of_lt hD)
      _ = D * C3 ^ d * (Real.log n) ^ d := by rw [hmulrpow]; ring
      _ ≤ C * (Real.log n) ^ d := by
          apply mul_le_mul_of_nonneg_right hCbound
          positivity

end StructuralWindow.Goldbach
