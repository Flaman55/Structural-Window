import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# StructuralWindow.Goldbach.StirlingBounds — explicit two-sided bounds on `log(N!)`

Phase 1 of the `AnchorDoublingRate` plan (see `MovingCeiling.lean`'s docstring): a genuinely
two-sided, explicit-enough bound on `T(N) := log(N!)`, needed as the foundation of the
Chebyshev-scheme argument (`ν₂ = δ₁ − δ₂ − 2δ₃ + δ₆`) that will eventually close
`AnchorDoublingRate`.

**We do not reprove Stirling's inequality from scratch.** Mathlib's own `Stirling.lean` — present
at the pinned `v4.14.0`, built to establish the *asymptotic* limit `stirlingSeq → √π` — proves two
finite-`n` facts along the way that are exactly what is needed here, well short of the full
asymptotic result:

* `Stirling.stirlingSeq'_bounded_by_pos_constant` : the sequence `stirlingSeq(n+1)` is bounded
  *below* by some fixed positive constant, for every `n`. This gives `T_ge` below.
* `Stirling.stirlingSeq'_antitone` : the sequence is antitone (non-increasing) from its first
  term onward, so that first term bounds every later one from above. This gives `T_le` below.

Neither constant (`C_lo`, `C_hi`) is computed to a specific numeral — only `∃ C, ∀ N, ...` is
needed. The leading term `N·log N − N` is what the later `ν₂`-scheme argument actually uses; the
`O(log N)` correction terms wash out once four scaled copies of `T` are combined and divided by
`N`.

**Confidence note.** This file is real-number analysis (`Real.log`, `Real.sqrt`, `rpow`-free
`^`), written without a local Lean toolchain in this session, in the same spirit as
`Goldbach/MovingCeiling.lean` and `Goldbach/AnchorGrowth.lean`. The mathematical content is
checked by hand above (see the plan discussion); the specific Mathlib lemma names
(`Real.log_mul`, `Real.log_pow`, `Real.log_div`, `Real.log_sqrt`, `le_div_iff₀`) carry the usual
risk of small signature mismatches against this exact pin. Run `lake build` and paste the full
error if something does not go through — it will be fixed precisely, not guessed at.
-/

open Real

namespace StructuralWindow.Goldbach

/-- `T(N) := log(N!)`, the summatory logarithm (matches the classical `T(x) = log⌊x⌋!`). -/
noncomputable def T (N : ℕ) : ℝ := Real.log ((Nat.factorial N : ℕ) : ℝ)

/-- **Lower Stirling bound.** Some fixed `C_lo` with `N·log N − N + C_lo ≤ T(N)` for every
    `N ≥ 1`. From `stirlingSeq'_bounded_by_pos_constant`: the Stirling sequence never drops
    below some positive `a`, so `N! ≥ a·√(2N)·(N/e)^N`; the `(1/2)log(2N) ≥ 0` term (for
    `N ≥ 1`) is simply dropped, giving a slightly looser but cleaner bound. -/
theorem exists_T_ge :
    ∃ C_lo : ℝ, ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * Real.log N - N + C_lo ≤ T N := by
  obtain ⟨a, ha_pos, ha⟩ := Stirling.stirlingSeq'_bounded_by_pos_constant
  refine ⟨Real.log a, fun N hN => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hbound := ha n
  unfold Stirling.stirlingSeq at hbound
  push_cast at hbound
  have hn1R : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * ((n : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hpow_pos : 0 < (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1) := by positivity
  have hdenom_pos := mul_pos hsqrt_pos hpow_pos
  rw [le_div_iff₀ hdenom_pos] at hbound
  have hlhs_pos : 0 < a * (Real.sqrt (2 * ((n : ℝ) + 1)) * (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1)) :=
    mul_pos ha_pos hdenom_pos
  have hlog := Real.log_le_log hlhs_pos hbound
  rw [Real.log_mul (ne_of_gt ha_pos) (ne_of_gt hdenom_pos),
      Real.log_mul (ne_of_gt hsqrt_pos) (ne_of_gt hpow_pos),
      Real.log_pow, Real.log_div (by positivity) (Real.exp_ne_zero 1), Real.log_exp,
      Real.log_sqrt (by positivity)] at hlog
  push_cast at hlog
  have hlog2N_nonneg : (0 : ℝ) ≤ Real.log (2 * ((n : ℝ) + 1)) / 2 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith
    have := Real.log_nonneg h1
    linarith
  have hexpand : ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - 1)
      = ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1) := by ring
  rw [hexpand] at hlog
  unfold T
  push_cast
  linarith [hlog, hlog2N_nonneg]

/-- **Upper Stirling bound.** Some fixed `C_hi` with `T(N) ≤ N·log N − N + log N + C_hi` for
    every `N ≥ 1`. From `stirlingSeq'_antitone`: the sequence is non-increasing from its first
    term `stirlingSeq(1)` onward, so `N! ≤ stirlingSeq(1)·√(2N)·(N/e)^N`; the term
    `(1/2)log(2N) = (1/2)log 2 + (1/2)log N` is bounded above by `(1/2)log2 + log N` (for
    `N ≥ 1`, where `log N ≥ 0`), folded into the single explicit `log N` correction term. -/
theorem exists_T_le :
    ∃ C_hi : ℝ, ∀ N : ℕ, 1 ≤ N →
      T N ≤ (N : ℝ) * Real.log N - N + Real.log N + C_hi := by
  have hb_pos : 0 < Stirling.stirlingSeq 1 := Stirling.stirlingSeq'_pos 0
  refine ⟨Real.log 2 / 2 + Real.log (Stirling.stirlingSeq 1), fun N hN => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  simp only [Function.comp_apply, Nat.zero_add] at hanti
  -- hanti : Stirling.stirlingSeq (n + 1) ≤ Stirling.stirlingSeq (0 + 1)
  have hbound0 : Stirling.stirlingSeq (n + 1) ≤ Stirling.stirlingSeq 1 := by
    simpa using hanti
  set b : ℝ := Stirling.stirlingSeq 1 with hbdef
  have hbound := hbound0
  unfold Stirling.stirlingSeq at hbound
  push_cast at hbound
  have hn1R : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * ((n : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hpow_pos : 0 < (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1) := by positivity
  have hdenom_pos := mul_pos hsqrt_pos hpow_pos
  rw [div_le_iff₀ hdenom_pos] at hbound
  have hlog := Real.log_le_log (by positivity) hbound
  rw [Real.log_mul (ne_of_gt hb_pos) (ne_of_gt hdenom_pos),
      Real.log_mul (ne_of_gt hsqrt_pos) (ne_of_gt hpow_pos),
      Real.log_pow, Real.log_div (by positivity) (Real.exp_ne_zero 1), Real.log_exp,
      Real.log_sqrt (by positivity)] at hlog
  push_cast at hlog
  have hlog2N_le : Real.log (2 * ((n : ℝ) + 1)) / 2 ≤ Real.log 2 / 2 + Real.log ((n : ℝ) + 1) := by
    have h1 : (0:ℝ) < 2 := by norm_num
    have h2 : (0:ℝ) < (n:ℝ) + 1 := hn1R
    rw [Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlogN_nonneg : (0:ℝ) ≤ Real.log ((n:ℝ) + 1) := Real.log_nonneg (by linarith)
    linarith
  have hexpand : ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - 1)
      = ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1) := by ring
  rw [hexpand] at hlog
  unfold T
  push_cast
  linarith [hlog, hlog2N_le]

end StructuralWindow.Goldbach
