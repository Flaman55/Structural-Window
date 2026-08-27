import Mathlib.NumberTheory.Primorial
import StructuralWindow.Goldbach.PrimePowerGap

/-!
# StructuralWindow.Goldbach.PrimeWindow — towards a prime in `(21j, 40j]`

Phase 5a of the `AnchorGeometricRate` plan (see the session's re-scoping: literal
`AnchorDoublingRate`, base `2`, needs PNT-strength input not available in Mathlib at this pin;
the achievable target is a *fixed* `r > 1` window, chosen here as `r = 21/20 = 1.05`, giving the
window `(21j, 40j]` at `N = 40j`).

**This file's first installment**: the two ingredients that don't yet need an asymptotic
("eventually") argument.

* `theta_le_mul_log4` : `θ(N) ≤ N·log 4`, from Mathlib's own `primorial_le_4_pow` — since
  `primorial N = ∏_{p ≤ N, prime} p` and `θ(N) = Σ_{p ≤ N, prime} log p = log(primorial N)`
  (`theta_eq_log_primorial`), taking `log` of `primorial N ≤ 4^N` gives the bound directly.
* `K_pos` : `40·A_ν2 − 21·log 4 > 0` — the margin that makes the window `(21j, 40j]` viable:
  combining `θ(40j) ≥ A_ν2·40j − (error)` (`PsiLowerBound`/`PrimePowerGap`) with
  `θ(21j) ≤ 21j·log 4` needs `40·A_ν2 > 21·log 4`, i.e. (closed form) `60·log 3 > 86·log 2`,
  i.e. `3^60 > 2^86` — checked by `native_decide` (both sides are ~30-digit naturals, but the
  margin is large: `3^60 ≈ 4.2×10^28` against `2^86 ≈ 7.7×10^25`, a factor of ~550).
* `theta_ge_linear` : combines `PsiLowerBound.psi_ge_linear` and
  `PrimePowerGap.psi_sub_theta_le` into a single two-sided-looking bound
  `θ(N) ≥ A_ν2·N − C·log N − C − √N·log N` for `N ≥ 6` (`√` here is `Nat.sqrt`, matching
  `psi_sub_theta_le`'s statement).

**Still to come** (next installment, not in this file): showing the right-hand correction terms
in `θ(40j) > θ(21j)` are eventually dominated by `K·j` as `j → ∞` — a genuine asymptotic
("eventually") argument, needing `Real.isLittleO_log_rpow_atTop` (confirmed present at `v4.14.0`)
composed via `Filter.Tendsto`/`eventually_atTop`, in the same spirit as `AnchorGrowth.lean`'s
`anchorSuperlinear`. Kept as a separate step so this lower-risk half can be checked first.

**Confidence note.** `theta_eq_log_primorial` reuses the exact `push_cast` + `Real.log_prod`
pattern already confirmed working in `Psi.lean`'s `T_eq_sum_log`. `K_pos`'s `native_decide` call
computes two large (but not huge) naturals — should be fast, but flagged in case the kernel
reduction is slow. Run `lake build` and paste the full error if something does not go through.
-/

namespace StructuralWindow.Goldbach

open Finset

/-- `primorial`'s defining filter (`range (N+1)`) and `theta`'s (`Icc 1 N`) pick out the same
    primes: `0` is never prime, so filtering removes exactly the difference between the two
    underlying ranges. -/
theorem range_filter_prime_eq_Icc_filter_prime (N : ℕ) :
    (Finset.range (N + 1)).filter Nat.Prime = (Finset.Icc 1 N).filter Nat.Prime := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.pos, by omega⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3⟩

/-- **`θ(N) = log(primorial N)`.** Unfolds both sides to sums/products over the same filtered
    prime range, using `Λ p = log p` on primes (`vonMangoldt_apply_prime`). -/
theorem theta_eq_log_primorial (N : ℕ) : theta N = Real.log (primorial N) := by
  unfold theta primorial
  rw [← range_filter_prime_eq_Icc_filter_prime]
  push_cast
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp']
  · intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    exact_mod_cast hp'.pos.ne'

/-- **The crude Erdős-style upper bound `θ(N) ≤ N·log 4`**, from Mathlib's own
    `primorial_le_4_pow` (already reused, unchanged, by this project's own `BinomialBound.lean`
    for the Bertrand instance). -/
theorem theta_le_mul_log4 (N : ℕ) : theta N ≤ (N : ℝ) * Real.log 4 := by
  rw [theta_eq_log_primorial]
  have h1 : (primorial N : ℝ) ≤ (4 : ℝ) ^ N := by exact_mod_cast primorial_le_4_pow N
  have h2 : (0 : ℝ) < (primorial N : ℝ) := by exact_mod_cast primorial_pos N
  have hlog := Real.log_le_log h2 h1
  rwa [Real.log_pow] at hlog

/-- The concrete Nat inequality behind `K_pos`: `3^60 > 2^86` (margin factor ~550). -/
theorem pow3_60_gt_pow2_86 : (2 : ℕ) ^ 86 < 3 ^ 60 := by native_decide

/-- **The window margin.** `40·A_ν2 − 21·log 4 > 0`: the exact algebraic content behind
    "`r = 21/20` fits inside the ν₂ scheme's proven strength". -/
theorem K_pos : 0 < 40 * A_ν2 - 21 * Real.log 4 := by
  unfold A_ν2
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [hlog4]
  have h60_86 : (2 : ℝ) ^ 86 < (3 : ℝ) ^ 60 := by exact_mod_cast pow3_60_gt_pow2_86
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ 86 := by positivity
  have hl := Real.log_lt_log h2pos h60_86
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  linarith [hl]

/-- **`θ(N) ≥ A_ν2·N − C·log N − C − √N·log N`, for `N ≥ 6`.** Combines `psi_ge_linear`
    (`PsiLowerBound`) with the prime-power correction `psi_sub_theta_le` (`PrimePowerGap`). -/
theorem theta_ge_linear :
    ∃ C : ℝ, ∀ N : ℕ, 6 ≤ N →
      A_ν2 * (N : ℝ) - C * Real.log (N : ℝ) - C - (Nat.sqrt N : ℝ) * Real.log N ≤ theta N := by
  obtain ⟨C, hC⟩ := psi_ge_linear
  refine ⟨C, fun N hN => ?_⟩
  have hN0 : N ≠ 0 := by omega
  have h1 := hC N hN
  have h2 := psi_sub_theta_le N hN0
  linarith [h1, h2]

/-! ## The existence argument: `θ` jump ⇒ prime in the gap -/

/-- If no prime lies in `(M, N]`, the two filtered prime-ranges defining `θ` coincide, so
    `θ` is unchanged across the gap. -/
theorem theta_eq_of_no_prime_in_Ioc {M N : ℕ} (hMN : M ≤ N)
    (hnop : ∀ p, M < p → p ≤ N → ¬ p.Prime) : theta M = theta N := by
  unfold theta
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.trans hMN⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    by_contra hcon
    push_neg at hcon
    exact hnop n hcon h2 h3

/-- **`θ` jump ⇒ a genuine prime in the gap.** Contrapositive of
    `theta_eq_of_no_prime_in_Ioc`. -/
theorem exists_prime_of_theta_lt {M N : ℕ} (hMN : M ≤ N) (hlt : theta M < theta N) :
    ∃ p : ℕ, p.Prime ∧ M < p ∧ p ≤ N := by
  by_contra hcon
  exact absurd
    (theta_eq_of_no_prime_in_Ioc hMN (fun p h1 h2 hp => hcon ⟨p, hp, h1, h2⟩))
    (ne_of_lt hlt)

/-! ## The asymptotic domination argument -/

/-- **`log x / √x → 0`** (real-valued), from `isLittleO_log_rpow_atTop` at `r = 1/2`. -/
theorem tendsto_log_div_sqrt_atTop :
    Filter.Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) Filter.atTop (nhds 0) := by
  have hlo : Real.log =o[Filter.atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have heq : (fun x : ℝ => x ^ (1 / 2 : ℝ)) = Real.sqrt := by
    funext x; rw [Real.sqrt_eq_rpow]
  rw [heq] at hlo
  simpa using hlo.tendsto_div_nhds_zero

/-- `x ↦ 40x` tends to `atTop` (elementary, avoids hunting for the exact `const_mul_atTop`
    combinator name). -/
theorem tendsto_forty_mul_atTop : Filter.Tendsto (fun x : ℝ => 40 * x) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [Filter.eventually_ge_atTop (b / 40)] with x hx
  linarith

/-- The composed asymptotic fact, indexed by `j : ℕ`: `log(40j) / √(40j) → 0`. -/
theorem tendsto_log_div_sqrt_forty_mul_natCast :
    Filter.Tendsto (fun j : ℕ => Real.log (40 * (j : ℝ)) / Real.sqrt (40 * (j : ℝ)))
      Filter.atTop (nhds 0) :=
  (tendsto_log_div_sqrt_atTop.comp tendsto_forty_mul_atTop).comp tendsto_natCast_atTop_atTop

/-- `(Nat.sqrt (40j) : ℝ) ≤ √(40j)` (real square root), bridging `PrimePowerGap`'s `Nat.sqrt`
    correction term to the real-analytic argument above. -/
theorem natSqrt_le_realSqrt (j : ℕ) :
    (Nat.sqrt (40 * j) : ℝ) ≤ Real.sqrt (40 * (j : ℝ)) := by
  have h1 : Nat.sqrt (40 * j) ^ 2 ≤ 40 * j := Nat.sqrt_le' (40 * j)
  have h2 : ((Nat.sqrt (40 * j) : ℝ)) ^ 2 ≤ (40 : ℝ) * (j : ℝ) := by
    exact_mod_cast h1
  have h3 : (0 : ℝ) ≤ (Nat.sqrt (40 * j) : ℝ) := Nat.cast_nonneg _
  calc (Nat.sqrt (40 * j) : ℝ) = Real.sqrt ((Nat.sqrt (40 * j) : ℝ) ^ 2) := (Real.sqrt_sq h3).symm
    _ ≤ Real.sqrt (40 * (j : ℝ)) := Real.sqrt_le_sqrt h2

/-- **The main existence theorem.** For `j` large enough, `(21j, 40j]` contains a prime — the
    `r = 21/20` window, the achievable target given the ν₂ scheme's proven strength
    (`K_pos`). -/
theorem exists_prime_window :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∃ p : ℕ, p.Prime ∧ 21 * j < p ∧ p ≤ 40 * j := by
  obtain ⟨C, hC⟩ := theta_ge_linear
  have hK : 0 < 40 * A_ν2 - 21 * Real.log 4 := K_pos
  set K : ℝ := 40 * A_ν2 - 21 * Real.log 4 with hKdef
  set ε : ℝ := K / (120 * (|C| + 1)) with hεdef
  have hCabs1 : (0 : ℝ) < |C| + 1 := by have := abs_nonneg C; linarith
  have hεpos : 0 < ε := div_pos hK (by linarith)
  obtain ⟨j₁, hj₁⟩ :=
    Filter.eventually_atTop.mp (tendsto_log_div_sqrt_forty_mul_natCast.eventually (Iio_mem_nhds hεpos))
  set j₂ : ℕ := ⌈3 * |C| / K⌉₊ + 1 with hj₂def
  set j₀ : ℕ := max 1 (max j₁ j₂) with hj₀def
  -- Freeze `K`/`ε` as opaque values from here on: their unfolded bodies are only needed via the
  -- explicit `hKdef`/`hεdef` equations below, and keeping them transparent made `nlinarith`
  -- badly time out trying to unfold nested `set`s during the heavy steps that follow.
  clear_value K ε
  refine ⟨j₀, fun j hj => ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_left _ _) hj
  have hjj1 : j₁ ≤ j := le_trans (le_max_left _ _ ) (le_trans (le_max_right _ _) hj)
  have hjj2 : j₂ ≤ j := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hj)
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hjpos : (0 : ℝ) < (j : ℝ) := by linarith
  have h40jpos : (0 : ℝ) < 40 * (j : ℝ) := by linarith
  have hsqrtpos : (0 : ℝ) < Real.sqrt (40 * (j : ℝ)) := Real.sqrt_pos.mpr h40jpos
  -- Step 1: the ratio bound at this j
  have hratbound : Real.log (40 * (j : ℝ)) / Real.sqrt (40 * (j : ℝ)) < ε := hj₁ j hjj1
  have hlogbound : Real.log (40 * (j : ℝ)) < ε * Real.sqrt (40 * (j : ℝ)) := by
    rw [div_lt_iff₀ hsqrtpos] at hratbound; linarith
  have hlognonneg : 0 ≤ Real.log (40 * (j : ℝ)) := Real.log_nonneg (by linarith)
  -- Step 2: √(40j)·log(40j) < ε·40j
  have hsqrtlogbound : Real.sqrt (40 * (j : ℝ)) * Real.log (40 * (j : ℝ)) < ε * (40 * (j : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_left hlogbound hsqrtpos
    have hsq : Real.sqrt (40 * (j : ℝ)) * Real.sqrt (40 * (j : ℝ)) = 40 * (j : ℝ) :=
      Real.mul_self_sqrt (le_of_lt h40jpos)
    have hrhs : Real.sqrt (40 * (j : ℝ)) * (ε * Real.sqrt (40 * (j : ℝ))) = ε * (40 * (j : ℝ)) := by
      have hreassoc : Real.sqrt (40 * (j : ℝ)) * (ε * Real.sqrt (40 * (j : ℝ)))
          = ε * (Real.sqrt (40 * (j : ℝ)) * Real.sqrt (40 * (j : ℝ))) := by ring
      rw [hreassoc, hsq]
    linarith [hmul, hrhs]
  -- Step 3: (Nat.sqrt(40j):ℝ)·log(40j) < K·j/3
  have hnatsqrt_le := natSqrt_le_realSqrt j
  have hterm1 : (Nat.sqrt (40 * j) : ℝ) * Real.log (40 * (j : ℝ)) < K * j / 3 := by
    have hstep : (Nat.sqrt (40 * j) : ℝ) * Real.log (40 * (j : ℝ))
        ≤ Real.sqrt (40 * (j : ℝ)) * Real.log (40 * (j : ℝ)) :=
      mul_le_mul_of_nonneg_right hnatsqrt_le hlognonneg
    have hbound : ε * (40 * (j : ℝ)) ≤ K * j / 3 := by
      have hprod : (0:ℝ) ≤ K * (j:ℝ) * |C| := by positivity
      have hkey : K * (40 * (j : ℝ)) * 3 ≤ K * (j:ℝ) * (120 * (|C| + 1)) := by nlinarith [hprod]
      rw [hεdef, div_mul_eq_mul_div, div_le_div_iff (by linarith) (by norm_num)]
      linarith [hkey]
    linarith [hstep, hsqrtlogbound, hbound]
  -- Step 4: C·log(40j) ≤ K·j/3
  have hterm2 : C * Real.log (40 * (j : ℝ)) ≤ K * j / 3 := by
    have hCle : C * Real.log (40 * (j : ℝ)) ≤ |C| * Real.log (40 * (j : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hlognonneg
    have hle : |C| * Real.log (40 * (j : ℝ)) ≤ |C| * (ε * Real.sqrt (40 * (j : ℝ))) :=
      mul_le_mul_of_nonneg_left hlogbound.le (abs_nonneg C)
    have hbound2 : |C| * (ε * Real.sqrt (40 * (j : ℝ))) ≤ K * j / 3 := by
      have hsq_le : Real.sqrt (40 * (j : ℝ)) ≤ 40 * (j : ℝ) := by
        calc Real.sqrt (40 * (j : ℝ)) ≤ Real.sqrt ((40 * (j : ℝ)) ^ 2) := by
              apply Real.sqrt_le_sqrt; nlinarith
          _ = 40 * (j : ℝ) := Real.sqrt_sq (le_of_lt h40jpos)
      have h1 : |C| * (ε * Real.sqrt (40 * (j : ℝ))) ≤ |C| * (ε * (40 * (j : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
        exact mul_le_mul_of_nonneg_left hsq_le (le_of_lt hεpos)
      have h2 : |C| * (ε * (40 * (j : ℝ))) ≤ K * j / 3 := by
        rw [hεdef]
        rw [show |C| * (K / (120 * (|C| + 1)) * (40 * (j:ℝ)))
            = (|C| / (|C| + 1)) * (K * (j:ℝ) / 3) by field_simp; ring]
        have hfrac_le : |C| / (|C| + 1) ≤ 1 := by
          rw [div_le_one hCabs1]; linarith
        have hKj3_nonneg : (0:ℝ) ≤ K * (j:ℝ) / 3 := by positivity
        nlinarith [hfrac_le, hKj3_nonneg]
      linarith [h1, h2]
    linarith [hCle, hle, hbound2]
  -- Step 5: C ≤ K·j/3
  have hterm3 : C ≤ K * j / 3 := by
    have hCle : C ≤ |C| := le_abs_self C
    have hj2R : (3 : ℝ) * |C| / K < (j : ℝ) := by
      have h1 : (⌈3 * |C| / K⌉₊ : ℝ) < (j : ℝ) := by
        have h1' : (⌈3 * |C| / K⌉₊ : ℕ) + 1 ≤ j := by rw [hj₂def] at hjj2; exact hjj2
        exact_mod_cast (by omega : ⌈3 * |C| / K⌉₊ < j)
      exact lt_of_le_of_lt (Nat.le_ceil _) h1
    have hCbound : |C| < K * (j : ℝ) / 3 := by
      rw [div_lt_iff₀ hK] at hj2R
      rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 3)]
      linarith [hj2R]
    linarith [hCle, hCbound]
  -- Combine: θ(40j) > θ(21j)
  have hjcast : ((40 * j : ℕ) : ℝ) = 40 * (j : ℝ) := by push_cast; ring
  have hjcast21 : ((21 * j : ℕ) : ℝ) = 21 * (j : ℝ) := by push_cast; ring
  have h40j6 : 6 ≤ 40 * j := by omega
  have hbig := hC (40 * j) h40j6
  rw [hjcast] at hbig
  have hsmall := theta_le_mul_log4 (21 * j)
  rw [hjcast21] at hsmall
  have hKmul : K * (j : ℝ) = A_ν2 * (40 * (j : ℝ)) - 21 * (j : ℝ) * Real.log 4 := by
    rw [hKdef]; ring
  have hthetalt : theta (21 * j) < theta (40 * j) := by
    linarith [hbig, hsmall, hterm1, hterm2, hterm3, hKmul]
  obtain ⟨p, hp, hlo, hhi⟩ := exists_prime_of_theta_lt (by omega) hthetalt
  exact ⟨p, hp, hlo, hhi⟩

end StructuralWindow.Goldbach
