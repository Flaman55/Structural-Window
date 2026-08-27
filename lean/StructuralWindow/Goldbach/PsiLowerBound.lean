import StructuralWindow.Goldbach.SchemeV

/-!
# StructuralWindow.Goldbach.PsiLowerBound — `ψ(N) ≥ A·N − O(log N)`

Phase 3c of the `AnchorDoublingRate` plan: combines `StirlingBounds` (Phase 1), the `T`-identity
(Phase 2), and `V_le_psi` (Phase 3b) into an explicit linear lower bound on `ψ`.

**Why multiples of 6 first.** `V(N) = T(N) − T(N/2) − 2·T(N/3) + T(N/6)` uses *Nat* (floor)
division for its three sub-arguments. At a general `N` these floors lose up to `O(1)` against the
real quotients `N/2, N/3, N/6`, which would need a monotonicity/mean-value argument on
`x·log x − x` to control. At `N = 6M`, all three divisions are *exact* — `6M/2 = 3M`,
`6M/3 = 2M`, `6M/6 = M` — so no such argument is needed: the four Stirling bounds combine by pure
algebra, and (not a coincidence — this is exactly the cancellation condition
`Σ ν₂(n)/n = 0` checked in the literature) both the `N·log N`-order terms *and* the plain linear
`N`-order terms cancel exactly, leaving only the target `A·N` term plus `O(log N)` correction.
`psi_ge_linear` at the end extends this from multiples of `6` to every `N`, via `psi_mono` and the
fact that every `N` is within `5` of a multiple of `6` below it.

**Confidence note.** The final combination in `V_ge_six_mul` is real-number algebra combining four
Stirling bounds after full `ring`-based expansion (following the pattern that worked in
`StirlingBounds.lean`: pre-expand every product before calling `linarith`, since `linarith` does
not distribute products on its own). Written without a local Lean toolchain — the *mathematics*
was checked by hand twice (the `N·log N` coefficient `6-3-4+1=0`, the linear coefficient
`-6+3+4-1=0`, and the target coefficient `6·log6 − 3·log3 − 4·log2 = 6A` all cross-checked against
the closed form `A = (log2)/3+(log3)/2`), but the Lean encoding is unverified by a compiler.
-/

namespace StructuralWindow.Goldbach

/-- The ν₂ scheme's leading coefficient, in closed form. Matches Gantumur 2025's numerically
    reported `A(ν₂) = 0.7803...`: from `log2/2 + 2·log3/3 − log6/6` and `log6 = log2+log3`,
    `A(ν₂) = log2·(1/2−1/6) + log3·(2/3−1/6) = log2/3 + log3/2` exactly. -/
noncomputable def A_ν2 : ℝ := Real.log 2 / 3 + Real.log 3 / 2

theorem A_ν2_pos : 0 < A_ν2 := by
  unfold A_ν2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- **The scheme's lower bound on `V`, at multiples of `6`.** Stated with the error term in
    `Real.log M` (not `Real.log(6M)`) — the scale that falls out of the derivation directly, with
    no swap needed; converting to `Real.log(6M)`-scale (strictly larger, so the bound only
    weakens) is a one-line follow-up (`psi_ge_six_mul_coarse` below), kept separate so this
    theorem's own proof stays purely linear-in-its-atoms for `linarith`. -/
theorem V_ge_six_mul :
    ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
      A_ν2 * (6 * (M : ℝ)) - C * Real.log (M : ℝ) - C ≤ V (6 * M) := by
  obtain ⟨C_lo, hClo⟩ := exists_T_ge
  obtain ⟨C_hi, hChi⟩ := exists_T_le
  refine ⟨2 * |C_lo| + 3 * |C_hi| + Real.log 3 + 2 * Real.log 2 + 3, fun M hM => ?_⟩
  have e2 : 6 * M / 2 = 3 * M := by omega
  have e3 : 6 * M / 3 = 2 * M := by omega
  have e6 : 6 * M / 6 = M := by omega
  have h6M1 : 1 ≤ 6 * M := by omega
  have h3M1 : 1 ≤ 3 * M := by omega
  have h2M1 : 1 ≤ 2 * M := by omega
  have hT6M := hClo (6 * M) h6M1
  have hT3M := hChi (3 * M) h3M1
  have hT2M := hChi (2 * M) h2M1
  have hTM := hClo M hM
  unfold V
  rw [e2, e3, e6]
  set m : ℝ := (M : ℝ) with hm
  have hmpos : 0 < m := by rw [hm]; exact_mod_cast hM
  have hcast6 : ((6 * M : ℕ) : ℝ) = 6 * m := by push_cast; ring
  have hcast3 : ((3 * M : ℕ) : ℝ) = 3 * m := by push_cast; ring
  have hcast2 : ((2 * M : ℕ) : ℝ) = 2 * m := by push_cast; ring
  rw [hcast6] at hT6M
  rw [hcast3] at hT3M
  rw [hcast2] at hT2M
  have hlog6full : Real.log (6 * m) = Real.log 2 + Real.log 3 + Real.log m := by
    rw [show (6 : ℝ) * m = 2 * (3 * m) by ring,
        Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) (ne_of_gt hmpos)]
    ring
  have hlog3full : Real.log (3 * m) = Real.log 3 + Real.log m :=
    Real.log_mul (by norm_num) (ne_of_gt hmpos)
  have hlog2full : Real.log (2 * m) = Real.log 2 + Real.log m :=
    Real.log_mul (by norm_num) (ne_of_gt hmpos)
  rw [hlog6full] at hT6M
  rw [hlog3full] at hT3M
  rw [hlog2full] at hT2M
  have hexp6 : 6 * m * (Real.log 2 + Real.log 3 + Real.log m)
      = 6 * m * Real.log 2 + 6 * m * Real.log 3 + 6 * m * Real.log m := by ring
  have hexp3 : 3 * m * (Real.log 3 + Real.log m) = 3 * m * Real.log 3 + 3 * m * Real.log m := by
    ring
  have hexp2 : 2 * m * (Real.log 2 + Real.log m) = 2 * m * Real.log 2 + 2 * m * Real.log m := by
    ring
  rw [hexp6] at hT6M
  rw [hexp3] at hT3M
  rw [hexp2] at hT2M
  have hgoal_expand : A_ν2 * (6 * m) = 2 * (m * Real.log 2) + 3 * (m * Real.log 3) := by
    unfold A_ν2; ring
  have hlogm_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by rw [hm]; exact_mod_cast hM)
  rw [hgoal_expand]
  have hCabs_lo : C_lo ≤ |C_lo| := le_abs_self C_lo
  have hCabs_lo' : -|C_lo| ≤ C_lo := neg_abs_le C_lo
  have hCabs_hi : C_hi ≤ |C_hi| := le_abs_self C_hi
  have hCabs_hi' : -|C_hi| ≤ C_hi := neg_abs_le C_hi
  -- The error constant `C := 2|C_lo|+3|C_hi|+log3+2log2+3` does two separate linear jobs:
  -- (i) `C ≥ 3`, combined with `logm ≥ 0`, gives the genuine PRODUCT bound `C*logm ≥ 3*logm`
  -- (supplied explicitly via `mul_le_mul_of_nonneg_right`, since `linarith` never multiplies
  -- hypotheses on its own); (ii) `C ≥ log3+2log2-2C_lo+3C_hi` is itself linear in the abs-bounds
  -- above. Together these make the final combination purely linear in its atoms.
  have hCge3 : (3 : ℝ) ≤ 2 * |C_lo| + 3 * |C_hi| + Real.log 3 + 2 * Real.log 2 + 3 := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith [abs_nonneg C_lo, abs_nonneg C_hi]
  have hCmul : 3 * Real.log m
      ≤ (2 * |C_lo| + 3 * |C_hi| + Real.log 3 + 2 * Real.log 2 + 3) * Real.log m :=
    mul_le_mul_of_nonneg_right hCge3 hlogm_nonneg
  linarith [hT6M, hT3M, hT2M, hTM, hlogm_nonneg, hCabs_lo, hCabs_lo', hCabs_hi, hCabs_hi', hCmul]

/-- **`ψ(N) ≥ A·N − O(log M)`, at multiples of `6` (`N = 6M`).** Combines `V_ge_six_mul` with
    `V_le_psi`. -/
theorem psi_ge_six_mul :
    ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
      A_ν2 * (6 * (M : ℝ)) - C * Real.log (M : ℝ) - C ≤ psi (6 * M) := by
  obtain ⟨C, hC⟩ := V_ge_six_mul
  exact ⟨C, fun M hM => le_trans (hC M hM) (V_le_psi (6 * M))⟩

/-- **Coarsened to `Real.log(6M)`-scale**, for composition where the argument itself (`N = 6M`)
    is the natural scale to quote the error term against. -/
theorem psi_ge_six_mul_coarse :
    ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
      A_ν2 * (6 * (M : ℝ)) - C * Real.log (6 * (M : ℝ)) - C ≤ psi (6 * M) := by
  obtain ⟨C, hC⟩ := psi_ge_six_mul
  refine ⟨C + |C|, fun M hM => ?_⟩
  have hmpos : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
  have hlogm_le6 : Real.log (M:ℝ) ≤ Real.log (6 * (M:ℝ)) := by
    apply Real.log_le_log hmpos; nlinarith
  have hlogm_nonneg : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hCabs : C ≤ |C| := le_abs_self C
  have hthis := hC M hM
  -- Same principle as `V_ge_six_mul`'s final step: `linarith`/`nlinarith` never multiply or
  -- distribute nonlinear atoms on their own, so the needed product facts are supplied as
  -- explicit `have`s rather than left to automatic search.
  have hCC_nonneg : 0 ≤ C + |C| := by linarith [neg_abs_le C]
  have hstep1 : (C + |C|) * Real.log (M : ℝ) ≤ (C + |C|) * Real.log (6 * (M : ℝ)) :=
    mul_le_mul_of_nonneg_left hlogm_le6 hCC_nonneg
  have hexpand : (C + |C|) * Real.log (M : ℝ)
      = C * Real.log (M : ℝ) + |C| * Real.log (M : ℝ) := by ring
  have hprod_nonneg : 0 ≤ |C| * Real.log (M : ℝ) := mul_nonneg (abs_nonneg C) hlogm_nonneg
  linarith [hthis, hstep1, hexpand, hprod_nonneg, abs_nonneg C]

/-- **`ψ(N) ≥ A·N − O(log N)`, for every `N ≥ 6`** (not just multiples of `6`). Writes
    `N = 6M + s` with `M = N/6` and `0 ≤ s < 6`: `psi_mono` gives `ψ(6M) ≤ ψ(N)`, and `6M ≥ N−5`
    absorbs the leading-term gap into a single enlarged constant alongside `psi_ge_six_mul_coarse`'s
    own error term. -/
theorem psi_ge_linear :
    ∃ C : ℝ, ∀ N : ℕ, 6 ≤ N →
      A_ν2 * (N : ℝ) - C * Real.log (N : ℝ) - C ≤ psi N := by
  obtain ⟨C, hC⟩ := psi_ge_six_mul_coarse
  refine ⟨|C| + 5 * A_ν2, fun N hN => ?_⟩
  set M := N / 6 with hMdef
  have hM1 : 1 ≤ M := by rw [hMdef]; omega
  have h6M_le_N : 6 * M ≤ N := by rw [hMdef]; omega
  have hN_le : N ≤ 6 * M + 5 := by rw [hMdef]; omega
  have hpsi_mono : psi (6 * M) ≤ psi N := psi_mono h6M_le_N
  have hbound := hC M hM1
  have hcast_le : (6 : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast h6M_le_N
  have hcast_gap : (N : ℝ) ≤ 6 * (M : ℝ) + 5 := by exact_mod_cast hN_le
  have h6M_ge1 : (1 : ℝ) ≤ 6 * (M : ℝ) := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog6M_nonneg : 0 ≤ Real.log (6 * (M : ℝ)) := Real.log_nonneg h6M_ge1
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hlog_le : Real.log (6 * (M : ℝ)) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by linarith) hcast_le
  have hCabs : C ≤ |C| := le_abs_self C
  have hCabs_nonneg : 0 ≤ |C| := abs_nonneg C
  -- `C*log(6M) ≤ |C|*log(6M) ≤ |C|*logN ≤ (|C|+5A)*logN` — each step a genuine product
  -- inequality, supplied explicitly (never automatic for `linarith`).
  have hs1 : C * Real.log (6 * (M : ℝ)) ≤ |C| * Real.log (6 * (M : ℝ)) :=
    mul_le_mul_of_nonneg_right hCabs hlog6M_nonneg
  have hs2 : |C| * Real.log (6 * (M : ℝ)) ≤ |C| * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_le hCabs_nonneg
  have h5A_nonneg : 0 ≤ 5 * A_ν2 := by linarith [A_ν2_pos]
  have hprod5A : 0 ≤ 5 * A_ν2 * Real.log (N : ℝ) := mul_nonneg h5A_nonneg hlogN_nonneg
  have hexpand3 : (|C| + 5 * A_ν2) * Real.log (N : ℝ)
      = |C| * Real.log (N : ℝ) + 5 * A_ν2 * Real.log (N : ℝ) := by ring
  -- `A·N ≤ A·(6M) + 5·A` — the leading-term gap, again an explicit product (multiplying
  -- `N ≤ 6M+5` by `A_ν2 > 0`).
  have hs4 : A_ν2 * (N : ℝ) ≤ A_ν2 * (6 * (M : ℝ) + 5) :=
    mul_le_mul_of_nonneg_left hcast_gap (le_of_lt A_ν2_pos)
  have hexpand4 : A_ν2 * (6 * (M : ℝ) + 5) = A_ν2 * (6 * (M : ℝ)) + 5 * A_ν2 := by ring
  linarith [hbound, hpsi_mono, hs1, hs2, hprod5A, hexpand3, hs4, hexpand4, hCabs]

end StructuralWindow.Goldbach
