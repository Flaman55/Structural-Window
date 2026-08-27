import StructuralWindow.Goldbach.Psi

/-!
# StructuralWindow.Goldbach.SchemeV — the ν₂ scheme, and `V(N) ≤ ψ(N)`

Phase 3 of the `AnchorDoublingRate` plan. Defines `V(N) = T(N) - T(N/2) - 2·T(N/3) + T(N/6)`,
the Chebyshev-Sylvester scheme `ν₂ = δ₁ − δ₂ − 2δ₃ + δ₆` (Gantumur 2025, "An expository review of
the Chebyshev-Sylvester method", eq. 39) — the smallest scheme in the literature past the
borderline of the plain central-binomial argument (`ν₁ = δ₁ − 2δ₂`, which reproves Bertrand's
postulate but with *zero* margin left over — matching this project's own finding that
`StructuralWindow.Bertrand`'s window-widening attempt was exactly circular).

**The main result** is `V_le_psi : V N ≤ psi N`, the direction of the scheme that needs no
recursive (Sylvester) refinement: it follows from `E(x) := x − x/2 − 2·(x/3) + x/6 ≤ 1` for
every `x`, checked once (`coeff_le_one`, purely arithmetic) and applied at `x = N/d` for every
divisor-candidate `d` via `T`'s divisor-sum identity (`Psi.lean`).

**Confidence note.** `coeff_le_one` is discharged by `omega`, which is expected to handle
multiple named-constant divisions (`x/2`, `x/3`, `x/6`) via its built-in div/mod support — this
is the one place in the file relying on tactic automation rather than a hand-checked identity
chain. The sum-combination step (`hcombine` inside `V_le_psi`) merges four separate `Finset.sum`s
into one via `Finset.sum_sub_distrib`/`Finset.sum_add_distrib`/`Finset.mul_sum`, applied via
`simp only` in reverse — written without a local Lean toolchain, so the exact associativity `simp`
settles on is unverified. Run `lake build` and paste the full error if something does not go
through.
-/

namespace StructuralWindow.Goldbach

open ArithmeticFunction

/-- Extends a `T`-identity sum from the smaller range `[1,M]` to the larger range `[1,N]`
    (`M ≤ N`): the extra terms (`d > M`) contribute `Λ(d)·0 = 0`, since Nat division gives
    `M / d = 0` for `d > M`. -/
theorem T_eq_sum_vonMangoldt_div_Icc {M N : ℕ} (hMN : M ≤ N) :
    T M = ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ((M / d : ℕ) : ℝ) := by
  rw [T_eq_sum_vonMangoldt_div M]
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right hMN)
  intro d hd hd'
  simp only [Finset.mem_Icc] at hd hd'
  have hM0 : M / d = 0 := Nat.div_eq_of_lt (by omega)
  simp [hM0]

/-- **The ν₂ scheme's `V`.** `V(N) = T(N) − T(N/2) − 2·T(N/3) + T(N/6)`. -/
noncomputable def V (N : ℕ) : ℝ := T N - T (N / 2) - 2 * T (N / 3) + T (N / 6)

/-- **The elementary residue bound.** `x + x/6 ≤ x/2 + 2·(x/3) + 1` for every `x` — the
    rearranged, subtraction-free form of "`E(x) ≤ 1`" for the period-6 pattern
    `E(x) = x − x/2 − 2·(x/3) + x/6`. Checked by hand against the literature (Gantumur 2025,
    Fig. 4, scheme `ν₂`): `E` takes values `0,1,1,0,0,1` on residues `0,1,2,3,4,5` mod `6`
    respectively, so `E(x) ∈ {0,1}` always — in particular `E(x) ≤ 1`. -/
theorem coeff_le_one (x : ℕ) : x + x / 6 ≤ x / 2 + 2 * (x / 3) + 1 := by omega

/-- **`V(N) ≤ ψ(N)`.** The "`E(x) ≤ 1`" direction of the scheme (needs no Sylvester recursion):
    each divisor `d`'s coefficient in `V(N)`'s expansion is `E(N/d) ≤ 1`
    (`Nat.div_div_eq_div_mul` identifies the nested divisions `(N/2)/d`, `(N/3)/d`, `(N/6)/d`
    with `E`'s own `x/2, x/3, x/6` at `x = N/d`), so termwise comparison against
    `ψ(N) = Σ_d Λ(d)` gives the bound. -/
theorem V_le_psi (N : ℕ) : V N ≤ psi N := by
  have hcombine : V N = ∑ d ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt d *
        (((N / d : ℕ) : ℝ) - ((N / 2 / d : ℕ) : ℝ) - 2 * ((N / 3 / d : ℕ) : ℝ)
          + ((N / 6 / d : ℕ) : ℝ)) := by
    unfold V
    rw [T_eq_sum_vonMangoldt_div_Icc (M := N) le_rfl,
        T_eq_sum_vonMangoldt_div_Icc (M := N / 2) (Nat.div_le_self N 2),
        T_eq_sum_vonMangoldt_div_Icc (M := N / 3) (Nat.div_le_self N 3),
        T_eq_sum_vonMangoldt_div_Icc (M := N / 6) (Nat.div_le_self N 6)]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hcombine]
  unfold psi
  refine Finset.sum_le_sum fun d _ => ?_
  have hΛnonneg : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  have hcoeff : ((N / d : ℕ) : ℝ) - ((N / 2 / d : ℕ) : ℝ) - 2 * ((N / 3 / d : ℕ) : ℝ)
      + ((N / 6 / d : ℕ) : ℝ) ≤ 1 := by
    have hd2 : N / 2 / d = N / d / 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; congr 1; ring
    have hd3 : N / 3 / d = N / d / 3 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; congr 1; ring
    have hd6 : N / 6 / d = N / d / 6 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; congr 1; ring
    rw [hd2, hd3, hd6]
    have hb := coeff_le_one (N / d)
    have hcast : ((N / d : ℕ) : ℝ) + ((N / d / 6 : ℕ) : ℝ)
        ≤ ((N / d / 2 : ℕ) : ℝ) + 2 * ((N / d / 3 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hb
    linarith [hcast]
  calc ArithmeticFunction.vonMangoldt d *
        (((N / d : ℕ) : ℝ) - ((N / 2 / d : ℕ) : ℝ) - 2 * ((N / 3 / d : ℕ) : ℝ)
          + ((N / 6 / d : ℕ) : ℝ))
      ≤ ArithmeticFunction.vonMangoldt d * 1 := by
        apply mul_le_mul_of_nonneg_left hcoeff hΛnonneg
    _ = ArithmeticFunction.vonMangoldt d := mul_one _

end StructuralWindow.Goldbach
