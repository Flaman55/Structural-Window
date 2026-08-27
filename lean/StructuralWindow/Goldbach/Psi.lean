import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Intervals
import StructuralWindow.Goldbach.StirlingBounds

/-!
# StructuralWindow.Goldbach.Psi — Chebyshev's `ψ`, built from scratch, and the `T`-identity

Phase 2 of the `AnchorDoublingRate` plan. `Mathlib.NumberTheory.Chebyshev` (which defines `ψ`,
`θ` directly) postdates the pinned `v4.14.0` — confirmed by checking the tag's tree directly
earlier in this project's history — so `ψ` is built here from primitives that *are* present at
the pin: `ArithmeticFunction.vonMangoldt` (`Mathlib.NumberTheory.VonMangoldt`) and its
divisor-sum identity `vonMangoldt_sum : ∑ i ∈ n.divisors, Λ i = log n`.

**The main result of this file** is the identity

    T(N) = Σ_{d=1}^{N} Λ(d) · (N / d)

(`T_eq_sum_vonMangoldt_div`), obtained by (1) rewriting `T(N) = log(N!)` as `Σ_{n=1}^N log n`
(via `Finset.prod_Icc_succ_top` + `Real.log_prod`), (2) expanding each `log n` via
`vonMangoldt_sum`, and (3) swapping the resulting double sum over `{(n,d) : 1≤n≤N, d∣n}` — grouped
first by `n` (giving `Σ_n log n`), then regrouped by `d` (giving `Σ_d Λ(d)·(N/d)`, via
`Nat.card_multiples'`, counting how many `n ∈ [1,N]` each `d` divides). This is the specific
instance needed here of the general identity `T(x) = Σ_{k≤x} ψ(x/k)` from the literature
(Gantumur 2025, "Chebyshev-Sylvester method", eq. 17) — proved directly, not via the general
Dirichlet-hyperbola machinery (`Mathlib.NumberTheory.AbelSummation`), since only this one finite
identity is needed.

**Confidence note.** Every named Mathlib lemma below (`Finset.prod_Icc_succ_top`,
`Real.log_prod`, `ArithmeticFunction.vonMangoldt_sum`, `Nat.card_multiples'`,
`Nat.mem_divisors`) was checked to exist at this exact pin by inspecting the Mathlib source
directly, not from memory — but their composition here is unverified by a compiler. Run
`lake build` and paste the full error if something does not go through.
-/

open Finset

namespace StructuralWindow.Goldbach

/-- Chebyshev's `ψ`: `ψ(N) = Σ_{n=1}^N Λ(n)`. Not present in the pinned Mathlib — built here
    from `ArithmeticFunction.vonMangoldt`. -/
noncomputable def psi (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n

theorem psi_nonneg (N : ℕ) : 0 ≤ psi N :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem psi_mono : Monotone psi := by
  intro a b hab
  unfold psi
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
    fun i _ _ => ArithmeticFunction.vonMangoldt_nonneg

/-! ## `N! = ∏_{i=1}^N i`, and `T(N) = Σ_{n=1}^N log n` -/

theorem prod_Icc_one_eq_factorial (N : ℕ) : ∏ i ∈ Finset.Icc 1 N, i = Nat.factorial N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ, mul_comm]

/-- `T(N) = Σ_{n=1}^N log n`: unfolds `T`'s definition (`log(N!)`) via the factorial-as-product
    identity above and `Real.log_prod` (each factor `n ∈ [1,N]` is nonzero). -/
theorem T_eq_sum_log (N : ℕ) : T N = ∑ n ∈ Finset.Icc 1 N, Real.log n := by
  unfold T
  rw [← prod_Icc_one_eq_factorial]
  push_cast
  rw [Real.log_prod]
  intro n hn
  simp only [Finset.mem_Icc] at hn
  exact_mod_cast (by omega : n ≠ 0)

/-! ## The divisor-set / range-filter bridge -/

/-- For `1 ≤ n ≤ N`, the divisors of `n` are exactly the elements of `Icc 1 N` dividing `n`
    (every divisor of a positive `n` lies in `[1, n] ⊆ [1, N]`). -/
theorem divisors_eq_filter_Icc {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    n.divisors = (Finset.Icc 1 N).filter (· ∣ n) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hdvd, hn0⟩
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · exfalso; rw [hd0] at hdvd; exact hn0 (Nat.eq_zero_of_zero_dvd hdvd)
      · exact hd0
    exact ⟨⟨by omega, (Nat.le_of_dvd (by omega) hdvd).trans hnN⟩, hdvd⟩
  · rintro ⟨⟨_, _⟩, hdvd⟩
    exact ⟨hdvd, by omega⟩

/-- The number of elements of `Icc 1 N` divisible by `d` is `N / d`, bridging to
    `Nat.card_multiples'` (stated over `range N.succ`). -/
theorem Icc_one_filter_dvd_card (N d : ℕ) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card = N / d := by
  rw [← Nat.card_multiples' N d]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by omega, by omega⟩, h3⟩

/-! ## The `T`-identity -/

/-- **The main identity.** `T(N) = Σ_{d=1}^N Λ(d) · (N/d)`. -/
theorem T_eq_sum_vonMangoldt_div (N : ℕ) :
    T N = ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  rw [T_eq_sum_log]
  have hstep1 : ∀ n ∈ Finset.Icc 1 N, Real.log n =
      ∑ d ∈ Finset.Icc 1 N, if d ∣ n then ArithmeticFunction.vonMangoldt d else 0 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    rw [← Finset.sum_filter, ← divisors_eq_filter_Icc hn.1 hn.2,
        ArithmeticFunction.vonMangoldt_sum]
  rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Icc_one_filter_dvd_card]
  ring

end StructuralWindow.Goldbach
