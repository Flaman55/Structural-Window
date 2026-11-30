module

public import StructuralWindow.Goldbach.PairGrowth
public import StructuralWindow.Goldbach.PrimeWindow

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Goldbach.PrimeCountingBound — `primeCountUpTo(N) ≥ θ(N)/log N`

The second of two counting estimates: how many index PAIRS are
added at each cascade step vs how many NEW even numbers that step needs to cover
(`MonotoneReach.card_newIndexPairs`). This gap needs something stronger than
`PairGrowth.primeCountUpTo_anchor_ge` (linear in `k`, too weak -- the window size grows
exponentially in `k`, not linearly).

The missing ingredient already EXISTED in the project in the form of `theta_ge_linear`
(`PrimeWindow.lean`) -- an elementary, PNT-free lower bound on `θ(N) = Σ_{p≤N} log p`,
built from the ν₂ scheme (a `decide +kernel` margin) plus a correction for prime powers
(`PrimePowerGap.psi_sub_theta_le`). Only ONE trivial step was missing: converting `θ(N)`
into `primeCountUpTo(N)` via the simplest possible bound -- every term of the sum
`θ(N) = Σ_{p≤N} log p` satisfies `log p ≤ log N` (since `p≤N`), so
`θ(N) ≤ primeCountUpTo(N)·log N`. Hence `primeCountUpTo(N) ≥ θ(N)/log N`, and combined
with `theta_ge_linear`: `primeCountUpTo(N) ≥ (A_ν2·N − C·log N − C − √N·log N)/log N` --
zero new analysis, just combining two existing pieces.

**Why this suffices where the linear `primeCountUpTo_anchor_ge` did not**: the dominant
term is now `A_ν2·N/log N`, meaning the base size grows SUPERLINEARLY in `N` (and hence,
combined with the cascade, much faster than linearly in `k`) -- this is exactly the right
order of magnitude (the classical `π(N) ~ N/log N`), just proved here elementarily, with
an explicit constant, without citing PNT.
-/

namespace StructuralWindow.Goldbach

/-- The sets `Icc 1 N` and `Icc 2 N` filtered by primality coincide -- `1` is never prime,
    so its presence/absence at the lower end of the interval changes nothing. A bridge
    between the definition of `theta` (`Icc 1 N`) and `primeCountUpTo` (`Icc 2 N`). -/
theorem icc1_filter_prime_eq_icc2_filter_prime (N : ℕ) :
    (Finset.Icc 1 N).filter Nat.Prime = (Finset.Icc 2 N).filter Nat.Prime := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, h2⟩, hp⟩
    exact ⟨⟨hp.two_le, h2⟩, hp⟩
  · rintro ⟨⟨h1, h2⟩, hp⟩
    exact ⟨⟨by omega, h2⟩, hp⟩

/-- **`θ(N) ≤ primeCountUpTo(N)·log N`.** Every term of the sum defining `θ` is `log p`
    for a prime `p ≤ N`, so `log p ≤ log N` (monotonicity of `log`, `p ≥ 2 > 0`) --
    summing this uniform upper bound over `primeCountUpTo N` terms gives the result
    directly, without any density estimate. -/
theorem theta_le_primeCountUpTo_mul_log (N : ℕ) (hN : 2 ≤ N) :
    theta N ≤ (primeCountUpTo N : ℝ) * Real.log N := by
  unfold theta primeCountUpTo
  rw [icc1_filter_prime_eq_icc2_filter_prime N]
  have hbound : ∀ n ∈ (Finset.Icc 2 N).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt n ≤ Real.log N := by
    intro n hn
    obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, hNn⟩ := Finset.mem_Icc.mp hmem
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    apply Real.log_le_log (by exact_mod_cast hp.pos)
    exact_mod_cast hNn
  calc ∑ n ∈ (Finset.Icc 2 N).filter Nat.Prime, ArithmeticFunction.vonMangoldt n
      ≤ ∑ _n ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log N :=
        Finset.sum_le_sum hbound
    _ = ((Finset.Icc 2 N).filter Nat.Prime).card * Real.log N := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **`primeCountUpTo(N) ≥ (A_ν2·N − C·log N − C − √N·log N)/log N`, for `N ≥ 6`.**
    A combination of `theta_ge_linear` (a lower bound on `θ`) with
    `theta_le_primeCountUpTo_mul_log` (an upper bound on `θ` via the base size) --
    transitivity of inequalities, zero new analytic content. -/
theorem primeCountUpTo_ge_linear :
    ∃ C : ℝ, ∀ N : ℕ, 6 ≤ N →
      (A_ν2 * (N : ℝ) - C * Real.log N - C - (Nat.sqrt N : ℝ) * Real.log N) / Real.log N
        ≤ (primeCountUpTo N : ℝ) := by
  obtain ⟨C, hC⟩ := theta_ge_linear
  refine ⟨C, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log N := Real.log_pos hN1
  rw [div_le_iff₀ hlog_pos]
  have h1 := hC N hN
  have h2 := theta_le_primeCountUpTo_mul_log N (by omega)
  linarith [h1, h2]

end StructuralWindow.Goldbach
