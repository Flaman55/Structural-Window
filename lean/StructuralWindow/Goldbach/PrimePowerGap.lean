import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import StructuralWindow.Goldbach.PsiLowerBound

/-!
# StructuralWindow.Goldbach.PrimePowerGap — `ψ(N) − θ(N) ≤ √N · log N`

Phase 4 of the `AnchorDoublingRate` plan: bounds the gap between Chebyshev's `ψ` (all prime
powers) and `θ` (primes only), so that a `ψ`-jump in a window eventually forces a genuine new
*prime*, not just a prime power.

**The classical argument.** `ψ(N) − θ(N)` sums `Λ(n) = log(minFac n)` over composite prime
powers `n = p^k` (`k ≥ 2`) up to `N`. Every such `n` has `minFac n = p` with `p² ≤ n ≤ N`
(`minFac_mem_Icc_of_composite_primePow`), so grouping the sum by `p` (`Finset.sum_fiberwise_of_maps_to`,
the same "regroup a sum by a projection" combinator used nowhere else yet in this project) reduces
the problem to a bound *per prime* `p ≤ √N`: the exponents `k` contributing at a fixed `p` are
`2, 3, …` up to `Nat.log p N` (`Nat.pow_le_iff_le_log`), and their combined weight telescopes to at
most `Nat.log p N · log p ≤ log N` (`Nat.pow_log_le_self`, `fiber_sum_le_log`). Summing this
uniform `log N` bound over the `≤ √N` candidate primes gives the final `√N · log N` bound
(`psi_sub_theta_le`) — far smaller than `AnchorDoublingRate`'s target linear-in-`N` scale, so this
correction is absorbed for free once combined with `PsiLowerBound`'s `ψ(N) ≥ A·N − O(log N)`.

**Confidence note.** This is the most combinatorially involved file in the `AnchorDoublingRate`
plan so far: it uses the prime-power reconstruction identity
`IsPrimePow.minFac_pow_factorization_eq` (`n.minFac ^ n.factorization n.minFac = n`) to get an
*injective* map from each fiber into an interval of exponents, and `Finset.card_le_card_of_injOn`
to turn that into a cardinality bound. Every named lemma below was checked to exist at the pinned
`v4.14.0` by inspecting `Mathlib/Algebra/IsPrimePow.lean`, `Mathlib/Data/Nat/Factorization/PrimePow.lean`,
`Mathlib/Data/Nat/Sqrt.lean`, `Mathlib/Data/Nat/Log.lean`, and
`Mathlib/Algebra/BigOperators/Group/Finset.lean` directly — but this file's *composition* of them
is unverified by a compiler. Run `lake build` and paste the full error if something does not go
through; expect this file in particular to need a round of fixes.
-/

namespace StructuralWindow.Goldbach

open ArithmeticFunction

/-- Chebyshev's `θ`: `θ(N) = Σ_{p ≤ N, p prime} log p` (written via `Λ`, which agrees with
    `Real.log p` exactly on primes). -/
noncomputable def theta (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter Nat.Prime, ArithmeticFunction.vonMangoldt n

theorem theta_nonneg (N : ℕ) : 0 ≤ theta N :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

/-- Splits `ψ` into the prime part `θ` and the rest (composite `n`, i.e. `n` not prime — this
    still includes non-prime-power `n`, which contribute `0` and are discarded next). -/
theorem psi_eq_theta_add_composite (N : ℕ) :
    psi N = theta N +
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
  unfold psi theta
  exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime
    ArithmeticFunction.vonMangoldt).symm

/-- Narrowing the "composite" filter to prime powers changes nothing: `Λ` vanishes on every
    composite `n` that is *not* a prime power (`vonMangoldt_eq_zero_iff`). -/
theorem composite_sum_eq_primePow_sum (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n
      = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n),
          ArithmeticFunction.vonMangoldt n := by
  refine (Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)).symm
  · simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1⟩
  · simp only [Finset.mem_filter] at hn hn'
    have hnp : ¬ IsPrimePow n := fun h => hn' ⟨hn.1, hn.2, h⟩
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp

/-- For a composite prime power `n`, the exponent of `minFac n` in `n`'s factorization is `≥ 2`
    — exponent `1` would make `n = minFac n` prime, contradicting compositeness. -/
theorem two_le_factorization_minFac_of_composite_primePow {n : ℕ} (hnp : ¬ n.Prime)
    (hpow : IsPrimePow n) : 2 ≤ n.factorization n.minFac := by
  have hprime : n.minFac.Prime := Nat.minFac_prime hpow.ne_one
  have hrecon : n.minFac ^ n.factorization n.minFac = n := hpow.minFac_pow_factorization_eq
  have hk_pos : 0 < n.factorization n.minFac :=
    Nat.pos_of_ne_zero hpow.factorization_minFac_ne_zero
  rcases Nat.lt_or_ge (n.factorization n.minFac) 2 with h | h
  · exfalso
    have hk1 : n.factorization n.minFac = 1 := by omega
    exact hnp (by rw [← hrecon, hk1, pow_one]; exact hprime)
  · exact h

/-- **The `minFac`-image bound.** Every composite prime power `n ≤ N` has `minFac n` a prime
    with `(minFac n)² ≤ n ≤ N`, hence `minFac n ≤ √N`. -/
theorem minFac_mem_Icc_of_composite_primePow {N n : ℕ}
    (hn : n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)) :
    n.minFac ∈ Finset.Icc 2 (Nat.sqrt N) := by
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn
  obtain ⟨⟨_, hnN⟩, hnp, hpow⟩ := hn
  have hprime : n.minFac.Prime := Nat.minFac_prime hpow.ne_one
  have hrecon : n.minFac ^ n.factorization n.minFac = n := hpow.minFac_pow_factorization_eq
  have hk2 : 2 ≤ n.factorization n.minFac :=
    two_le_factorization_minFac_of_composite_primePow hnp hpow
  have hsq : n.minFac * n.minFac ≤ n := by
    calc n.minFac * n.minFac = n.minFac ^ 2 := (sq n.minFac).symm
      _ ≤ n.minFac ^ n.factorization n.minFac := Nat.pow_le_pow_right hprime.one_lt.le hk2
      _ = n := hrecon
  exact Finset.mem_Icc.mpr ⟨hprime.two_le, Nat.le_sqrt.mpr (hsq.trans hnN)⟩

/-- **The per-prime fiber bound.** Fixing `p = minFac n`, the composite prime powers of `p` up to
    `N` are `p², p³, …, p^(Nat.log p N)` — an injective image (via the reconstruction identity)
    into `Icc 2 (Nat.log p N)` — so their total `Λ`-weight is at most
    `Nat.log p N · log p ≤ log N`. -/
theorem fiber_sum_le_log (N p : ℕ) (hN : N ≠ 0) (hp : 1 < p) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => (¬ n.Prime ∧ IsPrimePow n) ∧ n.minFac = p),
      ArithmeticFunction.vonMangoldt n ≤ Real.log N := by
  set fiber := (Finset.Icc 1 N).filter (fun n => (¬ n.Prime ∧ IsPrimePow n) ∧ n.minFac = p) with
    hfiber
  have hval : ∀ n ∈ fiber, ArithmeticFunction.vonMangoldt n = Real.log p := by
    intro n hn
    rw [hfiber, Finset.mem_filter] at hn
    obtain ⟨_, ⟨_, hpow⟩, hmf⟩ := hn
    rw [ArithmeticFunction.vonMangoldt_apply, if_pos hpow, hmf]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  have hcard : fiber.card ≤ (Finset.Icc 2 (Nat.log p N)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n.factorization p)
    · intro n hn
      rw [hfiber, Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_Icc]
      obtain ⟨⟨_, hnN⟩, ⟨hnp, hpow⟩, hmf⟩ := hn
      have hk2 : 2 ≤ n.factorization n.minFac :=
        two_le_factorization_minFac_of_composite_primePow hnp hpow
      have hrecon : p ^ n.factorization p = n := by
        rw [← hmf]; exact hpow.minFac_pow_factorization_eq
      refine ⟨hmf ▸ hk2, ?_⟩
      have hle : p ^ n.factorization p ≤ N := by rw [hrecon]; exact hnN
      exact (Nat.pow_le_iff_le_log hp hN).mp hle
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_coe, hfiber, Finset.mem_filter] at hn₁ hn₂
      obtain ⟨_, ⟨_, hpow₁⟩, hmf₁⟩ := hn₁
      obtain ⟨_, ⟨_, hpow₂⟩, hmf₂⟩ := hn₂
      have h1 : p ^ n₁.factorization p = n₁ := by rw [← hmf₁]; exact hpow₁.minFac_pow_factorization_eq
      have h2 : p ^ n₂.factorization p = n₂ := by rw [← hmf₂]; exact hpow₂.minFac_pow_factorization_eq
      have heq' : n₁.factorization p = n₂.factorization p := heq
      rw [← h1, ← h2, heq']
  have hcardIcc : (Finset.Icc 2 (Nat.log p N)).card ≤ Nat.log p N := by
    rw [Nat.card_Icc]; omega
  have hcardR : (fiber.card : ℝ) ≤ (Nat.log p N : ℝ) := by exact_mod_cast hcard.trans hcardIcc
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hstep : (fiber.card : ℝ) * Real.log p ≤ (Nat.log p N : ℝ) * Real.log p :=
    mul_le_mul_of_nonneg_right hcardR (le_of_lt hlogp_pos)
  have hpowbound : (p : ℝ) ^ (Nat.log p N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self p hN
  have hppos : (0 : ℝ) < (p : ℝ) ^ (Nat.log p N) := by positivity
  have hfinal : (Nat.log p N : ℝ) * Real.log p ≤ Real.log N := by
    have hlog := Real.log_le_log hppos hpowbound
    rwa [Real.log_pow] at hlog
  linarith [hstep, hfinal]

/-- **The main bound: `ψ(N) − θ(N) ≤ √N · log N`.** Combines the fiberwise regrouping with the
    per-prime bound above. -/
theorem psi_sub_theta_le (N : ℕ) (hN : N ≠ 0) :
    psi N - theta N ≤ (Nat.sqrt N : ℝ) * Real.log N := by
  set s := (Finset.Icc 1 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n) with hs
  have hmaps : ∀ n ∈ s, n.minFac ∈ Finset.Icc 2 (Nat.sqrt N) := by
    intro n hn; exact minFac_mem_Icc_of_composite_primePow (hs ▸ hn)
  have hfiberwise := Finset.sum_fiberwise_of_maps_to hmaps (fun n => ArithmeticFunction.vonMangoldt n)
  have hbound : ∀ p ∈ Finset.Icc 2 (Nat.sqrt N),
      ∑ n ∈ s.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n ≤ Real.log N := by
    intro p hp
    simp only [Finset.mem_Icc] at hp
    rw [hs, Finset.filter_filter]
    exact fiber_sum_le_log N p hN (by omega)
  have hcard : (Finset.Icc 2 (Nat.sqrt N)).card ≤ Nat.sqrt N := by
    rw [Nat.card_Icc]; omega
  have hcardR : ((Finset.Icc 2 (Nat.sqrt N)).card : ℝ) ≤ (Nat.sqrt N : ℝ) := by
    exact_mod_cast hcard
  have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
  calc psi N - theta N
      = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
        rw [psi_eq_theta_add_composite N]; ring
    _ = ∑ n ∈ s, ArithmeticFunction.vonMangoldt n := composite_sum_eq_primePow_sum N
    _ = ∑ p ∈ Finset.Icc 2 (Nat.sqrt N), ∑ n ∈ s.filter (fun n => n.minFac = p),
          ArithmeticFunction.vonMangoldt n := hfiberwise.symm
    _ ≤ ∑ _p ∈ Finset.Icc 2 (Nat.sqrt N), Real.log N := Finset.sum_le_sum hbound
    _ = ((Finset.Icc 2 (Nat.sqrt N)).card : ℝ) * Real.log N := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.sqrt N : ℝ) * Real.log N := mul_le_mul_of_nonneg_right hcardR hlogN_nonneg

end StructuralWindow.Goldbach
