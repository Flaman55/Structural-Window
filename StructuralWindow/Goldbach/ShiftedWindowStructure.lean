module

public import StructuralWindow.Goldbach.ShiftedWindowBound
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Goldbach.ShiftedWindowStructure — what blocks a shifted window

A layer target `r + c` is reached by a step `k` down the base with `r - k` and `c + k` both prime
(`layer_rep_iff_shift`). This file records three structural facts about the steps that fail.

* `dead_ring`: a prime `ℓ` dividing the target `r + c` cannot block any step. If `ℓ ∣ c + k` and
  `ℓ ∣ r + c`, then `ℓ` divides the prime `r - k`, so `ℓ = r - k`: the blocking class of `ℓ` is the
  class that primality of `r - k` already excludes.
* `prime_sub_iff_avoids`, `layer_rep_iff_tail`: a witness is a prime `q = r - k` of the tail of
  the base that avoids the class of the target modulo each prime `ℓ` with `ℓ² ≤ c + k`; the small
  summand is decided by the small rings alone, read on the large summand.
* `mod_eq_of_add_of_lt`, `hasGoldbachRep_iff_residue`: past the midpoint the partner of a
  prime `q` is the remainder `n % q`; Goldbach is a prime remainder of `n` modulo a prime in
  `(n/2, n]`, or `n/2` prime.
* `half_walk`: the walk down the shifted window can stop at the midpoint `2k ≤ r - c`, where the
  two summands meet; past it every pair repeats in reverse order.
* `witness_le_prev`, `gap_below_le_of_shiftedWindowBound`: for a composite offset the first step
  lies at or below the previous prime, so `k ≥ r - r'`. The shifted-window bound therefore bounds
  every prime gap `r - r'` that is followed by a gap of at least `8` by `C · (log r)²`.
* `exists_deep_layer`, `exists_layer_without_witness_below`: for every `K` there are arbitrarily
  large primes `r` whose layer target `r + 9` has no witness with `k ≤ K`. The arrangement is
  forced by the Chinese remainder theorem and realized by Dirichlet's theorem; a bound on the
  first witness must therefore grow with `r`.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- **A ring dividing the target cannot block.** If a number `ℓ` divides both the target `r + c`
and the shifted position `c + k`, while `r - k` is prime, then `ℓ = 1` or `ℓ = r - k`. -/
theorem dead_ring {r c k ℓ : ℕ} (hk : k ≤ r) (hq : (r - k).Prime) (hn : ℓ ∣ r + c)
    (hm : ℓ ∣ c + k) : ℓ = 1 ∨ ℓ = r - k := by
  have hsum : r + c = (r - k) + (c + k) := by omega
  rw [hsum] at hn
  exact hq.eq_one_or_self_of_dvd ℓ ((Nat.dvd_add_left hm).mp hn)

/-- **The walk ends at the midpoint.** Steps past `(r - c) / 2` only repeat pairs already met in
reverse order: the step `r - c - k` exchanges the two summands. So a layer target `r + c` has a
witness `k ≤ r - c` if and only if it has one with `2 * k ≤ r - c`. -/
theorem half_walk {r c : ℕ} (hc : c ≤ r) :
    (∃ k ≤ r - c, (r - k).Prime ∧ (c + k).Prime) ↔
      ∃ k, 2 * k ≤ r - c ∧ (r - k).Prime ∧ (c + k).Prime := by
  constructor
  · rintro ⟨k, hk, hq, hp⟩
    by_cases h : 2 * k ≤ r - c
    · exact ⟨k, h, hq, hp⟩
    · refine ⟨r - c - k, by omega, ?_, ?_⟩
      · rwa [show r - (r - c - k) = c + k by omega]
      · rwa [show c + (r - c - k) = r - k by omega]
  · rintro ⟨k, hk, hq, hp⟩
    exact ⟨k, by omega, hq, hp⟩

/-- **Primality of the small summand is decided by the small rings, read on the large summand.**
For `q ≤ n`, the number `n - q` is prime exactly when it is at least `2` and, for every prime `ℓ`
with `ℓ² ≤ n - q`, the large summand `q` avoids the class of `n` modulo `ℓ`. -/
theorem prime_sub_iff_avoids {n q : ℕ} (hq : q ≤ n) :
    (n - q).Prime ↔
      2 ≤ n - q ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ * ℓ ≤ n - q → ¬ q ≡ n [MOD ℓ] := by
  constructor
  · intro hp
    refine ⟨hp.two_le, fun ℓ hℓ hsq hmod => ?_⟩
    have hdvd : ℓ ∣ n - q := (Nat.modEq_iff_dvd' hq).mp hmod
    have heq := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hdvd
    have h2 := hℓ.two_le
    rw [← heq] at hsq
    nlinarith
  · rintro ⟨h2, havoid⟩
    by_contra hnp
    have hm1 : n - q ≠ 1 := by omega
    have hmin := Nat.minFac_prime hm1
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    exact havoid _ hmin (by nlinarith) ((Nat.modEq_iff_dvd' hq).mpr (Nat.minFac_dvd _))

/-- **A layer witness is a tail prime avoiding the small classes.** For `c ≤ r`, the target `r + c`
is a sum of two primes `≤ r` exactly when some prime `q = r - k` of the base, `k ≤ r - c`, avoids
the class of `r + c` modulo every prime `ℓ` with `ℓ² ≤ c + k`. For the witnesses found in
practice `c + k` is small, so only the first few rings enter. -/
theorem layer_rep_iff_tail {r c : ℕ} (hc : c ≤ r) :
    additiveSelfContained r (r + c) ↔
      ∃ k ≤ r - c, (r - k).Prime ∧ 2 ≤ c + k ∧
        ∀ ℓ : ℕ, ℓ.Prime → ℓ * ℓ ≤ c + k → ¬ r - k ≡ r + c [MOD ℓ] := by
  rw [layer_rep_iff_shift hc]
  constructor
  · rintro ⟨k, hk, hq, hp⟩
    have h := (prime_sub_iff_avoids (n := r + c) (q := r - k) (by omega)).mp
      (by rwa [show r + c - (r - k) = c + k by omega])
    rw [show r + c - (r - k) = c + k by omega] at h
    exact ⟨k, hk, hq, h⟩
  · rintro ⟨k, hk, hq, h2, havoid⟩
    refine ⟨k, hk, hq, ?_⟩
    have h := (prime_sub_iff_avoids (n := r + c) (q := r - k) (by omega)).mpr
      (by rw [show r + c - (r - k) = c + k by omega]; exact ⟨h2, havoid⟩)
    rwa [show r + c - (r - k) = c + k by omega] at h

/-- **The partner is a remainder.** If `p + q = n` with `p < q`, then `n % q = p`, so that
`n = q + n % q`. -/
theorem mod_eq_of_add_of_lt {p q n : ℕ} (h : p + q = n) (hpq : p < q) : n % q = p := by
  subst h
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hpq]

/-- **Goldbach in residue form.** An even `n` is a sum of two primes exactly when either
`n / 2` is prime, or some prime `q` with `q ≤ n < 2q` leaves a prime remainder `n % q`. On the
diagonal `p + q = n` of the prime grid, the remainder `n % q` is the height of the diagonal
above `q`, for every `q` past the midpoint. -/
theorem hasGoldbachRep_iff_residue (n : ℕ) :
    hasGoldbachRep n ↔
      (∃ q : ℕ, q.Prime ∧ q ≤ n ∧ n < 2 * q ∧ (n % q).Prime) ∨ (∃ q : ℕ, q.Prime ∧ 2 * q = n) := by
  constructor
  · rintro ⟨p, q, hp, hq, hsum⟩
    rcases lt_trichotomy p q with hlt | heq | hgt
    · left
      refine ⟨q, hq, by omega, by omega, ?_⟩
      rwa [mod_eq_of_add_of_lt hsum hlt]
    · right
      exact ⟨q, hq, by omega⟩
    · left
      refine ⟨p, hp, by omega, by omega, ?_⟩
      rwa [mod_eq_of_add_of_lt (show q + p = n by omega) hgt]
  · rintro (⟨q, hq, hqn, hn2, hr⟩ | ⟨q, hq, h2⟩)
    · have hmod : n % q = n - q := by
        rw [Nat.mod_eq_sub_mod hqn, Nat.mod_eq_of_lt (by omega)]
      refine ⟨n % q, q, hr, hq, ?_⟩
      omega
    · exact ⟨q, q, hq, hq, by omega⟩

/-- **The first witness of a composite offset lies below the previous prime.** -/
theorem witness_le_prev {r' r c k : ℕ} (hr' : r' < r) (hgap : NoPrimeBetween r' r)
    (hc : ¬ c.Prime) (hq : (r - k).Prime) (hp : (c + k).Prime) : r - r' ≤ k := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hc (by simpa using hp)
  by_contra h
  have hlt : r' < r - k := by omega
  have := hgap (r - k) hq hlt
  have hpos : 0 < r - k := hq.pos
  omega

/-- **The shifted-window bound contains a gap bound.** If `ShiftedWindowBound C` holds, every
prime gap `r - r'` directly below a prime `r` whose next gap is at least `8` is at most
`C · (log r)²`. -/
theorem gap_below_le_of_shiftedWindowBound {C : ℝ} (h : ShiftedWindowBound C) {r' r s : ℕ}
    (hr3 : 3 ≤ r) (hrp : r.Prime) (hs : s.Prime) (hr' : r' < r) (hgap' : NoPrimeBetween r' r)
    (hrs : r < s) (hgap : NoPrimeBetween r s) (h8 : 8 ≤ s - r) :
    ((r - r' : ℕ) : ℝ) ≤ C * Real.log r ^ 2 := by
  obtain ⟨k, hkC, -, hq, hp⟩ :=
    h r s 9 hr3 hrp hs hrs hgap (by norm_num) (by omega) (by norm_num)
  have hle := witness_le_prev hr' hgap' (by norm_num) hq hp
  calc ((r - r' : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    _ ≤ C * Real.log r ^ 2 := hkC

/-- The `n`-th prime is at least `n`. -/
theorem le_nth_prime (n : ℕ) : n ≤ Nat.nth Nat.Prime n :=
  Nat.le_nth fun hf => absurd hf Nat.infinite_setOfPred_prime

/-- **Deep blocks exist at every depth.** For every `K` and `n` there is a prime `r > n` such that
`r + 1, …, r + 7` and `r - 1, …, r - K` are all composite. Each of these positions is assigned its
own prime modulus, the Chinese remainder theorem fixes one residue of `r`, and Dirichlet's theorem
supplies primes in that residue class. -/
theorem exists_deep_layer (K n : ℕ) :
    ∃ r > n, r.Prime ∧ (∀ i, 1 ≤ i → i ≤ 7 → ¬ (r + i).Prime) ∧
      (∀ k, 1 ≤ k → k ≤ K → ¬ (r - k).Prime) := by
  -- positions `r + t - K` for `t ∈ T`, i.e. `r - K, …, r - 1, r + 1, …, r + 7`
  set T : Finset ℕ := (Finset.range (K + 8)).erase K with hT
  set ℓ : ℕ → ℕ := fun t => Nat.nth Nat.Prime (K + 8 + t) with hℓ
  have hℓp : ∀ t, (ℓ t).Prime := fun t => Nat.prime_nth_prime _
  have hℓbig : ∀ t, K + 8 + t ≤ ℓ t := fun t => le_nth_prime _
  have hℓinj : ∀ s t, ℓ s = ℓ t → s = t := by
    intro s t hst
    have := Nat.nth_injective Nat.infinite_setOfPred_prime hst
    omega
  have hs0 : ∀ t ∈ T, ℓ t ≠ 0 := fun t _ => (hℓp t).ne_zero
  have hpp : Set.Pairwise (T : Set ℕ) (Function.onFun Nat.Coprime ℓ) := by
    intro s _ t _ hst
    exact (Nat.coprime_primes (hℓp s) (hℓp t)).mpr (fun h => hst (hℓinj s t h))
  set a : ℕ → ℕ := fun t => K + ℓ t - t with ha
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset a ℓ T hs0 hpp
  set M : ℕ := ∏ t ∈ T, ℓ t with hM
  have hMpos : 0 < M := Finset.prod_pos fun t _ => (hℓp t).pos
  have hdvdM : ∀ t ∈ T, ℓ t ∣ M := fun t ht => Finset.dvd_prod_of_mem ℓ ht
  -- the key congruence: `x + t ≡ K` modulo `ℓ t`
  have hkey : ∀ y, ∀ t ∈ T, y ≡ x [MOD ℓ t] → y + t ≡ K [MOD ℓ t] := by
    intro y t ht hy
    have h1 : y + t ≡ a t + t [MOD ℓ t] := (hy.trans (hx t ht)).add_right t
    have h2 : a t + t = K + ℓ t := by
      have := hℓbig t
      simp only [ha]
      omega
    rw [h2] at h1
    exact h1.trans (by simp [Nat.ModEq])
  have hcop : Nat.Coprime x M := by
    refine Nat.Coprime.prod_right fun t ht => ?_
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hℓp t)]
    intro hdvd
    have h1 := hkey x t ht (Nat.ModEq.refl x)
    have htK : t ≠ K := (Finset.mem_erase.mp ht).1
    have htlt : t < K + 8 := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
    have hb := hℓbig t
    have h2 : (x + t) % ℓ t = t := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (show t < ℓ t by omega)]
    have h3 : K % ℓ t = K := Nat.mod_eq_of_lt (by omega)
    unfold Nat.ModEq at h1
    omega
  have hcopZ : IsCoprime (x : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  obtain ⟨r, hrn, hrp, hrx⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (n + K + M) hMpos.ne' hcopZ
  have hrx' : r ≡ x [MOD M] := Int.natCast_modEq_iff.mp hrx
  have hpos : ∀ t ∈ T, ℓ t ∣ r + t - K := by
    intro t ht
    have h1 := hkey r t ht (hrx'.of_dvd (hdvdM t ht))
    have hK : K ≤ r + t := by omega
    have : r + t - K + K = r + t := by omega
    rw [← this] at h1
    exact (Nat.modEq_zero_iff_dvd).mp
      (Nat.ModEq.add_right_cancel' K (by simpa using h1))
  have hbig : ∀ t ∈ T, ℓ t < r + t - K := by
    intro t ht
    have := Nat.le_of_dvd hMpos (hdvdM t ht)
    omega
  have hcomp : ∀ t ∈ T, ¬ (r + t - K).Prime := by
    intro t ht hp
    have := (Nat.prime_dvd_prime_iff_eq (hℓp t) hp).mp (hpos t ht)
    have := hbig t ht
    omega
  refine ⟨r, by omega, hrp, ?_, ?_⟩
  · intro i hi1 hi7
    have ht : K + i ∈ T := by
      rw [hT, Finset.mem_erase, Finset.mem_range]; omega
    have := hcomp (K + i) ht
    rwa [show r + (K + i) - K = r + i by omega] at this
  · intro k hk1 hkK
    have ht : K - k ∈ T := by
      rw [hT, Finset.mem_erase, Finset.mem_range]; omega
    have := hcomp (K - k) ht
    rwa [show r + (K - k) - K = r - k by omega] at this

/-- **No uniform depth.** For every `K` there are arbitrarily large primes `r` whose next prime
gap is at least `8` and whose layer target `r + 9` has no representation `(r - k) + (9 + k)` with
`k ≤ K`. -/
theorem exists_layer_without_witness_below (K n : ℕ) :
    ∃ r > n, r.Prime ∧ NoPrimeBetween r (r + 8) ∧
      ∀ k ≤ K, ¬ ((r - k).Prime ∧ (9 + k).Prime) := by
  obtain ⟨r, hrn, hrp, habove, hbelow⟩ := exists_deep_layer K n
  refine ⟨r, hrn, hrp, ?_, ?_⟩
  · intro t ht hrt
    by_contra h
    exact habove (t - r) (by omega) (by omega) (by rwa [show r + (t - r) = t by omega])
  · rintro k hk ⟨hq, hp⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact absurd hp (by norm_num)
    · exact hbelow k hk0 hk hq

end StructuralWindow.Goldbach
