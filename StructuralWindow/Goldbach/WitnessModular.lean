module

public import StructuralWindow.Goldbach.SmallWitness

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Goldbach — WitnessModular (excluding candidates mod L, any prime)

An empirical finding (`witness_scan2.py`, N=2×10⁷, ~3.3M points per residue class mod 6):
the residual `log(witness) − step_average` depends strongly and statistically
overwhelmingly on `n mod 3` (`n mod 6 = 0` → residual ≈ −0.12; `= 4` (i.e. `n≡1 mod3`) →
≈ −0.03; `= 2` (i.e. `n≡2 mod3`) → ≈ +0.15 — differences of the order of hundreds of
standard errors, not noise).

The mechanism is fully elementary, zero analytic input, and works for ANY prime `L`, not
only 3: if `p ≡ n (mod L)`, then `n − p ≡ 0 (mod L)`, so `n − p` (if `> L`) is divisible by
`L` and larger than `L` — composite. Such a `p` can NEVER be a witness, regardless of
whether `p = L` or not (the computation does not need this distinction -- verified; the
first version of this file assumed `p ≠ 3` unnecessarily).

For `L = 3` this deterministically forces about half of the candidates to drop out,
depending on `n mod 3`. Among the smallest ~17 primes (excluding 2, 3) there are 10 with
residue `≡2 (mod 3)` and only 7 with residue `≡1` — a finite, checkable fact about a
specific stretch of primes (not a density hypothesis at infinity) -- hence when
`n≡2 (mod 3)`, it is precisely this larger pool of small candidates that drops out, and one
must search further.

**Scope.** This NARROWS the search space and EXPLAINS the measured
asymmetry -- it does not prove the existence of a witness. It is not a step toward
`WitnessStepBound` as a whole (that still requires an existence argument, exactly where the
parity problem lies), only a precise, fully elementary description of ONE of the mechanisms
governing its size. The generalization below (any prime `L`) is a step toward combining
exclusions via CRT over several small moduli at once (`5, 7, 11, ...`), measured
empirically separately.
-/

namespace StructuralWindow.Goldbach

/-- **Exclusion mod `L`, for any prime `L`.** If `p` shares the same residue mod `L` as
    `n`, and the pair `p+q=n` has `q > L`, then `q` cannot be prime — `n-p` (i.e. `q`) is
    divisible by `L` and larger than `L`, hence composite. Zero analytic input, no need to
    distinguish `p = L` from `p ≠ L` (unnecessary -- the computation works the same
    either way). -/
theorem not_prime_of_modL_forced {n p q L : ℕ} (hL : L.Prime) (hpq : p + q = n)
    (hmod : p % L = n % L) (hqL : L < q) : ¬ q.Prime := by
  intro hqp
  have hple : p ≤ n := by omega
  have hdvd' : L ∣ (n - p) := (Nat.modEq_iff_dvd' hple).mp hmod
  have hqeq : q = n - p := by omega
  have hdvd : L ∣ q := by rw [hqeq]; exact hdvd'
  have hL2 := hL.two_le
  rcases hqp.eq_one_or_self_of_dvd L hdvd with h | h <;> omega

/-- **Positive reformulation, any `L`.** Every working witness (with partner `q > L`) must
    have `p % L ≠ n % L` — candidates matching `n`'s residue mod `L` can be skipped right
    away. -/
theorem witness_modL_ne {n p q L : ℕ} (hL : L.Prime) (hpq : p + q = n) (hqL : L < q)
    (hqp : q.Prime) : p % L ≠ n % L := fun hmod =>
  not_prime_of_modL_forced hL hpq hmod hqL hqp

/-- **The case `L = 3`** (the one the data analysis found), as a consequence of the
    general theorem above. -/
theorem not_prime_of_mod3_forced {n p q : ℕ} (hpq : p + q = n) (hmod : p % 3 = n % 3)
    (hq3 : 3 < q) : ¬ q.Prime :=
  not_prime_of_modL_forced (by norm_num) hpq hmod hq3

/-- Positive reformulation for `L = 3`. -/
theorem witness_mod3_ne {n p q : ℕ} (hpq : p + q = n) (hq3 : 3 < q) (hqp : q.Prime) :
    p % 3 ≠ n % 3 :=
  witness_modL_ne (by norm_num) hpq hq3 hqp

/-! ## Combining over a finite list of moduli (CRT)

An empirical counterpart (`witness_scan3.py`, `witness_scan4_parallel.py`): for every `n`
we compute `d_theory(n)`/`d_actual(n)` — the fraction of small candidates `p` that survive
exclusion simultaneously across ALL moduli in a fixed list of primes
`{3,5,7,11,13,17,19,23,...}`. The measured correlation of this quantity with the
(residual-adjusted) size of the actual witness increases monotonically with the number of
added moduli — from `r≈-0.14` (4 moduli) to `r≈-0.22` (40 moduli) at `N=5×10⁸`, with
decreasing but still nonzero marginal increments (converging, not flat, within the examined
range).

The theorems below are **exactly the same fact that the script computes** — not a density
hypothesis, just a finite conjunction/disjunction of `not_prime_of_modL_forced` over the
list. They formalize the MECHANISM behind the measured correlation; they do not prove that
such a `p` exists (that is still `WitnessStepBound`), only that every working witness must
avoid every residue on the list simultaneously — and anyone who hits any one of them drops
out immediately. -/

/-- **Positive version, list of moduli.** If a witness `p` works (its partner `q` is prime
    and larger than EVERY modulus on the list), then `p` avoids ALL residues `n mod L` on
    the list simultaneously. Exactly this conjunction is what `d_actual`/`d_theory` count
    as "the candidate survived". A simple consequence of `witness_modL_ne`, applied
    pointwise to each element of the list. -/
theorem witness_avoids_all_moduli {n p q : ℕ} {moduli : List ℕ}
    (hall : ∀ L ∈ moduli, L.Prime) (hpq : p + q = n) (hqL : ∀ L ∈ moduli, L < q)
    (hqp : q.Prime) : ∀ L ∈ moduli, p % L ≠ n % L := by
  intro L hL
  exact witness_modL_ne (hall L hL) hpq (hqL L hL) hqp

/-- **Excluding version, list of moduli** — the contrapositive of the above. If `p` hits
    the same residue as `n` for ANY modulus from the list (and the partner exceeds
    precisely that modulus), `p` cannot be a witness: one hit modulus is enough for the
    candidate to drop out — this is exactly what `first_excl` computes in
    `witness_scan4_parallel.py` (the first excluding index on the list). -/
theorem not_prime_of_someModL_forced {n p q : ℕ} {moduli : List ℕ}
    (hpq : p + q = n) (hex : ∃ L ∈ moduli, L.Prime ∧ p % L = n % L ∧ L < q) :
    ¬ q.Prime := by
  obtain ⟨L, _, hLp, hmod, hqL⟩ := hex
  exact not_prime_of_modL_forced hLp hpq hmod hqL

end StructuralWindow.Goldbach
