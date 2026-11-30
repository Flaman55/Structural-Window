module

public import StructuralWindow.Goldbach.SmallGapPropagation
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# A necessary residue condition at the first composite offset

If `r` and `r+8` are primes above three, they force `r ≡ 2 (mod 3)`.
The newly exposed even target `r+9` is also `2 (mod 3)`. Every old-base
prime pair for that target must have both entries `1 (mod 3)`; neither
entry can be three because its partner would exceed `r`.

This explains why the nearby candidates `11+(r-2)` and `17+(r-8)` never
work in a genuine gap-eight step. The residue condition is necessary only;
it does not assert that any prime pair exists.
-/

namespace StructuralWindow.Goldbach

private theorem prime_mod_three_ne_zero {p : ℕ}
    (hp : p.Prime) (hne : p ≠ 3) : p % 3 ≠ 0 := by
  intro hzero
  have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero hzero
  have heq : p = 3 := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hdiv
  exact hne heq

/-- Endpoint primes at distance eight force the smaller one into the
residue class two modulo three. Consecutiveness is not needed. -/
theorem gap_eight_start_mod_three {r : ℕ}
    (hr : 3 < r) (hprime : r.Prime) (hnext : (r + 8).Prime) :
    r % 3 = 2 := by
  have hr0 := prime_mod_three_ne_zero hprime (by omega : r ≠ 3)
  have hs0 := prime_mod_three_ne_zero hnext (by omega : r + 8 ≠ 3)
  omega

/-- Every existing old-base prime pair for `r+9` lies in the residue class
one modulo three on both sides. This restricts witnesses, not existence. -/
theorem gap_eight_old_pair_mod_three {r p q : ℕ}
    (hr : 3 < r) (hprime : r.Prime) (hnext : (r + 8).Prime)
    (hp : p.Prime) (hq : q.Prime)
    (hsum : p + q = r + 9) (hpold : p ≤ r) (hqold : q ≤ r) :
    p % 3 = 1 ∧ q % 3 = 1 := by
  have hrmod := gap_eight_start_mod_three hr hprime hnext
  have hpne : p ≠ 3 := by omega
  have hqne : q ≠ 3 := by omega
  have hp0 := prime_mod_three_ne_zero hp hpne
  have hq0 := prime_mod_three_ne_zero hq hqne
  omega

/-- Two of the four nearest candidate left summands in the G28 diagnostic
are necessarily composite, for structural mod-three reasons. -/
theorem gap_eight_two_nearest_excluded {r : ℕ}
    (hr : 13 ≤ r) (hprime : r.Prime) (hnext : (r + 8).Prime) :
    ¬ (r - 2).Prime ∧ ¬ (r - 8).Prime := by
  have hrmod := gap_eight_start_mod_three (by omega) hprime hnext
  constructor
  · intro hp
    have hzero : (r - 2) % 3 = 0 := by omega
    exact (prime_mod_three_ne_zero hp (by omega)) hzero
  · intro hp
    have hzero : (r - 8) % 3 = 0 := by omega
    exact (prime_mod_three_ne_zero hp (by omega)) hzero

end StructuralWindow.Goldbach
