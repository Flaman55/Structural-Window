module

public import StructuralWindow.Goldbach.SelfContainment
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# Goldbach microsteps between consecutive primes

When the anchor advances from a prime `r` to the next prime `s`, the even
targets newly admitted by the necessity bound lie in `(r+2, s+2]`. A
representation of one of these targets, if it exists, already uses primes at
most `r`. Adding `s` therefore cannot repair a target at the instant that
target enters the necessity zone. This is a necessity statement, not an
existence theorem; uniform coverage of these layers remains Goldbach's
conjecture.
-/

namespace StructuralWindow.Goldbach

/-- There is no prime strictly between `r` and `s`. The endpoint hypotheses
are kept separate so the arithmetic lemma only uses the gap property. -/
def NoPrimeBetween (r s : ℕ) : Prop :=
  ∀ t : ℕ, t.Prime → r < t → s ≤ t

/-- In an even Goldbach representation above four, neither summand is two. -/
theorem odd_prime_summands_of_even_rep {n p q : ℕ}
    (hn4 : 4 < n) (heven : n % 2 = 0)
    (hp : p.Prime) (hq : q.Prime) (hpq : p + q = n) :
    3 ≤ p ∧ 3 ≤ q := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp_ne_two : p ≠ 2 := by
    intro h
    subst p
    rcases hq.eq_two_or_odd with hq_eq | hq_odd
    · omega
    · omega
  have hq_ne_two : q ≠ 2 := by
    intro h
    subst q
    rcases hp.eq_two_or_odd with hp_eq | hp_odd
    · omega
    · omega
  omega

/-- Any representation below `s+2` by odd primes lies entirely in the old
base when no prime lies between `r` and `s`. -/
theorem rep_below_next_prime_is_old {r s n p q : ℕ}
    (hgap : NoPrimeBetween r s) (hn : n ≤ s + 2)
    (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p + q = n) :
    p ≤ r ∧ q ≤ r := by
  constructor
  · by_contra h
    have hlt : r < p := by omega
    have hsp : s ≤ p := hgap p hp hlt
    omega
  · by_contra h
    have hlt : r < q := by omega
    have hsq : s ≤ q := hgap q hq hlt
    omega

/-- The microstep necessity law. Every representation in the newly exposed
even layer was already available from primes at most `r`. -/
theorem microstep_rep_is_old {r s n : ℕ}
    (hr : 3 ≤ r) (hgap : NoPrimeBetween r s)
    (hlow : r + 2 < n) (hhigh : n ≤ s + 2)
    (heven : n % 2 = 0) (hrep : hasGoldbachRep n) :
    additiveSelfContained r n := by
  obtain ⟨p, q, hp, hq, hpq⟩ := hrep
  have hn4 : 4 < n := by omega
  obtain ⟨hp3, hq3⟩ := odd_prime_summands_of_even_rep hn4 heven hp hq hpq
  obtain ⟨hpr, hqr⟩ := rep_below_next_prime_is_old hgap hhigh hp hq hp3 hq3 hpq
  exact ⟨p, q, hpr, hqr, hp, hq, hpq⟩

/-- On the microstep layer, restricting both summands to the previous prime
base excludes no representation. This equivalence does not prove coverage. -/
theorem microstep_rep_iff_old {r s n : ℕ}
    (hr : 3 ≤ r) (hgap : NoPrimeBetween r s)
    (hlow : r + 2 < n) (hhigh : n ≤ s + 2)
    (heven : n % 2 = 0) :
    hasGoldbachRep n ↔ additiveSelfContained r n := by
  constructor
  · exact microstep_rep_is_old hr hgap hlow hhigh heven
  · rintro ⟨p, q, _, _, hp, hq, hpq⟩
    exact ⟨p, q, hp, hq, hpq⟩

end StructuralWindow.Goldbach
