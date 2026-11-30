module

public import StructuralWindow.Goldbach.CascadeStepSplit
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# Which new primes can represent the interior of a cascade layer?

On the actual cascade step `a → b`, the complete new base contains every
prime in `(a,b]`. An even target strictly below the new edge `b+3`
cannot use the anchor prime `b`: its other prime summand must be at
least three. Thus any new-base representation of an interior target
either was prepared by the old base or uses a prime strictly between
`a` and `b`. This is a classification of existing representations,
not a proof that each interior target has one.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- A pair with a prime newly admitted between the two cascade anchors,
excluding the new anchor itself. -/
def usesIntermediatePrime (a b n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < b ∧ q < b ∧
    (a < p ∨ a < q) ∧ p + q = n

/-- Below the even edge `b+3`, an even prime-pair sum above four
cannot use `b` or any larger prime. -/
theorem even_pair_below_edge_uses_smaller_primes {b n p q : ℕ}
    (hn4 : 4 < n) (hhi : n < b + 3) (heven : n % 2 = 0)
    (hp : p.Prime) (hq : q.Prime) (hpq : p + q = n) :
    p < b ∧ q < b := by
  obtain ⟨hp3, hq3⟩ := odd_prime_summands_of_even_rep hn4 heven hp hq hpq
  omega

/-- For an interior even target, a newly admitted prime in a
representation must be intermediate, not the next anchor. -/
theorem usesNewPrime_iff_usesIntermediatePrime {a b n : ℕ}
    (hn4 : 4 < n) (hhi : n < b + 3) (heven : n % 2 = 0) :
    usesNewPrime a b n ↔ usesIntermediatePrime a b n := by
  constructor
  · rintro ⟨p, q, hp, hq, _, _, hnew, hsum⟩
    obtain ⟨hpb, hqb⟩ := even_pair_below_edge_uses_smaller_primes
      hn4 hhi heven hp hq hsum
    exact ⟨p, q, hp, hq, hpb, hqb, hnew, hsum⟩
  · rintro ⟨p, q, hp, hq, hpb, hqb, hnew, hsum⟩
    exact ⟨p, q, hp, hq, by omega, by omega, hnew, hsum⟩

/-- Exact old-prepared or intermediate-prime classification for an
interior target in the actual Bertrand-cascade layer. -/
theorem cascade_interior_rep_iff_prepared_or_intermediate {k n : ℕ}
    (hlo : anchor k + 3 < n)
    (hhi : n < anchor (k + 1) + 3)
    (heven : n % 2 = 0) :
    hasGoldbachRep n ↔
      additiveSelfContained (anchor k) n ∨
        usesIntermediatePrime (anchor k) (anchor (k + 1)) n := by
  have hn4 : 4 < n := by
    have ha := anchor_ge_two k
    omega
  rw [cascade_layer_rep_iff_prepared_or_new hlo (by omega) heven,
    usesNewPrime_iff_usesIntermediatePrime hn4 hhi heven]

/-- If the new anchor itself occurs in a pair for an even target at
or below the new edge, that target must be the edge. -/
theorem cascade_pair_using_new_anchor_eq_edge {k n p q : ℕ}
    (hn4 : 4 < n) (hhi : n ≤ anchor (k + 1) + 3)
    (heven : n % 2 = 0) (hp : p.Prime) (hq : q.Prime)
    (hanchor : p = anchor (k + 1) ∨ q = anchor (k + 1))
    (hsum : p + q = n) :
    n = anchor (k + 1) + 3 := by
  obtain ⟨hp3, hq3⟩ := odd_prime_summands_of_even_rep hn4 heven hp hq hsum
  rcases hanchor with h | h <;> omega

end StructuralWindow.Goldbach
