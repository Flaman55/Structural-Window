module

public import StructuralWindow.Goldbach.BertrandOverlap
public import StructuralWindow.Goldbach.CascadeStepSplit
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# Preparation before the Goldbach edge reaches forty-four

At old bound `Pmax=23`, the Goldbach even edge is `23+3=26`, so `44`
is not a current coverage obligation. It lies in the Bertrand-only tail
up to `2*23=46`, and has no pair in the complete base `≤23`. At bound
`31`, the pair `13+31=44` is available as advance preparation, while
`44` remains beyond the Goldbach edge `31+3=34`. At bound `41`, the
edge reaches `44=41+3`, with the direct pair `3+41`. The actual
Bertrand cascade jumps from anchor `23` to `43` and admits all these
intermediate primes. This is a finite timeline, not a uniform argument.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- For any target `a+1`, an existing prime pair uses two primes
strictly below `a`. The anchor `a` itself cannot be a summand. -/
theorem pair_for_anchor_plus_one_strict {a p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hsum : p + q = a + 1) :
    p < a ∧ q < a := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  omega

/-- The next actual cascade anchor after twenty-three is forty-three. -/
theorem cascade_twenty_three_to_forty_three :
    anchor 5 = 23 ∧ anchor 6 = 43 := by
  decide

/-- No two primes from the complete old base `≤23` sum to forty-four. -/
theorem forty_four_not_prepared_by_base_twenty_three :
    ¬ additiveSelfContained 23 44 := by
  rintro ⟨p, q, hp, hq, hpp, hqp, hsum⟩
  have hcases : p = 21 ∨ p = 22 ∨ p = 23 := by omega
  rcases hcases with h | h | h
  · subst p
    norm_num at hpp
  · subst p
    norm_num at hpp
  · subst p
    have hq21 : q = 21 := by omega
    subst q
    norm_num at hqp

/-- The newly admitted prime thirty-one supplies a pair for forty-four
inside the complete base at anchor forty-three. -/
theorem forty_four_uses_new_prime :
    usesNewPrime 23 43 44 ∧ additiveSelfContained 43 44 := by
  constructor
  · exact ⟨13, 31, by norm_num, by norm_num, by omega,
      by omega, Or.inr (by omega), by omega⟩
  · exact ⟨13, 31, by omega, by omega,
      by norm_num, by norm_num, by omega⟩

/-- Forty-four is prepared at prime bound thirty-one, before it reaches
that bound's Goldbach edge. -/
theorem forty_four_prepared_at_thirty_one :
    additiveSelfContained 31 44 ∧ 31 + 3 < 44 := by
  exact ⟨⟨13, 31, by omega, by omega,
    by norm_num, by norm_num, by omega⟩, by omega⟩

/-- At prime bound forty-one, forty-four is exactly the Goldbach edge
and has the direct pair `3+41`. Forty-one is an intermediate prime of
the `23→43` cascade jump, not itself a cascade anchor. -/
theorem forty_four_at_edge_forty_one :
    (41 : ℕ).Prime ∧ additiveSelfContained 41 44 ∧ 41 + 3 = 44 := by
  exact ⟨by norm_num,
    ⟨3, 41, by omega, by omega, by norm_num, by norm_num, by omega⟩,
    by omega⟩

/-- Exact finite timeline: beyond the old Goldbach edge but inside
Bertrand reach at `23`, prepared at `31`, then at the Goldbach edge at
`41`; the next actual cascade anchor is `43`. -/
theorem cascade_forty_four_window_timeline :
    anchor 5 = 23 ∧ anchor 6 = 43 ∧
      23 + 3 < 44 ∧ 44 ≤ 2 * 23 ∧
      ¬ additiveSelfContained 23 44 ∧
      additiveSelfContained 31 44 ∧ 31 + 3 < 44 ∧
      additiveSelfContained 41 44 ∧ 41 + 3 = 44 ∧
      44 ≤ 43 + 3 := by
  obtain ⟨h23, h43⟩ := cascade_twenty_three_to_forty_three
  obtain ⟨h31, h31edge⟩ := forty_four_prepared_at_thirty_one
  obtain ⟨_, h41, h41edge⟩ := forty_four_at_edge_forty_one
  exact ⟨h23, h43, by omega, by omega,
    forty_four_not_prepared_by_base_twenty_three,
    h31, h31edge, h41, h41edge, by omega⟩

end StructuralWindow.Goldbach
