module

public import StructuralWindow.Goldbach.CascadeStartup
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# Exact old/new prime split on a Bertrand cascade step

The cascade grows its anchor from `a` to `b = nextAnchor a`, admitting
every prime in `(a,b]` to the complete base. On the new even edge layer,
an existing representation either was already prepared with both primes
at most `a`, or uses at least one of the newly admitted primes. This is
an exact classification of existing pairs, not a proof of their existence.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- A pair formed inside the new complete base that uses at least one
prime absent from the old base. -/
def usesNewPrime (a b n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ b ∧ q ≤ b ∧
    (a < p ∨ a < q) ∧ p + q = n

/-- Exact split of a representation in a growing complete prime base.
No Goldbach existence is asserted by this equivalence. -/
theorem new_base_rep_split {a b n : ℕ} (hab : a ≤ b) :
    additiveSelfContained b n ↔
      additiveSelfContained a n ∨ usesNewPrime a b n := by
  constructor
  · rintro ⟨p, q, hpb, hqb, hp, hq, hsum⟩
    by_cases hpa : p ≤ a
    · by_cases hqa : q ≤ a
      · exact Or.inl ⟨p, q, hpa, hqa, hp, hq, hsum⟩
      · exact Or.inr ⟨p, q, hp, hq, hpb, hqb, Or.inr (by omega), hsum⟩
    · exact Or.inr ⟨p, q, hp, hq, hpb, hqb, Or.inl (by omega), hsum⟩
  · rintro (⟨p, q, hpa, hqa, hp, hq, hsum⟩ |
      ⟨p, q, hp, hq, hpb, hqb, _, hsum⟩)
    · exact ⟨p, q, hpa.trans hab, hqa.trans hab, hp, hq, hsum⟩
    · exact ⟨p, q, hpb, hqb, hp, hq, hsum⟩

/-- Exact representation interface for the new even edge layer of the
actual Bertrand cascade. This is a reformulation, not layer coverage. -/
theorem cascade_layer_rep_iff_prepared_or_new {k n : ℕ}
    (hlo : anchor k + 3 < n)
    (hhi : n ≤ anchor (k + 1) + 3)
    (heven : n % 2 = 0) :
    hasGoldbachRep n ↔
      additiveSelfContained (anchor k) n ∨
        usesNewPrime (anchor k) (anchor (k + 1)) n := by
  have hab : anchor k ≤ anchor (k + 1) :=
    Nat.le_of_lt (anchor_lt_succ k)
  have hn4 : 4 < n := by
    have hanchor := anchor_ge_two k
    omega
  calc
    hasGoldbachRep n ↔ additiveSelfContained (anchor (k + 1)) n := by
      constructor
      · exact even_rep_below_base_plus_three_is_old hn4 heven hhi
      · rintro ⟨p, q, _, _, hp, hq, hsum⟩
        exact ⟨p, q, hp, hq, hsum⟩
    _ ↔ _ := new_base_rep_split hab

/-- At the `7→13` step, twelve and fourteen were prepared by the old
complete base, while sixteen needs the newly admitted part. -/
theorem cascade_seven_to_thirteen_pair_sources :
    additiveSelfContained 7 12 ∧
      additiveSelfContained 7 14 ∧
      ¬ additiveSelfContained 7 16 ∧
      usesNewPrime 7 13 16 := by
  refine ⟨⟨5, 7, by decide, by decide, by decide, by decide, rfl⟩,
    ⟨7, 7, by decide, by decide, by decide, by decide, rfl⟩,
    sixteen_not_in_base_seven,
    ⟨3, 13, by decide, by decide, by decide, by decide,
      Or.inr (by omega), rfl⟩⟩

end StructuralWindow.Goldbach
