module

public import StructuralWindow.Goldbach.CascadeAnchorContribution
public import StructuralWindow.Goldbach.SmallGapPropagation
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# Exact propagation of the Goldbach edge across consecutive primes

The complete prime base grows from an odd prime `r` to the next prime `s`.
An even target in the old edge remains an old-base obligation. Every even
target strictly between the two edges must already be represented by the
old base: `s` arrives too late to form it. The new upper edge `s+3` has
the direct pair `(s,3)`. This is an exact propagation identity, not a
proof that the interior targets have representations.

The Bertrand cascade can skip intermediate primes, so this microstep
identity must be iterated across *all* admitted primes before it is used
for a cascade step.
-/

namespace StructuralWindow.Goldbach

/-- Coverage of the even Goldbach edge through a complete prime base `B`. -/
def primeEdgeCovered (B : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ B + 3 → n % 2 = 0 → additiveSelfContained B n

/-- Coverage at a larger complete base implies coverage of the smaller
Goldbach edge, since any existing even pair through that edge already
belongs to the smaller base. This is a containment law, not existence. -/
theorem primeEdgeCovered_of_larger {B C : ℕ}
    (hB : 2 ≤ B) (hBC : B ≤ C) (hC : primeEdgeCovered C) :
    primeEdgeCovered B := by
  intro n hn4 hnB heven
  obtain ⟨p, q, _, _, hp, hq, hsum⟩ :=
    hC n hn4 (by omega) heven
  by_cases hn4s : 4 < n
  · exact even_rep_below_base_plus_three_is_old
      hn4s heven hnB ⟨p, q, hp, hq, hsum⟩
  · have heq : n = 4 := by omega
    subst n
    exact ⟨2, 2, by omega, by omega, by decide, by decide, by omega⟩

/-- The exact induction condition across consecutive odd prime bounds:
the old edge is covered, and every even target strictly between the old
and new edges was prepared by the old complete base. The new edge itself
is covered directly by `s+3`. The right-hand interior condition remains
an open arithmetic obligation in general. -/
theorem primeEdgeCovered_next_iff {r s : ℕ}
    (hr : 3 ≤ r) (hs : s.Prime) (hrs : r < s)
    (hgap : NoPrimeBetween r s) :
    primeEdgeCovered s ↔
      primeEdgeCovered r ∧
        (∀ n : ℕ, r + 3 < n → n < s + 3 → n % 2 = 0 →
          additiveSelfContained r n) := by
  constructor
  · intro hnew
    constructor
    · exact primeEdgeCovered_of_larger (by omega) (by omega) hnew
    · intro n hlow hhigh heven
      have hn4 : 4 ≤ n := by omega
      have hns : n ≤ s + 3 := by omega
      obtain ⟨p, q, _, _, hp, hq, hsum⟩ := hnew n hn4 hns heven
      exact microstep_rep_is_old hr hgap (by omega) (by omega) heven
        ⟨p, q, hp, hq, hsum⟩
  · rintro ⟨hold, hinterior⟩ n hn4 hns heven
    by_cases hnr : n ≤ r + 3
    · obtain ⟨p, q, hpr, hqr, hp, hq, hsum⟩ := hold n hn4 hnr heven
      exact ⟨p, q, hpr.trans (by omega), hqr.trans (by omega), hp, hq, hsum⟩
    · by_cases hlt : n < s + 3
      · obtain ⟨p, q, hpr, hqr, hp, hq, hsum⟩ :=
          hinterior n (by omega) hlt heven
        exact ⟨p, q, hpr.trans (by omega), hqr.trans (by omega), hp, hq, hsum⟩
      · have hnedge : n = s + 3 := by omega
        subst n
        exact ⟨s, 3, le_refl _, by omega, hs, by decide, by omega⟩

/-- The same exact edge propagation identity for one *actual Bertrand
cascade step*. The complete new base includes every intermediate prime,
even when the sequence of cascade anchors skips it. Interior coverage
must come from the old base or from one of those intermediate primes;
the new anchor supplies the upper edge. This equivalence does not
establish the required interior coverage. -/
theorem cascadeEdgeCovered_succ_iff (k : ℕ) :
    primeEdgeCovered (anchor (k + 1)) ↔
      primeEdgeCovered (anchor k) ∧
        (∀ n : ℕ, anchor k + 3 < n → n < anchor (k + 1) + 3 →
          n % 2 = 0 →
            additiveSelfContained (anchor k) n ∨
              usesIntermediatePrime (anchor k) (anchor (k + 1)) n) := by
  have hab : anchor k ≤ anchor (k + 1) :=
    Nat.le_of_lt (anchor_lt_succ k)
  constructor
  · intro hnew
    constructor
    · exact primeEdgeCovered_of_larger (anchor_ge_two k) hab hnew
    · intro n hlo hhi heven
      have hn4 : 4 ≤ n := by
        have ha := anchor_ge_two k
        omega
      obtain ⟨p, q, _, _, hp, hq, hsum⟩ :=
        hnew n hn4 (by omega) heven
      exact (cascade_interior_rep_iff_prepared_or_intermediate
        hlo hhi heven).mp ⟨p, q, hp, hq, hsum⟩
  · rintro ⟨hold, hinterior⟩ n hn4 hnedge heven
    by_cases hnold : n ≤ anchor k + 3
    · obtain ⟨p, q, hpa, hqa, hp, hq, hsum⟩ :=
        hold n hn4 hnold heven
      exact ⟨p, q, hpa.trans hab, hqa.trans hab, hp, hq, hsum⟩
    · by_cases hninside : n < anchor (k + 1) + 3
      · rcases hinterior n (by omega) hninside heven with
          ⟨p, q, hpa, hqa, hp, hq, hsum⟩ |
          ⟨p, q, hp, hq, hpb, hqb, _, hsum⟩
        · exact ⟨p, q, hpa.trans hab, hqa.trans hab, hp, hq, hsum⟩
        · exact ⟨p, q, by omega, by omega, hp, hq, hsum⟩
      · have hnupper : n = anchor (k + 1) + 3 := by omega
        subst n
        have hs : (anchor (k + 1)).Prime :=
          nextAnchor_prime (by have ha := anchor_ge_two k; omega)
        exact ⟨anchor (k + 1), 3, le_refl _,
          by have ha := anchor_ge_two (k + 1); omega,
          hs, by decide, by omega⟩

/-- **Goldbach is coverage of every Goldbach edge.** Every even `n ≥ 4` is a sum of two primes
if and only if, for every base `B ≥ 2`, every even target in `[4, B + 3]` is a sum of two primes
both at most `B`. A representation of an even `n ≤ B + 3` never needs a summand above `B`: the
only candidate, `B + 1` paired with `2`, would make `B + 1` an even prime. -/
theorem goldbach_iff_forall_primeEdgeCovered :
    Goldbach ↔ ∀ B : ℕ, 2 ≤ B → primeEdgeCovered B := by
  constructor
  · intro hG B hB n hn4 hnB heven
    obtain ⟨p, q, hp, hq, hsum⟩ := hG n hn4 (Nat.even_iff.mpr heven)
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have key : ∀ a b : ℕ, a.Prime → 2 ≤ b → a + b = n → a ≤ B := by
      intro a b ha hb hab
      by_contra hcon
      have ha1 : a = B + 1 := by omega
      have hb2 : b = 2 := by omega
      rcases ha.eq_two_or_odd with h2 | hodd
      · omega
      · omega
    exact ⟨p, q, key p q hp hq2 hsum, key q p hq hp2 (by omega), hp, hq, hsum⟩
  · intro hE n hn4 heven
    obtain ⟨p, q, _, _, hp, hq, hsum⟩ :=
      hE n (by omega) n hn4 (by omega) (Nat.even_iff.mp heven)
    exact ⟨p, q, hp, hq, hsum⟩

end StructuralWindow.Goldbach
