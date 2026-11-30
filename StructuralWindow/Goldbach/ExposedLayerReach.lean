module

public import StructuralWindow.Goldbach.Microstep
public import StructuralWindow.Bertrand.Main

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# The newly exposed Goldbach layer and the old additive reach

At a consecutive-prime step `r < s`, the old prime base has possible
additive reach through `2*r`, whereas its Goldbach necessity zone ends at
`r+2`. An odd offset `c` in the exposed layer gives an even target `r+c`
outside the old necessity zone but inside the old possible reach. It enters
the new necessity zone ending at `s+2`.

The bounds are arithmetic placement statements. Neither they nor the
old-base equivalence below establish that the target is represented.
-/

namespace StructuralWindow.Goldbach

/-- Bertrand's theorem and the no-intervening-prime condition bound the
next prime by twice the old anchor. -/
theorem next_prime_le_old_double {r s : ℕ}
    (hr : 3 ≤ r) (hgap : NoPrimeBetween r s) : s ≤ 2 * r := by
  obtain ⟨p, hpr, hp2r, hp⟩ :=
    StructuralWindow.Bertrand.bertrand_chebyshev r (by omega : 1 < r)
  exact (hgap p hp hpr).trans hp2r

/-- Pure arithmetic placement under an explicit bound `s ≤ 2*r`.
`c` need only be odd and at least three here; its compositeness is used by
the C2 experiment, not by these bounds. -/
theorem exposed_offset_bounds_of_double {r s c : ℕ}
    (hrs : r < s) (hc : 3 ≤ c)
    (hcupper : c ≤ s - r + 1)
    (hr_odd : r % 2 = 1) (hc_odd : c % 2 = 1)
    (hs2r : s ≤ 2 * r) :
    r + 2 < r + c ∧ r + c ≤ s + 1 ∧ r + c < s + 2 ∧
      r + c ≤ 2 * r ∧ (r + c) % 2 = 0 := by
  omega

/-- The exposed offset lies within the old base's possible additive reach
and inside the newly admitted necessity zone. This instantiates the pure
arithmetic lemma using the project's Bertrand theorem. -/
theorem exposed_offset_in_old_reach {r s c : ℕ}
    (hr : 3 ≤ r) (hrs : r < s) (hc : 3 ≤ c)
    (hcupper : c ≤ s - r + 1)
    (hr_odd : r % 2 = 1) (hc_odd : c % 2 = 1)
    (hgap : NoPrimeBetween r s) :
    r + 2 < r + c ∧ r + c ≤ s + 1 ∧ r + c < s + 2 ∧
      r + c ≤ 2 * r ∧ (r + c) % 2 = 0 := by
  exact exposed_offset_bounds_of_double hrs hc hcupper hr_odd hc_odd
    (next_prime_le_old_double hr hgap)

/-- For such a newly exposed target, every representation already uses the
old prime base. The biconditional is conditional on representation and does
not assert existence. -/
theorem exposed_offset_rep_iff_old {r s c : ℕ}
    (hr : 3 ≤ r) (hrs : r < s) (hc : 3 ≤ c)
    (hcupper : c ≤ s - r + 1)
    (hr_odd : r % 2 = 1) (hc_odd : c % 2 = 1)
    (hgap : NoPrimeBetween r s) :
    hasGoldbachRep (r + c) ↔ additiveSelfContained r (r + c) := by
  have hlow : r + 2 < r + c := by omega
  have hhigh : r + c ≤ s + 2 := by omega
  have heven : (r + c) % 2 = 0 := by omega
  exact microstep_rep_iff_old hr hgap hlow hhigh heven

end StructuralWindow.Goldbach
