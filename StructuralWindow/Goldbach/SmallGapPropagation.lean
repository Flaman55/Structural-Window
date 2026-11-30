module

public import StructuralWindow.Goldbach.ExposedLayerReach

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# Direct coverage of small newly exposed Goldbach layers

For consecutive odd primes `r < s`, a prime offset `c` in the newly
exposed layer gives the old-base representation `r + c`. If `s - r ≤ 6`,
every admissible odd offset is one of `3`, `5`, or `7`, hence prime.
This proves only the small-gap case; larger gaps can expose composite
offsets that require a different representation.

The first new target `r+3` has the direct pair `r+3` for every odd prime
`r`, independently of the next gap. It gives an unbounded represented
subsequence but not coverage of all even targets.
-/

namespace StructuralWindow.Goldbach

/-- The first even target beyond the `r+2` necessity boundary is `r+3`.
For every prime `r≥3`, it is represented by `r+3` inside the old base;
no next-prime gap hypothesis is needed. -/
theorem first_exposed_even_old_base {r : ℕ}
    (hr : 3 ≤ r) (hrprime : r.Prime) :
    additiveSelfContained r (r + 3) := by
  exact ⟨r, 3, le_refl _, hr, hrprime, by decide, rfl⟩

/-- There are arbitrarily large represented even targets of the form
`r+3` with `r` prime. This gives an unbounded subsequence, not coverage
of every even integer or every newly exposed layer. -/
theorem unbounded_represented_even (B : ℕ) :
    ∃ n : ℕ, B < n ∧ n % 2 = 0 ∧ hasGoldbachRep n := by
  obtain ⟨r, hrB, hrprime⟩ := Nat.exists_infinite_primes (max (B + 1) 3)
  have hr : 3 ≤ r := (le_max_right (B + 1) 3).trans hrB
  have hne : r ≠ 2 := by omega
  obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hne
  have heven : (r + 3) % 2 = 0 := by omega
  obtain ⟨p, q, _, _, hp, hq, hsum⟩ := first_exposed_even_old_base hr hrprime
  exact ⟨r + 3, by omega, heven, ⟨p, q, hp, hq, hsum⟩⟩

/-- A prime offset in the exposed layer is represented directly using
the old prime base. -/
theorem prime_offset_covers_exposed {r s c : ℕ}
    (hr : 3 ≤ r) (hrprime : r.Prime) (hrs : r < s)
    (hc : 3 ≤ c) (hcupper : c ≤ s - r + 1)
    (hr_odd : r % 2 = 1) (hc_odd : c % 2 = 1)
    (hgap : NoPrimeBetween r s) (hcprime : c.Prime) :
    additiveSelfContained r (r + c) := by
  have hplace := exposed_offset_in_old_reach hr hrs hc hcupper hr_odd hc_odd hgap
  have hc_le_r : c ≤ r := by omega
  exact ⟨r, c, le_refl _, hc_le_r, hrprime, hcprime, rfl⟩

/-- Every even target newly exposed by a consecutive-prime gap at most
six already has a representation in the preceding prime base. -/
theorem small_gap_exposed_layer_covered {r s n : ℕ}
    (hr : 3 ≤ r) (hrprime : r.Prime) (hrs : r < s)
    (hr_odd : r % 2 = 1) (hs_odd : s % 2 = 1)
    (hgap : NoPrimeBetween r s)
    (hsmall : s ≤ r + 6)
    (hlow : r + 2 < n) (hhigh : n ≤ s + 2)
    (heven : n % 2 = 0) :
    additiveSelfContained r n := by
  let c := n - r
  have hrc : r + c = n := by dsimp [c]; omega
  have hc : 3 ≤ c := by dsimp [c]; omega
  have hcupper : c ≤ s - r + 1 := by dsimp [c]; omega
  have hc_odd : c % 2 = 1 := by dsimp [c]; omega
  have hc7 : c ≤ 7 := by dsimp [c]; omega
  have hccases : c = 3 ∨ c = 5 ∨ c = 7 := by omega
  have hcprime : c.Prime := by
    rcases hccases with h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
  have hrep := prime_offset_covers_exposed hr hrprime hrs hc hcupper
    hr_odd hc_odd hgap hcprime
  simpa only [hrc] using hrep

end StructuralWindow.Goldbach
