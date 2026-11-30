module

public import StructuralWindow.Goldbach.ReflectedWindow
public import StructuralWindow.Goldbach.Bridge
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Goldbach.ShiftedWindowBound — one uniform estimate for every layer

Edge propagation (`EdgePropagation`, `ReflectedWindow`) leaves open only the layers exposed by
prime gaps: for consecutive primes `r < s` and an odd offset `c` of the new layer, the target
`r + c` needs a prime `r - k` below `r` with `c + k` prime. `ShiftedWindowBound C` asks for such a
`k` within `C · (log r)²`, uniformly in the gap: the gap enters only through the range of `c`.

* `goldbach_of_shiftedWindowBound`: the estimate, for any `C`, implies Goldbach's conjecture, by
  induction over consecutive primes from the edge of `3`.
* `layer_witness_le`: under the estimate, every layer target `r + c` has a representation whose
  smaller summand is at most `c + C · (log r)²`.

The estimate itself asserts representations; it is a named open hypothesis, measured
numerically (`scan/layer_witness.c`), not proved.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- **The shifted-window bound with constant `C`.** For consecutive primes `3 ≤ r < s` and every
odd offset `3 ≤ c ≤ s - r + 1` of the layer they expose, some `k ≤ C · (log r)²` with
`c + k ≤ r` makes both `r - k` and `c + k` prime. -/
def ShiftedWindowBound (C : ℝ) : Prop :=
  ∀ r s c : ℕ, 3 ≤ r → r.Prime → s.Prime → r < s → NoPrimeBetween r s →
    3 ≤ c → c ≤ s - r + 1 → c % 2 = 1 →
      ∃ k : ℕ, (k : ℝ) ≤ C * Real.log r ^ 2 ∧ k ≤ r - c ∧ (r - k).Prime ∧ (c + k).Prime

/-- The edge of `3` is covered: `4 = 2 + 2`, `6 = 3 + 3`. -/
theorem primeEdgeCovered_three : primeEdgeCovered 3 := by
  intro n hn4 hn heven
  rcases (show n = 4 ∨ n = 6 by omega) with rfl | rfl
  · exact ⟨2, 2, by omega, by omega, Nat.prime_two, Nat.prime_two, rfl⟩
  · exact ⟨3, 3, le_refl _, le_refl _, Nat.prime_three, Nat.prime_three, rfl⟩

/-- The largest prime below a prime `s ≥ 5` is at least `3`, and no prime lies strictly between. -/
theorem exists_prev_prime {s : ℕ} (hs4 : 4 ≤ s) :
    ∃ r : ℕ, 3 ≤ r ∧ r.Prime ∧ r < s ∧ NoPrimeBetween r s := by
  refine ⟨Nat.findGreatest Nat.Prime (s - 1), ?_, ?_, ?_, ?_⟩
  · exact Nat.le_findGreatest (by omega) Nat.prime_three
  · exact Nat.findGreatest_spec (P := Nat.Prime) (show 3 ≤ s - 1 by omega) Nat.prime_three
  · have := Nat.findGreatest_le (P := Nat.Prime) (s - 1); omega
  · intro t ht hrt
    by_contra hts
    have hle : t ≤ Nat.findGreatest Nat.Prime (s - 1) := Nat.le_findGreatest (by omega) ht
    omega

/-- **The estimate covers every prime edge.** -/
theorem primeEdgeCovered_of_shiftedWindowBound {C : ℝ} (h : ShiftedWindowBound C) :
    ∀ s : ℕ, 3 ≤ s → s.Prime → primeEdgeCovered s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs3 hs
    rcases (show s = 3 ∨ 4 ≤ s by omega) with rfl | hs4
    · exact primeEdgeCovered_three
    obtain ⟨r, hr3, hrp, hrs, hgap⟩ := exists_prev_prime hs4
    have hs2r : s ≤ 2 * r := next_prime_le_old_double hr3 hgap
    have hr_odd : r % 2 = 1 := Nat.odd_iff.mp (hrp.eq_two_or_odd'.resolve_left (by omega))
    have hs_odd : s % 2 = 1 := Nat.odd_iff.mp (hs.eq_two_or_odd'.resolve_left (by omega))
    rw [primeEdgeCovered_next_iff_shifted hr3 hrp hs hrs hgap]
    refine ⟨ih r hrs hr3 hrp, fun c hc3 hcs heven => ?_⟩
    have hc_odd : c % 2 = 1 := by omega
    obtain ⟨k, -, hk, hq, hp⟩ :=
      h r s c hr3 hrp hs hrs hgap (by omega) (by omega) hc_odd
    refine ⟨c + k, ?_, (prime_iff_reflVoid (by omega)).mp hp⟩
    unfold shiftedWindow
    rw [Finset.mem_image]
    exact ⟨k, by rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hq⟩, rfl⟩

/-- **The shifted-window bound implies Goldbach's conjecture**, for any constant `C`. -/
theorem goldbach_of_shiftedWindowBound {C : ℝ} (h : ShiftedWindowBound C) : Goldbach := by
  rw [goldbach_iff_forall_primeEdgeCovered]
  intro B hB
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (max B 3)
  exact primeEdgeCovered_of_larger hB (le_trans (le_max_left _ _) hpB)
    (primeEdgeCovered_of_shiftedWindowBound h p (le_trans (le_max_right _ _) hpB) hp)

/-- **Witness size on a layer.** Under the estimate, a layer target `r + c` is a sum of two primes
`≤ r` whose smaller-offset summand `c + k` is at most `c + C · (log r)²`. -/
theorem layer_witness_le {C : ℝ} (h : ShiftedWindowBound C) {r s c : ℕ} (hr3 : 3 ≤ r)
    (hrp : r.Prime) (hs : s.Prime) (hrs : r < s) (hgap : NoPrimeBetween r s) (hc3 : 3 ≤ c)
    (hcs : c ≤ s - r + 1) (hc_odd : c % 2 = 1) :
    ∃ p q : ℕ, (p : ℝ) ≤ c + C * Real.log r ^ 2 ∧ q ≤ r ∧ p.Prime ∧ q.Prime ∧ p + q = r + c := by
  obtain ⟨k, hkC, hk, hq, hp⟩ := h r s c hr3 hrp hs hrs hgap hc3 hcs hc_odd
  refine ⟨c + k, r - k, ?_, by omega, hp, hq, by omega⟩
  push_cast
  linarith

end StructuralWindow.Goldbach
