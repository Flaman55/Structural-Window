module

public import StructuralWindow.Core
public import StructuralWindow.Goldbach.EdgePropagation
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Goldbach.ReflectedWindow — Goldbach as Bertrand on a reflected window

The multiplicative readout asks whether a window `(A, A + W]` has a void: a position no prime of
the active base `{ℓ : ℓ² ≤ A + W}` divides. Bertrand's postulate is the statement that the window
`(n, 2n]` is never fully covered by its base.

The additive readout has the same shape on a different set. For a target `t`, reflect the primes
below it: `reflectedWindow t = {t - p : p prime, p ≤ t - 2}`. A position `q` of this set is a
void of the base `activeBase t` when no base prime other than `q` itself divides it
(`reflVoid`); for `q ≤ t` this is exactly primality (`prime_iff_reflVoid`). Hence:

* `hasGoldbachRep_iff_reflected_hasVoid`: `t` is a sum of two primes if and only if its reflected
  window has a void;
* `not_hasGoldbachRep_iff_reflected_covered`: `t` has no Goldbach representation if and only if
  every position of its reflected window is covered by a base prime `ℓ ≠ q`;
* `additiveSelfContained_iff_reflected_hasVoid`: the same inside a base `≤ B`, the form used by
  edge propagation;
* `layer_rep_iff_shift`, `not_layer_rep_iff_shifted_covered`: for a layer target `r + c`, a
  representation is a prime `r - k` below `r` with `c + k` prime, and its absence is the full
  covering of the shifted window `{c + k : r - k prime}`.

Bertrand rules out full covering of an interval of consecutive integers. Goldbach asks the same
of the reflected window, which is not an interval: its positions are the primes below `t`,
reflected. The two readouts therefore differ only in the set the one base is asked to cover.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- The reflected window of a target `t`: the numbers `t - p` for primes `p ≤ t - 2`. -/
def reflectedWindow (t : ℕ) : Finset ℕ :=
  ((Finset.range (t - 1)).filter Nat.Prime).image (fun p => t - p)

/-- `q` is a void of the reflected window of `t`: `q ≥ 2`, and no prime of the active base of `t`
other than `q` itself divides `q`. -/
def reflVoid (t q : ℕ) : Prop :=
  2 ≤ q ∧ ∀ ℓ ∈ activeBase t, ℓ ∣ q → ℓ = q

/-- **Void ⟺ prime, below the top.** For `q ≤ t`, `q` is a void of the active base of `t` exactly
when `q` is prime: a composite `q ≤ t` has its least prime factor in the base. -/
theorem prime_iff_reflVoid {t q : ℕ} (hq : q ≤ t) : q.Prime ↔ reflVoid t q := by
  constructor
  · intro hp
    refine ⟨hp.two_le, fun ℓ hℓ hdvd => ?_⟩
    unfold activeBase at hℓ
    rw [Finset.mem_filter] at hℓ
    exact (Nat.prime_dvd_prime_iff_eq hℓ.2.1 hp).mp hdvd
  · rintro ⟨h2, hbase⟩
    by_contra hnp
    have hq1 : q ≠ 1 := by omega
    have hmp : (Nat.minFac q).Prime := Nat.minFac_prime hq1
    have hmsq : (Nat.minFac q) ^ 2 ≤ q := by
      exact Nat.minFac_sq_le_self (by omega) hnp
    have hmem : Nat.minFac q ∈ activeBase t := by
      unfold activeBase
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hmp, le_trans hmsq hq⟩
      have := Nat.minFac_le (show 0 < q by omega)
      omega
    have heq := hbase _ hmem (Nat.minFac_dvd q)
    exact hnp (heq ▸ hmp)

/-- **Goldbach is a void in the reflected window.** -/
theorem hasGoldbachRep_iff_reflected_hasVoid (t : ℕ) :
    hasGoldbachRep t ↔ ∃ q ∈ reflectedWindow t, reflVoid t q := by
  constructor
  · rintro ⟨p, q, hp, hq, hsum⟩
    have hq2 := hq.two_le
    refine ⟨q, ?_, (prime_iff_reflVoid (by omega)).mp hq⟩
    unfold reflectedWindow
    rw [Finset.mem_image]
    refine ⟨p, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp⟩
  · rintro ⟨q, hqw, hvoid⟩
    unfold reflectedWindow at hqw
    rw [Finset.mem_image] at hqw
    obtain ⟨p, hpm, rfl⟩ := hqw
    rw [Finset.mem_filter, Finset.mem_range] at hpm
    have hqp : (t - p).Prime := (prime_iff_reflVoid (by omega)).mpr hvoid
    exact ⟨p, t - p, hpm.2, hqp, by omega⟩

/-- **No Goldbach representation is full covering of the reflected window.** Every position `q`
of the reflected window of `t` is divided by a prime `ℓ ≠ q` of the active base of `t`; this is
the additive counterpart of a Bertrand window without a void. -/
theorem not_hasGoldbachRep_iff_reflected_covered (t : ℕ) :
    ¬ hasGoldbachRep t ↔
      ∀ q ∈ reflectedWindow t, ∃ ℓ ∈ activeBase t, ℓ ∣ q ∧ ℓ ≠ q := by
  rw [hasGoldbachRep_iff_reflected_hasVoid]
  constructor
  · intro h q hq
    have hq2 : 2 ≤ q := by
      unfold reflectedWindow at hq
      rw [Finset.mem_image] at hq
      obtain ⟨p, hpm, rfl⟩ := hq
      rw [Finset.mem_filter, Finset.mem_range] at hpm
      omega
    by_contra hall
    push Not at hall
    exact h ⟨q, hq, hq2, fun ℓ hℓ hd => hall ℓ hℓ hd⟩
  · rintro h ⟨q, hq, h2, hbase⟩
    obtain ⟨ℓ, hℓ, hd, hne⟩ := h q hq
    exact hne (hbase ℓ hℓ hd)

/-! ## The reflected window inside a base

Edge propagation (`EdgePropagation`) asks for representations with both summands in the base
`≤ B`. The matching reflected window keeps only the primes `p` with `t - B ≤ p ≤ B`, so that both
`p` and `t - p` lie in the base. -/

/-- The reflected window of `t` inside the base `≤ B`. -/
def reflectedWindowIn (B t : ℕ) : Finset ℕ :=
  ((Finset.Icc (t - B) B).filter Nat.Prime).image (fun p => t - p)

/-- **Self-contained Goldbach is a void in the reflected window inside the base.** -/
theorem additiveSelfContained_iff_reflected_hasVoid (B t : ℕ) :
    additiveSelfContained B t ↔ ∃ q ∈ reflectedWindowIn B t, reflVoid t q := by
  constructor
  · rintro ⟨p, q, hpB, hqB, hp, hq, hsum⟩
    have hq2 := hq.two_le
    refine ⟨q, ?_, (prime_iff_reflVoid (by omega)).mp hq⟩
    unfold reflectedWindowIn
    rw [Finset.mem_image]
    refine ⟨p, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hpB⟩, hp⟩
  · rintro ⟨q, hqw, hvoid⟩
    unfold reflectedWindowIn at hqw
    rw [Finset.mem_image] at hqw
    obtain ⟨p, hpm, rfl⟩ := hqw
    rw [Finset.mem_filter, Finset.mem_Icc] at hpm
    have h2 := hvoid.1
    have hqp : (t - p).Prime := (prime_iff_reflVoid (by omega)).mpr hvoid
    exact ⟨p, t - p, hpm.1.2, by omega, hpm.2, hqp, by omega⟩

/-! ## The reflected window of a layer target

For a target `t = r + c` of the layer exposed at the base `≤ r` (edge propagation), write the
large summand as `r - k`, a prime at distance `k` below `r`. The small summand is then `c + k`.
So the reflected window of a layer target is the set of shifts `c + k` taken at the primes
`r - k` below `r`: a short set near `c` when `r - k` runs over the primes just below `r`. -/

/-- The shifted window of the layer target `r + c`: the numbers `c + k` for which `r - k` is
prime and `c + k ≤ r`. -/
def shiftedWindow (r c : ℕ) : Finset ℕ :=
  ((Finset.range (r - c + 1)).filter (fun k => (r - k).Prime)).image (fun k => c + k)

/-- **A layer target is a pair (prime below `r`, shifted small prime).** For `c ≤ r`, `r + c` is a
sum of two primes `≤ r` if and only if some `k ≤ r - c` makes both `r - k` and `c + k` prime. -/
theorem layer_rep_iff_shift {r c : ℕ} (hc : c ≤ r) :
    additiveSelfContained r (r + c) ↔ ∃ k ≤ r - c, (r - k).Prime ∧ (c + k).Prime := by
  constructor
  · rintro ⟨p, q, hpr, hqr, hp, hq, hsum⟩
    exact ⟨r - q, by omega, by rw [show r - (r - q) = q by omega]; exact hq,
      by rw [show c + (r - q) = p by omega]; exact hp⟩
  · rintro ⟨k, hk, hq, hp⟩
    have hq2 := hq.two_le
    exact ⟨c + k, r - k, by omega, by omega, hp, hq, by omega⟩

/-- **An uncovered layer target fully covers its shifted window.** For `2 ≤ c ≤ r`, the target
`r + c` has no representation by two primes `≤ r` if and only if every position `c + k` of its
shifted window is divided by a prime `ℓ ≠ c + k` of the active base of `r + c`. This is the
Bertrand-type covering statement for a single layer target. -/
theorem not_layer_rep_iff_shifted_covered {r c : ℕ} (hc2 : 2 ≤ c) (hc : c ≤ r) :
    ¬ additiveSelfContained r (r + c) ↔
      ∀ m ∈ shiftedWindow r c, ∃ ℓ ∈ activeBase (r + c), ℓ ∣ m ∧ ℓ ≠ m := by
  rw [layer_rep_iff_shift hc]
  constructor
  · intro h m hm
    unfold shiftedWindow at hm
    rw [Finset.mem_image] at hm
    obtain ⟨k, hkm, rfl⟩ := hm
    rw [Finset.mem_filter, Finset.mem_range] at hkm
    have hnp : ¬ (c + k).Prime := fun hp => h ⟨k, by omega, hkm.2, hp⟩
    by_contra hall
    push Not at hall
    exact hnp ((prime_iff_reflVoid (t := r + c) (by omega)).mpr ⟨by omega, hall⟩)
  · rintro h ⟨k, hk, hq, hp⟩
    have hmem : c + k ∈ shiftedWindow r c := by
      unfold shiftedWindow
      rw [Finset.mem_image]
      exact ⟨k, by rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hq⟩, rfl⟩
    obtain ⟨ℓ, hℓ, hd, hne⟩ := h _ hmem
    exact hne (((prime_iff_reflVoid (t := r + c) (by omega)).mp hp).2 ℓ hℓ hd)

/-- **Edge propagation in the language of shifted windows.** Across consecutive primes `r < s`,
the edge propagates exactly when, for every odd offset `c` of the new interior layer, the shifted
window `{c + k : r - k prime}` has a void. -/
theorem primeEdgeCovered_next_iff_shifted {r s : ℕ} (hr : 3 ≤ r) (hrp : r.Prime) (hs : s.Prime)
    (hrs : r < s) (hgap : NoPrimeBetween r s) :
    primeEdgeCovered s ↔
      primeEdgeCovered r ∧
        ∀ c : ℕ, 3 < c → r + c < s + 3 → (r + c) % 2 = 0 →
          ∃ m ∈ shiftedWindow r c, reflVoid (r + c) m := by
  have hs2r : s ≤ 2 * r := next_prime_le_old_double hr hgap
  have hr_odd : r % 2 = 1 := Nat.odd_iff.mp (hrp.eq_two_or_odd'.resolve_left (by omega))
  have hs_odd : s % 2 = 1 := Nat.odd_iff.mp (hs.eq_two_or_odd'.resolve_left (by omega))
  rw [primeEdgeCovered_next_iff hr hs hrs hgap]
  apply and_congr Iff.rfl
  constructor
  · intro h c hc3 hcs heven
    have hcr : c ≤ r := by omega
    have hrep := h (r + c) (by omega) hcs heven
    by_contra hno
    push Not at hno
    exact (not_layer_rep_iff_shifted_covered (by omega) hcr).mpr
      (fun m hm => by
        have hm2 : 2 ≤ m := by
          unfold shiftedWindow at hm
          rw [Finset.mem_image] at hm
          obtain ⟨k, _, rfl⟩ := hm
          omega
        by_contra hall
        push Not at hall
        exact hno m hm ⟨hm2, hall⟩) hrep
  · intro h n hlo hhi heven
    have hcr : n - r ≤ r := by omega
    obtain ⟨m, hm, hvoid⟩ := h (n - r) (by omega) (by omega) (by omega)
    have hn : r + (n - r) = n := by omega
    rw [← hn]
    by_contra hno
    obtain ⟨ℓ, hℓ, hd, hne⟩ :=
      (not_layer_rep_iff_shifted_covered (by omega) hcr).mp hno m hm
    exact hne (hvoid.2 ℓ hℓ hd)

end StructuralWindow.Goldbach
