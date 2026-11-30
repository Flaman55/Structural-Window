module

public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Core — the one shared mechanism

**The class, not a method.** A single sieve, parametrized by an anchor `A` and a width `W`:
the window `(A, A+W]`, its active-covering base (primes `p` with `p² ≤ A+W`), and the
generative-determinism engine `void ⟹ prime`. Every instance below — Bertrand, Legendre,
Baker–Harman–Pintz, and Goldbach — runs this *same* sieve; what differs between them is only
which data is extracted from it. Bertrand/Legendre/BHP read off *which positions survive
elimination* (new primes), at different widths `W`, governed by `WidthLaw`/`GapCertificate`.
Goldbach reads off *which sums of two elements of the base* land on a given even position —
a different query against the identical base and window, not a different sieve.

Ported, unchanged in content, from `StructuralWindow.Legendre.Basic` / `.Determinism` / `.Unification`
/ `.Certificate` / `.WidthLaw` / `.GeneralLaw` (that project already built this engine; it was
simply filed under one instance's name instead of the class's). The width-law instances
themselves (`bertrandLaw`, `legendreLaw`, and later a Baker–Harman–Pintz law) live in their own
method files and are not duplicated here.
-/

namespace StructuralWindow

/-! ## The window and its active base -/

/-- Coupled window with left endpoint (anchor) `A` and width `W`: the interval `(A, A+W]`. -/
def coupledWindow (A W : ℕ) : Finset ℕ := Finset.Ioc A (A + W)

/-- Active-covering base for a window with top `T`: the primes `p` with `p² ≤ T`. A composite
    `n ≤ T` has least prime factor `≤ √T`, so only these primes can cover the window. -/
def activeBase (T : ℕ) : Finset ℕ :=
  (Finset.range (T + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ T)

/-- `n` is a *void* for the window `(A, A+W]`: no active-covering prime of the window divides
    it. Inside the deterministic range this makes `n` prime. -/
def isVoid (A W n : ℕ) : Prop := ∀ p ∈ activeBase (A + W), ¬ p ∣ n

/-- The window `(A, A+W]` contains a void — the anchor-agnostic form of "the window contains a
    prime". -/
def windowHasVoid (A W : ℕ) : Prop := ∃ n ∈ coupledWindow A W, isVoid A W n

instance instDecidableIsVoid (A W n : ℕ) : Decidable (isVoid A W n) := by
  unfold isVoid; infer_instance

instance instDecidableWindowHasVoid (A W : ℕ) : Decidable (windowHasVoid A W) := by
  unfold windowHasVoid; infer_instance

/-! ## The engine: generative determinism, void ⟹ prime -/

/-- A void in the window is prime (the generative determinism `void ⟹ prime`). This is the one
    shared theorem behind Bertrand's `thm:det`/`thm:break`, Legendre's `prime_of_isVoid`, and
    Goldbach's `void_isPrime` — all three were, up to naming, this same proof. -/
theorem prime_of_isVoid {A W n : ℕ} (hn : n ∈ coupledWindow A W) (h1 : 1 < n)
    (hv : isVoid A W n) : n.Prime := by
  rw [coupledWindow, Finset.mem_Ioc] at hn
  by_contra hnp
  have hpp : (n.minFac).Prime := Nat.minFac_prime (by omega)
  have hpd : n.minFac ∣ n := Nat.minFac_dvd n
  obtain ⟨k, hk⟩ := hpd
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.mul_zero] at hk; omega
    · exact h
  have hk1 : k ≠ 1 := by
    intro h; rw [h, Nat.mul_one] at hk; rw [← hk] at hpp; exact hnp hpp
  have hpk : n.minFac ≤ k := by
    have hkn : k ∣ n := hk.symm ▸ dvd_mul_left k n.minFac
    have hkm : k.minFac ∣ n := dvd_trans (Nat.minFac_dvd k) hkn
    have h1' : n.minFac ≤ k.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hk1).two_le hkm
    have h2' : k.minFac ≤ k := Nat.minFac_le hkpos
    omega
  have hsq : n.minFac ^ 2 ≤ n := by
    have h := mul_le_mul_right hpk n.minFac
    rw [← hk] at h
    rw [pow_two]; exact h
  have hpn : n.minFac ≤ n := Nat.le_of_dvd (by omega) (Nat.minFac_dvd n)
  have hmem : n.minFac ∈ activeBase (A + W) := by
    unfold activeBase
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hpp, by omega⟩
  exact hv n.minFac hmem (Nat.minFac_dvd n)

/-- Survivors are new primes, for **any** interval sitting in the base's deterministic reach:
    a void in `(A, A+W]` is a prime in `(A, A+W]`. This is the whole law — Bertrand, Legendre,
    Baker–Harman–Pintz, and everything between are widths `W` at a common anchor `A`. -/
theorem exists_prime_of_windowHasVoid {A W : ℕ} (hA : 1 ≤ A) (h : windowHasVoid A W) :
    ∃ p, A < p ∧ p ≤ A + W ∧ p.Prime := by
  obtain ⟨m, hm, hv⟩ := h
  have hm' := hm
  rw [coupledWindow, Finset.mem_Ioc] at hm'
  exact ⟨m, hm'.1, hm'.2, prime_of_isVoid hm (by omega) hv⟩

/-! ## Voids are coprimes to the ring product (the bridge to gap bounds) -/

/-- The product of the active base of a window with top `T`. -/
def activeBaseProd (T : ℕ) : ℕ := (activeBase T).prod id

/-- A void is precisely a position coprime to the product of the active base. -/
theorem isVoid_iff_coprime (A W n : ℕ) :
    isVoid A W n ↔ Nat.Coprime (activeBaseProd (A + W)) n := by
  unfold isVoid activeBaseProd
  rw [Nat.coprime_prod_left_iff]
  constructor
  · intro h p hp
    exact ((Finset.mem_filter.mp hp).2.1.coprime_iff_not_dvd).mpr (h p hp)
  · intro h p hp
    exact ((Finset.mem_filter.mp hp).2.1.coprime_iff_not_dvd).mp (h p hp)

/-- The window contains a void iff it contains an integer coprime to the active-base product —
    the exact input to the Jacobsthal gap bound. -/
theorem windowHasVoid_iff_exists_coprime (A W : ℕ) :
    windowHasVoid A W ↔ ∃ n ∈ coupledWindow A W, Nat.Coprime (activeBaseProd (A + W)) n := by
  unfold windowHasVoid
  apply exists_congr; intro n
  apply and_congr_right; intro _
  exact isVoid_iff_coprime A W n

/-! ## The generalized forcing condition (the mechanism itself, position and width free) -/

/-- The generalized forcing condition for a coupled window `(A, A+W]`: a coprime to the active-ring
    product, equivalently a void. Position and width are free — this is the mechanism itself. -/
def WindowForcing (A W : ℕ) : Prop :=
  ∃ m ∈ Finset.Ioc A (A + W), Nat.Coprime (activeBaseProd (A + W)) m

/-- The mechanism is exactly `windowHasVoid`. -/
theorem windowHasVoid_iff_windowForcing (A W : ℕ) :
    windowHasVoid A W ↔ WindowForcing A W :=
  windowHasVoid_iff_exists_coprime A W

/-! ## Monotonicity: windows widen safely within the coupled range -/

/-- **Windows widen safely, within the coupled range.** If a window of width `W₁` (at most `A`)
    has a void, so does any wider window `W₂ ≤ A` at the same anchor. This is not free monotonicity
    of a fixed predicate: growing `W` also grows the active base (`p² ≤ A+W`), so the void
    condition at `W₂` is *stronger*, not weaker, than at `W₁`. It holds anyway because the witness
    `n` is already forced prime by `prime_of_isVoid`, so the only prime that could newly threaten
    its void status as the base grows is `n` itself — and `n > A` together with `W₂ ≤ A` forces
    `(A+1)² ≤ n² ` while `A + W₂ ≤ 2A < (A+1)²`, so `n` never enters its own active base. This is
    exactly the fact `coupledWindow`'s name points at, and is the load-bearing lemma behind any
    attempt to push a single-width analytic citation (e.g. Baker–Harman–Pintz) through the
    `GeneralLaw` slot: see `StructuralWindow.BHP.GeneralLaw`. -/
theorem windowHasVoid_mono {A W1 W2 : ℕ} (h12 : W1 ≤ W2) (h2A : W2 ≤ A)
    (h : windowHasVoid A W1) : windowHasVoid A W2 := by
  obtain ⟨n, hn, hv⟩ := h
  have hn' := hn
  rw [coupledWindow, Finset.mem_Ioc] at hn'
  obtain ⟨hnA, hnW1⟩ := hn'
  have hnprime : n.Prime := prime_of_isVoid hn (by omega) hv
  refine ⟨n, ?_, ?_⟩
  · rw [coupledWindow, Finset.mem_Ioc]
    omega
  · intro p hp hpn
    rw [activeBase, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_, hpp, hpsq⟩ := hp
    have hpeq : p = n := (Nat.prime_dvd_prime_iff_eq hpp hnprime).mp hpn
    rw [hpeq, pow_two] at hpsq
    have hmul : (A + 1) * (A + 1) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
    nlinarith [hmul, hpsq, h2A]

/-! ## Width laws and the general target -/

/-- A width law: assigns to each anchor `A` a window width `W A`. -/
abbrev WidthLaw := ℕ → ℕ

/-- A width law forces a new prime at every anchor. -/
def GapCertificate (L : WidthLaw) : Prop := ∀ A, 1 ≤ A → windowHasVoid A (L A)

/-- From the certificate: a new prime in every window of the family. -/
theorem exists_prime_of_gapCertificate {L : WidthLaw} (h : GapCertificate L) {A : ℕ} (hA : 1 ≤ A) :
    ∃ p, A < p ∧ p ≤ A + L A ∧ p.Prime :=
  exists_prime_of_windowHasVoid hA (h A hA)

/-- The general law to infinity: at every anchor, every window from the Legendre width up to the
    Bertrand width contains a void (a new prime). Bertrand and Legendre are read off as
    corollaries in their own method files; a closed Baker–Harman–Pintz-type width law would
    shrink the genuinely open span of this law without changing its statement. -/
def GeneralLaw : Prop :=
  ∀ A W, 2 ≤ A → 2 * Nat.sqrt A + 1 ≤ W → W ≤ A → windowHasVoid A W

/-- From the general law: a new prime in every window of the family. -/
theorem exists_prime_of_generalLaw (h : GeneralLaw) {A W : ℕ}
    (hA : 2 ≤ A) (hlo : 2 * Nat.sqrt A + 1 ≤ W) (hhi : W ≤ A) :
    ∃ p, A < p ∧ p ≤ A + W ∧ p.Prime :=
  exists_prime_of_windowHasVoid (by omega) (h A W hA hlo hhi)

/-! ## The additive readout: sums against the same base, not survivors of it -/

/-- `n` is buildable from base `B`: a sum of two primes with the smaller one `≤ B`. This is the
    *additive* query against the same prime base the window mechanism above already uses —
    not a new sieve, a different extraction from the same one. -/
def buildableFromBase (B n : ℕ) : Prop :=
  ∃ p q : ℕ, p ≤ B ∧ p.Prime ∧ q.Prime ∧ p + q = n

/-- A witness of constructibility is in particular a witness of an ordinary sum-of-two-primes
    representation. -/
theorem hasRep_of_buildableFromBase {B n : ℕ} (h : buildableFromBase B n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  obtain ⟨p, q, _, hp, hq, hpq⟩ := h
  exact ⟨p, q, hp, hq, hpq⟩

end StructuralWindow
