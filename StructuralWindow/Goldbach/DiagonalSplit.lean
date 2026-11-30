module

public import StructuralWindow.Goldbach.MonotoneReach
public import StructuralWindow.Goldbach.PairGrowth
public import StructuralWindow.Goldbach.NecessityZoneCheck

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Goldbach.DiagonalSplit — how many evens are diagonal, how many are not

Formalization of a formula observed empirically in `diagonal_split.py`:
the number of evens in the necessity zone for which `n = p+p` (`p` itself is prime --
"diagonal"), is EXACTLY the number of primes `≤ (Pmax+2)/2` -- a pure cumulative
counter `primeCountUpTo`, no estimation at all. The rest ("non-diagonal", `n = p+q` with
`p≠q`) is the complement: the whole zone minus the diagonal ones.

The geometric reason is trivial: `n=2p` is in the zone `[4,Pmax+2]` exactly when
`2 ≤ p ≤ (Pmax+2)/2` -- the map `n ↦ n/2` (the inverse of `p ↦ 2p`) is a bijection between
the diagonal evens and `primeBase ((Pmax+2)/2)`. Zero analysis, zero `decide +kernel` --
just integer-division arithmetic + `Finset.card_image_of_injective`.

This explains (not merely observes) the trend seen in the printout: the fraction of
diagonal ones is `primeCountUpTo((Pmax+2)/2) / [(Pmax-2)/2+1]` -- the density of primes
among numbers up to `~Pmax/2`, decreasing classically like `1/log(x)`. The crossover point
(non-diagonal ones overtaking diagonal ones) is nothing other than the prime density
dropping below 1/2 -- a known phenomenon, not newly discovered by this file, just computed
here exactly and unconditionally for the necessity zone.
-/

namespace StructuralWindow.Goldbach

/-- All evens in the necessity zone `[4, Pmax+2]` (`Pmin=2` fixed, following the
    convention of the whole `NecessityZoneCheck` file). -/
def necessityZoneEvens (Pmax : ℕ) : Finset ℕ :=
  (Finset.Icc 4 (2 + Pmax)).filter (fun n => n % 2 = 0)

/-- The subset of evens from `necessityZoneEvens` whose half is itself prime --
    "diagonal" in the sense `n = p+p`. -/
def diagonalEvens (Pmax : ℕ) : Finset ℕ :=
  (necessityZoneEvens Pmax).filter (fun n => Nat.Prime (n / 2))

/-- The complement: evens in the zone whose half is NOT prime -- they can only have
    representations `p+q` with `p≠q` (or none at all). -/
def nondiagonalEvens (Pmax : ℕ) : Finset ℕ :=
  necessityZoneEvens Pmax \ diagonalEvens Pmax

/-- **Diagonal ones = the image of `primeBase ((Pmax+2)/2)` under `p ↦ 2p`.** A direct
    bijection: `n ↦ n/2` and `p ↦ 2p` are inverse to each other on these sets, `n∈[4,Pmax+2]`
    with `n` even corresponds exactly to `n/2 ∈ [2,(Pmax+2)/2]`. -/
theorem diagonalEvens_eq_image (Pmax : ℕ) :
    diagonalEvens Pmax = (primeBase ((Pmax + 2) / 2)).image (fun p => 2 * p) := by
  unfold diagonalEvens necessityZoneEvens primeBase
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨h4, hPmax⟩, heven⟩, hprime⟩
    have hn2 : n = 2 * (n / 2) := by omega
    exact ⟨n / 2, ⟨⟨by omega, by omega⟩, hprime⟩, hn2.symm⟩
  · rintro ⟨p, ⟨⟨hp2, hple⟩, hpp⟩, rfl⟩
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
    have hdiv : (2 * p) / 2 = p := by omega
    rwa [hdiv]

/-- **The number of diagonal ones = `primeCountUpTo ((Pmax+2)/2)`.** A cumulative
    counter of primes, no estimation -- a simple consequence of the bijection above. -/
theorem diagonalEvens_card (Pmax : ℕ) :
    (diagonalEvens Pmax).card = primeCountUpTo ((Pmax + 2) / 2) := by
  rw [diagonalEvens_eq_image]
  have hinj : Function.Injective (fun p : ℕ => 2 * p) := fun a b h => by
    simp only at h; omega
  rw [Finset.card_image_of_injective _ hinj]
  rfl

/-- **The number of all evens in the zone = `(Pmax-2)/2+1`.** A specialization of
    `card_even_Icc` (`MonotoneReach.lean`) to `a=4, b=Pmax+2`. -/
theorem necessityZoneEvens_card (Pmax : ℕ) (hPmax : 2 ≤ Pmax) :
    (necessityZoneEvens Pmax).card = (Pmax - 2) / 2 + 1 := by
  unfold necessityZoneEvens
  have h := card_even_Icc (a := 4) (b := 2 + Pmax) (by norm_num) (by omega)
  have heq : 2 + Pmax - 4 = Pmax - 2 := by omega
  rwa [heq] at h

/-- **The number of non-diagonal ones = the whole zone minus the diagonal ones, by an
    explicit formula.** This closes the observation: there is no need to count the
    non-diagonal ones separately -- it is the complement of the exactly counted diagonal
    ones within the exactly counted whole zone. -/
theorem nondiagonalEvens_card (Pmax : ℕ) (hPmax : 2 ≤ Pmax) :
    (nondiagonalEvens Pmax).card
      = ((Pmax - 2) / 2 + 1) - primeCountUpTo ((Pmax + 2) / 2) := by
  have hsub : diagonalEvens Pmax ⊆ necessityZoneEvens Pmax := Finset.filter_subset _ _
  unfold nondiagonalEvens
  rw [Finset.card_sdiff_of_subset hsub, diagonalEvens_card, necessityZoneEvens_card Pmax hPmax]

end StructuralWindow.Goldbach
