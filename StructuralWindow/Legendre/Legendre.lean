module

public import StructuralWindow.Core
public import StructuralWindow.Legendre.SmallAnchors

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Legendre.Legendre — the instances and the crossover

Bertrand `(P, 2P]` and Legendre `(n², (n+1)²]` are two placements of one object. Concrete windows
are settled by evaluation. The point of interest is the structural crossover at `n = 42`:

* for `n ≤ 41` the Jacobsthal floor of the participating rings is below the width `2n+1`, so a
  void is *structurally forced* (the small-anchor regime);
* at `n = 42`, window `(1764, 1849]`, the prime `43` enters the active set and the floor jumps to
  `g = 90 > 85 = 2·42+1`, so the worst-case CRT arrangement could cover the window — the
  structural forcing gives out.

The Jacobsthal floors of the large primorials are not computable in-kernel, so the crossover
value is the external fact `g(∏ p≤43) = 90` (OEIS A048670). What *is* checkable is that the void
is nonetheless present at and past the crossover: Legendre holds computationally here, even where
the structural bound no longer forces it. That gap — worst-case CRT vs the actual square
positions — is the open problem.
-/

open StructuralWindow

namespace StructuralWindow.Legendre

/-- The Legendre statement at scale `n`: a void in `(n², (n+1)²]`. Combined with the generative
    determinism `void ⟹ prime` (`StructuralWindow.prime_of_isVoid`), this is "a prime between
    consecutive squares". -/
def LegendreVoid (n : ℕ) : Prop := windowHasVoid (n ^ 2) (2 * n + 1)

instance instDecidableLegendreVoid (n : ℕ) : Decidable (LegendreVoid n) := by
  unfold LegendreVoid; infer_instance

/-- Legendre's conjecture in void form — the target of the development (open). -/
def LegendreConjecture : Prop := ∀ n, 0 < n → LegendreVoid n

/-- A void between consecutive squares is a prime there: `LegendreVoid` really is "a prime in
    `(n², (n+1)²]`". Combines the atom with generative determinism. -/
theorem exists_prime_between_squares {n : ℕ} (hn : 2 ≤ n) (h : LegendreVoid n) :
    ∃ p, n ^ 2 < p ∧ p ≤ (n + 1) ^ 2 ∧ p.Prime := by
  obtain ⟨m, hm, hv⟩ := h
  have hmem := hm
  rw [coupledWindow, Finset.mem_Ioc] at hmem
  have hm1 : 1 < m := by nlinarith [hmem.1, hn]
  have hp : m.Prime := prime_of_isVoid hm hm1 hv
  refine ⟨m, hmem.1, ?_, hp⟩
  have heq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
  omega

/-- Legendre's conjecture in its usual form follows from the void form. -/
theorem legendre_of_conjecture (h : LegendreConjecture) {n : ℕ} (hn : 2 ≤ n) :
    ∃ p, n ^ 2 < p ∧ p ≤ (n + 1) ^ 2 ∧ p.Prime :=
  exists_prime_between_squares hn (h n (by omega))

/-- A prime witness for a Legendre window: a prime `p ∈ (n², n² + 2n + 1]` with
    `n² + 2n + 1 < p²` is a void of the window. -/
theorem legendreVoid_of_prime {n p : ℕ} (hp : p.Prime) (h1 : n ^ 2 < p)
    (h2 : p ≤ n ^ 2 + (2 * n + 1)) (h3 : n ^ 2 + (2 * n + 1) < p ^ 2) : LegendreVoid n := by
  refine ⟨p, Finset.mem_Ioc.mpr ⟨h1, h2⟩, fun q hq hqp => ?_⟩
  unfold activeBase at hq
  rw [Finset.mem_filter] at hq
  have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq.2.1 hp).mp hqp
  subst hqp'
  exact absurd hq.2.2 (not_le.mpr h3)

-- Concrete Legendre windows carry a void, including the crossover and beyond.
example : LegendreVoid 7 := by decide +kernel          -- (49, 64]
example : LegendreVoid 41 :=
  legendreVoid_of_prime (p := 1693) (by norm_num) (by norm_num) (by norm_num) (by norm_num)          -- last structurally forced (g ≤ width)
example : LegendreVoid 42 :=
  legendreVoid_of_prime (p := 1777) (by norm_num) (by norm_num) (by norm_num) (by norm_num)          -- crossover (1764,1849]: g=90 > 85, void present
example : LegendreVoid 60 :=
  legendreVoid_of_prime (p := 3607) (by norm_num) (by norm_num) (by norm_num) (by norm_num)          -- well past the crossover

-- Bertrand windows likewise (the near-edge end of the same object).
example : windowHasVoid 7 7 := by decide +kernel         -- (7, 14]
example : windowHasVoid 97 97 := by decide +kernel       -- (97, 194]

end StructuralWindow.Legendre
