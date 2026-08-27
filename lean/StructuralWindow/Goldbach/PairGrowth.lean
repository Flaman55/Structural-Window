import StructuralWindow.Cascade

/-!
# StructuralWindow.Goldbach — PairGrowth (the growth of pairs is inseparable from Bertrand)

Closure of today's conversation: what `comb_growth.py` computes (the exact formula
`Δpairs = Δm·m + Δm(Δm+1)/2` for the growth of the pair pool at each cascade step) is
INSEPARABLY tied to the new primes entering the base at each window -- and the fact that
this process never ends is exactly Bertrand's postulate, already proved in this project
(`StructuralWindow.Cascade`), zero additional assumptions.

The proof chain is short and fully elementary:

1. `nextAnchor Pmax` is PRIME (`Cascade.nextAnchor_prime`) -- Bertrand guarantees not only
   that something larger than `Pmax` exists, but that this something is a prime number.
2. `anchor (k+1) > anchor k` (`Cascade.anchor_lt_succ`, already proved) -- so this new
   prime could NOT already have been counted in the base `≤ anchor k`.
3. Hence `primeCountUpTo (anchor (k+1)) > primeCountUpTo (anchor k)` -- the base GROWS by
   at least one prime element at EVERY cascade step, without exception, forever.
4. Since the number of pairs `m·(m+1)/2` is a strictly increasing function of `m`, the
   growth of the pair pool is strictly positive at every step -- the pool never stops
   growing.

**This is exactly what was asked: where the growth of combinations comes from, and why it
never ends.** The growth comes from (1)+(2)+(3): every new prime pairs up with the ENTIRE
base built so far, so the increment `Δm·m` is always positive when `Δm≥1`. And `Δm≥1`
forever -- that is, the fact that this process never stops -- is literally the content of
Bertrand's postulate, used here as `nextAnchor_prime`+`anchor_lt_succ`, not merely cited,
but USED as an active ingredient of the proof.

Terminology (for the chat conversation): what is happening here is the classical
**representation function** of the sumset `A+A` (`r(n) = #{(p,q)∈A×A : p+q=n}`) -- the
additive counterpart of long multiplication, where written multiplication computes the
digit convolution at `x^i·x^j=x^{i+j}`, here exactly the same mechanism computes sums at
`p_i+p_j=n`. The Hardy-Littlewood circle method computes the same quantity via the Fourier
transform; here it comes out of bare counting, without analysis -- in keeping with the
project's principle.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- The number of primes `≤ x` -- the same filtered-`Finset` idiom as `nextAnchor`. -/
def primeCountUpTo (x : ℕ) : ℕ := ((Finset.Icc 2 x).filter Nat.Prime).card

/-- **The cascade's base grows by at least one prime at EVERY step, without exception.**
    Proof: `anchor (k+1)` is a new prime (`nextAnchor_prime`), larger than `anchor k`
    (`anchor_lt_succ`), so appending it to the set `{2,...,anchor k}` filtered by
    primality gives a set at least one element larger, contained in
    `{2,...,anchor (k+1)}`. -/
theorem primeCountUpTo_strictMono (k : ℕ) :
    primeCountUpTo (anchor k) < primeCountUpTo (anchor (k + 1)) := by
  have hmono : anchor k < anchor (k + 1) := anchor_lt_succ k
  have h1 : 1 ≤ anchor k := by have := anchor_ge_two k; omega
  have h2 : 2 ≤ anchor (k + 1) := anchor_ge_two (k + 1)
  have hprime : Nat.Prime (anchor (k + 1)) := by
    have heq : anchor (k + 1) = nextAnchor (anchor k) := rfl
    rw [heq]; exact nextAnchor_prime h1
  unfold primeCountUpTo
  have hnotmem : anchor (k + 1) ∉ (Finset.Icc 2 (anchor k)).filter Nat.Prime := by
    intro hmem
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1
    omega
  have hsub : insert (anchor (k + 1)) ((Finset.Icc 2 (anchor k)).filter Nat.Prime) ⊆
      (Finset.Icc 2 (anchor (k + 1))).filter Nat.Prime := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, le_refl _⟩, hprime⟩
    · obtain ⟨hmemIcc, hp⟩ := Finset.mem_filter.mp hx
      have hicc := Finset.mem_Icc.mp hmemIcc
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hicc.1, by omega⟩, hp⟩
  have hcard : ((Finset.Icc 2 (anchor k)).filter Nat.Prime).card + 1 ≤
      ((Finset.Icc 2 (anchor (k + 1))).filter Nat.Prime).card := by
    calc ((Finset.Icc 2 (anchor k)).filter Nat.Prime).card + 1
        = (insert (anchor (k + 1)) ((Finset.Icc 2 (anchor k)).filter Nat.Prime)).card :=
          (Finset.card_insert_of_not_mem hnotmem).symm
      _ ≤ ((Finset.Icc 2 (anchor (k + 1))).filter Nat.Prime).card := Finset.card_le_card hsub
  omega

/-- **Never ends** -- a consequence of Bertrand's postulate in pure form: the number of
    primes in the cascade's base grows at least linearly with the number of steps, so it
    is unbounded. Zero PNT, zero density estimates -- only `primeCountUpTo_strictMono`
    summed up by induction. -/
theorem primeCountUpTo_anchor_ge (k : ℕ) :
    primeCountUpTo (anchor 0) + k ≤ primeCountUpTo (anchor k) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have := primeCountUpTo_strictMono n
    omega

/-- Twice the number of available pairs (unordered, including self-pairs) from the base
    of primes `≤ x` -- `2 · pairCapacity` without integer division, so the monotonicity
    proof does not have to deal with `Nat` division. Exactly the quantity that
    `comb_growth.py` computes as `m·(m+1)`. -/
def twicePairCapacity (x : ℕ) : ℕ :=
  let m := primeCountUpTo x
  m * (m + 1)

/-- **The growth of the pair pool is strictly positive at every cascade step, forever.**
    Closes the question from the conversation: the growth of combinations is inseparably
    tied to new primes in the base (`primeCountUpTo_strictMono`), and the fact that this
    process never stops is exactly Bertrand's postulate -- used here, not merely cited. -/
theorem twicePairCapacity_strictMono (k : ℕ) :
    twicePairCapacity (anchor k) < twicePairCapacity (anchor (k + 1)) := by
  have h := primeCountUpTo_strictMono k
  unfold twicePairCapacity
  nlinarith [h]

end StructuralWindow.Goldbach
