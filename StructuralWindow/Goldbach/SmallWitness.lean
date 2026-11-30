module

public import StructuralWindow.Goldbach.Constructive

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Goldbach — SmallWitness (a witness of size polylog n)

`Constructive.lean` established the **old-base** rule: the witness `p` can always be taken
from among the primes ≤ the previous cascade anchor (of order `n`). This already abandons
the spirit of pure counting — but it still searches a space of order `n`.

A measurement (Python, `witness_scan.py`, cascade up to base ≈ 81,600,000) shows something
much sharper: the WORST witness in every window does not grow proportionally to the base —
it fits within the band

    p ≈ C · (log base)^k,   k ≈ 2.3-2.7 (decreasing toward ~2 as the range of examined data
                                          grows, not precisely stabilized within the examined
                                          range)

without exception, from base = 4 to base ≈ 81,600,000. This is structurally the same kind
of reduction as `minFac ≤ √n` in Bertrand — from a space of order `n` to a polylogarithmic
space.

**An honest distinction from `void_isPrime`:** `minFac ≤ √n` is an ARITHMETIC FACT — zero
analytic input, no density estimate. `p = O(log^k n)` here is for now a COMPUTATIONAL
OBSERVATION, not an elementary proof — analogous to the conjecture about the "smallest
Goldbach witness" studied in analytic number theory. `SmallWitness` below records EXACTLY
this missing estimate — nothing more, nothing less — so that it can be plugged in (or an
attempt made to prove it) independently of the rest of the scaffolding.
-/

namespace StructuralWindow.Goldbach

open Finset

/-- **Reduction: a small witness.** There exist constants `C, k > 0` such that every even
    `n ≥ 4` has a Goldbach representation with witness `p ≤ C · (log n)^k` — a
    polylogarithmic, not linear-in-`n`, search space. This is the only missing piece: if
    this is true, `Goldbach` follows immediately (a witness is a witness). -/
def SmallWitness : Prop :=
  ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ ∀ n : ℕ, 4 ≤ n → Even n →
    ∃ p q : ℕ, (p : ℝ) ≤ C * (Real.log n) ^ k ∧ p.Prime ∧ q.Prime ∧ p + q = n

/-- **Closure:** `SmallWitness` ⟹ `Goldbach` directly — a witness bounded by a polylog
    quantity is in particular a witness of the representation, the size of the bound is
    not even needed for the conclusion here (it is the content, not the proof
    mechanism). -/
theorem goldbach_of_smallWitness (h : SmallWitness) : Goldbach := by
  intro n hn he
  obtain ⟨C, k, hC, hk, hw⟩ := h
  obtain ⟨p, q, _hple, hp, hq, hpq⟩ := hw n hn he
  exact ⟨p, q, hp, hq, hpq⟩

/-- `SmallWitness` is strictly stronger than `CascadeOldBaseSufficiency` in the sense that
    both speak of the existence of a witness — the difference is solely in the BOUND on its
    size: the old base (of order `n`) versus polylog. Both reduce `Goldbach` to a single
    existential statement; `SmallWitness` is sharper (a smaller search space), hence harder
    to prove, but closer to the actual mechanism (analogous to `void_isPrime`), were it
    possible to close it. -/
example : SmallWitness → Goldbach := goldbach_of_smallWitness

end StructuralWindow.Goldbach
