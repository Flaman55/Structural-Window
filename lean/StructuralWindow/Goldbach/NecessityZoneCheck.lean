import StructuralWindow.Cascade
import Mathlib.Tactic

/-!
# StructuralWindow.Goldbach — NecessityZoneCheck (mechanism verified via `native_decide`)

Artur asked explicitly: not for a universal proof, only for the MECHANISM he described
(the base, via its own indices, carries all even numbers in the necessity zone
`[2·Pmin, Pmin+Pmax]`) to be VERIFIED in Lean -- not merely asserted. This is exactly
that: `NecessityZoneCovered` is a decidable `Prop` (a finite conjunction/disjunction over
Finsets), so for a CONCRETE base Lean checks it computationally by itself via
`native_decide` -- the same epistemic status as `windowHasVoid_3`..`windowHasVoid_13`
in `StructuralBertrand/Rings.lean` (`decide`/`native_decide` as a sieve oracle, not as a
general theorem).

The certificates below check exactly the steps of the REAL cascade `StructuralWindow.
Cascade` (`anchor = [2,3,5,7,13,23,43,83,163,317,631,1259,2503,5003,...]`), with
`Pmin = 2` (the smallest prime at all, since `2+2=4` is the smallest even number in the
zone) -- a convention agreed together with Artur in conversation, after correcting the
typo `Pmin+2Pmax` -> `Pmin+Pmax`. The results were previously confirmed in Python
(without exception, for every step).

Honestly: these are certificates for FINITELY MANY concrete steps, not a theorem "for
every k". The things that ARE proved for every k without exception (not merely checked)
are the table's corners and the growth of the pair pool (`MonotoneReach.lean`,
`PairGrowth.lean`) -- that is a different, stronger kind of certainty than what is here.
-/

namespace StructuralWindow.Goldbach

open StructuralWindow

/-- The cascade's base at the step with anchor `x`: all primes `≤ x`, using the same idiom
    as `primeCountUpTo` in `PairGrowth.lean`. -/
def primeBase (x : ℕ) : Finset ℕ := (Finset.Icc 2 x).filter Nat.Prime

/-! ## Points 1-3 from the conversation, closed separately (none of them needed to be
proved again except point 1 -- 2 and 3 already exist elsewhere in the same project):

1. **The sum of two primes DIFFERENT FROM 2 is even** -- `odd_primes_sum_even` below.
   Precisely: not every pair from the base (2+3=5 is odd), only a pair of primes
   different from 2.
2. **The cascade generates new primes without end** -- already proved,
   `PairGrowth.primeCountUpTo_anchor_ge` (`primeCountUpTo (anchor 0) + k ≤
   primeCountUpTo (anchor k)`, with Bertrand as an active ingredient, not a citation).
3. **The base covers all composite numbers in the multiplicative window** -- already
   proved, `StructuralWindow.Bertrand.Rings.window_composite_smooth` +
   `void_iff_prime_in_window` (every composite number in `(Pk,2Pk]` has a prime divisor
   `≤ Pk`; what in this window is NOT covered by the base is exactly a prime number).

Point 4 ("so the absence of even numbers in windows is impossible") does NOT follow from
1+2+3: point 3 speaks about coverage by DIVISORS of the multiplicative window `(Pk,2Pk]`,
while the Goldbach necessity zone is an entirely different window, covered by SUMS, not
divisors. These two structures (multiplication and addition) do not translate into each
other automatically -- this is exactly the same reason why Bertrand is elementary and
Goldbach is not. -/

/-- **Point 1, closed.** The sum of two primes different from `2` is even -- from
    `Nat.Prime.eq_two_or_odd` (a prime is either `2` or odd), the rest by `omega`. -/
theorem odd_primes_sum_even {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) : (p + q) % 2 = 0 := by
  rcases hp.eq_two_or_odd with h1 | h1
  · exact absurd h1 hp2
  rcases hq.eq_two_or_odd with h2 | h2
  · exact absurd h2 hq2
  omega

/-- **The necessity zone is fully covered.** Every even number in `[2·Pmin, Pmin+Pmax]`
    has a representation as the sum of two elements of the given base. Directly decidable
    (finite `Finset`s, `p+q=n` has decidable equality) -- Lean infers `Decidable`
    automatically, no manual instance is needed. -/
def NecessityZoneCovered (base : Finset ℕ) (Pmin Pmax : ℕ) : Prop :=
  ∀ n ∈ (Finset.Icc (2 * Pmin) (Pmin + Pmax)).filter (fun n => n % 2 = 0),
    ∃ p ∈ base, ∃ q ∈ base, p + q = n

/-- `NecessityZoneCovered` is decidable -- a finite conjunction (`∀ n ∈ Finset`) over a
    finite disjunction (`∃ p ∈ base, ∃ q ∈ base, ...`) with decidable equality on `ℕ`.
    Without this explicit instance Lean would not automatically find the nested
    `Finset.decidableDexistsFinset` under `Finset.decidableBAll` -- the same idiom as
    `decidableIsVoid` in `StructuralBertrand/Rings.lean`. -/
instance decidableNecessityZoneCovered (base : Finset ℕ) (Pmin Pmax : ℕ) :
    Decidable (NecessityZoneCovered base Pmin Pmax) := by
  unfold NecessityZoneCovered
  infer_instance

/-! ## What the certificates REALLY check (2026-07-24)

A key observation, predating the formalization: for `n` in the necessity zone
(`n ≤ Pmax+2`), EVERY representation `n = p+q` by two primes -- any primes whatsoever,
without assuming in advance that they are `≤ Pmax` -- automatically lands in the base
`≤Pmax`. Reason: since `p ≥ 2` (the smallest possible prime), `q = n-p ≤ n-2 ≤ Pmax`;
symmetrically for `p`. The restriction to a finite base is therefore, in THIS zone,
entirely vacuous -- it excludes nothing. Hence `NecessityZoneCovered (primeBase Pmax) 2
Pmax` is NOT a separate, weaker statement than the Goldbach conjecture on the range
`[4,Pmax+2]` -- it is EXACTLY EQUIVALENT to it
(`necessityZoneCovered_primeBase_iff_goldbach_on_zone` below, proved without
`native_decide`, elementarily). The `native_decide` certificates in the next section
therefore do not check some separate sieve mechanism that we do not yet understand --
they check (small, finite) instances of the Goldbach conjecture itself, already
independently verified computationally around the world without exception up to about
`4×10¹⁸` (our range, up to `Pmax=5003`, lies deep within this already-verified region).
The exceptionless gap=2 at every checked step is therefore not a newly discovered law
about primes -- it is a reflection of the fact that Goldbach is true for small numbers,
which was already known independently of this project. -/

/-- **`NecessityZoneCovered` on `primeBase Pmax` = the Goldbach conjecture on
    `[4,Pmax+2]`, without weakening.** The `→` direction is trivial (forget about
    membership in the base). The `←` direction is the real content: `p.Prime → p ≥ 2`
    forces `q = n-p ≤ n-2 ≤ Pmax` (and symmetrically for `p`), so EVERY representation of
    `n` by two primes -- regardless of their size -- automatically fits within
    `primeBase Pmax`. -/
theorem necessityZoneCovered_primeBase_iff_goldbach_on_zone (Pmax : ℕ) :
    NecessityZoneCovered (primeBase Pmax) 2 Pmax ↔
      ∀ n ∈ (Finset.Icc 4 (2 + Pmax)).filter (fun n => n % 2 = 0),
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  unfold NecessityZoneCovered primeBase
  constructor
  · intro h n hn
    obtain ⟨p, hp, q, hq, hpq⟩ := h n hn
    obtain ⟨_, hpp⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hqp⟩ := Finset.mem_filter.mp hq
    exact ⟨p, q, hpp, hqp, hpq⟩
  · intro h n hn
    obtain ⟨p, q, hpp, hqp, hpq⟩ := h n hn
    have hn2 : n ≤ 2 + Pmax := by
      have hmem := (Finset.mem_filter.mp hn).1
      exact (Finset.mem_Icc.mp hmem).2
    have hp2 := hpp.two_le
    have hq2 := hqp.two_le
    have hple : p ≤ Pmax := by omega
    have hqle : q ≤ Pmax := by omega
    refine ⟨p, ?_, q, ?_, hpq⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hple⟩, hpp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq2, hqle⟩, hqp⟩

/-! ## Certificates for real cascade steps (native_decide, not a general theorem) -/

example : NecessityZoneCovered (primeBase 3) 2 3 := by native_decide
example : NecessityZoneCovered (primeBase 5) 2 5 := by native_decide
example : NecessityZoneCovered (primeBase 7) 2 7 := by native_decide
example : NecessityZoneCovered (primeBase 13) 2 13 := by native_decide
example : NecessityZoneCovered (primeBase 23) 2 23 := by native_decide
example : NecessityZoneCovered (primeBase 43) 2 43 := by native_decide
example : NecessityZoneCovered (primeBase 83) 2 83 := by native_decide
example : NecessityZoneCovered (primeBase 163) 2 163 := by native_decide
example : NecessityZoneCovered (primeBase 317) 2 317 := by native_decide

/-! ## Extending the range (2026-07-24)

Artur clarified precisely: the base grows according to the cascade's own doubling steps
(`2→4, 3→6, 7→14, ...`, i.e. `nextAnchor`), but the zone of EVENS that we are building at a
given step is EXCLUSIVELY `[4, Pmin+Pmax]` -- even numbers between `Pmin+Pmax+1` and
`2·Pmax` are deliberately of NO interest to us at this step (they will enter the necessity
zone only at the next step, with a larger base). This is exactly the convention that
`NecessityZoneCovered` already formalizes -- what follows is only an extension of the
checked range of cascade steps, after Python (`gap_both_windows.py`, this session)
confirmed zero omissions up to `Pmax=5003`, each time contrasting with the FULL doubling
window `(Pmax,2Pmax]` at the SAME base -- which has real gaps (e.g. `44` is missing in
`(23,46]` at base `≤23`, exactly the same example as below in this file) -- meaning the
narrower necessity zone is not an arbitrary choice, but exactly the range that the current
base actually reaches before the next anchor comes in. -/

example : NecessityZoneCovered (primeBase 631) 2 631 := by native_decide
example : NecessityZoneCovered (primeBase 1259) 2 1259 := by native_decide
example : NecessityZoneCovered (primeBase 2503) 2 2503 := by native_decide
example : NecessityZoneCovered (primeBase 5003) 2 5003 := by native_decide

/-! ## Where it actually breaks: `NecessityZoneCovered` is NOT a tautology

Proof that the check has real content (it is not always true by definition): pairing the
OLD base (from before the new anchor arrives) with a RANGE already belonging to the NEW
anchor genuinely fails -- `native_decide` here PROVES this, not merely observes it. The
base `≤23` (the cascade step before anchor=43) does not cover the zone `[4,45]` belonging
to Pmax=43: `44` is missing (confirmed earlier in Python, here -- in Lean, as a
`native_decide` proof of NONEXISTENCE). This is exactly the distinction Artur asked about:
when the base and the zone actually BELONG to the same cascade step (`primeBase Pmax` with
its own zone for that same `Pmax`), the check comes out `True`; when you mismatch them (old
base, someone else's larger zone), it comes out `False`. The mechanism checks something, it
does not always confirm. -/

example : ¬ NecessityZoneCovered (primeBase 23) 2 43 := by native_decide

/-! ## Artur's correction: this checks the correctness of the pairing, it is not a
counterexample

The example above is NOT a counterexample to the mechanism -- it only shows that the base
and its zone must BELONG to the same cascade step (`primeBase Pmax` with its own zone for
that same `Pmax`); pairing an old base with someone else's larger zone is a construction
error, not a flaw in the mechanism.

Second correction: `2` in the base is NOT a problem, just an indispensable element. On its
own it does not participate in a PAIRING giving an even value with any other prime
(`2+odd` is odd) -- but it occupies the `min` index in the base, and THAT is precisely
what pins `Pmin=2` at the corners of the table (`MonotoneReach.min_add_le_min_add_max`).
Proof: `4`, the smallest number in the necessity zone, cannot be composed at all from two
ODD primes (the smallest such sum is `3+3=6>4`) -- so without `2` in the `min` slot the
index geometry would indeed fall apart, exactly as Artur said. -/

/-- **Two is indispensable, not a problem.** `4` (the smallest number in the necessity
    zone) cannot be composed from two primes different from `2` -- both would have to be
    `≥3`, so their sum `≥6>4`. The only representation of `4` is `2+2`, so `2` MUST occupy
    the `min` slot of the base -- this is not a flaw of the convention, it is a necessary
    condition. -/
theorem two_necessary_for_four {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) : p + q ≠ 4 := by
  have h1 := hp.two_le
  have h2 := hq.two_le
  omega

/-! ## Truncated arithmetic does NOT carry over to Goldbach (2026-07-24)

Artur asked directly: does the generalized Bertrand mechanism (`gwindow`/`gtruncPrimorial`,
`StructuralWindow.Bertrand.Rings` -- the family `Pmin ≥ 2`, a truncated base, the window
growing together with `Pmin`) carry over to Goldbach -- that is, whether
`NecessityZoneCovered` with the base truncated to `{p prime : Pmin ≤ p ≤ Pmax}` and the
zone `[2·Pmin, Pmin+Pmax]` remains fully covered for `Pmin > 2`. Checked in Python (not
here, in Lean -- this is only a record of the conclusion): NO.
`two_necessary_for_four` already flags this directly for `Pmin > 2` (no pair of odd primes
can give `4`), but it turns out to be much more general: for `Pmin=7` the number `16` has
NO representation at all from two primes `≥7` -- its only decompositions, `3+13` and
`5+11`, require a prime smaller than `7` -- and no enlargement of `Pmax` fixes this
(checked up to `Pmax=2003`, the gap persisted from its first occurrence). The same holds
for `Pmin=13` (`n=28`), `Pmin=17` (`n=44`), `Pmin=23` (`n∈{48,50,56}`), `Pmin=43`
(`n∈{88,92,98}`).

A structural reason, not merely a computational one: for a specific even number the set of
its decompositions into two primes is FINITE and FIXED -- truncating the base from below
can remove all of its elements at once, and nothing on the additive side corresponds to the
mechanism of active rings on the multiplicative side (there, truncating the base does no
harm, because only primes with `p²≤Pmin·Pmax` can even possibly cover the window -- the
rest of the base is redundant by definition; here EVERY prime below `n` is potentially
needed, because addition has no counterpart to "`minFac≤√n`"). Conclusion: `Pmin=2` is not
the tightest member of an infinite family (as in Bertrand), but the ONLY value for which
the construction works at all -- the necessity-zone formula is rigid, `[4,Pmax+2]`, with no
second free parameter alongside `Pmax`.

`n=16`/`Pmin=7` is directly provable, without `native_decide` and without bounding `Pmax`:
from `p,q≥7 ∧ p+q=16` it follows that `p≤9`, so the only candidate prime is `p=7` (since
`8,9` are composite), which gives `q=9`, and `9` is not prime -- a contradiction from pure
arithmetic alone, regardless of how large the base is. Not yet formalized here as a
separate theorem -- to be done if Artur wants this as a certificate, not just a Python
result. -/

end StructuralWindow.Goldbach
