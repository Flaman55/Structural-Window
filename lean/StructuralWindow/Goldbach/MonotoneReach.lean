import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# StructuralWindow.Goldbach — MonotoneReach (the corner of the base's addition table)

A finding from today's analysis of `base_puncture_scan2.py`: arranging the base's sums
`p+q` as an addition table, indexed by the POSITION of the prime in the sorted base
(not by its value) -- exactly the same structure as digit convolution in long
multiplication (position `i` times position `j` lands in position `i+j` of the result;
here position `i` plus position `j` in the base lands in the value `p_i+p_j`). The four
corners of this table (for a base/subset `S` with `min(S)`, `max(S)`) are exactly:

  `M[0][0] = 2·min(S)`,  `M[0][k-1] = M[k-1][0] = min(S)+max(S)`,  `M[k-1][k-1] = 2·max(S)`.

`min(S)+max(S)` -- exactly the CORE/EXTENSION threshold from `base_puncture_scan2.py`
(`Pmin(S)+Pmax(S)`, here Pmin=2 fixed, so the threshold = `2+max(S)`) -- is not a
coincidental formula, it is literally the VALUE AT THE CORNER of the table, where the
extremes of the base meet.

The theorems below are a general (for ANY finite subset `S : Finset ℕ`, not only the
continuous base `{2,...,B}`) ordering fact, purely from the monotonicity of min/max: any
sum touching `min(S)` lands NO HIGHER than `min(S)+max(S)` (automatically in the necessity
zone), any sum touching `max(S)` lands NO LOWER than `min(S)+max(S)` (automatically in the
extension zone or on its boundary). This is a rigorous explanation (not just an empirical
observation) of the pattern seen on the participation map: small primes build densely near
the bottom of the window, large primes build only near/beyond the necessity boundary.

**Honestly about scope.** This is pure order algebra (`omega` from two inequalities), zero
analytic input -- but it also says NOTHING about the EXISTENCE of any sum. It is not a step
toward `WitnessStepBound`; it is a precise description of the GEOMETRY of the addition
table, the same geometry that `base_puncture_scan2.py` measured empirically. It generalizes
`SelfContainment`'s `additiveSelfContained` (there `B` is a scalar upper bound of the
continuous base `{2,...,B}`) to ANY finite subset -- exactly the object that
`base_puncture_scan.py`/`base_puncture_scan2.py` punch holes into.

One thing this theorem does NOT say: sums on diagonals of CONSTANT `i+j` (constant index
sum) do NOT have a constant value `p_i+p_j`, because the gaps between consecutive primes
are uneven -- the index only APPROXIMATES the value, it does not determine it exactly.
It is precisely in this irregularity (not in the table structure itself) that the real
difficulty hides.

**Addendum: `reachableSums` IS the representation function, proved, not declared.**
Artur explicitly asked for a proof (not a declaration) that the index-based construction
is exactly the same thing as what was earlier called, in conversation, the "representation
function" of the sumset `A+A` from additive combinatorics. `reachableSums_eq_valueSumset`
proves the identity of the SETS (index construction = sumset of values, for any `p`);
`repCount_index_eq_value` proves the identity of the CARDINALITIES (counting index pairs
giving `n` = counting value pairs giving `n`, when `p` is injective on `I` -- true for a
base of distinct primes). Both unconditional, zero estimation -- this is exactly the
combinatorial law that was asked about, not a theorem about the existence of anything in
Goldbach.
-/

namespace StructuralWindow.Goldbach

/-- Every sum from `c ∈ S` and `min(S)` is `≤ min(S)+max(S)` -- the left/top corner of the
    table never exceeds the diagonal corner. -/
theorem min_add_le_min_add_max {S : Finset ℕ} (hS : S.Nonempty) {c : ℕ} (hc : c ∈ S) :
    S.min' hS + c ≤ S.min' hS + S.max' hS := by
  have h := Finset.le_max' S c hc
  omega

/-- Dually: every sum from `c ∈ S` and `max(S)` is `≥ min(S)+max(S)`. -/
theorem min_add_max_le_max_add {S : Finset ℕ} (hS : S.Nonempty) {c : ℕ} (hc : c ∈ S) :
    S.min' hS + S.max' hS ≤ c + S.max' hS := by
  have h := Finset.min'_le S c hc
  omega

/-- **The version ready for Goldbach.** If `n = p+q`, `p,q ∈ S`, and `p` happens to be
    `min(S)`, then `n` fits within the necessity zone `[2·min(S), min(S)+max(S)]` --
    automatically, from monotonicity alone, without computing a single extra sum. -/
theorem sum_with_min_in_necessity_zone {S : Finset ℕ} (hS : S.Nonempty) {p q n : ℕ}
    (hp : p = S.min' hS) (hq : q ∈ S) (hn : p + q = n) : n ≤ S.min' hS + S.max' hS := by
  subst hp; subst hn
  exact min_add_le_min_add_max hS hq

/-- Dually: if `q = max(S)`, then `n` lies in the extension zone (or exactly on its
    boundary), `n ≥ min(S)+max(S)`. -/
theorem sum_with_max_in_extension_zone {S : Finset ℕ} (hS : S.Nonempty) {p q n : ℕ}
    (hp : p ∈ S) (hq : q = S.max' hS) (hn : p + q = n) : S.min' hS + S.max' hS ≤ n := by
  subst hq; subst hn
  exact min_add_max_le_max_add hS hp

/-! ## The full staircase geometry: building a sum as a two-stage process (index, then value)

The four theorems above only close off the CORNERS of the addition table. Below: its
full shape, and a formal record of the split that was discussed in conversation --
building an even number is (1) choosing a PAIR OF INDICES in the base (pure
combinatorics/geometry, requiring no values), only then (2) SUBSTITUTING the values `p`
to get a concrete `n`.

**Honestly about scope, exactly as asked.** This is NOT a shortcut for determining new
primes: `reachableSums` already requires a ready-made `p : Fin k → ℕ` (a complete base),
and building such a base up to a given range requires prior knowledge of all primes in
that range -- a vicious circle, there is no shortcut here and there cannot be. What this
DOES show is that the set of reachable even numbers decomposes exactly as a product: the
geometry of the indices (which pair may be chosen -- this part is purely order-theoretic,
the same shape for every base of that cardinality, regardless of values) times the
substitution of values (where all the arithmetic irregularity hides -- the gaps between
consecutive primes, the residues modulo L from `WitnessModular`, etc.). -/

/-- **The full staircase, not just the corners.** For any monotone `p : Fin k → ℕ`
    (index ↦ value) and any threshold `T`, the set of index pairs falling below `T`
    is a LOWER SET in the order of indices: if `(i,j)` fits, then EVERY pair with smaller
    or equal indices fits too. The corners from the theorems above (`min+min`, `min+max`,
    `max+max`) are just two special points on the boundary of this staircase.

    Key point: the proof uses ONLY the monotonicity of `p`, not its concrete values -- the
    SHAPE of the staircase (which index pairs fit) is purely combinatorial, the same for
    every base of the same cardinality, regardless of how uneven the gaps between
    consecutive values are. Only the EXACT location of the staircase's boundary (at which
    index the threshold gets exceeded) requires knowledge of the values -- this is exactly
    the boundary between "pure index geometry" and "value arithmetic" that was asked
    about. -/
theorem sublevel_isLowerSet {k : ℕ} {p : Fin k → ℕ} (hp : Monotone p) (T : ℕ)
    {i j i' j' : Fin k} (hi : i' ≤ i) (hj : j' ≤ j) (hle : p i + p j ≤ T) :
    p i' + p j' ≤ T := by
  have h1 : p i' ≤ p i := hp hi
  have h2 : p j' ≤ p j := hp hj
  omega

/-- **Building a sum as a two-stage process, recorded formally.** The set of numbers
    reachable from a subset of INDICES `I ⊆ Fin k` is the image of the available index
    pairs under `p`: first `I ×ˢ I` (pure geometry -- which index pairs are available
    after "puncturing" the base down to `I`, exactly what
    `base_puncture_scan.py`/`base_puncture_scan2.py` counts), only then
    `.image (p · + p ·)` (substituting the values to get a concrete `n`). -/
def reachableSums {k : ℕ} (p : Fin k → ℕ) (I : Finset (Fin k)) : Finset ℕ :=
  (I ×ˢ I).image (fun ij => p ij.1 + p ij.2)

/-! ## `reachableSums` IS the sumset's representation function -- proved, not declared

The name Artur partly remembered from an earlier conversation: the **representation
function** of the sumset `A+A` in additive combinatorics,
`r(n) = #{(a,b) ∈ A×A : a+b=n}` -- a standard notion (used e.g. in Sidon-set problems and
in the Hardy-Littlewood approach to Goldbach). The theorems below prove (not merely
assert) that `reachableSums` -- built by CHOOSING A PAIR OF INDICES, only then
substituting values -- is EXACTLY the same object as the sumset of the set of VALUES
`A = I.image p`, built directly from pairs of values. This is not a theorem about
existence or about Goldbach -- it is a theorem about the IDENTITY of two constructions,
fully elementary, unconditional, zero estimation. -/

/-- **The set of sums reachable via indices = the sumset of the set of values.** The
    construction "choose a pair of indices in `I`, then substitute values via `p`" gives
    EXACTLY the same set as "choose a pair of values in the image `I.image p`, then add" --
    a pure set identity, true for ANY `p` (even a non-injective one), zero assumptions.
    This is the formal statement that "the indices of a sum are nothing other than the
    sumset's representation function": on the level of sets, the geometry of indices and
    the sumset of values are one and the same object. -/
theorem reachableSums_eq_valueSumset {k : ℕ} (p : Fin k → ℕ) (I : Finset (Fin k)) :
    reachableSums p I = (I.image p ×ˢ I.image p).image (fun ab => ab.1 + ab.2) := by
  unfold reachableSums
  apply Finset.Subset.antisymm
  · intro n hn
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    refine Finset.mem_image.mpr ⟨(p i, p j), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem p hi, Finset.mem_image_of_mem p hj⟩
  · intro n hn
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩

/-- **Cardinality (not just the set): counting by indices = counting by values.** When `p`
    is injective on `I` (true for a base of distinct primes), then for EVERY `n` the number
    of INDEX PAIRS giving `n` equals the number of VALUE PAIRS giving `n` -- that is,
    `r(n)` (the representation function) computed via indices and computed via values is
    the same numerical result, not merely the same underlying set. Proof: the map
    `(i,j) ↦ (p i, p j)` is a bijection between the index pairs in `I×ˢI` giving `n` and the
    value pairs in `(I.image p)×ˢ(I.image p)` giving `n`, because the injectivity of `p` on
    `I` makes this map injective, and the definition of the image makes it surjective. -/
theorem repCount_index_eq_value {k : ℕ} (p : Fin k → ℕ) (I : Finset (Fin k))
    (hinj : Set.InjOn p I) (n : ℕ) :
    ((I ×ˢ I).filter (fun ij => p ij.1 + p ij.2 = n)).card
      = ((I.image p ×ˢ I.image p).filter (fun ab => ab.1 + ab.2 = n)).card := by
  apply Finset.card_bij (fun ij _ => (p ij.1, p ij.2))
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_product] at hij ⊢
    exact ⟨⟨Finset.mem_image_of_mem p hij.1.1, Finset.mem_image_of_mem p hij.1.2⟩, hij.2⟩
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' heq
    simp only [Finset.mem_filter, Finset.mem_product] at hij hij'
    simp only [Prod.mk.injEq] at heq
    have hi_eq : i = i' := hinj hij.1.1 hij'.1.1 heq.1
    have hj_eq : j = j' := hinj hij.1.2 hij'.1.2 heq.2
    simp [hi_eq, hj_eq]
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hab
    obtain ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, heq⟩ := hab
    refine ⟨(i, j), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hi, hj⟩, heq⟩

/-! ## Two goals agreed with Artur on 2026-07-23 (not "all evens in the window" -- narrower)

**Goal A: the same even numbers, regardless of base size.** As the base grows (`I ⊆ I'`),
no even number reached earlier is EVER lost -- `reachableSums` only grows, never loses
elements. This is the formal statement that "an even number once built stays built
forever", no matter how much the base grows afterward.

**Goal B: knowing the new primes, we know where the combinations for the same sum come
from.** The new full set of sums (`reachableSums p I'`) decomposes EXACTLY as: the old set
(Goal A) plus the image of EXCLUSIVELY the new index pairs (`newIndexPairs I I'` -- exactly
the increment that `Δpary` counts in `PairGrowth.lean` and `index_sum_verify4.py`). There
is no need to recompute everything from scratch -- knowledge of the NEW indices suffices to
know where all the new combinations come from. None of the theorems say anything about
whether this is a COMPLETE covering of the window -- that remains a separate, still-open
goal. -/

/-- **Goal A.** As the base (set of indices) grows, the set of reachable sums only grows --
    no previously reached sum ever disappears. -/
theorem reachableSums_mono {k : ℕ} (p : Fin k → ℕ) {I I' : Finset (Fin k)} (h : I ⊆ I') :
    reachableSums p I ⊆ reachableSums p I' := by
  unfold reachableSums
  apply Finset.image_subset_image
  intro ij hij
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  exact Finset.mem_product.mpr ⟨h hi, h hj⟩

/-- **Goal A, the value-level version.** If `n` is reachable from base `I`, it remains
    reachable from EVERY larger base `I' ⊇ I` -- the same `n`, no matter how much `I'`
    grows. -/
theorem value_reachable_persists {k : ℕ} (p : Fin k → ℕ) {I I' : Finset (Fin k)}
    (h : I ⊆ I') {n : ℕ} (hn : n ∈ reachableSums p I) : n ∈ reachableSums p I' :=
  reachableSums_mono p h hn

/-- New index pairs, as the base grows from `I` to `I'` (`I ⊆ I'`) -- exactly the
    combinatorial increment that `Δpary` counts in `PairGrowth.lean` /
    `index_sum_verify4.py` (pairs with at least one new index). -/
def newIndexPairs {k : ℕ} (I I' : Finset (Fin k)) : Finset (Fin k × Fin k) :=
  (I' ×ˢ I') \ (I ×ˢ I)

/-- **Goal B.** The new set of sums = the old set of sums ∪ the image of EXCLUSIVELY the
    new index pairs. Knowing which indices are new suffices to know where all the new
    combinations for sums come from -- there is no need to recompute the old pairs
    again. -/
theorem reachableSums_step {k : ℕ} (p : Fin k → ℕ) {I I' : Finset (Fin k)} (h : I ⊆ I') :
    reachableSums p I'
      = reachableSums p I ∪ (newIndexPairs I I').image (fun ij => p ij.1 + p ij.2) := by
  have hsub : I ×ˢ I ⊆ I' ×ˢ I' := by
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    exact Finset.mem_product.mpr ⟨h hi, h hj⟩
  have hsplit : I' ×ˢ I' = (I ×ˢ I) ∪ newIndexPairs I I' := by
    unfold newIndexPairs
    ext ij
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hij
      by_cases hc : ij ∈ I ×ˢ I
      · exact Or.inl hc
      · exact Or.inr ⟨hij, hc⟩
    · rintro (hij | ⟨hij, _⟩)
      · exact hsub hij
      · exact hij
  unfold reachableSums
  rw [hsplit, Finset.image_union]

/-! ## Reinforcement (backward) vs extension (forward) -- refining Goal B (2026-07-23)

The image of the new pairs (`newIndexPairs`) need not land exclusively on values never
reached before. Splitting into two categories:

* **reinforcement (backward)** -- a new pair lands on a sum that `I` could already build:
  the old even number gets an ADDITIONAL witness from the new index, but is not itself new;
* **extension (forward)** -- a new pair lands on a sum never reachable before: a genuine
  widening of the range.

**WHICH pairs are new is fully determined by the indices alone** -- `newIndexPairs`
depends EXCLUSIVELY on `I, I'` (see the definition: `p` does not appear in it at all), so
the number and identity of the new PAIRS is known before substituting any value at all.
Only WHICH of the two categories (reinforcement/extension) a given pair falls into
requires the values -- the same index/value boundary as in `sublevel_isLowerSet`. And
exactly as noted: since indices and values are the same object
(`reachableSums_eq_valueSumset`), the following is defined DIRECTLY via `reachableSums`,
without building anything parallel. -/

/-- Values from new pairs that land on sums ALREADY reachable (reinforcement, backward). -/
def reinforcedValues {k : ℕ} (p : Fin k → ℕ) (I I' : Finset (Fin k)) : Finset ℕ :=
  ((newIndexPairs I I').image (fun ij => p ij.1 + p ij.2)) ∩ reachableSums p I

/-- Values from new pairs that were NEVER reachable before (extension, forward). -/
def newlyExtendedValues {k : ℕ} (p : Fin k → ℕ) (I I' : Finset (Fin k)) : Finset ℕ :=
  ((newIndexPairs I I').image (fun ij => p ij.1 + p ij.2)) \ reachableSums p I

/-- **Decomposition of the new pairs' image: reinforcement ∪ extension, no third
    possibility.** -/
theorem newPairsImage_eq_reinforced_union_extended {k : ℕ} (p : Fin k → ℕ)
    (I I' : Finset (Fin k)) :
    (newIndexPairs I I').image (fun ij => p ij.1 + p ij.2)
      = reinforcedValues p I I' ∪ newlyExtendedValues p I I' := by
  unfold reinforcedValues newlyExtendedValues
  ext n
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

/-- **Goal B, refined: the new set of sums grows by EXACTLY `newlyExtendedValues`.**
    Reinforcements add nothing to the set -- the same mechanism as Goal A
    (`reachableSums_mono`): a sum once reached is already counted, an additional witness
    does not enlarge it. -/
theorem reachableSums_step_extended {k : ℕ} (p : Fin k → ℕ) {I I' : Finset (Fin k)}
    (h : I ⊆ I') :
    reachableSums p I' = reachableSums p I ∪ newlyExtendedValues p I I' := by
  rw [reachableSums_step p h, newPairsImage_eq_reinforced_union_extended p I I']
  unfold reinforcedValues
  ext n
  simp only [Finset.mem_union, Finset.mem_inter]
  tauto

/-! ## How many even numbers are in the window -- computed directly from its endpoints (2026-07-23)

Trivial, as announced: the number of evens in the interval `[a,b]` (`a` even) is
`(b-a)/2 + 1` -- pure arithmetic of the interval's TWO ENDPOINTS, zero reference to what
is in the middle. Substituted into the necessity zone (`a=2·Pmin`, `b=Pmin+Pmax`), this
means: the number of evens in the window depends EXCLUSIVELY on the two EXTREME elements
of the base (`min`, `max`) -- the rest of the base (the middle elements) has no effect
whatsoever on THIS number. "A variation of what's in the base", exactly as said: it only
changes together with the base's `min`/`max`, not with its internal content. -/

/-- **The number of evens in `[a,b]`, `a` even -- pure endpoint arithmetic.** Proof:
    bijection `i ↦ a+2i` between `[0,(b-a)/2]` and the even elements of `[a,b]`. -/
theorem card_even_Icc {a b : ℕ} (ha : a % 2 = 0) (hab : a ≤ b) :
    ((Finset.Icc a b).filter (fun n => n % 2 = 0)).card = (b - a) / 2 + 1 := by
  -- replace `b` by `a+w`, so that `b-a` stops being a truncated subtraction -- omega
  -- handles this much better when there is only ONE division in play at a time
  obtain ⟨w, rfl⟩ := Nat.le.dest hab
  have hba : a + w - a = w := by omega
  rw [hba]
  -- from this point on `a+w-a` no longer appears anywhere -- only `w`, so that omega does
  -- not see two different notations for the same quantity at once
  set t := w / 2 with ht
  have hw : w = 2 * t ∨ w = 2 * t + 1 := by omega
  have hinj : Function.Injective (fun i : ℕ => a + 2 * i) := by
    intro x y hxy
    simp only at hxy
    omega
  have hset : (Finset.Icc a (a + w)).filter (fun n => n % 2 = 0)
      = (Finset.Icc 0 t).image (fun i => a + 2 * i) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have heven : (n - a) % 2 = 0 := by omega
      refine ⟨(n - a) / 2, ⟨Nat.zero_le _, ?_⟩, ?_⟩
      · omega
      · omega
    · rintro ⟨i, ⟨_, hi2⟩, rfl⟩
      omega
  rw [hset, Finset.card_image_of_injective _ hinj]
  simp [Nat.card_Icc]

/-- **Necessity zone: the number of evens depends EXCLUSIVELY on `min(S)`, `max(S)`.** -/
theorem necessityZone_even_count {S : Finset ℕ} (hS : S.Nonempty) :
    ((Finset.Icc (2 * S.min' hS) (S.min' hS + S.max' hS)).filter
      (fun n => n % 2 = 0)).card = (S.max' hS - S.min' hS) / 2 + 1 := by
  have hmm : S.min' hS ≤ S.max' hS := Finset.min'_le S (S.max' hS) (Finset.max'_mem S hS)
  have h1 : (2 * S.min' hS) % 2 = 0 := by omega
  have h2 : 2 * S.min' hS ≤ S.min' hS + S.max' hS := by omega
  have hkey := card_even_Icc h1 h2
  have heq : S.min' hS + S.max' hS - 2 * S.min' hS = S.max' hS - S.min' hS := by omega
  rwa [heq] at hkey

/-! ## Surplus: how many new pairs vs how many new evens (2026-07-24)

The first of two estimates agreed with Artur: how many index PAIRS are added at each
cascade step vs how many NEW even numbers that step needs to cover. This pair count is
pure set combinatorics -- zero primes, zero analysis -- `newIndexPairs I I'` is
`(I'×ˢI')\(I×ˢI)`, and since `I⊆I'` forces `I×ˢI ⊆ I'×ˢI'`, `Finset.card_sdiff` +
`Finset.card_product` give this directly. The second estimate (no goal is ever skipped,
not merely that there are many pairs) remains a separate, harder task -- this theorem
speaks only about the NUMBER, not the DISTRIBUTION (exactly the difference that the
numerical data from n=24 vs n=44 showed: the number of pairs grows, but their structure
does not repeat). -/

/-- **The number of new index pairs = the difference of the squares of the base sizes.**
    Pure set arithmetic: `newIndexPairs` is the complement of the old square `I×ˢI` in the
    new `I'×ˢI'`, so its cardinality is `|I'|·|I'| - |I|·|I|` -- `Finset.card_sdiff`
    (because `I×ˢI ⊆ I'×ˢI'` from `I⊆I'`) composed with `Finset.card_product` (the
    cardinality of the Cartesian product). -/
theorem card_newIndexPairs {k : ℕ} {I I' : Finset (Fin k)} (h : I ⊆ I') :
    (newIndexPairs I I').card = I'.card * I'.card - I.card * I.card := by
  unfold newIndexPairs
  have hsub : I ×ˢ I ⊆ I' ×ˢ I' := by
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    exact Finset.mem_product.mpr ⟨h hi, h hj⟩
  rw [Finset.card_sdiff hsub, Finset.card_product, Finset.card_product]

end StructuralWindow.Goldbach
