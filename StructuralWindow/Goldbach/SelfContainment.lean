module

public import StructuralWindow.Goldbach.Constructive

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Goldbach — SelfContainment (necessity, not existence)

The additive counterpart of the multiplicative self-containment of the base
(`StructuralWindow.Core`'s `prime_of_isVoid`-style fact: `𝒫 = {2,…,Pmax}` builds EVERY
composite number `≤ 2·Pmax` exclusively from itself, because any factor `q > Pmax` forces
`n = q·m ≥ 2q > 2·Pmax`, `m ≥ 2` since `n` is composite) — this is a statement about
EXISTENCE (unique factorization always exists), so it proves full coverage for free.

Addition has no counterpart to unique factorization: the existence of a decomposition
`p+q=n` is NOT guaranteed unconditionally (this is the very heart of the Goldbach
conjecture — see `Structural.lean`'s `windowCovered`, an existence statement on
`[4, 2·Pmax]`, checked by `decide +kernel`, not proved directly). What DOES have an exact
counterpart is the NECESSITY side, via the same mechanism as in multiplication (the
smallest possible "complement" forces the range): if a decomposition `p+q=n` exists and
`n` is sufficiently small relative to `B`, then this SPECIFIC decomposition must fit within
the base `≤ B` on both sides — because `p, q ≥ 2` (the smallest prime), so
`n = p+q ≥ p+2`, hence `p ≤ n-2 ≤ B` when `n ≤ B+2` (symmetrically for `q`).

This COMPLEMENTS, rather than replaces, `windowCovered`: the coverage empirically reaches
much further than `B+2` (87-99% coverage in the zone `(B+2, 2·Pmax]`, measured for several
`Pmax` separately), but only `B+2` is proved unconditionally, without any `decide +kernel`.
The same file exists in parallel in the standalone project
`Hipoteza Goldbacha/lean/StructuralGoldbach/`; here it has been ported onto the shared
`StructuralWindow.Core`/`Cascade` engine.
-/

open StructuralWindow

namespace StructuralWindow.Goldbach

/-- **Both sides of the decomposition are within the base `≤ B`.** The additive
    counterpart of "all factors are `≤ B`" from multiplicative self-containment. Unlike
    `buildableFromBase` (`StructuralWindow.Core`, which only bounds the smaller term `p`),
    here we bound BOTH terms — this is the proper counterpart of full factorization within
    the base. -/
def additiveSelfContained (B n : ℕ) : Prop :=
  ∃ p q : ℕ, p ≤ B ∧ q ≤ B ∧ p.Prime ∧ q.Prime ∧ p + q = n

/-- **Main theorem: necessity, not existence.** If a Goldbach decomposition of `n` exists
    and `n ≤ B + 2`, then it is forced into the base `≤ B` on both sides. The proof mirrors
    the multiplicative one (`n = q·m`, `m ≥ 2` ⟹ `n ≥ 2q`), just for addition: `p, q ≥ 2`
    (Mathlib: `Nat.Prime.two_le`) and `p+q=n≤B+2` give `p≤B` and `q≤B` directly from
    arithmetic. Unconditional, zero `decide +kernel`. -/
theorem additiveSelfContained_of_hasGoldbachRep {B n : ℕ} (hn : n ≤ B + 2)
    (h : hasGoldbachRep n) : additiveSelfContained B n := by
  obtain ⟨p, q, hp, hq, hpq⟩ := h
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  exact ⟨p, q, by omega, by omega, hp, hq, hpq⟩

/-- A witness of `additiveSelfContained` is in particular a witness of `buildableFromBase`
    (we drop the constraint on `q`) — this links this file to the cascade's constructibility
    already described in `Constructive.lean`. -/
theorem buildableFromBase_of_additiveSelfContained {B n : ℕ} (h : additiveSelfContained B n) :
    buildableFromBase B n := by
  obtain ⟨p, q, hp, _, hpp, hqp, hpq⟩ := h
  exact ⟨p, q, hp, hpp, hqp, hpq⟩

/-! ## Sharpness of the bound `B + 2`

The example below shows that `B + 2` cannot be extended unconditionally: for `B = 3`
(base `{2, 3}`, the maximum achievable sum with both sides `≤ 3` is `3+3=6`), the number
`n = 8` has a Goldbach representation (`3 + 5`), but NONE of its representations fits
within the base `≤ 3` on both sides — and `8 > B + 2 = 5`, exactly where the guarantee
ends. Both parts below close without `decide +kernel` (pure arithmetic/`norm_num`). -/

example : hasGoldbachRep 8 := ⟨3, 5, by norm_num, by norm_num, by norm_num⟩

example : ¬ additiveSelfContained 3 8 := by
  rintro ⟨p, q, hp, hq, _, _, hpq⟩
  omega

end StructuralWindow.Goldbach
