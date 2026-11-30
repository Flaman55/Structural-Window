module

public import StructuralWindow.Core
public import StructuralWindow.BHP.WidthLaw

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.BHP.GeneralLaw — testing the slot: does BHP actually close it?

`StructuralWindow.Legendre.Bridge.generalLaw_of_shortInterval` is the project's one slot for
plugging an analytic short-interval result into `Core.GeneralLaw`: supply "a prime in every
coupled window `(A, A+W]` for `legendreLaw A ≤ W ≤ A`" and the whole law follows. Baker–Harman–
Pintz/Li, as cited in `BHP.WidthLaw`, does **not** supply that directly — it supplies a prime at
one specific width, `bhpLaw A`, not at every width down to `legendreLaw A`. This file checks how far the citation actually reaches once pushed through the slot — the same kind of
test that, for the Goldbach reduction's own open estimates, shows a genuine gap rather than a
full closure.

**What works.** `Core.windowHasVoid_mono`: a void at width `W₁` persists at any wider `W₂ ≤ A` —
growing the window can only help, within the coupled range (see that theorem's docstring for why).
So BHP's certificate at the single width `bhpLaw A` *does* propagate upward to every
`W ∈ [bhpLaw A, A]` — a genuine, if partial, instance of the slot mechanism working exactly as
designed, not just asserted in prose.

**What does not work.** `bhpLaw A = ⌈A^0.52⌉` is asymptotically *larger* than
`legendreLaw A = 2⌊√A⌋+1` (exponent `0.52 > 0.5`), so monotonicity alone cannot reach down into
`[legendreLaw A, bhpLaw A)`. The citation, pushed as far as it structurally can go, closes
`GeneralLaw` restricted to `W ≥ bhpLaw A` — not the full statement. No amount of Lean engineering
closes the remaining gap; only a stronger cited or proved exponent would. This mirrors exactly
what `BHP.lean`'s own docstring already says in prose ("what remains genuinely open... is the
exponent range `[0.5, 0.52)`") — this file is that same claim, now checked as an actual theorem
instead of asserted.
-/

open StructuralWindow

namespace StructuralWindow.BHP

/-- **The slot, tested.** BHP's citation, pushed through `windowHasVoid_mono`, closes `GeneralLaw`
    on the sub-range `W ∈ [bhpLaw A, A]` — genuinely, not just asserted. It does **not** reach
    `[legendreLaw A, bhpLaw A)`; that gap stays exactly as open as `BHP.lean` already documents. -/
theorem generalLaw_partial_of_bhp_eventually (h : BHP_GapCertificate_eventually) :
    ∃ A₀ : ℕ, ∀ A W : ℕ, A₀ ≤ A → bhpLaw A ≤ W → W ≤ A → windowHasVoid A W := by
  obtain ⟨A₀, hA₀⟩ := h
  refine ⟨A₀, fun A W hA hWlo hWhi => ?_⟩
  exact windowHasVoid_mono hWlo hWhi (hA₀ A hA)

end StructuralWindow.BHP
