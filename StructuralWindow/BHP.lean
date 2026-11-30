module

public import StructuralWindow.BHP.WidthLaw
public import StructuralWindow.BHP.Anchor
public import StructuralWindow.BHP.GeneralLaw

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.BHP — the Baker–Harman–Pintz-type instance

Fourth instance of the multiplicative readout, alongside `StructuralWindow.Bertrand` and
`StructuralWindow.Legendre`: the width law `bhpLaw A = ⌈A^0.52⌉`, sitting strictly between Legendre's
`2⌊√A⌋+1` (exponent `0.5`) and Bertrand's `A` (exponent `1`) on the exponent scale.

Unlike Bertrand and Legendre, this instance's certificate is not proved anywhere in this
development — it is Baker–Harman–Pintz's theorem (2001, exponent `0.525`) as sharpened by Runbo
Li (2024, exponent `0.52`), a deep analytic result (zero-density estimates for `ζ(s)`) with no
elementary or structural proof. It is named and cited (`BHP_GapCertificate_eventually`), exactly
as `StructuralWindow.Goldbach.SmallWitness` names its own open estimate — nothing here is asserted as
proved beyond what `WidthLaw.lean` actually closes: `bhpLaw_le_self` (unconditional, elementary)
and `exists_prime_of_bhp_eventually` (conditional on the cited certificate).

The citation, by itself, only asserts an *abstract* eventual fact — some unpublished threshold
beyond which every window of the stated width has a void, at every anchor `A` simultaneously. It
does not, by itself, pick out an anchor family the way Bertrand's `(A, 2A]` (every `A`) or
Legendre's `(n², (n+1)²]` (the squares) do. `Anchor.lean` supplies one: our own forward-running
sequence `anchor 0 = 2`, `anchor (k+1) = anchor k + bhpLaw (anchor k)`, whose existence and
strict growth are unconditional (`nextAnchor_gt`, `anchor_lt_succ`, `anchor_ge_add_two` — pure
arithmetic from `bhpLaw_pos`, no citation involved), and along which the cited certificate is
read off step by step (`exists_step_prime_of_bhp_eventually`) rather than asserted over all of
`ℕ` at once. Neither the literature theorem itself, nor an explicit numerical threshold for it,
is claimed here — a search of the Baker–Harman–Pintz (2001) and Li (2024) literature turned up no
published effective bound; the result is "effective in principle, not explicit in practice."
`Anchor.lean`'s contribution is only the *shape* of the family the citation would apply to, built
the same way every other method's window is built in this project: as our own choice.

## Where this leaves the open frontier

`StructuralWindow.Core.GeneralLaw` covers width exponents `[0.5, 1]` at every anchor; only the
exponent-`1` end (Bertrand) is closed unconditionally within this project, and the exponent-`0.5`
end (Legendre) is the open conjecture. Citing Baker–Harman–Pintz/Li closes the sub-range
`[0.52, 1]` too — not by elementary structural means, but by a cited literature result. What
remains genuinely open, with no proof of any kind, elementary or analytic, currently known, is
the exponent range `[0.5, 0.52)` — the gap between Legendre's conjecture and the best currently
known short-interval prime existence result. Adding this instance does not close that gap; it
sharpens exactly where it lies.

`GeneralLaw.lean` checks that claim as an actual theorem instead of leaving it as prose: pushing
the BHP citation through `Core.windowHasVoid_mono` genuinely closes `GeneralLaw` on `W ∈ [bhpLaw
A, A]`, and genuinely cannot reach `[legendreLaw A, bhpLaw A)` — the slot mechanism
(`Legendre.Bridge.generalLaw_of_shortInterval`'s cousin for partial ranges) accepts the citation
cleanly, but the citation itself doesn't reach the conjectural end, the same shape of outcome as
the Goldbach reduction's own open estimates.
-/
