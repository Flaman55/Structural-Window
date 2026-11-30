module

public import StructuralWindow.BHP.WidthLaw

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.BHP.Anchor — a concrete BHP window family

`StructuralWindow.BHP.WidthLaw` states the width law `bhpLaw A = ⌈A^0.52⌉` and cites the
Baker–Harman–Pintz/Li theorem as an *abstract* eventual fact: some unpublished `A₀` beyond which
*every* window `(A, A + bhpLaw A]` has a void. That statement, by itself, leaves BHP without an
anchor family of its own — Bertrand's window is `(A, 2A]` at *every* `A`, Legendre's is the
specific algebraic family `(n², (n+1)²]`, but nothing so far picks out *which* windows BHP
actually needs to certify.

This file supplies that family, in the same spirit as `StructuralWindow.Cascade` (which does the
analogous job for the Bertrand chain): a single, self-referential, forward-running sequence of
anchors, `anchor 0 = 2`, `anchor (k+1) = anchor k + bhpLaw (anchor k)`, advancing by exactly the
step the BHP width law grants at each point. The sequence itself, and its strict growth, are
**unconditional** — pure arithmetic plus `bhpLaw_pos`, no citation needed to *define* it or to
know it marches off to infinity. Only the claim that each resulting window actually *contains a
prime* still depends on the cited certificate (`exists_step_prime_of_bhp_eventually` below), read
off along this one sequence instead of asserted over all of `ℕ` at once.
-/

open StructuralWindow

namespace StructuralWindow.BHP

/-- **Next BHP anchor.** Advance by the BHP width law itself: `nextAnchor A = A + bhpLaw A`.
    Purely arithmetic — defining it needs no certificate, only `bhpLaw` (already unconditional
    as a function). -/
noncomputable def nextAnchor (A : ℕ) : ℕ := A + bhpLaw A

/-- **The BHP anchor sequence.** `anchor 0 = 2`, `anchor (k+1) = nextAnchor (anchor k)` — seeded
    at the same base point as `StructuralWindow.Cascade.anchor`, but advancing by the BHP width
    law instead of Bertrand's doubling step. This is *our* construction, chosen rather than
    cited, exactly as Legendre's `(n², (n+1)²]` is a choice, not a theorem. -/
noncomputable def anchor : ℕ → ℕ
  | 0 => 2
  | (k + 1) => nextAnchor (anchor k)

/-- `nextAnchor A` strictly exceeds `A`, given `A ≥ 1`. Unconditional: follows from
    `bhpLaw_pos` alone — a claim about the arithmetic of `bhpLaw`, not about primes. -/
theorem nextAnchor_gt {A : ℕ} (hA : 1 ≤ A) : A < nextAnchor A := by
  have hpos := bhpLaw_pos hA
  unfold nextAnchor
  omega

/-- All BHP anchors are `≥ 2`. -/
theorem anchor_ge_two (k : ℕ) : 2 ≤ anchor k := by
  induction k with
  | zero => simp [anchor]
  | succ n ih =>
    have h1 : 1 ≤ anchor n := by omega
    have hgt := nextAnchor_gt (A := anchor n) h1
    have heq : anchor (n + 1) = nextAnchor (anchor n) := rfl
    omega

/-- BHP anchors are strictly increasing step by step. -/
theorem anchor_lt_succ (k : ℕ) : anchor k < anchor (k + 1) := by
  have h1 : 1 ≤ anchor k := by have := anchor_ge_two k; omega
  have hgt := nextAnchor_gt (A := anchor k) h1
  have heq : anchor (k + 1) = nextAnchor (anchor k) := rfl
  omega

/-- A slow but free lower bound: `anchor k ≥ k + 2`. Strict growth alone gives unboundedness,
    exactly as `StructuralWindow.Cascade.anchor_ge_add_two` does for the Bertrand chain. -/
theorem anchor_ge_add_two (k : ℕ) : k + 2 ≤ anchor k := by
  induction k with
  | zero => simp [anchor]
  | succ n ih => have := anchor_lt_succ n; omega

/-- **The concrete BHP window at step `k`.** Our own construction — analogous to Bertrand's
    `(A, 2A]` and Legendre's `(n², (n+1)²]` — a specific, computable anchor family whose window
    width is by definition exactly `bhpLaw (anchor k)`, hence within the same family the general
    width law covers (`bhpLaw_le_self`: no wider than Bertrand's window at that anchor). -/
noncomputable def window (k : ℕ) : Set ℕ :=
  Set.Ioc (anchor k) (anchor k + bhpLaw (anchor k))

/-- **The BHP certificate, restricted to our own concrete family.** Given the cited literature
    theorem (`BHP_GapCertificate_eventually`), every window in *our* sequence, from some step
    `k₀` onward, contains a prime. This adds no new mathematical content beyond the citation — it
    is that same fact read off along one explicit, self-referential sequence instead of asserted
    over all of `ℕ`, using the sequence's unboundedness (`anchor_ge_add_two`) to turn the
    certificate's threshold `A₀` into a step index `k₀`. -/
theorem exists_step_prime_of_bhp_eventually (h : BHP_GapCertificate_eventually) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      ∃ p, anchor k < p ∧ p ≤ anchor k + bhpLaw (anchor k) ∧ p.Prime := by
  obtain ⟨A₀, hA₀⟩ := h
  refine ⟨A₀, fun k hk => ?_⟩
  have hge : A₀ ≤ anchor k := by have := anchor_ge_add_two k; omega
  have h1 : 1 ≤ anchor k := by have := anchor_ge_two k; omega
  exact exists_prime_of_windowHasVoid h1 (hA₀ (anchor k) hge)

end StructuralWindow.BHP
