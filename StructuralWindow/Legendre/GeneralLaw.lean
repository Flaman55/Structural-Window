module

public import StructuralWindow.Core
public import StructuralWindow.Legendre.Legendre

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Legendre.GeneralLaw — Bertrand and Legendre as corollaries

`StructuralWindow.GeneralLaw` is the class-level target: at every anchor `A`, every window
`(A, A+W]` whose width lies between the Legendre width `2⌊√A⌋+1` and the Bertrand width `A`
contains a new prime. This file supplies the method-specific *extraction*: Bertrand and Legendre
fall out of that one law as corollaries, proved unconditionally.
-/

open StructuralWindow

namespace StructuralWindow.Legendre

/-- Legendre falls out of the general law (anchor `A = n²`, width `W = 2n+1`, the lower end). -/
theorem legendreConjecture_of_generalLaw (h : GeneralLaw) : LegendreConjecture := by
  intro n hn
  rcases n with _ | _ | _ | k
  · omega
  · exact (by decide +kernel : LegendreVoid 1)
  · exact (by decide +kernel : LegendreVoid 2)
  · show windowHasVoid ((k + 3) ^ 2) (2 * (k + 3) + 1)
    apply h
    · nlinarith
    · simp [Nat.sqrt_eq']
    · nlinarith

/-- Bertrand falls out of the general law too (width `W = A`, the upper end). -/
theorem bertrand_of_generalLaw (h : GeneralLaw) {A : ℕ} (hA : 6 ≤ A) :
    ∃ p, A < p ∧ p ≤ 2 * A ∧ p.Prime := by
  have hlo : 2 * Nat.sqrt A + 1 ≤ A := by
    have hs : Nat.sqrt A ^ 2 ≤ A := Nat.sqrt_le' A
    rcases le_or_gt (Nat.sqrt A) 2 with h2 | h2
    · omega
    · nlinarith [hs, h2]
  obtain ⟨p, h1, h2p, h3⟩ :=
    exists_prime_of_windowHasVoid (by omega : 1 ≤ A) (h A A (by omega) hlo (le_refl A))
  exact ⟨p, h1, by omega, h3⟩

end StructuralWindow.Legendre
