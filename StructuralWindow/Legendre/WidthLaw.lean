module

public import StructuralWindow.Core
public import Mathlib

@[expose] public section

set_option backward.proofsInPublic true
set_option backward.privateInPublic true

/-!
# StructuralWindow.Legendre.WidthLaw — the two width laws at the ends of the family

`StructuralWindow.WidthLaw`/`GapCertificate` are the shared class-level notions (family of
windows by width law; the law forcing a new prime at every anchor). This file supplies the two
method-specific laws that sit at the ends. Bertrand's `W A = A` (the window `(A, 2A]`) is
**closed to infinity** here, using Mathlib's Bertrand. Legendre's `W A = 2⌊√A⌋ + 1` (`= 2n+1` at
`A = n²`) is the open end. The provable range of laws is the analytic frontier: width exponent
`1` (Chebyshev) down to `0.525` (Baker–Harman–Pintz). Legendre's `1/2` is the single gap below it.
-/

open StructuralWindow

namespace StructuralWindow.Legendre

/-- Bertrand's width law: `W A = A`, the window `(A, 2A]`. -/
def bertrandLaw : ℕ → ℕ := fun A => A

/-- Legendre's width law: `W A = 2⌊√A⌋ + 1`; at a square anchor it is the classical `2n+1`. -/
def legendreLaw : ℕ → ℕ := fun A => 2 * Nat.sqrt A + 1

theorem legendreLaw_sq (n : ℕ) : legendreLaw (n ^ 2) = 2 * n + 1 := by
  simp [legendreLaw, Nat.sqrt_eq']

/-- **The width-to-root ratio at a square anchor is always strictly above `2`.** At anchor `n²`,
    `legendreLaw(n²)/n = (2n+1)/n = 2 + 1/n`, which is `> 2` for every `n ≥ 1` since `1/n > 0`.
    Companion to `legendreLaw_sq_ratio_strictAnti` below: together the two show the ratio decreases
    monotonically toward `2` from above, never reaching it. -/
theorem legendreLaw_sq_ratio_gt_two {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) < (legendreLaw (n ^ 2) : ℝ) / n := by
  rw [legendreLaw_sq, lt_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast
  nlinarith

/-- **The width-to-root ratio at a square anchor is strictly decreasing in the anchor's root.**
    `(2n+1)/n` is strictly larger for a smaller `m < n`: the family's window is proportionally
    widest at the smallest anchors and narrows, in ratio to `√A`, as the anchor grows — exactly the
    "self-containment" shape observed against Bertrand's own (constant-ratio) window, where
    Legendre's `Θ(√A)` width vanishes in *absolute* proportion to `A` even though it never
    stabilizes in proportion to `√A` itself; it only approaches its own floor of `2`. -/
theorem legendreLaw_sq_ratio_strictAnti {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (legendreLaw (n ^ 2) : ℝ) / n < (legendreLaw (m ^ 2) : ℝ) / m := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  rw [legendreLaw_sq, legendreLaw_sq, div_lt_div_iff₀ hnR hmR]
  have hmnR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  push_cast
  nlinarith

/-- The Bertrand end of the family is closed to infinity (via Mathlib's Bertrand): every window
    `(A, 2A]` contains a void, hence a new prime. -/
theorem gapCertificate_bertrandLaw : GapCertificate bertrandLaw := by
  intro A hA
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul A (by omega)
  refine ⟨p, ?_, ?_⟩
  · rw [coupledWindow, Finset.mem_Ioc]
    refine ⟨hlt, ?_⟩
    simpa [bertrandLaw, two_mul] using hle
  · intro q hq hqp
    rw [activeBase, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨_, hqprime, hq2⟩ := hq
    have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hqprime hp).mp hqp
    subst hqeq
    simp only [bertrandLaw, pow_two] at hq2
    nlinarith [hp.two_le, hlt, hq2]

/-- Consequently Bertrand's postulate itself, in the family's form. -/
theorem exists_prime_bertrandLaw {A : ℕ} (hA : 1 ≤ A) : ∃ p, A < p ∧ p ≤ 2 * A ∧ p.Prime := by
  have := exists_prime_of_gapCertificate gapCertificate_bertrandLaw hA
  simpa [bertrandLaw, two_mul] using this

end StructuralWindow.Legendre
