import Mathlib

/-!
# Letting go is a trap only below the threshold

Let go (Vanature) rests at C = 0, with the outside word settled at E and
A = 1 - E, where δ E (1 - E) = β λ. The resting point that can hold is the
upper one, E ≥ 1/2.

Whether the self can come back from there is decided by one number, the
C-direction stability number α (1 - E) - γ E. Negative: the self stays let go.
Positive: it comes back. This file shows that number is negative exactly when
the force is below the paper's threshold λc = (δ/β) α γ / (α + γ)^2 (for α > γ).
-/

namespace LetGo

/-- The paper's three equations, as in `Asis.lean`. -/
def exoC (α γ C E A : ℝ) : ℝ := α * A * C * (1 - C) - γ * E * C
def exoE (β δ lam E A : ℝ) : ℝ := -β * lam * E + δ * (1 - A) * (1 - E) * E
def exoA (η C E A : ℝ) : ℝ := η * (1 - max (E - C) 0 - A)

/-- (C, E, A) = (0, E, 1 - E) with δ E (1 - E) = β λ is a resting point: let go. -/
theorem letgo_is_rest (α β γ δ η lam E : ℝ) (hE : 0 ≤ E)
    (hrest : δ * E * (1 - E) = β * lam) :
    exoC α γ 0 E (1 - E) = 0 ∧ exoE β δ lam E (1 - E) = 0 ∧ exoA η 0 E (1 - E) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold exoC
    ring
  · unfold exoE
    linear_combination E * hrest
  · have hm : max (E - 0) 0 = E := by
      rw [sub_zero]
      exact max_eq_left hE
    unfold exoA
    rw [hm]
    ring

/-- At the let-go resting point (E ≥ 1/2), the self cannot come back
(its stability number α (1 - E) - γ E is negative) exactly when
β λ (α + γ)^2 < δ α γ, that is, exactly when λ is below λc. -/
theorem letgo_trap_iff (α β γ δ lam E : ℝ) (_hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α)
    (hδ : 0 < δ) (hE : 1 / 2 ≤ E) (hrest : δ * E * (1 - E) = β * lam) :
    α * (1 - E) - γ * E < 0 ↔ β * lam * (α + γ) ^ 2 < δ * α * γ := by
  have key : δ * α * γ - β * lam * (α + γ) ^ 2
      = δ * ((α + γ) * E - α) * ((α + γ) * E - γ) := by
    linear_combination (α + γ) ^ 2 * hrest
  have half : (α + γ) * (1 / 2) ≤ (α + γ) * E :=
    mul_le_mul_of_nonneg_left hE (by linarith)
  have hpos : 0 < (α + γ) * E - γ := by linarith
  constructor
  · intro h
    have hm : 0 < (α + γ) * E - α := by linarith
    have hprod : 0 < δ * ((α + γ) * E - α) * ((α + γ) * E - γ) :=
      mul_pos (mul_pos hδ hm) hpos
    linarith
  · intro h
    by_contra hc
    have hm : (α + γ) * E - α ≤ 0 := by linarith
    have hprod : δ * ((α + γ) * E - α) * ((α + γ) * E - γ) ≤ 0 := by
      have h2 : 0 ≤ δ * ((α + γ) * E - γ) := mul_nonneg hδ.le hpos.le
      nlinarith
    linarith

end LetGo
