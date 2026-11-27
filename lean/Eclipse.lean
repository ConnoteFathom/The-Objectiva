import Mathlib

/-!
# A lasting Eclipse needs a weak force

Eclipse is "a linguistic wound left when perception defines itself by what it is
not". In the equations that is a self still held (C ≥ 0) while the outside "not"
sits above it (E ≥ C). This file shows such a state can only come to rest when
the force is at most the paper's threshold: β λ (α + γ)^2 ≤ δ α γ, that is
λ ≤ λc. Above λc no Eclipse can last.
-/

namespace Eclipse

/-- The paper's three equations, as in `Asis.lean`. -/
def exoC (α γ C E A : ℝ) : ℝ := α * A * C * (1 - C) - γ * E * C
def exoE (β δ lam E A : ℝ) : ℝ := -β * lam * E + δ * (1 - A) * (1 - E) * E
def exoA (η C E A : ℝ) : ℝ := η * (1 - max (E - C) 0 - A)

/-- At an Eclipse at rest (C > 0, E > 0, E ≥ C) the three equations reduce to
A = 1 - (E - C), α A (1 - C) = γ E and δ (E - C) (1 - E) = β λ. -/
theorem eclipse_rest_equations (α β γ δ η lam C E A : ℝ) (hη : 0 < η)
    (hC : 0 < C) (hE : 0 < E) (hCE : C ≤ E)
    (h1 : exoC α γ C E A = 0) (h2 : exoE β δ lam E A = 0) (h3 : exoA η C E A = 0) :
    A = 1 - (E - C) ∧ α * A * (1 - C) = γ * E ∧ δ * (E - C) * (1 - E) = β * lam := by
  have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
  have hA : A = 1 - (E - C) := by
    unfold exoA at h3
    rw [hm] at h3
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · linarith
  refine ⟨hA, ?_, ?_⟩
  · have e1 : exoC α γ C E A = C * (α * A * (1 - C) - γ * E) := by
      unfold exoC
      ring
    rw [e1] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · linarith
  · have e2 : exoE β δ lam E A = E * (δ * (1 - A) * (1 - E) - β * lam) := by
      unfold exoE
      ring
    rw [e2] at h2
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · rw [hA] at h
      linarith

/-- A self still held (C ≥ 0) with the outside "not" above it (E ≥ C) can rest
only when β λ (α + γ)^2 ≤ δ α γ: an Eclipse lasts only at or below λc. -/
theorem eclipse_needs_weak_force (α β γ δ lam C E : ℝ) (hα : 0 < α) (hγ : 0 < γ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (_hCE : C ≤ E) (hE1 : E ≤ 1)
    (hrestC : α * (1 - (E - C)) * (1 - C) = γ * E)
    (hrestE : δ * (E - C) * (1 - E) = β * lam) :
    β * lam * (α + γ) ^ 2 ≤ δ * α * γ := by
  -- the self still holding forces (α + γ)(E - C) ≤ α
  have ha : 0 ≤ α * (1 - (E - C)) := mul_nonneg hα.le (by linarith)
  have hp : 0 ≤ α * (1 - (E - C)) * C := mul_nonneg ha hC
  have hq : 0 ≤ γ * C := mul_nonneg hγ.le hC
  have hsu : 0 ≤ α - (α + γ) * (E - C) := by linarith
  -- an exact identity, using the two resting equations
  have key : (γ + α * (1 - (E - C))) * (δ * α * γ - β * lam * (α + γ) ^ 2)
      = δ * (α - (α + γ) * (E - C))
          * (α * (α + γ) * (E - C) ^ 2 - α * γ * (E - C) + γ * (α + γ)) := by
    linear_combination (-δ * (α + γ) ^ 2 * (E - C)) * hrestC
      + ((γ + α * (1 - (E - C))) * (α + γ) ^ 2) * hrestE
  have hD : 0 < γ + α * (1 - (E - C)) := by linarith
  have hQ : 0 < α * (α + γ) * (E - C) ^ 2 - α * γ * (E - C) + γ * (α + γ) := by
    have q1 : 0 ≤ α * (α + γ) * (E - C) ^ 2 :=
      mul_nonneg (mul_nonneg hα.le (by linarith)) (sq_nonneg _)
    have q2 : 0 ≤ α * γ * (1 - (E - C)) := mul_nonneg (mul_nonneg hα.le hγ.le) (by linarith)
    have q3 : 0 < γ * γ := mul_pos hγ hγ
    linarith
  have hR : 0 ≤ δ * (α - (α + γ) * (E - C))
      * (α * (α + γ) * (E - C) ^ 2 - α * γ * (E - C) + γ * (α + γ)) :=
    mul_nonneg (mul_nonneg hδ.le hsu) hQ.le
  by_contra hc
  have hneg : (γ + α * (1 - (E - C))) * (δ * α * γ - β * lam * (α + γ) ^ 2) < 0 :=
    mul_neg_of_pos_of_neg hD (by linarith)
  linarith

end Eclipse
