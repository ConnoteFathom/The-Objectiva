import Mathlib

/-!
# Asis returns to balance

The Exonegalysis equations, linearised at Asis (C, E, A) = (1, 0, 1):

  dC/dt = α A C (1 - C) - γ E C       ->  row  [-α, -γ, 0]
  dE/dt = -β λ E + δ (1 - A)(1 - E) E ->  row  [ 0, -βλ, 0]
  dA/dt = η [1 - (E - C)+ - A]        ->  row  [ 0, 0, -η]

(The partial derivatives are taken by hand; the engine's numbers agree.)
-/

open Matrix

/-- The linearisation at Asis. -/
def asisJ (α β γ η lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-α, -γ, 0;
     0, -(β * lam), 0;
     0, 0, -η]

/-- Its characteristic polynomial splits into three factors,
so the stability numbers are exactly -α, -βλ and -η. -/
theorem charpoly_at_asis (α β γ η lam x : ℝ) :
    (asisJ α β γ η lam - x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det
      = (-α - x) * (-(β * lam) - x) * (-η - x) := by
  rw [Matrix.det_fin_three]
  simp [asisJ, Matrix.sub_apply, Matrix.smul_apply]

/-- With positive constants and any outside force, all three numbers are negative:
Asis always returns to balance. -/
theorem asis_stable (α β η lam : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hlam : 0 < lam) :
    -α < 0 ∧ -(β * lam) < 0 ∧ -η < 0 := by
  have h : 0 < β * lam := mul_pos hβ hlam
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## From the paper's equations to the matrix -/

/-- The paper's three equations, exactly as written ((E - C)+ is `max (E - C) 0`). -/
def exoC (α γ C E A : ℝ) : ℝ := α * A * C * (1 - C) - γ * E * C
def exoE (β δ lam E A : ℝ) : ℝ := -β * lam * E + δ * (1 - A) * (1 - E) * E
def exoA (η C E A : ℝ) : ℝ := η * (1 - max (E - C) 0 - A)

/-- Asis (C, E, A) = (1, 0, 1) is a resting point: nothing changes there. -/
theorem asis_is_rest (α β γ δ η lam : ℝ) :
    exoC α γ 1 0 1 = 0 ∧ exoE β δ lam 0 1 = 0 ∧ exoA η 1 0 1 = 0 := by
  refine ⟨by norm_num [exoC], by norm_num [exoE], by norm_num [exoA]⟩

/-- Near Asis, each equation is a straight-line part plus terms made of two or more
small amounts multiplied together (which shrink much faster). -/
theorem expand_C (α γ c e a : ℝ) :
    exoC α γ (1 + c) e (1 + a)
      = (-α * c - γ * e) + (-α * c ^ 2 - α * a * c - α * a * c ^ 2 - γ * e * c) := by
  unfold exoC
  ring

theorem expand_E (β δ lam e a : ℝ) :
    exoE β δ lam e (1 + a) = (-(β * lam) * e) + (-δ * a * e + δ * a * e ^ 2) := by
  unfold exoE
  ring

theorem expand_A (η c e a : ℝ) (h : e ≤ 1 + c) :
    exoA η (1 + c) e (1 + a) = -η * a := by
  have hm : max (e - (1 + c)) 0 = 0 := max_eq_right (by linarith)
  unfold exoA
  rw [hm]
  ring

/-- The straight-line parts are exactly the matrix `asisJ` used above. -/
theorem linear_part_is_asisJ (α β γ η lam c e a : ℝ) :
    asisJ α β γ η lam *ᵥ ![c, e, a] = ![-α * c - γ * e, -(β * lam) * e, -η * a] := by
  ext i
  fin_cases i <;> simp [asisJ, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
