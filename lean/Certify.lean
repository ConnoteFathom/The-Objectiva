import Mathlib

/-!
# Algorithm 1, one step at a time

Algorithm 1 (certify.py) follows two enclosures, one below and one above the exact path,
in the coordinates y = (ℓ, E, A) with ℓ = ln C. Each step is an Euler step plus a
remainder Δ, in the order C up, E down, A up:

  lower: ℓ + h f_ℓ − Δ_ℓ,  min(1, E + h f_E + Δ_E),  max(0, A + h f_A − Δ_A)
  upper: min(0, ℓ + h f_ℓ + Δ_ℓ),  max(0, E + h f_E − Δ_E),  min(1, A + h f_A + Δ_A)

with Δ_i = h²/2 Σ_j L_ij (|f_j| + h G_j) + ρ, the bounds F = (α + γ, βλ + δ/4, η) on the
rates, the Lipschitz matrix L = ((α, γ, α), (0, βλ + δ, δ/4), (η, η, η)) and G = L F.

This file proves the heart of Theorem 4 (a): over one step of length h, an exact path
in the cube stays within Δ of the Euler step from its start (`one_step`), so the lower
step is below it and the upper step above it (`step_lo_le`, `step_hi_ge`). How:
* in ℓ the self moves at rate f_ℓ = αA(1 − C) − γE (`log_rate`);
* in the cube each rate is at most F_j in size (`rate_bounds`);
* the rates are Lipschitz with the matrix L (`lip_l`, `lip_E`, `lip_A`), using
  |e^x − e^y| ≤ |x − y| for x, y ≤ 0 (`exp_lip`);
* a rate at most B moves a number by at most B t (`lin_bound`), and a rate that drifts
  by at most K t moves it at most K t²/2 from the straight line (`quad_bound`).

Proved for exact numbers; the computer's rounding is the engine's own margin ρ. In the
engine: `certify` in certify.py.
-/

namespace Certify

open Real Set

/-- The paper's three equations, as in Asis.lean. -/
def exoC (α γ C E A : ℝ) : ℝ := α * A * C * (1 - C) - γ * E * C
def exoE (β δ lam E A : ℝ) : ℝ := -β * lam * E + δ * (1 - A) * (1 - E) * E
def exoA (η C E A : ℝ) : ℝ := η * (1 - max (E - C) 0 - A)

/-- The self's rate in ℓ = ln C. -/
def gl (α γ C E A : ℝ) : ℝ := α * A * (1 - C) - γ * E

theorem exoC_eq (α γ C E A : ℝ) : exoC α γ C E A = C * gl α γ C E A := by
  unfold exoC gl
  ring

/-- In ℓ = ln C the self moves at rate αA(1 − C) − γE. -/
theorem log_rate (α γ : ℝ) (C E A : ℝ → ℝ) (t : ℝ)
    (hC : HasDerivAt C (exoC α γ (C t) (E t) (A t)) t) (hpos : 0 < C t) :
    HasDerivAt (fun s => Real.log (C s)) (gl α γ (C t) (E t) (A t)) t := by
  have h := hC.log hpos.ne'
  rwa [exoC_eq, mul_div_cancel_left₀ _ hpos.ne'] at h

/-- For x, y ≤ 0, e^x − e^y ≤ x − y when y ≤ x. -/
theorem exp_sub_le (x y : ℝ) (hxy : y ≤ x) (hx : x ≤ 0) : exp x - exp y ≤ x - y := by
  have h1 := Real.add_one_le_exp (y - x)
  have h2 : exp x * exp (y - x) = exp y := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hex : 0 < exp x := exp_pos x
  have hex1 : exp x ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 hx
  have h3 := mul_le_mul_of_nonneg_left h1 hex.le
  have h4 := mul_le_mul_of_nonneg_right hex1 (sub_nonneg.2 hxy)
  nlinarith

/-- e^x is 1-Lipschitz for x ≤ 0. -/
theorem exp_lip (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) : |exp x - exp y| ≤ |x - y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact exp_sub_le x y h hx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact exp_sub_le y x h hy

/-- So for C, C' in (0, 1], |C − C'| ≤ |ln C − ln C'|. -/
theorem c_lip (C C' : ℝ) (h0 : 0 < C) (h1 : C ≤ 1) (h0' : 0 < C') (h1' : C' ≤ 1) :
    |C - C'| ≤ |Real.log C - Real.log C'| := by
  have h := exp_lip (Real.log C) (Real.log C') (Real.log_nonpos h0.le h1)
    (Real.log_nonpos h0'.le h1')
  rwa [Real.exp_log h0, Real.exp_log h0'] at h

/-- For numbers in [0, 1], a product moves by at most the sum of its factors' moves. -/
theorem lip2 (x y x' y' : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx0 : 0 ≤ x') (hx1 : x' ≤ 1) :
    |x * y - x' * y'| ≤ |x - x'| + |y - y'| := by
  have hid : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  have hP : |(x - x') * y| ≤ |x - x'| := by
    rw [abs_mul, abs_of_nonneg hy0]
    exact mul_le_of_le_one_right (abs_nonneg _) hy1
  have hQ : |x' * (y - y')| ≤ |y - y'| := by
    rw [abs_mul, abs_of_nonneg hx0]
    exact mul_le_of_le_one_left (abs_nonneg _) hx1
  rw [hid]
  have h1 := abs_le.1 hP
  have h2 := abs_le.1 hQ
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The positive part never moves two numbers apart. -/
theorem max0_lip (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  rw [abs_le]
  constructor <;> (simp only [max_def]; split_ifs <;> linarith)

/-- In the cube the rates are at most F = (α + γ, βλ + δ/4, η) in size. -/
theorem rate_bounds (α β γ δ η lam C E A : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hA0 : 0 ≤ A) (hA1 : A ≤ 1) :
    |gl α γ C E A| ≤ α + γ ∧ |exoE β δ lam E A| ≤ β * lam + δ / 4 ∧
      |exoA η C E A| ≤ η := by
  have hX0 : 0 ≤ A * (1 - C) := mul_nonneg hA0 (by linarith)
  have hX1 : A * (1 - C) ≤ 1 := by nlinarith
  have hq0 : 0 ≤ (1 - E) * E := mul_nonneg (by linarith) hE0
  have hq1 : (1 - E) * E ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * E - 1)]
  have hZ0 : 0 ≤ (1 - A) * ((1 - E) * E) := mul_nonneg (by linarith) hq0
  have hZ1 : (1 - A) * ((1 - E) * E) ≤ 1 / 4 := by nlinarith
  have hm0 : 0 ≤ max (E - C) 0 := le_max_right _ _
  have hm1 : max (E - C) 0 ≤ 1 := max_le (by linarith) zero_le_one
  refine ⟨?_, ?_, ?_⟩
  · have hid : gl α γ C E A = α * (A * (1 - C)) - γ * E := by unfold gl; ring
    rw [hid, abs_le]
    have k1 := mul_le_of_le_one_right hα hX1
    have k2 := mul_le_of_le_one_right hγ hE1
    have k3 := mul_nonneg hα hX0
    have k4 := mul_nonneg hγ hE0
    constructor <;> linarith
  · have hid : exoE β δ lam E A = -(β * lam * E) + δ * ((1 - A) * ((1 - E) * E)) := by
      unfold exoE; ring
    rw [hid, abs_le]
    have k1 := mul_le_of_le_one_right hβlam hE1
    have k2 := mul_le_mul_of_nonneg_left hZ1 hδ
    have k3 := mul_nonneg hβlam hE0
    have k4 := mul_nonneg hδ hZ0
    constructor <;> linarith
  · unfold exoA
    rw [abs_mul, abs_of_nonneg hη]
    have hz : |1 - max (E - C) 0 - A| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_of_le_one_right hη hz

/-- The self's rate in ℓ is Lipschitz: row (α, γ, α) of L. -/
theorem lip_l (α γ C E A C' E' A' : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hC0 : 0 < C) (hC1 : C ≤ 1) (hC0' : 0 < C') (hC1' : C' ≤ 1)
    (hA0' : 0 ≤ A') (hA1' : A' ≤ 1) :
    |gl α γ C E A - gl α γ C' E' A'|
      ≤ α * |Real.log C - Real.log C'| + γ * |E - E'| + α * |A - A'| := by
  have hc := c_lip C C' hC0 hC1 hC0' hC1'
  have hp := lip2 A (1 - C) A' (1 - C') (by linarith) (by linarith) hA0' hA1'
  rw [show (1 - C) - (1 - C') = -(C - C') by ring, abs_neg] at hp
  have hid : gl α γ C E A - gl α γ C' E' A'
      = α * (A * (1 - C) - A' * (1 - C')) - γ * (E - E') := by unfold gl; ring
  rw [hid]
  have k1 : |α * (A * (1 - C) - A' * (1 - C'))| ≤ α * (|A - A'| + |Real.log C - Real.log C'|) := by
    rw [abs_mul, abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left (by linarith) hα
  have k2 : |γ * (E - E')| ≤ γ * |E - E'| := by
    rw [abs_mul, abs_of_nonneg hγ]
  have j1 := abs_le.1 k1
  have j2 := abs_le.1 k2
  rw [abs_le]
  constructor <;> nlinarith [j1.1, j1.2, j2.1, j2.2]

/-- The outside word's rate is Lipschitz: row (0, βλ + δ, δ/4) of L. -/
theorem lip_E (β δ lam E A E' A' : ℝ) (hδ : 0 ≤ δ) (hβlam : 0 ≤ β * lam)
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hE0' : 0 ≤ E') (hE1' : E' ≤ 1) :
    |exoE β δ lam E A - exoE β δ lam E' A'|
      ≤ (β * lam + δ) * |E - E'| + δ / 4 * |A - A'| := by
  have hq : |(1 - E) * E - (1 - E') * E'| ≤ |E - E'| := by
    rw [show (1 - E) * E - (1 - E') * E' = (E - E') * (1 - E - E') by ring, abs_mul]
    have h : |1 - E - E'| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_of_le_one_right (abs_nonneg _) h
  have hq' : (1 - E') * E' ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * E' - 1)]
  have hq0' : 0 ≤ (1 - E') * E' := mul_nonneg (by linarith) hE0'
  have hZ : |(1 - A) * ((1 - E) * E - (1 - E') * E') + (A' - A) * ((1 - E') * E')|
      ≤ |E - E'| + 1 / 4 * |A - A'| := by
    have k1 : |(1 - A) * ((1 - E) * E - (1 - E') * E')| ≤ |E - E'| := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - A)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hq
    have k2 : |(A' - A) * ((1 - E') * E')| ≤ 1 / 4 * |A - A'| := by
      rw [abs_mul, abs_of_nonneg hq0', abs_sub_comm]
      nlinarith [mul_le_mul_of_nonneg_left hq' (abs_nonneg (A - A'))]
    have j1 := abs_le.1 k1
    have j2 := abs_le.1 k2
    rw [abs_le]
    constructor <;> linarith [j1.1, j1.2, j2.1, j2.2]
  have hid : exoE β δ lam E A - exoE β δ lam E' A'
      = -(β * lam * (E - E')) + δ * ((1 - A) * ((1 - E) * E - (1 - E') * E')
        + (A' - A) * ((1 - E') * E')) := by
    unfold exoE; ring
  rw [hid]
  have k1 : |β * lam * (E - E')| ≤ β * lam * |E - E'| := by
    rw [abs_mul, abs_of_nonneg hβlam]
  have k2 : |δ * ((1 - A) * ((1 - E) * E - (1 - E') * E') + (A' - A) * ((1 - E') * E'))|
      ≤ δ * (|E - E'| + 1 / 4 * |A - A'|) := by
    rw [abs_mul, abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left hZ hδ
  have j1 := abs_le.1 k1
  have j2 := abs_le.1 k2
  rw [abs_le]
  constructor <;> nlinarith [j1.1, j1.2, j2.1, j2.2]

/-- Wholeness's rate is Lipschitz: row (η, η, η) of L. -/
theorem lip_A (η C E A C' E' A' : ℝ) (hη : 0 ≤ η)
    (hC0 : 0 < C) (hC1 : C ≤ 1) (hC0' : 0 < C') (hC1' : C' ≤ 1) :
    |exoA η C E A - exoA η C' E' A'|
      ≤ η * |Real.log C - Real.log C'| + η * |E - E'| + η * |A - A'| := by
  have hc := c_lip C C' hC0 hC1 hC0' hC1'
  have hm := max0_lip (E - C) (E' - C')
  have hin : |-(max (E - C) 0 - max (E' - C') 0) - (A - A')|
      ≤ |Real.log C - Real.log C'| + |E - E'| + |A - A'| := by
    have h1 := abs_le.1 hm
    have h2 := abs_le.1 hc
    have h3 := le_abs_self (E - E')
    have h4 := neg_abs_le (E - E')
    have h5 := le_abs_self (A - A')
    have h6 := neg_abs_le (A - A')
    have h7 := le_abs_self ((E - C) - (E' - C'))
    have h8 := neg_abs_le ((E - C) - (E' - C'))
    have h9 : |(E - C) - (E' - C')| ≤ |E - E'| + |C - C'| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (C - C'), neg_abs_le (C - C')]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hid : exoA η C E A - exoA η C' E' A'
      = η * (-(max (E - C) 0 - max (E' - C') 0) - (A - A')) := by
    unfold exoA; ring
  rw [hid, abs_mul, abs_of_nonneg hη]
  nlinarith [mul_le_mul_of_nonneg_left hin hη]

/-- A number whose rate is at most B in size moves by at most B t. -/
theorem lin_bound (g g' : ℝ → ℝ) (B h : ℝ) (hg : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t)
    (hB : ∀ t, 0 ≤ t → t ≤ h → |g' t| ≤ B) :
    ∀ t, 0 ≤ t → t ≤ h → |g t - g 0| ≤ B * t := by
  intro t ht0 hth
  rcases ht0.lt_or_eq with htp | hz
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope g g' htp
      (fun x hx => (hg x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => hg x hx.1.le)
    have ht' : t - 0 ≠ 0 := by linarith
    rw [eq_div_iff ht', sub_zero] at hcs
    rw [← hcs, abs_mul, abs_of_pos htp]
    exact mul_le_mul_of_nonneg_right (hB c hc.1.le (by linarith [hc.2])) htp.le
  · rw [← hz]
    simp

/-- A number whose rate is never positive on [0, h] is no higher at h. -/
theorem mvt_le (g g' : ℝ → ℝ) (h : ℝ) (hh : 0 ≤ h) (hg : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t)
    (hneg : ∀ t, 0 ≤ t → t ≤ h → g' t ≤ 0) : g h ≤ g 0 := by
  rcases hh.lt_or_eq with hp | hz
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope g g' hp
      (fun x hx => (hg x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => hg x hx.1.le)
    have ht' : h - 0 ≠ 0 := by linarith
    rw [eq_div_iff ht', sub_zero] at hcs
    have := mul_le_mul_of_nonneg_right (hneg c hc.1.le hc.2.le) hp.le
    linarith
  · rw [← hz]

/-- A number that starts at 0 and whose rate stays within K t of 0 is within K h²/2 of 0
at time h. -/
theorem quad_bound (u u' : ℝ → ℝ) (K h : ℝ) (hh : 0 ≤ h)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (u' t) t) (hu0 : u 0 = 0)
    (hK : ∀ t, 0 ≤ t → t ≤ h → |u' t| ≤ K * t) : |u h| ≤ K * h ^ 2 / 2 := by
  have hsq : ∀ t, HasDerivAt (fun x => K * (x * x) / 2) (K * (1 * t + t * 1) / 2) t :=
    fun t => (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul K).div_const 2
  have h1 := mvt_le (fun x => u x - K * (x * x) / 2) (fun x => u' x - K * (1 * x + x * 1) / 2) h
    hh (fun t ht => (hu t ht).sub (hsq t)) (fun t ht hth => by
      have := (abs_le.1 (hK t ht hth)).2
      linarith)
  have h2 := mvt_le (fun x => -(u x + K * (x * x) / 2))
    (fun x => -(u' x + K * (1 * x + x * 1) / 2)) h hh
    (fun t ht => ((hu t ht).add (hsq t)).neg) (fun t ht hth => by
      have := (abs_le.1 (hK t ht hth)).1
      linarith)
  simp only [hu0, mul_zero, zero_div, sub_zero, add_zero, neg_zero] at h1 h2
  rw [abs_le]
  constructor <;> nlinarith [h1, h2]

/-- The bounds F, the drifts G = L F and the remainders Δ of Algorithm 1. -/
noncomputable def Gl (α β γ δ η lam : ℝ) : ℝ :=
  α * (α + γ) + γ * (β * lam + δ / 4) + α * η
noncomputable def GE (β δ η lam : ℝ) : ℝ :=
  (β * lam + δ) * (β * lam + δ / 4) + δ / 4 * η
noncomputable def GA (α β γ δ η lam : ℝ) : ℝ :=
  η * ((α + γ) + (β * lam + δ / 4) + η)

noncomputable def Dl (α β γ δ η lam h ρ fl fE fA : ℝ) : ℝ :=
  h ^ 2 / 2 * (α * (|fl| + h * Gl α β γ δ η lam) + γ * (|fE| + h * GE β δ η lam)
    + α * (|fA| + h * GA α β γ δ η lam)) + ρ
noncomputable def DE (α β γ δ η lam h ρ fE fA : ℝ) : ℝ :=
  h ^ 2 / 2 * ((β * lam + δ) * (|fE| + h * GE β δ η lam)
    + δ / 4 * (|fA| + h * GA α β γ δ η lam)) + ρ
noncomputable def DA (α β γ δ η lam h ρ fl fE fA : ℝ) : ℝ :=
  h ^ 2 / 2 * (η * (|fl| + h * Gl α β γ δ η lam) + η * (|fE| + h * GE β δ η lam)
    + η * (|fA| + h * GA α β γ δ η lam)) + ρ

/-- One step of an exact path in the cube stays within Δ − ρ of the Euler step. -/
theorem one_step (α β γ δ η lam h : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam) (hh : 0 ≤ h)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1) :
    |Real.log (C h) - Real.log (C 0) - h * gl α γ (C 0) (E 0) (A 0)|
        ≤ Dl α β γ δ η lam h 0 (gl α γ (C 0) (E 0) (A 0)) (exoE β δ lam (E 0) (A 0))
          (exoA η (C 0) (E 0) (A 0)) ∧
      |E h - E 0 - h * exoE β δ lam (E 0) (A 0)|
        ≤ DE α β γ δ η lam h 0 (exoE β δ lam (E 0) (A 0)) (exoA η (C 0) (E 0) (A 0)) ∧
      |A h - A 0 - h * exoA η (C 0) (E 0) (A 0)|
        ≤ DA α β γ δ η lam h 0 (gl α γ (C 0) (E 0) (A 0)) (exoE β δ lam (E 0) (A 0))
          (exoA η (C 0) (E 0) (A 0)) := by
  -- the rates along the path
  set rl : ℝ → ℝ := fun t => gl α γ (C t) (E t) (A t) with hrl
  set rE : ℝ → ℝ := fun t => exoE β δ lam (E t) (A t) with hrE
  set rA : ℝ → ℝ := fun t => exoA η (C t) (E t) (A t) with hrA
  have hl : ∀ t, 0 ≤ t → HasDerivAt (fun s => Real.log (C s)) (rl t) t :=
    fun t ht => log_rate α γ C E A t (hC t ht) (hw t ht).1
  have hb : ∀ t, 0 ≤ t → |rl t| ≤ α + γ ∧ |rE t| ≤ β * lam + δ / 4 ∧ |rA t| ≤ η := by
    intro t ht
    obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hw t ht
    exact rate_bounds α β γ δ η lam (C t) (E t) (A t) hα hγ hδ hη hβlam c0.le c1 e0 e1 a0 a1
  -- first moves: at most F t
  have d1l := lin_bound (fun s => Real.log (C s)) rl (α + γ) h hl (fun t ht _ => (hb t ht).1)
  have d1E := lin_bound E rE (β * lam + δ / 4) h hE (fun t ht _ => (hb t ht).2.1)
  have d1A := lin_bound A rA η h hA (fun t ht _ => (hb t ht).2.2)
  -- so the rates drift by at most G t, and stay below M = |f(0)| + h G
  have hw0 := hw 0 le_rfl
  have drift : ∀ t, 0 ≤ t → t ≤ h →
      |rl t - rl 0| ≤ Gl α β γ δ η lam * t ∧ |rE t - rE 0| ≤ GE β δ η lam * t ∧
        |rA t - rA 0| ≤ GA α β γ δ η lam * t := by
    intro t ht hth
    obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hw t ht
    obtain ⟨c0', c1', e0', e1', a0', a1'⟩ := hw0
    have xl : |Real.log (C t) - Real.log (C 0)| ≤ (α + γ) * t := d1l t ht hth
    have xE : |E t - E 0| ≤ (β * lam + δ / 4) * t := d1E t ht hth
    have xA : |A t - A 0| ≤ η * t := d1A t ht hth
    have kl := lip_l α γ (C t) (E t) (A t) (C 0) (E 0) (A 0) hα hγ c0 c1 c0' c1' a0' a1'
    have kE := lip_E β δ lam (E t) (A t) (E 0) (A 0) hδ hβlam e0 e1 a0 a1 e0' e1'
    have kA := lip_A η (C t) (E t) (A t) (C 0) (E 0) (A 0) hη c0 c1 c0' c1'
    refine ⟨kl.trans ?_, kE.trans ?_, kA.trans ?_⟩
    · unfold Gl
      nlinarith [mul_le_mul_of_nonneg_left xl hα, mul_le_mul_of_nonneg_left xE hγ,
        mul_le_mul_of_nonneg_left xA hα]
    · unfold GE
      nlinarith [mul_le_mul_of_nonneg_left xE (by linarith : (0 : ℝ) ≤ β * lam + δ),
        mul_le_mul_of_nonneg_left xA (by linarith : (0 : ℝ) ≤ δ / 4)]
    · unfold GA
      nlinarith [mul_le_mul_of_nonneg_left xl hη, mul_le_mul_of_nonneg_left xE hη,
        mul_le_mul_of_nonneg_left xA hη]
  have hG1 : 0 ≤ Gl α β γ δ η lam := by
    unfold Gl
    have := mul_nonneg hα (by linarith : (0 : ℝ) ≤ α + γ)
    have := mul_nonneg hγ (by linarith : (0 : ℝ) ≤ β * lam + δ / 4)
    have := mul_nonneg hα hη
    linarith
  have hG2 : 0 ≤ GE β δ η lam := by
    unfold GE
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ β * lam + δ)
      (by linarith : (0 : ℝ) ≤ β * lam + δ / 4)
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ δ / 4) hη
    linarith
  have hG3 : 0 ≤ GA α β γ δ η lam := by
    unfold GA
    exact mul_nonneg hη (by linarith)
  have bigM : ∀ t, 0 ≤ t → t ≤ h →
      |rl t| ≤ |rl 0| + h * Gl α β γ δ η lam ∧ |rE t| ≤ |rE 0| + h * GE β δ η lam ∧
        |rA t| ≤ |rA 0| + h * GA α β γ δ η lam := by
    intro t ht hth
    obtain ⟨k1, k2, k3⟩ := drift t ht hth
    have e1 := abs_sub_abs_le_abs_sub (rl t) (rl 0)
    have e2 := abs_sub_abs_le_abs_sub (rE t) (rE 0)
    have e3 := abs_sub_abs_le_abs_sub (rA t) (rA 0)
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hth hG1]
    · nlinarith [mul_le_mul_of_nonneg_left hth hG2]
    · nlinarith [mul_le_mul_of_nonneg_left hth hG3]
  -- second moves: at most M t
  have d2l := lin_bound (fun s => Real.log (C s)) rl (|rl 0| + h * Gl α β γ δ η lam) h hl
    (fun t ht hth => (bigM t ht hth).1)
  have d2E := lin_bound E rE (|rE 0| + h * GE β δ η lam) h hE
    (fun t ht hth => (bigM t ht hth).2.1)
  have d2A := lin_bound A rA (|rA 0| + h * GA α β γ δ η lam) h hA
    (fun t ht hth => (bigM t ht hth).2.2)
  -- so the rates drift by at most (L M) t, and the step is within (L M) h²/2
  set Ml := |rl 0| + h * Gl α β γ δ η lam with hMle
  set ME := |rE 0| + h * GE β δ η lam with hMEe
  set MA := |rA 0| + h * GA α β γ δ η lam with hMAe
  have hMl : 0 ≤ Ml := add_nonneg (abs_nonneg _) (mul_nonneg hh hG1)
  have hME : 0 ≤ ME := add_nonneg (abs_nonneg _) (mul_nonneg hh hG2)
  have hMA : 0 ≤ MA := add_nonneg (abs_nonneg _) (mul_nonneg hh hG3)
  have drift2 : ∀ t, 0 ≤ t → t ≤ h →
      |rl t - rl 0| ≤ (α * Ml + γ * ME + α * MA) * t ∧
        |rE t - rE 0| ≤ ((β * lam + δ) * ME + δ / 4 * MA) * t ∧
        |rA t - rA 0| ≤ (η * Ml + η * ME + η * MA) * t := by
    intro t ht hth
    obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hw t ht
    obtain ⟨c0', c1', e0', e1', a0', a1'⟩ := hw0
    have xl : |Real.log (C t) - Real.log (C 0)| ≤ Ml * t := d2l t ht hth
    have xE : |E t - E 0| ≤ ME * t := d2E t ht hth
    have xA : |A t - A 0| ≤ MA * t := d2A t ht hth
    have kl := lip_l α γ (C t) (E t) (A t) (C 0) (E 0) (A 0) hα hγ c0 c1 c0' c1' a0' a1'
    have kE := lip_E β δ lam (E t) (A t) (E 0) (A 0) hδ hβlam e0 e1 a0 a1 e0' e1'
    have kA := lip_A η (C t) (E t) (A t) (C 0) (E 0) (A 0) hη c0 c1 c0' c1'
    refine ⟨kl.trans ?_, kE.trans ?_, kA.trans ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left xl hα, mul_le_mul_of_nonneg_left xE hγ,
        mul_le_mul_of_nonneg_left xA hα]
    · nlinarith [mul_le_mul_of_nonneg_left xE (by linarith : (0 : ℝ) ≤ β * lam + δ),
        mul_le_mul_of_nonneg_left xA (by linarith : (0 : ℝ) ≤ δ / 4)]
    · nlinarith [mul_le_mul_of_nonneg_left xl hη, mul_le_mul_of_nonneg_left xE hη,
        mul_le_mul_of_nonneg_left xA hη]
  have ql : |Real.log (C h) - Real.log (C 0) - h * rl 0|
      ≤ (α * Ml + γ * ME + α * MA) * h ^ 2 / 2 :=
    quad_bound (fun t => Real.log (C t) - Real.log (C 0) - t * rl 0)
    (fun t => rl t - rl 0) (α * Ml + γ * ME + α * MA) h hh
    (fun t ht => ((hl t ht).sub_const _).sub (by simpa using (hasDerivAt_id' t).mul_const (rl 0)))
    (by simp) (fun t ht hth => (drift2 t ht hth).1)
  have qE : |E h - E 0 - h * rE 0| ≤ ((β * lam + δ) * ME + δ / 4 * MA) * h ^ 2 / 2 :=
    quad_bound (fun t => E t - E 0 - t * rE 0)
    (fun t => rE t - rE 0) ((β * lam + δ) * ME + δ / 4 * MA) h hh
    (fun t ht => ((hE t ht).sub_const _).sub (by simpa using (hasDerivAt_id' t).mul_const (rE 0)))
    (by simp) (fun t ht hth => (drift2 t ht hth).2.1)
  have qA : |A h - A 0 - h * rA 0| ≤ (η * Ml + η * ME + η * MA) * h ^ 2 / 2 :=
    quad_bound (fun t => A t - A 0 - t * rA 0)
    (fun t => rA t - rA 0) (η * Ml + η * ME + η * MA) h hh
    (fun t ht => ((hA t ht).sub_const _).sub (by simpa using (hasDerivAt_id' t).mul_const (rA 0)))
    (by simp) (fun t ht hth => (drift2 t ht hth).2.2)
  refine ⟨le_trans ql (le_of_eq ?_), le_trans qE (le_of_eq ?_), le_trans qA (le_of_eq ?_)⟩
  · rw [hMle, hMEe, hMAe]
    simp only [hrl, hrE, hrA]
    unfold Dl
    ring
  · rw [hMEe, hMAe]
    simp only [hrE, hrA]
    unfold DE
    ring
  · rw [hMle, hMEe, hMAe]
    simp only [hrl, hrE, hrA]
    unfold DA
    ring

end Certify
