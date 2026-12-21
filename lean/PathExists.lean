import Mathlib

/-!
# Every start has a path

The other files prove what every path that follows the paper's three equations does.
This file proves that such a path exists: from every start in the cube
0 ≤ C, E, A ≤ 1, for any constants α, γ, δ, η ≥ 0 and force βλ ≥ 0, there is a path
that follows the equations for all t ≥ 0 (`path_exists`), and it stays in the cube.

How:
* clamp each coordinate to [0, 1] (`cl`) and use the equations on the clamped state
  (`flowF`). In the cube nothing changes (`cl_of_mem`). Outside it, the clamped field
  is bounded (`flowF_norm_le`) and Lipschitz (`flowF_lipschitz`), built from small
  facts about products of numbers in [0, 1] (`lip2`, `lip3`, `cl_lip`, `max0_lip`);
* Mathlib's Picard–Lindelöf theorem gives a path of the clamped field on each time
  span [−1, n], Mathlib's uniqueness theorem says any two agree where both live
  (`agree`), and gluing them gives one path for all times (`clamped_path`);
* on every face of the cube the clamped field never pushes out (`floor_stays`, the
  mean value theorem), so the path stays in the cube, where it follows the paper's own
  equations.

In the engine: `simulate` in dynamics.py runs these paths.
-/

namespace PathExists

open Real Set Filter Topology
open scoped NNReal

/-- The paper's three equations, as in Asis.lean. -/
def exoC (α γ C E A : ℝ) : ℝ := α * A * C * (1 - C) - γ * E * C
def exoE (β δ lam E A : ℝ) : ℝ := -β * lam * E + δ * (1 - A) * (1 - E) * E
def exoA (η C E A : ℝ) : ℝ := η * (1 - max (E - C) 0 - A)

/-- Clamp a number to [0, 1]. -/
def cl (x : ℝ) : ℝ := max 0 (min 1 x)

theorem cl_mem (x : ℝ) : 0 ≤ cl x ∧ cl x ≤ 1 := by
  unfold cl
  constructor
  · exact le_max_left _ _
  · exact max_le zero_le_one (min_le_left _ _)

theorem cl_of_mem (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : cl x = x := by
  unfold cl
  rw [min_eq_right h1, max_eq_right h0]

theorem cl_of_neg (x : ℝ) (h : x < 0) : cl x = 0 := by
  unfold cl
  rw [min_eq_right (by linarith), max_eq_left h.le]

theorem cl_of_gt (x : ℝ) (h : 1 < x) : cl x = 1 := by
  unfold cl
  rw [min_eq_left h.le, max_eq_right zero_le_one]

/-- Clamping never moves two numbers further apart. -/
theorem cl_lip (x y : ℝ) : |cl x - cl y| ≤ |x - y| := by
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  unfold cl
  rw [abs_le]
  constructor <;> (simp only [max_def, min_def]; split_ifs <;> linarith)

/-- Nor does taking the positive part. -/
theorem max0_lip (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  rw [abs_le]
  constructor <;> (simp only [max_def]; split_ifs <;> linarith)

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

theorem lip3 (x y z x' y' z' : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hx0 : 0 ≤ x') (hx1 : x' ≤ 1) (hy0' : 0 ≤ y') (hy1' : y' ≤ 1) :
    |x * y * z - x' * y' * z'| ≤ |x - x'| + |y - y'| + |z - z'| := by
  have h1 := lip2 (x * y) z (x' * y') z' hz0 hz1 (mul_nonneg hx0 hy0')
    (by nlinarith [mul_le_mul hx1 hy1' hy0' zero_le_one])
  have h2 := lip2 x y x' y' hy0 hy1 hx0 hx1
  linarith

/-- The equations on the clamped state. -/
def flowF (α β γ δ η lam : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (exoC α γ (cl p.1) (cl p.2.1) (cl p.2.2), exoE β δ lam (cl p.2.1) (cl p.2.2),
    exoA η (cl p.1) (cl p.2.1) (cl p.2.2))

/-- On the cube the three rates are at most α + γ, βλ + δ and η in size. -/
theorem exo_bounds (α β γ δ η lam c e a : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |exoC α γ c e a| ≤ α + γ ∧ |exoE β δ lam e a| ≤ β * lam + δ ∧ |exoA η c e a| ≤ η := by
  have hac : 0 ≤ a * c := mul_nonneg ha0 hc0
  have hac1 : a * c ≤ 1 := by nlinarith [mul_le_mul ha1 hc1 hc0 zero_le_one]
  have hX0 : 0 ≤ a * c * (1 - c) := mul_nonneg hac (by linarith)
  have hX1 : a * c * (1 - c) ≤ 1 := by nlinarith
  have hY0 : 0 ≤ e * c := mul_nonneg he0 hc0
  have hY1 : e * c ≤ 1 := by nlinarith [mul_le_mul he1 hc1 hc0 zero_le_one]
  have hae : 0 ≤ (1 - a) * (1 - e) := mul_nonneg (by linarith) (by linarith)
  have hae1 : (1 - a) * (1 - e) ≤ 1 := by
    nlinarith [mul_le_mul (by linarith : 1 - a ≤ 1) (by linarith : 1 - e ≤ 1) (by linarith)
      zero_le_one]
  have hZ0 : 0 ≤ (1 - a) * (1 - e) * e := mul_nonneg hae he0
  have hZ1 : (1 - a) * (1 - e) * e ≤ 1 := by nlinarith
  have hm0 : 0 ≤ max (e - c) 0 := le_max_right _ _
  have hm1 : max (e - c) 0 ≤ 1 := max_le (by linarith) zero_le_one
  refine ⟨?_, ?_, ?_⟩
  · have hid : exoC α γ c e a = α * (a * c * (1 - c)) - γ * (e * c) := by unfold exoC; ring
    rw [hid, abs_le]
    have k1 := mul_le_of_le_one_right hα hX1
    have k2 := mul_le_of_le_one_right hγ hY1
    have k3 := mul_nonneg hα hX0
    have k4 := mul_nonneg hγ hY0
    constructor <;> linarith
  · have hid : exoE β δ lam e a = -(β * lam * e) + δ * ((1 - a) * (1 - e) * e) := by
      unfold exoE; ring
    rw [hid, abs_le]
    have k1 := mul_le_of_le_one_right hβlam he1
    have k2 := mul_le_of_le_one_right hδ hZ1
    have k3 := mul_nonneg hβlam he0
    have k4 := mul_nonneg hδ hZ0
    constructor <;> linarith
  · unfold exoA
    rw [abs_mul, abs_of_nonneg hη]
    have hz : |1 - max (e - c) 0 - a| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_of_le_one_right hη hz

/-- The clamped field is bounded by L = α + γ + βλ + δ + η. -/
theorem flowF_norm_le (α β γ δ η lam : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam) (p : ℝ × ℝ × ℝ) :
    ‖flowF α β γ δ η lam p‖ ≤ α + γ + β * lam + δ + η := by
  obtain ⟨c0, c1⟩ := cl_mem p.1
  obtain ⟨e0, e1⟩ := cl_mem p.2.1
  obtain ⟨a0, a1⟩ := cl_mem p.2.2
  obtain ⟨b1, b2, b3⟩ := exo_bounds α β γ δ η lam (cl p.1) (cl p.2.1) (cl p.2.2) hα hγ hδ hη
    hβlam c0 c1 e0 e1 a0 a1
  rw [Prod.norm_def, Prod.norm_def]
  simp only [flowF, Real.norm_eq_abs]
  refine max_le ?_ (max_le ?_ ?_) <;> linarith

/-- The clamped field is Lipschitz, with K = 3α + 2γ + βλ + 3δ + 3η. -/
theorem flowF_dist_le (α β γ δ η lam : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam) (p p' : ℝ × ℝ × ℝ) :
    dist (flowF α β γ δ η lam p) (flowF α β γ δ η lam p')
      ≤ (3 * α + 2 * γ + β * lam + 3 * δ + 3 * η) * dist p p' := by
  set d := dist p p' with hd
  have hd0 : 0 ≤ d := dist_nonneg
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [flowF]
  have hdist : d = max |p.1 - p'.1| (max |p.2.1 - p'.2.1| |p.2.2 - p'.2.2|) := by
    rw [hd, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  have dc : |cl p.1 - cl p'.1| ≤ d := (cl_lip _ _).trans (by rw [hdist]; exact le_max_left _ _)
  have de : |cl p.2.1 - cl p'.2.1| ≤ d := (cl_lip _ _).trans
    (by rw [hdist]; exact (le_max_left _ _).trans (le_max_right _ _))
  have da : |cl p.2.2 - cl p'.2.2| ≤ d := (cl_lip _ _).trans
    (by rw [hdist]; exact (le_max_right _ _).trans (le_max_right _ _))
  set c := cl p.1
  set e := cl p.2.1
  set a := cl p.2.2
  set c' := cl p'.1
  set e' := cl p'.2.1
  set a' := cl p'.2.2
  obtain ⟨c0, c1⟩ := cl_mem p.1
  obtain ⟨e0, e1⟩ := cl_mem p.2.1
  obtain ⟨a0, a1⟩ := cl_mem p.2.2
  obtain ⟨c0', c1'⟩ := cl_mem p'.1
  obtain ⟨e0', e1'⟩ := cl_mem p'.2.1
  obtain ⟨a0', a1'⟩ := cl_mem p'.2.2
  have hneg : ∀ u u' : ℝ, |(1 - u) - (1 - u')| = |u - u'| := fun u u' => by
    rw [show (1 - u) - (1 - u') = -(u - u') by ring, abs_neg]
  -- the self's rate
  have hC : |exoC α γ c e a - exoC α γ c' e' a'| ≤ (3 * α + 2 * γ) * d := by
    have hX := lip3 a c (1 - c) a' c' (1 - c') c0 c1 (by linarith) (by linarith) a0' a1' c0' c1'
    have hY := lip2 e c e' c' c0 c1 e0' e1'
    rw [hneg] at hX
    have hid : exoC α γ c e a - exoC α γ c' e' a'
        = α * (a * c * (1 - c) - a' * c' * (1 - c')) - γ * (e * c - e' * c') := by
      unfold exoC; ring
    rw [hid]
    have k1 : |α * (a * c * (1 - c) - a' * c' * (1 - c'))| ≤ α * (3 * d) := by
      rw [abs_mul, abs_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left (by linarith) hα
    have k2 : |γ * (e * c - e' * c')| ≤ γ * (2 * d) := by
      rw [abs_mul, abs_of_nonneg hγ]
      exact mul_le_mul_of_nonneg_left (by linarith) hγ
    have j1 := abs_le.1 k1
    have j2 := abs_le.1 k2
    rw [abs_le]
    constructor <;> linarith [j1.1, j1.2, j2.1, j2.2]
  -- the outside word's rate
  have hE : |exoE β δ lam e a - exoE β δ lam e' a'| ≤ (β * lam + 3 * δ) * d := by
    have hZ := lip3 (1 - a) (1 - e) e (1 - a') (1 - e') e' (by linarith) (by linarith) e0 e1
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [hneg, hneg] at hZ
    have hid : exoE β δ lam e a - exoE β δ lam e' a'
        = -(β * lam * (e - e')) + δ * ((1 - a) * (1 - e) * e - (1 - a') * (1 - e') * e') := by
      unfold exoE; ring
    rw [hid]
    have k1 : |β * lam * (e - e')| ≤ β * lam * d := by
      rw [abs_mul, abs_of_nonneg hβlam]
      exact mul_le_mul_of_nonneg_left de hβlam
    have k2 : |δ * ((1 - a) * (1 - e) * e - (1 - a') * (1 - e') * e')| ≤ δ * (3 * d) := by
      rw [abs_mul, abs_of_nonneg hδ]
      exact mul_le_mul_of_nonneg_left (by linarith) hδ
    have j1 := abs_le.1 k1
    have j2 := abs_le.1 k2
    rw [abs_le]
    constructor <;> linarith [j1.1, j1.2, j2.1, j2.2]
  -- wholeness's rate
  have hA : |exoA η c e a - exoA η c' e' a'| ≤ (3 * η) * d := by
    have hm := max0_lip (e - c) (e' - c')
    have hm2 : |(e - c) - (e' - c')| ≤ 2 * d := by
      have h1 := abs_le.1 de
      have h2 := abs_le.1 dc
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hid : exoA η c e a - exoA η c' e' a'
        = η * (-(max (e - c) 0 - max (e' - c') 0) - (a - a')) := by
      unfold exoA; ring
    rw [hid, abs_mul, abs_of_nonneg hη]
    have hin : |-(max (e - c) 0 - max (e' - c') 0) - (a - a')| ≤ 3 * d := by
      have h1 := abs_le.1 (hm.trans hm2)
      have h2 := abs_le.1 da
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    nlinarith [mul_le_mul_of_nonneg_left hin hη]
  refine max_le ?_ (max_le ?_ ?_)
  · refine hC.trans (mul_le_mul_of_nonneg_right ?_ hd0)
    linarith
  · refine hE.trans (mul_le_mul_of_nonneg_right ?_ hd0)
    linarith
  · refine hA.trans (mul_le_mul_of_nonneg_right ?_ hd0)
    linarith

/-- The first coordinate of a path's rate is the rate of its first coordinate. -/
theorem deriv_fst {f : ℝ → ℝ × ℝ × ℝ} {f' : ℝ × ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).1) f'.1 t := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  exact h1

theorem deriv_snd {f : ℝ → ℝ × ℝ × ℝ} {f' : ℝ × ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).2) f'.2 t := by
  have h1 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  exact h1

theorem deriv_snd_fst {f : ℝ → ℝ × ℝ × ℝ} {f' : ℝ × ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).2.1) f'.2.1 t := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (deriv_snd h)
  exact h1

theorem deriv_snd_snd {f : ℝ → ℝ × ℝ × ℝ} {f' : ℝ × ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).2.2) f'.2.2 t := by
  have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (deriv_snd h)
  exact h1

/-- A path of the clamped field exists for all times, from any start. -/
theorem clamped_path (α β γ δ η lam : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam) (x₀ : ℝ × ℝ × ℝ) :
    ∃ P : ℝ → ℝ × ℝ × ℝ, P 0 = x₀ ∧
      ∀ t, 0 ≤ t → HasDerivAt P (flowF α β γ δ η lam (P t)) t := by
  set F := flowF α β γ δ η lam
  have hL0 : 0 ≤ α + γ + β * lam + δ + η := by linarith
  have hK0 : 0 ≤ 3 * α + 2 * γ + β * lam + 3 * δ + 3 * η := by linarith
  set L : ℝ≥0 := ⟨α + γ + β * lam + δ + η, hL0⟩
  set K : ℝ≥0 := ⟨3 * α + 2 * γ + β * lam + 3 * δ + 3 * η, hK0⟩
  have hFL : LipschitzWith K F :=
    LipschitzWith.of_dist_le_mul (fun p p' => flowF_dist_le α β γ δ η lam hα hγ hδ hη hβlam p p')
  have hFb : ∀ p, ‖F p‖ ≤ L := fun p => flowF_norm_le α β γ δ η lam hα hγ hδ hη hβlam p
  -- a path on each time span [−1, n]
  have hex : ∀ n : ℕ, ∃ y : ℝ → ℝ × ℝ × ℝ, y 0 = x₀ ∧
      ∀ t ∈ Icc (-1 : ℝ) n, HasDerivWithinAt y (F (y t)) (Icc (-1 : ℝ) n) t := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hPL : IsPicardLindelof (fun _ => F) (tmin := -1) (tmax := (n : ℝ))
        ⟨0, ⟨by norm_num, hn⟩⟩ x₀ (L * ((n : ℝ≥0) + 1)) 0 L K := by
      apply IsPicardLindelof.of_time_independent
      · intro x _
        exact hFb x
      · exact hFL.lipschitzOnWith
      · change (L : ℝ) * max ((n : ℝ) - 0) (0 - -1) ≤ ((L * ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) - 0
        rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, sub_zero,
          sub_zero]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) L.coe_nonneg
    obtain ⟨y, hy0, hy⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨y, hy0, hy⟩
  choose Y hY0 hYd using hex
  have hint : ∀ n : ℕ, ∀ t ∈ Ioo (-1 : ℝ) n, HasDerivAt (Y n) (F (Y n t)) t :=
    fun n t ht => (hYd n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hcont : ∀ n : ℕ, ContinuousOn (Y n) (Icc (-1 : ℝ) n) :=
    fun n t ht => (hYd n t ht).continuousWithinAt
  -- any two agree where both live
  have agree_le : ∀ n m : ℕ, 1 ≤ n → n ≤ m → EqOn (Y n) (Y m) (Icc (-1 : ℝ) n) := by
    intro n m hn hnm
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => F) (s := fun _ => Set.univ) (K := K)
      (fun _ _ => hFL.lipschitzOnWith) (⟨by norm_num, by linarith⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) n)
      (hcont n) (hint n) (fun _ _ => Set.mem_univ _)
      ((hcont m).mono (Icc_subset_Icc_right hnm'))
      (fun t ht => hint m t ⟨ht.1, lt_of_lt_of_le ht.2 hnm'⟩) (fun _ _ => Set.mem_univ _) ?_
    rw [hY0 n, hY0 m]
  have agree : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ∀ t : ℝ, -1 ≤ t → t ≤ n → t ≤ m →
      Y n t = Y m t := by
    intro n m hn hm t h1 h2 h3
    rcases le_total n m with h | h
    · exact agree_le n m hn h ⟨h1, h2⟩
    · exact (agree_le m n hm h ⟨h1, h3⟩).symm
  -- glue them
  refine ⟨fun t => Y (⌈t⌉₊ + 1) t, ?_, ?_⟩
  · change Y (⌈(0 : ℝ)⌉₊ + 1) 0 = x₀
    rw [Nat.ceil_zero]
    exact hY0 _
  · intro t ht
    obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈t⌉₊ + 2 := ⟨_, rfl⟩
    have htc : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    have hN : (N : ℝ) = (⌈t⌉₊ : ℝ) + 2 := by rw [hNdef]; norm_num
    have htN : t ∈ Ioo (-1 : ℝ) N := ⟨by linarith, by linarith⟩
    have heq : (fun s => Y (⌈s⌉₊ + 1) s) =ᶠ[𝓝 t] Y N := by
      refine Filter.mem_of_superset (Ioo_mem_nhds htN.1 htN.2) ?_
      intro s hs
      have hsc : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
      have hs1 : s ≤ ((⌈s⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact agree _ _ (by omega) (by omega) s hs.1.le hs1 hs.2.le
    have hval : Y (⌈t⌉₊ + 1) t = Y N t := heq.eq_of_nhds
    have h := (hint N t htN).congr_of_eventuallyEq heq
    change HasDerivAt (fun s => Y (⌈s⌉₊ + 1) s) (F (Y (⌈t⌉₊ + 1) t)) t
    rw [hval]
    exact h

/-- A number that starts at 0 or above, and never falls while below 0, stays at 0 or
above. -/
theorem floor_stays (g g' : ℝ → ℝ) (hg : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t)
    (h0 : 0 ≤ g 0) (hneg : ∀ t, 0 ≤ t → g t < 0 → 0 ≤ g' t) :
    ∀ t, 0 ≤ t → 0 ≤ g t := by
  intro t1 ht1
  by_contra hlt
  push Not at hlt
  have hc : ContinuousOn g (Icc 0 t1) :=
    fun t ht => (hg t ht.1).continuousAt.continuousWithinAt
  set S : Set ℝ := Icc 0 t1 ∩ g ⁻¹' Ici 0
  have hSc : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨0, ⟨le_rfl, ht1⟩, h0⟩
  have hSb : BddAbove S := ⟨t1, fun t ht => ht.1.2⟩
  have hσS : sSup S ∈ S := hSc.csSup_mem hSne hSb
  set σ := sSup S
  have hσ0 : 0 ≤ σ := hσS.1.1
  have hgσ : 0 ≤ g σ := hσS.2
  have hσt : σ < t1 := by
    rcases hσS.1.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hgσ
      linarith
  have hafter : ∀ x, σ < x → x ≤ t1 → g x < 0 := by
    intro x hx hxt
    by_contra h
    push Not at h
    have hxS : x ∈ S := ⟨⟨by linarith, hxt⟩, h⟩
    have := le_csSup hSb hxS
    linarith
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope g g' hσt
    (hc.mono (Icc_subset_Icc_left hσ0)) (fun x hx => hg x (by linarith [hx.1]))
  have hgc : 0 ≤ g' c := hneg c (by linarith [hc1.1]) (hafter c hc1.1 hc1.2.le)
  rw [hc2] at hgc
  have hpos : 0 < t1 - σ := by linarith
  have h3 : 0 ≤ g t1 - g σ := by
    have := mul_nonneg hgc hpos.le
    rwa [div_mul_cancel₀ _ hpos.ne'] at this
  linarith

/-- Every start in the cube has a path that follows the paper's equations for all t ≥ 0,
and the path stays in the cube. -/
theorem path_exists (α β γ δ η lam C0 E0 A0 : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam)
    (hC0 : 0 ≤ C0) (hC1 : C0 ≤ 1) (hE0 : 0 ≤ E0) (hE1 : E0 ≤ 1) (hA0 : 0 ≤ A0) (hA1 : A0 ≤ 1) :
    ∃ C E A : ℝ → ℝ, C 0 = C0 ∧ E 0 = E0 ∧ A 0 = A0 ∧
      (∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t) ∧
      ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 := by
  obtain ⟨P, hP0, hP⟩ := clamped_path α β γ δ η lam hα hγ hδ hη hβlam (C0, E0, A0)
  set C : ℝ → ℝ := fun s => (P s).1
  set E : ℝ → ℝ := fun s => (P s).2.1
  set A : ℝ → ℝ := fun s => (P s).2.2
  have hdC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (cl (C t)) (cl (E t)) (cl (A t))) t :=
    fun t ht => deriv_fst (hP t ht)
  have hdE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (cl (E t)) (cl (A t))) t :=
    fun t ht => deriv_snd_fst (hP t ht)
  have hdA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (cl (C t)) (cl (E t)) (cl (A t))) t :=
    fun t ht => deriv_snd_snd (hP t ht)
  have hC00 : C 0 = C0 := by simp only [C, hP0]
  have hE00 : E 0 = E0 := by simp only [E, hP0]
  have hA00 : A 0 = A0 := by simp only [A, hP0]
  -- the six faces: the clamped field never pushes out
  have wC0 : ∀ t, 0 ≤ t → 0 ≤ C t := by
    refine floor_stays C _ hdC (by rw [hC00]; exact hC0) ?_
    intro t _ h
    show 0 ≤ exoC α γ (cl (C t)) (cl (E t)) (cl (A t))
    rw [cl_of_neg _ h]
    unfold exoC
    simp
  have wC1 : ∀ t, 0 ≤ t → 0 ≤ 1 - C t := by
    refine floor_stays (fun s => 1 - C s) (fun s => 0 - exoC α γ (cl (C s)) (cl (E s))
      (cl (A s))) (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hdC t ht))
      (by show 0 ≤ 1 - C 0; rw [hC00]; linarith) ?_
    intro t _ h
    have h2 : 1 - C t < 0 := h
    have h' : 1 < C t := by linarith
    change 0 ≤ 0 - exoC α γ (cl (C t)) (cl (E t)) (cl (A t))
    rw [cl_of_gt _ h']
    unfold exoC
    nlinarith [mul_nonneg hγ (cl_mem (E t)).1]
  have wE0 : ∀ t, 0 ≤ t → 0 ≤ E t := by
    refine floor_stays E _ hdE (by rw [hE00]; exact hE0) ?_
    intro t _ h
    show 0 ≤ exoE β δ lam (cl (E t)) (cl (A t))
    rw [cl_of_neg _ h]
    unfold exoE
    simp
  have wE1 : ∀ t, 0 ≤ t → 0 ≤ 1 - E t := by
    refine floor_stays (fun s => 1 - E s) (fun s => 0 - exoE β δ lam (cl (E s)) (cl (A s)))
      (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hdE t ht))
      (by show 0 ≤ 1 - E 0; rw [hE00]; linarith) ?_
    intro t _ h
    have h2 : 1 - E t < 0 := h
    have h' : 1 < E t := by linarith
    change 0 ≤ 0 - exoE β δ lam (cl (E t)) (cl (A t))
    rw [cl_of_gt _ h']
    unfold exoE
    nlinarith
  have wA0 : ∀ t, 0 ≤ t → 0 ≤ A t := by
    refine floor_stays A _ hdA (by rw [hA00]; exact hA0) ?_
    intro t _ h
    show 0 ≤ exoA η (cl (C t)) (cl (E t)) (cl (A t))
    rw [cl_of_neg _ h]
    unfold exoA
    have hm : max (cl (E t) - cl (C t)) 0 ≤ 1 :=
      max_le (by linarith [(cl_mem (E t)).2, (cl_mem (C t)).1]) zero_le_one
    nlinarith [mul_nonneg hη (sub_nonneg.2 hm)]
  have wA1 : ∀ t, 0 ≤ t → 0 ≤ 1 - A t := by
    refine floor_stays (fun s => 1 - A s) (fun s => 0 - exoA η (cl (C s)) (cl (E s))
      (cl (A s))) (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hdA t ht))
      (by show 0 ≤ 1 - A 0; rw [hA00]; linarith) ?_
    intro t _ h
    have h2 : 1 - A t < 0 := h
    have h' : 1 < A t := by linarith
    change 0 ≤ 0 - exoA η (cl (C t)) (cl (E t)) (cl (A t))
    rw [cl_of_gt _ h']
    unfold exoA
    nlinarith [mul_nonneg hη (le_max_right (cl (E t) - cl (C t)) 0)]
  -- in the cube the clamp does nothing, so the path follows the paper's equations
  have hin : ∀ t, 0 ≤ t → cl (C t) = C t ∧ cl (E t) = E t ∧ cl (A t) = A t := by
    intro t ht
    exact ⟨cl_of_mem _ (wC0 t ht) (by linarith [wC1 t ht]),
      cl_of_mem _ (wE0 t ht) (by linarith [wE1 t ht]),
      cl_of_mem _ (wA0 t ht) (by linarith [wA1 t ht])⟩
  refine ⟨C, E, A, hC00, hE00, hA00, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ⟨wC0 t ht, by linarith [wC1 t ht], wE0 t ht, by linarith [wE1 t ht],
      wA0 t ht, by linarith [wA1 t ht]⟩⟩
  · have h := hdC t ht
    obtain ⟨h1, h2, h3⟩ := hin t ht
    rwa [h1, h2, h3] at h
  · have h := hdE t ht
    obtain ⟨_, h2, h3⟩ := hin t ht
    rwa [h2, h3] at h
  · have h := hdA t ht
    obtain ⟨h1, h2, h3⟩ := hin t ht
    rwa [h1, h2, h3] at h

/-! ## Continuous moving forces

These results use the same clamped equations and finite-window bounds as
the constant-force construction. No global bound on the force is needed.
Discontinuous and merely measurable forcing are not covered.
-/

/-- On a compact time interval, the moving clamped field has a uniform norm
bound and a uniform Lipschitz constant in its state. -/
theorem moving_bounds (α β γ δ η : ℝ) (lam : ℝ → ℝ) (a b : ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hlc : ContinuousOn lam (Icc a b)) (hβlam : ∀ t ∈ Icc a b, 0 ≤ β * lam t) :
    ∃ L K : ℝ≥0,
      (∀ t ∈ Icc a b, ∀ p, ‖flowF α β γ δ η (lam t) p‖ ≤ L) ∧
      (∀ t ∈ Icc a b, LipschitzWith K (flowF α β γ δ η (lam t))) := by
  have hc : ContinuousOn (fun t => β * lam t) (Icc a b) :=
    continuousOn_const.mul hlc
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc
  set B := max M 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ t ∈ Icc a b, β * lam t ≤ B := by
    intro t ht
    have hm : β * lam t ≤ M := hM ⟨t, ht, rfl⟩
    exact hm.trans (le_max_left _ _)
  let L : ℝ≥0 := ⟨α + γ + B + δ + η, by linarith⟩
  let K : ℝ≥0 := ⟨3 * α + 2 * γ + B + 3 * δ + 3 * η, by linarith⟩
  refine ⟨L, K, ?_, ?_⟩
  · intro t ht p
    refine (flowF_norm_le α β γ δ η (lam t) hα hγ hδ hη (hβlam t ht) p).trans ?_
    change α + γ + β * lam t + δ + η ≤ α + γ + B + δ + η
    linarith [hB t ht]
  · intro t ht
    apply LipschitzWith.of_dist_le_mul
    intro p q
    refine (flowF_dist_le α β γ δ η (lam t) hα hγ hδ hη (hβlam t ht) p q).trans ?_
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    change 3 * α + 2 * γ + β * lam t + 3 * δ + 3 * η ≤ 3 * α + 2 * γ + B + 3 * δ + 3 * η
    linarith [hB t ht]

/-- The clamped field with continuous time-dependent force has a forward path.
The force need not be bounded on the entire half-line. -/
theorem clamped_path_moving (α β γ δ η : ℝ) (lam : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hlc : Continuous lam) (hβlam : ∀ t, 0 ≤ β * lam t) (x₀ : ℝ × ℝ × ℝ) :
    ∃ P : ℝ → ℝ × ℝ × ℝ, P 0 = x₀ ∧
      ∀ t, 0 ≤ t → HasDerivAt P (flowF α β γ δ η (lam t) (P t)) t := by
  set F := fun t => flowF α β γ δ η (lam t)
  have hFc : ∀ x, Continuous (fun t => F t x) := by
    intro x
    dsimp [F, flowF, exoC, exoE, exoA]
    fun_prop
  -- a path on each time span [−1, n]
  have hex : ∀ n : ℕ, ∃ y : ℝ → ℝ × ℝ × ℝ, y 0 = x₀ ∧
      ∀ t ∈ Icc (-1 : ℝ) n, HasDerivWithinAt y (F t (y t)) (Icc (-1 : ℝ) n) t := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨L, K, hFb, hFL⟩ := moving_bounds α β γ δ η lam (-1) (n : ℝ)
      hα hγ hδ hη hlc.continuousOn (fun t _ => hβlam t)
    have hPL : IsPicardLindelof F (tmin := -1) (tmax := (n : ℝ))
        ⟨0, ⟨by norm_num, hn⟩⟩ x₀ (L * ((n : ℝ≥0) + 1)) 0 L K := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t ht
        exact (hFL t ht).lipschitzOnWith
      · intro x _
        exact (hFc x).continuousOn
      · intro t ht x _
        exact hFb t ht x
      · change (L : ℝ) * max ((n : ℝ) - 0) (0 - -1) ≤ ((L * ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) - 0
        rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, sub_zero,
          sub_zero]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) L.coe_nonneg
    obtain ⟨y, hy0, hy⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨y, hy0, hy⟩
  choose Y hY0 hYd using hex
  have hint : ∀ n : ℕ, ∀ t ∈ Ioo (-1 : ℝ) n, HasDerivAt (Y n) (F t (Y n t)) t :=
    fun n t ht => (hYd n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hcont : ∀ n : ℕ, ContinuousOn (Y n) (Icc (-1 : ℝ) n) :=
    fun n t ht => (hYd n t ht).continuousWithinAt
  -- any two agree where both live
  have agree_le : ∀ n m : ℕ, 1 ≤ n → n ≤ m → EqOn (Y n) (Y m) (Icc (-1 : ℝ) n) := by
    intro n m hn hnm
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    obtain ⟨_, K, _, hFL⟩ := moving_bounds α β γ δ η lam (-1) (n : ℝ)
      hα hγ hδ hη hlc.continuousOn (fun t _ => hβlam t)
    refine ODE_solution_unique_of_mem_Icc (v := F) (s := fun _ => Set.univ) (K := K)
      (fun t ht => (hFL t (Ioo_subset_Icc_self ht)).lipschitzOnWith) (⟨by norm_num, by linarith⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) n)
      (hcont n) (hint n) (fun _ _ => Set.mem_univ _)
      ((hcont m).mono (Icc_subset_Icc_right hnm'))
      (fun t ht => hint m t ⟨ht.1, lt_of_lt_of_le ht.2 hnm'⟩) (fun _ _ => Set.mem_univ _) ?_
    rw [hY0 n, hY0 m]
  have agree : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ∀ t : ℝ, -1 ≤ t → t ≤ n → t ≤ m →
      Y n t = Y m t := by
    intro n m hn hm t h1 h2 h3
    rcases le_total n m with h | h
    · exact agree_le n m hn h ⟨h1, h2⟩
    · exact (agree_le m n hm h ⟨h1, h3⟩).symm
  -- glue them
  refine ⟨fun t => Y (⌈t⌉₊ + 1) t, ?_, ?_⟩
  · change Y (⌈(0 : ℝ)⌉₊ + 1) 0 = x₀
    rw [Nat.ceil_zero]
    exact hY0 _
  · intro t ht
    obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈t⌉₊ + 2 := ⟨_, rfl⟩
    have htc : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    have hN : (N : ℝ) = (⌈t⌉₊ : ℝ) + 2 := by rw [hNdef]; norm_num
    have htN : t ∈ Ioo (-1 : ℝ) N := ⟨by linarith, by linarith⟩
    have heq : (fun s => Y (⌈s⌉₊ + 1) s) =ᶠ[𝓝 t] Y N := by
      refine Filter.mem_of_superset (Ioo_mem_nhds htN.1 htN.2) ?_
      intro s hs
      have hsc : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
      have hs1 : s ≤ ((⌈s⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact agree _ _ (by omega) (by omega) s hs.1.le hs1 hs.2.le
    have hval : Y (⌈t⌉₊ + 1) t = Y N t := heq.eq_of_nhds
    have h := (hint N t htN).congr_of_eventuallyEq heq
    change HasDerivAt (fun s => Y (⌈s⌉₊ + 1) s) (F t (Y (⌈t⌉₊ + 1) t)) t
    rw [hval]
    exact h

/-- From each cube start, continuous nonnegative force on the half-line admits a path
for every t ≥ 0. The left extension of the force is constant at its value at zero,
so the witness also has a two-sided derivative at zero. -/
theorem path_exists_moving (α β γ δ η : ℝ) (lam : ℝ → ℝ) (C0 E0 A0 : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hlc : ContinuousOn lam (Ici 0))
    (hβlam : ∀ t, 0 ≤ t → 0 ≤ β * lam t)
    (hC0 : 0 ≤ C0) (hC1 : C0 ≤ 1) (hE0 : 0 ≤ E0) (hE1 : E0 ≤ 1) (hA0 : 0 ≤ A0) (hA1 : A0 ≤ 1) :
    ∃ C E A : ℝ → ℝ, C 0 = C0 ∧ E 0 = E0 ∧ A 0 = A0 ∧
      (∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt E (exoE β δ (lam t) (E t) (A t)) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t) ∧
      ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 := by
  let l : ℝ → ℝ := fun t => lam (max t 0)
  have hl : Continuous l :=
    hlc.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  have hl0 : ∀ t, 0 ≤ β * l t := fun t => hβlam (max t 0) (le_max_right t 0)
  obtain ⟨P, hP0, hP⟩ := clamped_path_moving α β γ δ η l hα hγ hδ hη hl hl0 (C0, E0, A0)
  set C : ℝ → ℝ := fun s => (P s).1
  set E : ℝ → ℝ := fun s => (P s).2.1
  set A : ℝ → ℝ := fun s => (P s).2.2
  have hdC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (cl (C t)) (cl (E t)) (cl (A t))) t :=
    fun t ht => deriv_fst (hP t ht)
  have hdE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ (lam t) (cl (E t)) (cl (A t))) t :=
    fun t ht => by
      have h := deriv_snd_fst (hP t ht)
      simpa only [flowF, l, max_eq_left ht, C, E, A] using h
  have hdA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (cl (C t)) (cl (E t)) (cl (A t))) t :=
    fun t ht => deriv_snd_snd (hP t ht)
  have hC00 : C 0 = C0 := by simp only [C, hP0]
  have hE00 : E 0 = E0 := by simp only [E, hP0]
  have hA00 : A 0 = A0 := by simp only [A, hP0]
  -- the six faces: the clamped field never pushes out
  have wC0 : ∀ t, 0 ≤ t → 0 ≤ C t := by
    refine floor_stays C _ hdC (by rw [hC00]; exact hC0) ?_
    intro t _ h
    show 0 ≤ exoC α γ (cl (C t)) (cl (E t)) (cl (A t))
    rw [cl_of_neg _ h]
    unfold exoC
    simp
  have wC1 : ∀ t, 0 ≤ t → 0 ≤ 1 - C t := by
    refine floor_stays (fun s => 1 - C s) (fun s => 0 - exoC α γ (cl (C s)) (cl (E s))
      (cl (A s))) (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hdC t ht))
      (by show 0 ≤ 1 - C 0; rw [hC00]; linarith) ?_
    intro t _ h
    have h2 : 1 - C t < 0 := h
    have h' : 1 < C t := by linarith
    change 0 ≤ 0 - exoC α γ (cl (C t)) (cl (E t)) (cl (A t))
    rw [cl_of_gt _ h']
    unfold exoC
    nlinarith [mul_nonneg hγ (cl_mem (E t)).1]
  have wE0 : ∀ t, 0 ≤ t → 0 ≤ E t := by
    refine floor_stays E _ hdE (by rw [hE00]; exact hE0) ?_
    intro t _ h
    show 0 ≤ exoE β δ (lam t) (cl (E t)) (cl (A t))
    rw [cl_of_neg _ h]
    unfold exoE
    simp
  have wE1 : ∀ t, 0 ≤ t → 0 ≤ 1 - E t := by
    refine floor_stays (fun s => 1 - E s) (fun s => 0 - exoE β δ (lam s) (cl (E s)) (cl (A s)))
      (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hdE t ht))
      (by show 0 ≤ 1 - E 0; rw [hE00]; linarith) ?_
    intro t ht h
    have h2 : 1 - E t < 0 := h
    have h' : 1 < E t := by linarith
    change 0 ≤ 0 - exoE β δ (lam t) (cl (E t)) (cl (A t))
    rw [cl_of_gt _ h']
    unfold exoE
    nlinarith [hβlam t ht]
  have wA0 : ∀ t, 0 ≤ t → 0 ≤ A t := by
    refine floor_stays A _ hdA (by rw [hA00]; exact hA0) ?_
    intro t _ h
    show 0 ≤ exoA η (cl (C t)) (cl (E t)) (cl (A t))
    rw [cl_of_neg _ h]
    unfold exoA
    have hm : max (cl (E t) - cl (C t)) 0 ≤ 1 :=
      max_le (by linarith [(cl_mem (E t)).2, (cl_mem (C t)).1]) zero_le_one
    nlinarith [mul_nonneg hη (sub_nonneg.2 hm)]
  have wA1 : ∀ t, 0 ≤ t → 0 ≤ 1 - A t := by
    refine floor_stays (fun s => 1 - A s) (fun s => 0 - exoA η (cl (C s)) (cl (E s))
      (cl (A s))) (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hdA t ht))
      (by show 0 ≤ 1 - A 0; rw [hA00]; linarith) ?_
    intro t _ h
    have h2 : 1 - A t < 0 := h
    have h' : 1 < A t := by linarith
    change 0 ≤ 0 - exoA η (cl (C t)) (cl (E t)) (cl (A t))
    rw [cl_of_gt _ h']
    unfold exoA
    nlinarith [mul_nonneg hη (le_max_right (cl (E t) - cl (C t)) 0)]
  -- in the cube the clamp does nothing, so the path follows the paper's equations
  have hin : ∀ t, 0 ≤ t → cl (C t) = C t ∧ cl (E t) = E t ∧ cl (A t) = A t := by
    intro t ht
    exact ⟨cl_of_mem _ (wC0 t ht) (by linarith [wC1 t ht]),
      cl_of_mem _ (wE0 t ht) (by linarith [wE1 t ht]),
      cl_of_mem _ (wA0 t ht) (by linarith [wA1 t ht])⟩
  refine ⟨C, E, A, hC00, hE00, hA00, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ⟨wC0 t ht, by linarith [wC1 t ht], wE0 t ht, by linarith [wE1 t ht],
      wA0 t ht, by linarith [wA1 t ht]⟩⟩
  · have h := hdC t ht
    obtain ⟨h1, h2, h3⟩ := hin t ht
    rwa [h1, h2, h3] at h
  · have h := hdE t ht
    obtain ⟨_, h2, h3⟩ := hin t ht
    rwa [h2, h3] at h
  · have h := hdA t ht
    obtain ⟨h1, h2, h3⟩ := hin t ht
    rwa [h1, h2, h3] at h

/-- Membership in the paper's unit cube. -/
def MovingCube (p : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 1

/-- The original, unclamped equations in product form. -/
def movingF (α β γ δ η : ℝ) (lam : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  (exoC α γ p.1 p.2.1 p.2.2, exoE β δ (lam t) p.2.1 p.2.2,
    exoA η p.1 p.2.1 p.2.2)

/-- Two cube-valued paths for the same continuous force agree on the finite window
if they start together. Right derivatives on the interior and at the start suffice;
only continuity is required at the right endpoint. -/
theorem path_unique_on_moving (α β γ δ η : ℝ) (lam : ℝ → ℝ) (T : ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hlc : ContinuousOn lam (Ici 0)) (hβlam : ∀ t, 0 ≤ t → 0 ≤ β * lam t)
    (P Q : ℝ → ℝ × ℝ × ℝ) (h0 : P 0 = Q 0)
    (hPc : ContinuousOn P (Icc 0 T)) (hQc : ContinuousOn Q (Icc 0 T))
    (hPd : ∀ t ∈ Ico 0 T, HasDerivWithinAt P (movingF α β γ δ η lam t (P t)) (Ici t) t)
    (hQd : ∀ t ∈ Ico 0 T, HasDerivWithinAt Q (movingF α β γ δ η lam t (Q t)) (Ici t) t)
    (hPw : ∀ t ∈ Icc 0 T, MovingCube (P t))
    (hQw : ∀ t ∈ Icc 0 T, MovingCube (Q t)) : EqOn P Q (Icc 0 T) := by
  obtain ⟨_, K, _, hFL⟩ := moving_bounds α β γ δ η lam 0 T hα hγ hδ hη
    (hlc.mono (fun _ ht => ht.1)) (fun t ht => hβlam t ht.1)
  have heq (t : ℝ) (x : ℝ × ℝ × ℝ) (hx : MovingCube x) :
      flowF α β γ δ η (lam t) x = movingF α β γ δ η lam t x := by
    obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hx
    simp only [flowF, movingF, cl_of_mem _ c0 c1, cl_of_mem _ e0 e1, cl_of_mem _ a0 a1]
  refine ODE_solution_unique_of_mem_Icc_right
    (v := fun t => flowF α β γ δ η (lam t)) (s := fun _ => Set.univ) (K := K)
    (fun t ht => (hFL t (Ico_subset_Icc_self ht)).lipschitzOnWith) hPc ?_
    (fun _ _ => Set.mem_univ _) hQc ?_ (fun _ _ => Set.mem_univ _) h0
  · intro t ht
    rw [heq t (P t) (hPw t (Ico_subset_Icc_self ht))]
    exact hPd t ht
  · intro t ht
    rw [heq t (Q t) (hQw t (Ico_subset_Icc_self ht))]
    exact hQd t ht

/-- Every finite, cube-valued path for continuous nonnegative forcing extends to
an all-forward-time cube path. Uniqueness on finite windows identifies the extension
with the original path. -/
theorem path_extends_moving (α β γ δ η : ℝ) (lam : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hlc : ContinuousOn lam (Ici 0)) (hβlam : ∀ t, 0 ≤ t → 0 ≤ β * lam t)
    (P : ℝ → ℝ × ℝ × ℝ) (hPc : ContinuousOn P (Icc 0 T))
    (hPd : ∀ t ∈ Ico 0 T, HasDerivWithinAt P (movingF α β γ δ η lam t (P t)) (Ici t) t)
    (hPw : ∀ t ∈ Icc 0 T, MovingCube (P t)) :
    ∃ Q : ℝ → ℝ × ℝ × ℝ, Q 0 = P 0 ∧
      (∀ t, 0 ≤ t → HasDerivAt Q (movingF α β γ δ η lam t (Q t)) t) ∧
      (∀ t, 0 ≤ t → MovingCube (Q t)) ∧ EqOn P Q (Icc 0 T) := by
  obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hPw 0 ⟨le_rfl, hT⟩
  obtain ⟨C, E, A, hC0, hE0, hA0, hCd, hEd, hAd, hw⟩ :=
    path_exists_moving α β γ δ η lam (P 0).1 (P 0).2.1 (P 0).2.2
      hα hγ hδ hη hlc hβlam c0 c1 e0 e1 a0 a1
  let Q : ℝ → ℝ × ℝ × ℝ := fun t => (C t, E t, A t)
  have hQ0 : Q 0 = P 0 := by simp [Q, hC0, hE0, hA0]
  have hQd : ∀ t, 0 ≤ t → HasDerivAt Q (movingF α β γ δ η lam t (Q t)) t :=
    fun t ht => (hCd t ht).prodMk ((hEd t ht).prodMk (hAd t ht))
  have hQw : ∀ t, 0 ≤ t → MovingCube (Q t) := fun t ht => hw t ht
  refine ⟨Q, hQ0, hQd, hQw, ?_⟩
  exact path_unique_on_moving α β γ δ η lam T hα hγ hδ hη hlc hβlam P Q hQ0.symm
    hPc (fun t ht => (hQd t ht.1).continuousAt.continuousWithinAt)
    hPd (fun t ht => (hQd t ht.1).hasDerivWithinAt) hPw (fun t ht => hQw t ht.1)

end PathExists
