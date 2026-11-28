import Mathlib

/-!
# Regions of return and no return, let go when α ≤ γ, and how long E takes to fade

The paper's Proposition 3, the second branch of λc, and its finite-tolerance bound,
for the paper's three equations (`exoC`, `exoE`, `exoA`, as in Asis.lean). In the
engine these are `in_return_r1`, `in_return_r2`, `in_no_return`, `lambda_c`,
`vanature_roots` and `t_eps_a_posteriori` in dynamics.py.

Proved here:
* a bound on the outside word's rate: wherever A ≥ A_min (A_min ≤ 1) and
  0 ≤ E ≤ 1, E' ≤ −(βλ − δ(1 − A_min)) E (`e_rate`);
* in region R1 (βλ > δ(1 − A)) the outside word falls (`r1_E_falls`);
* in region R2 (E ≤ C, δ(1 − A)(1 − E) ≤ βλ) it cannot rise, and wholeness cannot
  fall (`r2_E_holds`, `r2_A_rises`);
* in the region of no return V (A ≤ a₀, α a₀ < γ E, δ(1 − a₀)(1 − E) ≥ βλ) the self
  falls and the outside word cannot fall (`v_C_falls`, `v_E_grows`);
* let go has levels only when βλ ≤ δ/4, and then it has them exactly
  (`letgo_needs_quarter`, `letgo_level_root`); when α ≤ γ the upper level is a trap
  for any such force, so λc = δ/(4β) there (`letgo_trap_small_alpha`);
* while A stays at least A_min, E(t) ≤ E(0) e^(−r t) with r = βλ − δ(1 − A_min)
  (`decay`, `e_decay`), so E is below ε from t = ln(E(0)/ε)/r on: the a posteriori
  finite-tolerance bound (`t_eps_bound`, `t_eps_a_posteriori`).

Not proved here: that a path in R1 or R2 goes on to reach Asis, and the kicks out of
Asis (Proposition 3 (c), (d)); the engine checks these by running (paper.py). The a
priori bound is the same bound with A_min = A(0): it holds while A stays at least
A(0), which the engine's runs confirm.
-/

namespace Regions

open Real Topology Filter

def exoC (α γ C E A : ℝ) : ℝ := α * A * C * (1 - C) - γ * E * C
def exoE (β δ lam E A : ℝ) : ℝ := -β * lam * E + δ * (1 - A) * (1 - E) * E
def exoA (η C E A : ℝ) : ℝ := η * (1 - max (E - C) 0 - A)

/-! ## Signs in the regions -/

/-- Where A ≥ A_min and 0 ≤ E ≤ 1, the outside word's rate is at most
−(βλ − δ(1 − A_min)) E. -/
theorem e_rate (β δ lam E A Amin : ℝ) (hδ : 0 ≤ δ) (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (hA : Amin ≤ A) (hAmin : Amin ≤ 1) :
    exoE β δ lam E A ≤ -(β * lam - δ * (1 - Amin)) * E := by
  have h1 : 0 ≤ (1 - E) * E := mul_nonneg (by linarith) hE0
  have h2 : (1 - A) * ((1 - E) * E) ≤ (1 - Amin) * ((1 - E) * E) :=
    mul_le_mul_of_nonneg_right (by linarith) h1
  have h3 : (1 - Amin) * ((1 - E) * E) ≤ (1 - Amin) * E :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hδ
  unfold exoE
  nlinarith [h4]

/-- In R1 the outside word falls. -/
theorem r1_E_falls (β δ lam E A : ℝ) (hδ : 0 ≤ δ) (hE0 : 0 < E) (hE1 : E ≤ 1) (hA1 : A ≤ 1)
    (hR1 : δ * (1 - A) < β * lam) : exoE β δ lam E A < 0 := by
  have h := e_rate β δ lam E A A hδ hE0.le hE1 le_rfl hA1
  have h2 : 0 < (β * lam - δ * (1 - A)) * E := mul_pos (by linarith) hE0
  linarith

/-- In R2 the outside word cannot rise. -/
theorem r2_E_holds (β δ lam E A : ℝ) (hE0 : 0 ≤ E) (hR2 : δ * (1 - A) * (1 - E) ≤ β * lam) :
    exoE β δ lam E A ≤ 0 := by
  have h : 0 ≤ E * (β * lam - δ * (1 - A) * (1 - E)) := mul_nonneg hE0 (by linarith)
  unfold exoE
  nlinarith [h]

/-- With the outside word no higher than the self (E ≤ C), wholeness cannot fall. -/
theorem r2_A_rises (η C E A : ℝ) (hη : 0 ≤ η) (hEC : E ≤ C) (hA1 : A ≤ 1) :
    0 ≤ exoA η C E A := by
  have hmax : max (E - C) 0 = 0 := max_eq_right (by linarith)
  unfold exoA
  rw [hmax]
  exact mul_nonneg hη (by linarith)

/-- In V the self falls. -/
theorem v_C_falls (α γ C E A a₀ : ℝ) (hα : 0 ≤ α) (hC0 : 0 < C) (hA0 : 0 ≤ A)
    (hAa : A ≤ a₀) (hV : α * a₀ < γ * E) : exoC α γ C E A < 0 := by
  have h1 : 0 ≤ α * A * C := mul_nonneg (mul_nonneg hα hA0) hC0.le
  have h2 : 0 ≤ α * (a₀ - A) := mul_nonneg hα (by linarith)
  have hb : α * A * (1 - C) - γ * E < 0 := by nlinarith
  have he : exoC α γ C E A = C * (α * A * (1 - C) - γ * E) := by
    unfold exoC
    ring
  rw [he]
  exact mul_neg_of_pos_of_neg hC0 hb

/-- In V the outside word cannot fall. -/
theorem v_E_grows (β δ lam E A a₀ : ℝ) (hδ : 0 ≤ δ) (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (hAa : A ≤ a₀) (hV : β * lam ≤ δ * (1 - a₀) * (1 - E)) : 0 ≤ exoE β δ lam E A := by
  have h1 : 0 ≤ δ * (a₀ - A) * (1 - E) := mul_nonneg (mul_nonneg hδ (by linarith)) (by linarith)
  have hb : 0 ≤ δ * (1 - A) * (1 - E) - β * lam := by nlinarith
  have he : exoE β δ lam E A = E * (δ * (1 - A) * (1 - E) - β * lam) := by
    unfold exoE
    ring
  rw [he]
  exact mul_nonneg hE0 hb

/-! ## Let go, and the second branch of λc -/

/-- Let go has a level (δ E (1 − E) = βλ) only when βλ ≤ δ/4. -/
theorem letgo_needs_quarter (β δ lam E : ℝ) (hδ : 0 ≤ δ) (h : δ * E * (1 - E) = β * lam) :
    4 * (β * lam) ≤ δ := by
  nlinarith [mul_nonneg hδ (sq_nonneg (2 * E - 1))]

/-- And then it has one: E = (1 + √(1 − 4βλ/δ))/2, the upper level. -/
theorem letgo_level_root (β δ lam : ℝ) (hδ : 0 < δ) (h : 4 * (β * lam) ≤ δ) :
    δ * ((1 + Real.sqrt (1 - 4 * (β * lam) / δ)) / 2)
      * (1 - (1 + Real.sqrt (1 - 4 * (β * lam) / δ)) / 2) = β * lam := by
  have hx : 0 ≤ 1 - 4 * (β * lam) / δ := by
    rw [sub_nonneg, div_le_one hδ]
    exact h
  have hs := Real.sq_sqrt hx
  have hδ' : δ ≠ 0 := hδ.ne'
  have hd : δ * (4 * (β * lam) / δ) = 4 * (β * lam) := by
    field_simp
  linear_combination (-δ / 4) * hs + (1 / 4) * hd

/-- When α ≤ γ, at the upper level (E ≥ 1/2) the self's growth rate α(1 − E) − γE is
never positive: let go is a trap for every force that has a level, so λc = δ/(4β). -/
theorem letgo_trap_small_alpha (α γ E : ℝ) (hα : 0 ≤ α) (hαγ : α ≤ γ) (hE : 1 / 2 ≤ E) :
    α * (1 - E) - γ * E ≤ 0 := by
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - E ≤ E) hα,
    mul_le_mul_of_nonneg_right hαγ (by linarith : (0 : ℝ) ≤ E)]

/-! ## How long the outside word takes to fade -/

/-- Anything that shrinks at rate s is below its start times e^(−s t) (as in Settle.lean). -/
theorem decay (W W' : ℝ → ℝ) (s : ℝ) (hW : ∀ t, 0 ≤ t → HasDerivAt W (W' t) t)
    (hdec : ∀ t, 0 ≤ t → W' t ≤ -s * W t) (t : ℝ) (ht : 0 ≤ t) :
    W t ≤ W 0 * exp (-s * t) := by
  have hg : ∀ x, 0 ≤ x → HasDerivAt (fun x => W x * exp (s * x))
      (W' x * exp (s * x) + W x * (exp (s * x) * s)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => s * x) s x := by
      simpa using (hasDerivAt_id x).const_mul s
    exact (hW x hx).mul h1.exp
  have hanti : AntitoneOn (fun x => W x * exp (s * x)) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => W' x * exp (s * x) + W x * (exp (s * x) * s)) (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hg x (le_of_lt hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      show W' x * exp (s * x) + W x * (exp (s * x) * s) ≤ 0
      have h := hdec x (le_of_lt hx)
      have he := exp_pos (s * x)
      nlinarith [h, he]
  have h0 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [mul_zero, exp_zero, mul_one] at h0
  have hx : exp (s * t) * exp (-s * t) = 1 := by
    rw [← exp_add, show s * t + -s * t = 0 by ring, exp_zero]
  calc W t = W t * exp (s * t) * exp (-s * t) := by rw [mul_assoc, hx, mul_one]
    _ ≤ W 0 * exp (-s * t) := mul_le_mul_of_nonneg_right h0 (exp_pos _).le


/-- So while A stays at least A_min, E(t) ≤ E(0) e^(−r t) with r = βλ − δ(1 − A_min). -/
theorem e_decay (β δ lam Amin : ℝ) (E A : ℝ → ℝ) (hδ : 0 ≤ δ) (hAmin : Amin ≤ 1)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hbox : ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ 1 ∧ Amin ≤ A t) (t : ℝ) (ht : 0 ≤ t) :
    E t ≤ E 0 * exp (-(β * lam - δ * (1 - Amin)) * t) :=
  decay E (fun t => exoE β δ lam (E t) (A t)) (β * lam - δ * (1 - Amin)) hE
    (fun t ht => e_rate β δ lam (E t) (A t) Amin hδ (hbox t ht).1 (hbox t ht).2.1
      (hbox t ht).2.2 hAmin) t ht

/-- From t = ln(E(0)/ε)/r on, E(0) e^(−r t) is at most ε. -/
theorem t_eps_bound (r E0 ε t : ℝ) (hr : 0 < r) (hE0 : 0 < E0) (hε : 0 < ε)
    (ht : Real.log (E0 / ε) / r ≤ t) : E0 * exp (-r * t) ≤ ε := by
  have hE0' : E0 ≠ 0 := hE0.ne'
  have h1 : Real.log (E0 / ε) ≤ t * r := (div_le_iff₀ hr).mp ht
  have h2 : exp (-r * t) ≤ exp (-Real.log (E0 / ε)) := Real.exp_le_exp.mpr (by linarith)
  have h3 : exp (-Real.log (E0 / ε)) = ε / E0 := by
    rw [Real.exp_neg, Real.exp_log (div_pos hE0 hε), inv_div]
  calc E0 * exp (-r * t) ≤ E0 * (ε / E0) := by
        rw [← h3]
        exact mul_le_mul_of_nonneg_left h2 hE0.le
    _ = ε := by field_simp

/-- The a posteriori finite-tolerance bound: E is below ε from t = ln(E(0)/ε)/r on. -/
theorem t_eps_a_posteriori (β δ lam Amin ε : ℝ) (E A : ℝ → ℝ) (hδ : 0 ≤ δ) (hAmin : Amin ≤ 1)
    (hr : 0 < β * lam - δ * (1 - Amin)) (hE0 : 0 < E 0) (hε : 0 < ε)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hbox : ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ 1 ∧ Amin ≤ A t) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : Real.log (E 0 / ε) / (β * lam - δ * (1 - Amin)) ≤ t) : E t ≤ ε :=
  (e_decay β δ lam Amin E A hδ hAmin hE hbox t ht0).trans
    (t_eps_bound _ (E 0) ε t hr hE0 hε ht)

end Regions
