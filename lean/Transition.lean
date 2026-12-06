import Timescales
import PathExists

/-!
# λc is a real transition

The paper's threshold λc = (δ/β)αγ/(α + γ)² (for α > γ) is where the one-self system
changes what it can end in. This file proves the pieces that make that a theorem, for the
paper's three equations (`Return.exoC`, `Return.exoE`, `Return.exoA`).

The straight-line part (Jacobian). Away from the kink E = C the equations are smooth, and
their partial derivatives are the entries of `jacW` on the wound side (E > C) and `jacH`
on the held side (E < C) (`jacW_partials`, `jacH_partials`). A stability number is a root
z of det(J − z·1) = 0, allowed to be complex.

* Asis (1, 0, 1): the numbers are −α, −βλ, −η, so every one has a negative real part,
  at every force (`asis_charpoly`, `asis_stable`).
* Let go at its upper level (0, E, 1 − E), δE(1 − E) = βλ, E ≥ 1/2: the numbers are the
  self's rate μ = α(1 − E) − γE and the two roots of z² + (δE² + η)z + ηδE(2E − 1)
  (`letgo_charpoly`). The two roots always have negative real part (`quad_stable`).
  Below λc, μ < 0 and let go is stable (`letgo_stable_below`); above λc (while let go
  still exists, βλ ≤ δ/4) μ > 0 is a real positive number and let go is unstable
  (`letgo_unstable_above`). At λc, μ = 0 and it crosses with slope
  β(α + γ)²/(δ(α − γ)) > 0 (`exchange_at_lc`, from Timescales.mu_threshold): the exchange of
  stability.
* The Eclipse branch: every resting Eclipse with C > 0 needs λ strictly below λc
  (`eclipse_strictly_below`), so nothing branches off on the far side. Along the branch
  E = α(1 − C²)/(γ + α(1 − C)) (`branch_rest`) it starts at let go's point at λc
  (`branch_start`), and for every size c₀ there is an ε so that every force in
  (λc − ε, λc) has a resting Eclipse with 0 < C < c₀ whose Jacobian has a real positive
  number: a saddle (`saddle_branch`). The branch leaves λc on the side where let go is
  still stable: the transcritical exchange is subcritical.

The two endings and the jump.
* Below λc (any α, γ): some start with C(0) > 0 has a path, and on every path from it the
  self decays to 0 at an exponential rate (`lost_start_below`); and every small kick from
  Asis, (1, E_k, 1) with E_k(α + γ) < α, comes home (Return.kick_absorbed). Both endings
  attract starts: bistability (`bistable`).
* Above λc no path with C(0) > 0 loses its self that way (`none_lost_above`).
* So, for α > γ and any force other than λc: a start that loses its self exists exactly
  when λ < λc (`lost_iff_below`). The long-run self is 0 for those starts right up to λc
  and 1 for every start just past it, with no stable resting point in between near let go:
  a discontinuous jump.

Not proved here: what happens exactly at λ = λc (there μ = 0 and the straight-line part
decides nothing), hysteresis for a force that changes in time, other resting Eclipses far
below λc, and loops at or below λc (see Cycles.lean). Lasting.lean proves the first three
as far as they go: a stable lasting Eclipse at the app's constants, hysteresis, and what
holds exactly at λc. "Stable" for let go and Asis above is about the straight-line
part; the nonlinear statements are `bistable`, `none_lost_above` and `lost_iff_below`.

In the engine: `jacobian`, `eigenvalues3`, `equilibria`, `eclipse_equilibria`,
`vanature_rate`, `lambda_c` in dynamics.py.
-/

namespace Transition

open Real Topology Filter Matrix

/-! ## The straight-line part -/

theorem quad_deriv (p q r x : ℝ) :
    HasDerivAt (fun y => p + q * y + r * y ^ 2) (q + 2 * r * x) x := by
  have h1 : HasDerivAt (fun y : ℝ => q * y) (q * 1) x := HasDerivAt.const_mul q (hasDerivAt_id x)
  have h2 : HasDerivAt (fun y : ℝ => r * y ^ 2) (r * ((2 : ℕ) * x ^ (2 - 1))) x :=
    HasDerivAt.const_mul r (hasDerivAt_pow 2 x)
  have h := (h1.const_add p).add h2
  convert h using 1
  push_cast
  ring

/-- The Jacobian on the wound side, E > C. -/
def jacW (α β γ δ η lam C E A : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![α * A * (1 - 2 * C) - γ * E, -(γ * C), α * C * (1 - C);
     0, -(β * lam) + δ * (1 - A) * (1 - 2 * E), -(δ * (1 - E) * E);
     η, -η, -η]

/-- The Jacobian on the held side, E < C. -/
def jacH (α β γ δ η lam C E A : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![α * A * (1 - 2 * C) - γ * E, -(γ * C), α * C * (1 - C);
     0, -(β * lam) + δ * (1 - A) * (1 - 2 * E), -(δ * (1 - E) * E);
     0, 0, -η]

theorem dC_dC (α γ C E A : ℝ) :
    HasDerivAt (fun c => Return.exoC α γ c E A) (α * A * (1 - 2 * C) - γ * E) C := by
  have h := quad_deriv 0 (α * A - γ * E) (-(α * A)) C
  convert h using 1
  · funext c
    unfold Return.exoC
    ring
  · ring

theorem dC_dE (α γ C E A : ℝ) : HasDerivAt (fun e => Return.exoC α γ C e A) (-(γ * C)) E := by
  have h := quad_deriv (α * A * C * (1 - C)) (-(γ * C)) 0 E
  convert h using 1
  · funext e
    unfold Return.exoC
    ring
  · ring

theorem dC_dA (α γ C E A : ℝ) :
    HasDerivAt (fun a => Return.exoC α γ C E a) (α * C * (1 - C)) A := by
  have h := quad_deriv (-(γ * E * C)) (α * C * (1 - C)) 0 A
  convert h using 1
  · funext a
    unfold Return.exoC
    ring
  · ring

theorem dE_dC (β δ lam C E A : ℝ) :
    HasDerivAt (fun _ : ℝ => Return.exoE β δ lam E A) 0 C := hasDerivAt_const C _

theorem dE_dE (β δ lam E A : ℝ) :
    HasDerivAt (fun e => Return.exoE β δ lam e A) (-(β * lam) + δ * (1 - A) * (1 - 2 * E)) E := by
  have h := quad_deriv 0 (-(β * lam) + δ * (1 - A)) (-(δ * (1 - A))) E
  convert h using 1
  · funext e
    unfold Return.exoE
    ring
  · ring

theorem dE_dA (β δ lam E A : ℝ) :
    HasDerivAt (fun a => Return.exoE β δ lam E a) (-(δ * (1 - E) * E)) A := by
  have h := quad_deriv (-β * lam * E + δ * (1 - E) * E) (-(δ * (1 - E) * E)) 0 A
  convert h using 1
  · funext a
    unfold Return.exoE
    ring
  · ring

theorem dA_dA (η C E A : ℝ) : HasDerivAt (fun a => Return.exoA η C E a) (-η) A := by
  have h := quad_deriv (η * (1 - max (E - C) 0)) (-η) 0 A
  convert h using 1
  · funext a
    unfold Return.exoA
    ring
  · ring

theorem dA_dC_wound (η C E A : ℝ) (hCE : C < E) :
    HasDerivAt (fun c => Return.exoA η c E A) η C := by
  have h := quad_deriv (η * (1 - E - A)) η 0 C
  have h' : HasDerivAt (fun c => η * (1 - E - A) + η * c + 0 * c ^ 2) η C := by
    convert h using 1
    ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hCE] with c hc
  have hm : max (E - c) 0 = E - c := max_eq_left (by simp only [Set.mem_Iio] at hc; linarith)
  unfold Return.exoA
  rw [hm]
  ring

theorem dA_dE_wound (η C E A : ℝ) (hCE : C < E) :
    HasDerivAt (fun e => Return.exoA η C e A) (-η) E := by
  have h := quad_deriv (η * (1 + C - A)) (-η) 0 E
  have h' : HasDerivAt (fun e => η * (1 + C - A) + -η * e + 0 * e ^ 2) (-η) E := by
    convert h using 1
    ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hCE] with e he
  have hm : max (e - C) 0 = e - C := max_eq_left (by simp only [Set.mem_Ioi] at he; linarith)
  unfold Return.exoA
  rw [hm]
  ring

theorem dA_dC_held (η C E A : ℝ) (hEC : E < C) :
    HasDerivAt (fun c => Return.exoA η c E A) 0 C := by
  apply (hasDerivAt_const C (η * (1 - A))).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hEC] with c hc
  have hm : max (E - c) 0 = 0 := max_eq_right (by simp only [Set.mem_Ioi] at hc; linarith)
  unfold Return.exoA
  rw [hm]
  ring

theorem dA_dE_held (η C E A : ℝ) (hEC : E < C) :
    HasDerivAt (fun e => Return.exoA η C e A) 0 E := by
  apply (hasDerivAt_const E (η * (1 - A))).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hEC] with e he
  have hm : max (e - C) 0 = 0 := max_eq_right (by simp only [Set.mem_Iio] at he; linarith)
  unfold Return.exoA
  rw [hm]
  ring

/-- On the wound side (E > C) the entries of `jacW` are the equations' partial derivatives:
row i, column j is the rate of equation i (C, E, A) in variable j (C, E, A). -/
theorem jacW_partials (α β γ δ η lam C E A : ℝ) (hCE : C < E) :
    HasDerivAt (fun c => Return.exoC α γ c E A) (jacW α β γ δ η lam C E A 0 0) C ∧
    HasDerivAt (fun e => Return.exoC α γ C e A) (jacW α β γ δ η lam C E A 0 1) E ∧
    HasDerivAt (fun a => Return.exoC α γ C E a) (jacW α β γ δ η lam C E A 0 2) A ∧
    HasDerivAt (fun _ : ℝ => Return.exoE β δ lam E A) (jacW α β γ δ η lam C E A 1 0) C ∧
    HasDerivAt (fun e => Return.exoE β δ lam e A) (jacW α β γ δ η lam C E A 1 1) E ∧
    HasDerivAt (fun a => Return.exoE β δ lam E a) (jacW α β γ δ η lam C E A 1 2) A ∧
    HasDerivAt (fun c => Return.exoA η c E A) (jacW α β γ δ η lam C E A 2 0) C ∧
    HasDerivAt (fun e => Return.exoA η C e A) (jacW α β γ δ η lam C E A 2 1) E ∧
    HasDerivAt (fun a => Return.exoA η C E a) (jacW α β γ δ η lam C E A 2 2) A := by
  simp only [jacW, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two,
    empty_val', cons_val_fin_one, head_cons, head_fin_const, tail_cons]
  exact ⟨dC_dC α γ C E A, dC_dE α γ C E A, dC_dA α γ C E A, dE_dC β δ lam C E A,
    dE_dE β δ lam E A, dE_dA β δ lam E A, dA_dC_wound η C E A hCE, dA_dE_wound η C E A hCE,
    dA_dA η C E A⟩

/-- On the held side (E < C) the entries of `jacH` are the partial derivatives. -/
theorem jacH_partials (α β γ δ η lam C E A : ℝ) (hEC : E < C) :
    HasDerivAt (fun c => Return.exoC α γ c E A) (jacH α β γ δ η lam C E A 0 0) C ∧
    HasDerivAt (fun e => Return.exoC α γ C e A) (jacH α β γ δ η lam C E A 0 1) E ∧
    HasDerivAt (fun a => Return.exoC α γ C E a) (jacH α β γ δ η lam C E A 0 2) A ∧
    HasDerivAt (fun _ : ℝ => Return.exoE β δ lam E A) (jacH α β γ δ η lam C E A 1 0) C ∧
    HasDerivAt (fun e => Return.exoE β δ lam e A) (jacH α β γ δ η lam C E A 1 1) E ∧
    HasDerivAt (fun a => Return.exoE β δ lam E a) (jacH α β γ δ η lam C E A 1 2) A ∧
    HasDerivAt (fun c => Return.exoA η c E A) (jacH α β γ δ η lam C E A 2 0) C ∧
    HasDerivAt (fun e => Return.exoA η C e A) (jacH α β γ δ η lam C E A 2 1) E ∧
    HasDerivAt (fun a => Return.exoA η C E a) (jacH α β γ δ η lam C E A 2 2) A := by
  simp only [jacH, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two,
    empty_val', cons_val_fin_one, head_cons, head_fin_const, tail_cons]
  exact ⟨dC_dC α γ C E A, dC_dE α γ C E A, dC_dA α γ C E A, dE_dC β δ lam C E A,
    dE_dE β δ lam E A, dE_dA β δ lam E A, dA_dC_held η C E A hEC, dA_dE_held η C E A hEC,
    dA_dA η C E A⟩

/-- A real matrix read as a complex one, to allow complex stability numbers. -/
def toC (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℂ := M.map (fun r => (r : ℂ))

/-- Every real 3 × 3 matrix: det(M − x·1) = −x³ + (trace) x² − m₂ x + det M. -/
theorem charpoly3 (M : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ) :
    (M - x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det
      = -x ^ 3 + (M 0 0 + M 1 1 + M 2 2) * x ^ 2
        - (M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0
            + M 1 1 * M 2 2 - M 1 2 * M 2 1) * x + M.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.sub_apply, Matrix.smul_apply]
  ring

/-- A real cubic −x³ + a₂x² + a₁x + a₀ with a₀ > 0 has a positive real root. -/
theorem cubic_pos_root (a₂ a₁ a₀ : ℝ) (h : 0 < a₀) :
    ∃ x, 0 < x ∧ -x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ = 0 := by
  set f : ℝ → ℝ := fun x => -x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ with hf
  set K : ℝ := 1 + |a₂| + |a₁| + a₀ with hK
  have hK1 : 1 ≤ K := by
    have := abs_nonneg a₂
    have := abs_nonneg a₁
    linarith
  have hfK : f K < 0 := by
    have e2 : a₂ * K ^ 2 ≤ |a₂| * K ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self a₂) (sq_nonneg K)
    have e1 : a₁ * K ≤ |a₁| * K := mul_le_mul_of_nonneg_right (le_abs_self a₁) (by linarith)
    have e1' : |a₁| * K ≤ |a₁| * K ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg a₁)
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    have e0 : a₀ ≤ a₀ * K ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hK2 h.le]
    have hKK : K ^ 3 = K * K ^ 2 := by ring
    have hsum : K ^ 3 = (1 + |a₂| + |a₁| + a₀) * K ^ 2 := by rw [hKK]
    have hpos : 0 < K ^ 2 := by positivity
    simp only [hf]
    nlinarith
  have hcont : ContinuousOn f (Set.Icc 0 K) := by
    apply Continuous.continuousOn
    simp only [hf]
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (f K) (f 0) := by
    constructor
    · exact hfK.le
    · simp only [hf]
      norm_num
      exact h.le
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (by linarith) hcont hmem
  refine ⟨x, ?_, hfx⟩
  rcases hx.1.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    rw [← heq] at hfx
    simp only [hf] at hfx
    norm_num at hfx
    linarith

/-- A matrix with det > 0 has a real positive stability number: det(M − x·1) = 0 for some
x > 0. -/
theorem pos_det_unstable (M : Matrix (Fin 3) (Fin 3) ℝ) (h : 0 < M.det) :
    ∃ x : ℝ, 0 < x ∧ (M - x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
  obtain ⟨x, hx, hr⟩ := cubic_pos_root (M 0 0 + M 1 1 + M 2 2)
    (-(M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0
      + M 1 1 * M 2 2 - M 1 2 * M 2 1)) M.det h
  refine ⟨x, hx, ?_⟩
  rw [charpoly3]
  linarith

/-- z² + Tz + D = 0 with T, D > 0: z has negative real part (Routh–Hurwitz for two). -/
theorem quad_stable (T D : ℝ) (z : ℂ) (hT : 0 < T) (hD : 0 < D)
    (h : z ^ 2 + (T : ℂ) * z + (D : ℂ) = 0) : z.re < 0 := by
  have h1 : z.re * z.re - z.im * z.im + T * z.re + D = 0 := by
    simpa [pow_two] using congrArg Complex.re h
  have h2 : z.re * z.im + z.im * z.re + T * z.im = 0 := by
    simpa [pow_two] using congrArg Complex.im h
  have h3 : z.im * (2 * z.re + T) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with hi | hr
  · rw [hi] at h1
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hc hc, mul_nonneg hT.le hc]
  · linarith

/-! ## Asis -/

/-- Asis sits on the held side; its numbers are −α, −βλ, −η. -/
theorem asis_charpoly (α β γ δ η lam : ℝ) (z : ℂ) :
    (toC (jacH α β γ δ η lam 1 0 1) - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det
      = (-(α : ℂ) - z) * (-((β : ℂ) * lam) - z) * (-(η : ℂ) - z) := by
  rw [Matrix.det_fin_three]
  simp [toC, jacH, Matrix.sub_apply, Matrix.smul_apply, -mul_eq_mul_left_iff,
    -mul_eq_mul_right_iff]
  ring

/-- Every stability number of Asis has negative real part, at every force βλ > 0. -/
theorem asis_stable (α β γ δ η lam : ℝ) (hα : 0 < α) (hη : 0 < η) (hL : 0 < β * lam)
    (z : ℂ) (hz : (toC (jacH α β γ δ η lam 1 0 1) - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0) :
    z.re < 0 := by
  rw [asis_charpoly] at hz
  rcases mul_eq_zero.mp hz with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have := congrArg Complex.re h
      simp at this
      linarith
    · have := congrArg Complex.re h
      simp at this
      nlinarith
  · have := congrArg Complex.re h
    simp at this
    linarith

/-! ## Let go -/

/-- At let go (0, E, 1 − E) with δE(1 − E) = βλ: the numbers are μ = α(1 − E) − γE and the
roots of z² + (δE² + η)z + ηδE(2E − 1). -/
theorem letgo_charpoly (α β γ δ η lam E : ℝ) (hrest : δ * E * (1 - E) = β * lam) (z : ℂ) :
    (toC (jacW α β γ δ η lam 0 E (1 - E)) - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det
      = ((α : ℂ) * (1 - E) - γ * E - z)
        * (z ^ 2 + ((δ : ℂ) * E ^ 2 + η) * z + (η : ℂ) * δ * E * (2 * E - 1)) := by
  have hc : (δ : ℂ) * E * (1 - E) = β * lam := by exact_mod_cast hrest
  rw [Matrix.det_fin_three]
  simp [toC, jacW, Matrix.sub_apply, Matrix.smul_apply]
  linear_combination (-((η : ℂ) + z) * ((α : ℂ) * (1 - E) - γ * E - z)) * hc

/-- The same in real numbers. -/
theorem letgo_charpoly_real (α β γ δ η lam E : ℝ) (hrest : δ * E * (1 - E) = β * lam) (x : ℝ) :
    (jacW α β γ δ η lam 0 E (1 - E) - x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det
      = (α * (1 - E) - γ * E - x) * (x ^ 2 + (δ * E ^ 2 + η) * x + η * δ * E * (2 * E - 1)) := by
  rw [Matrix.det_fin_three]
  simp [jacW, Matrix.sub_apply, Matrix.smul_apply]
  linear_combination (-(η + x) * (α * (1 - E) - γ * E - x)) * hrest

/-- The self's rate at let go is negative below λc and positive above, for α > γ. -/
theorem mu_sign (α β γ δ lam E : ℝ) (_hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α) (hδ : 0 < δ)
    (hE : 1 / 2 ≤ E) (hrest : δ * E * (1 - E) = β * lam) :
    (β * lam * (α + γ) ^ 2 < δ * α * γ → α * (1 - E) - γ * E < 0) ∧
    (δ * α * γ < β * lam * (α + γ) ^ 2 → 0 < α * (1 - E) - γ * E) := by
  have key : δ * α * γ - β * lam * (α + γ) ^ 2
      = δ * ((α + γ) * E - α) * ((α + γ) * E - γ) := by
    linear_combination (α + γ) ^ 2 * hrest
  have half : (α + γ) * (1 / 2) ≤ (α + γ) * E := mul_le_mul_of_nonneg_left hE (by linarith)
  have hpos : 0 < (α + γ) * E - γ := by linarith
  have hdp : 0 < δ * ((α + γ) * E - γ) := mul_pos hδ hpos
  constructor
  · intro h
    by_contra hc
    have hm : (α + γ) * E - α ≤ 0 := by linarith
    have : δ * ((α + γ) * E - α) * ((α + γ) * E - γ) ≤ 0 := by nlinarith
    linarith
  · intro h
    by_contra hc
    have hm : 0 ≤ (α + γ) * E - α := by linarith
    have : 0 ≤ δ * ((α + γ) * E - α) * ((α + γ) * E - γ) := by nlinarith
    linarith

/-- Below λc (α > γ), let go at its upper level is stable: every stability number has
negative real part. -/
theorem letgo_stable_below (α β γ δ η lam E : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α)
    (hδ : 0 < δ) (hη : 0 < η) (hE : 1 / 2 ≤ E) (hrest : δ * E * (1 - E) = β * lam)
    (hlow : β * lam * (α + γ) ^ 2 < δ * α * γ) (z : ℂ)
    (hz : (toC (jacW α β γ δ η lam 0 E (1 - E)) - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0) :
    z.re < 0 := by
  have hmu := (mu_sign α β γ δ lam E hα hγ hαγ hδ hE hrest).1 hlow
  -- E is strictly above 1/2: at 1/2 the force would be δ/4 ≥ λc
  have hE' : 1 / 2 < E := by
    rcases hE.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hrest
      have : δ * (α + γ) ^ 2 / 4 < δ * α * γ := by nlinarith
      nlinarith [mul_nonneg hδ.le (sq_nonneg (α - γ))]
  rw [letgo_charpoly α β γ δ η lam E hrest] at hz
  rcases mul_eq_zero.mp hz with h | h
  · have := congrArg Complex.re h
    simp at this
    linarith
  · have hT : 0 < δ * E ^ 2 + η := by positivity
    have hD : 0 < η * δ * E * (2 * E - 1) := by
      have : 0 < 2 * E - 1 := by linarith
      have : 0 < E := by linarith
      positivity
    exact quad_stable _ _ z hT hD (by push_cast; linear_combination h)

/-- Above λc (α > γ), while let go still exists, μ > 0 is a real positive stability number:
let go is unstable. -/
theorem letgo_unstable_above (α β γ δ η lam E : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α)
    (hδ : 0 < δ) (hE : 1 / 2 ≤ E) (hrest : δ * E * (1 - E) = β * lam)
    (hhigh : δ * α * γ < β * lam * (α + γ) ^ 2) :
    0 < α * (1 - E) - γ * E ∧
    (jacW α β γ δ η lam 0 E (1 - E)
      - (α * (1 - E) - γ * E) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
  refine ⟨(mu_sign α β γ δ lam E hα hγ hαγ hδ hE hrest).2 hhigh, ?_⟩
  rw [letgo_charpoly_real α β γ δ η lam E hrest]
  ring

/-- The exchange: at λc the self's rate at let go is 0 and crosses with positive slope
(Timescales.mu_threshold), so let go's stability number in C passes through 0 there. -/
theorem exchange_at_lc (α β γ δ : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 < β) (hδ : 0 < δ)
    (hαγ : γ < α) :
    Timescales.mu α β γ δ (δ / β * (α * γ / (α + γ) ^ 2)) = 0 ∧
    HasDerivAt (fun l => Timescales.mu α β γ δ l) (β * (α + γ) ^ 2 / (δ * (α - γ)))
      (δ / β * (α * γ / (α + γ) ^ 2)) ∧
    0 < β * (α + γ) ^ 2 / (δ * (α - γ)) :=
  Timescales.mu_threshold α β γ δ hα hγ hβ hδ hαγ

/-! ## The Eclipse branch -/

/-- Every resting Eclipse with C > 0 needs the force strictly below λc. -/
theorem eclipse_strictly_below (α β γ δ lam C E : ℝ) (hα : 0 < α) (hγ : 0 < γ)
    (hδ : 0 < δ) (hC : 0 < C) (_hCE : C ≤ E) (hE1 : E ≤ 1)
    (hrestC : α * (1 - (E - C)) * (1 - C) = γ * E)
    (hrestE : δ * (E - C) * (1 - E) = β * lam) :
    β * lam * (α + γ) ^ 2 < δ * α * γ := by
  have hu1 : 0 ≤ 1 - (E - C) := by linarith
  have hsu : α - (α + γ) * (E - C) = C * (α * (1 - (E - C)) + γ) := by
    linear_combination hrestC
  have hsu' : 0 < α - (α + γ) * (E - C) := by
    rw [hsu]
    exact mul_pos hC (by nlinarith)
  have key : (γ + α * (1 - (E - C))) * (δ * α * γ - β * lam * (α + γ) ^ 2)
      = δ * (α - (α + γ) * (E - C))
          * (α * (α + γ) * (E - C) ^ 2 - α * γ * (E - C) + γ * (α + γ)) := by
    linear_combination (-δ * (α + γ) ^ 2 * (E - C)) * hrestC
      + ((γ + α * (1 - (E - C))) * (α + γ) ^ 2) * hrestE
  have hD : 0 < γ + α * (1 - (E - C)) := by nlinarith
  have hQ : 0 < α * (α + γ) * (E - C) ^ 2 - α * γ * (E - C) + γ * (α + γ) := by
    have q1 : 0 ≤ α * (α + γ) * (E - C) ^ 2 :=
      mul_nonneg (mul_nonneg hα.le (by linarith)) (sq_nonneg _)
    have q2 : 0 ≤ α * γ * (1 - (E - C)) := mul_nonneg (mul_nonneg hα.le hγ.le) hu1
    have q3 : 0 < γ * γ := mul_pos hγ hγ
    nlinarith
  have hR : 0 < δ * (α - (α + γ) * (E - C))
      * (α * (α + γ) * (E - C) ^ 2 - α * γ * (E - C) + γ * (α + γ)) :=
    mul_pos (mul_pos hδ hsu') hQ
  by_contra hc
  have : (γ + α * (1 - (E - C))) * (δ * α * γ - β * lam * (α + γ) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hD.le (by linarith)
  linarith

/-- The determinant at a resting Eclipse (E > C, A = 1 − E + C):
det J = C E δ η R(C, E). -/
noncomputable def detR (α γ C E : ℝ) : ℝ :=
  2 * C ^ 2 * α - 4 * C * E * α + C * α + 2 * E ^ 2 * α - 2 * E * α - E * γ + α + γ

theorem eclipse_det (α β γ δ η lam C E : ℝ)
    (hrestC : α * (1 - (E - C)) * (1 - C) = γ * E)
    (hrestE : δ * (E - C) * (1 - E) = β * lam) :
    (jacW α β γ δ η lam C E (1 - E + C)).det = C * E * δ * η * detR α γ C E := by
  rw [Matrix.det_fin_three]
  simp [jacW, detR]
  linear_combination
    (-η * (-(δ * (E - C) * E)) - η * δ * E * (1 - E)
      - η * (δ * (E - C) * (1 - E) - β * lam)) * hrestC
    + (-η * (-(α * (1 - E + C) * C)) - α * C * (1 - C) * η) * hrestE

/-- The branch: E as a function of C. -/
noncomputable def ebr (α γ C : ℝ) : ℝ := α * (1 - C ^ 2) / (γ + α * (1 - C))

/-- The branch's force level βλ as a function of C. -/
noncomputable def lbr (α γ δ C : ℝ) : ℝ := δ * (ebr α γ C - C) * (1 - ebr α γ C)

theorem branch_rest (α γ C : ℝ) (hd : γ + α * (1 - C) ≠ 0) :
    α * (1 - (ebr α γ C - C)) * (1 - C) = γ * ebr α γ C := by
  unfold ebr
  field_simp
  ring

/-- The branch starts at let go's point at λc: C = 0, E = α/(α + γ), βλ = δαγ/(α + γ)². -/
theorem branch_start (α γ δ : ℝ) (hα : 0 < α) (hγ : 0 < γ) :
    ebr α γ 0 = α / (α + γ) ∧ lbr α γ δ 0 = δ * α * γ / (α + γ) ^ 2 := by
  have hs : α + γ ≠ 0 := by linarith
  have h1 : ebr α γ 0 = α / (α + γ) := by
    unfold ebr
    congr 1 <;> ring
  refine ⟨h1, ?_⟩
  unfold lbr
  rw [h1]
  field_simp
  ring

theorem ebr_cont (α γ : ℝ) (hα : 0 < α) (hγ : 0 < γ) :
    ContinuousOn (ebr α γ) (Set.Icc 0 1) := by
  have he : ebr α γ = fun C => (α * (1 - C ^ 2)) / (γ + α * (1 - C)) := rfl
  rw [he]
  have hf : ContinuousOn (fun C : ℝ => α * (1 - C ^ 2)) (Set.Icc 0 1) := by fun_prop
  have hg : ContinuousOn (fun C : ℝ => γ + α * (1 - C)) (Set.Icc 0 1) := by fun_prop
  refine hf.div hg ?_
  intro x hx
  have : 0 < γ + α * (1 - x) := by nlinarith [hx.2]
  exact this.ne'

/-- Near λc, on the side below it, there is a resting Eclipse with a small self, and it is a
saddle: its Jacobian has a real positive stability number. For every size c₀ > 0 there is an
ε > 0 that works for every force in (λc − ε, λc). -/
theorem saddle_branch (α β γ δ η : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η)
    (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ ε, 0 < ε ∧ ∀ lam, δ * α * γ / (α + γ) ^ 2 - ε < β * lam →
      β * lam < δ * α * γ / (α + γ) ^ 2 →
      ∃ C E A, 0 < C ∧ C < c₀ ∧ C < E ∧ E < 1 ∧ 0 < A ∧ A < 1 ∧
        Return.exoC α γ C E A = 0 ∧ Return.exoE β δ lam E A = 0 ∧ Return.exoA η C E A = 0 ∧
        0 < (jacW α β γ δ η lam C E A).det ∧
        ∃ x : ℝ, 0 < x ∧
          (jacW α β γ δ η lam C E A - x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
  have hs : 0 < α + γ := by linarith
  obtain ⟨he0, hl0⟩ := branch_start α γ δ hα hγ
  -- continuity at 0 of the three things that must stay positive
  have hden : ∀ x : ℝ, x ≤ 1 → 0 < γ + α * (1 - x) := fun x hx => by nlinarith
  have hcont0 : ContinuousAt (ebr α γ) 0 := by
    have he : ebr α γ = fun C => (α * (1 - C ^ 2)) / (γ + α * (1 - C)) := rfl
    rw [he]
    have hf : ContinuousAt (fun C : ℝ => α * (1 - C ^ 2)) 0 := by fun_prop
    have hg : ContinuousAt (fun C : ℝ => γ + α * (1 - C)) 0 := by fun_prop
    exact hf.div hg (hden 0 (by norm_num)).ne'
  have hR0 : 0 < detR α γ 0 (ebr α γ 0) := by
    rw [he0]
    unfold detR
    have key : (2 * 0 ^ 2 * α - 4 * 0 * (α / (α + γ)) * α + 0 * α + 2 * (α / (α + γ)) ^ 2 * α
        - 2 * (α / (α + γ)) * α - α / (α + γ) * γ + α + γ)
        = (α ^ 3 + 2 * α * γ ^ 2 + γ ^ 3) / (α + γ) ^ 2 := by
      field_simp
      ring
    rw [key]
    positivity
  have hE0lt : ebr α γ 0 < 1 := by
    rw [he0, div_lt_one hs]
    linarith
  have hE0pos : 0 < ebr α γ 0 := by
    rw [he0]
    positivity
  have ev1 : ∀ᶠ x in 𝓝 (0 : ℝ), x < ebr α γ x :=
    (continuousAt_id).eventually_lt hcont0 hE0pos
  have ev2 : ∀ᶠ x in 𝓝 (0 : ℝ), ebr α γ x < 1 :=
    hcont0.eventually_lt continuousAt_const hE0lt
  have hRc : ContinuousAt (fun x => detR α γ x (ebr α γ x)) 0 := by
    unfold detR
    have := hcont0
    fun_prop
  have ev3 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < detR α γ x (ebr α γ x) :=
    continuousAt_const.eventually_lt hRc hR0
  obtain ⟨c₁, hc₁, hball⟩ := Metric.eventually_nhds_iff.mp (ev1.and (ev2.and ev3))
  set c : ℝ := min (c₀ / 2) (min (c₁ / 2) (1 / 2)) with hc
  have hcpos : 0 < c := by positivity
  have hcc₀ : c < c₀ := by
    have := min_le_left (c₀ / 2) (min (c₁ / 2) (1 / 2))
    linarith
  have hcc₁ : c < c₁ := by
    have := min_le_right (c₀ / 2) (min (c₁ / 2) (1 / 2))
    have := min_le_left (c₁ / 2) (1 / 2)
    linarith
  have hc1 : c ≤ 1 / 2 := by
    have := min_le_right (c₀ / 2) (min (c₁ / 2) (1 / 2))
    have := min_le_right (c₁ / 2) (1 / 2)
    linarith
  have good : ∀ x, 0 ≤ x → x ≤ c →
      x < ebr α γ x ∧ ebr α γ x < 1 ∧ 0 < detR α γ x (ebr α γ x) := by
    intro x hx0 hxc
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
    linarith
  -- the force level at c is below λc
  obtain ⟨gc1, gc2, -⟩ := good c hcpos.le le_rfl
  have hlc : lbr α γ δ c < δ * α * γ / (α + γ) ^ 2 := by
    have h := eclipse_strictly_below α 1 γ δ (lbr α γ δ c) c (ebr α γ c) hα hγ hδ hcpos gc1.le
      gc2.le (branch_rest α γ c (hden c (by linarith)).ne') (by unfold lbr; ring)
    rw [lt_div_iff₀ (by positivity)]
    linarith
  refine ⟨δ * α * γ / (α + γ) ^ 2 - lbr α γ δ c, by linarith, ?_⟩
  intro lam hlo hhi
  -- the intermediate value theorem on [0, c]
  have hcont : ContinuousOn (lbr α γ δ) (Set.Icc 0 c) := by
    have he : ContinuousOn (ebr α γ) (Set.Icc 0 c) :=
      (ebr_cont α γ hα hγ).mono (Set.Icc_subset_Icc le_rfl (by linarith))
    unfold lbr
    fun_prop
  have hmem : β * lam ∈ Set.Icc (lbr α γ δ c) (lbr α γ δ 0) := by
    rw [hl0]
    constructor <;> linarith
  obtain ⟨C, hC, hCl⟩ := intermediate_value_Icc' hcpos.le hcont hmem
  have hC0 : 0 < C := by
    rcases hC.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, hl0] at hCl
      linarith
  obtain ⟨g1, g2, g3⟩ := good C hC.1 hC.2
  set E := ebr α γ C with hEdef
  have hrestC := branch_rest α γ C (hden C (by linarith [hC.2])).ne'
  have hrestE : δ * (E - C) * (1 - E) = β * lam := by
    rw [← hCl]
    unfold lbr
    ring
  refine ⟨C, E, 1 - E + C, hC0, by linarith [hC.2], g1, g2, by linarith, by linarith,
    ?_, ?_, ?_, ?_⟩
  · have : Return.exoC α γ C E (1 - E + C) = C * (α * (1 - (E - C)) * (1 - C) - γ * E) := by
      unfold Return.exoC
      ring
    rw [this, hrestC, sub_self, mul_zero]
  · have : Return.exoE β δ lam E (1 - E + C) = E * (δ * (E - C) * (1 - E) - β * lam) := by
      unfold Return.exoE
      ring
    rw [this, hrestE, sub_self, mul_zero]
  · have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
    unfold Return.exoA
    rw [hm]
    ring
  · have hdet := eclipse_det α β γ δ η lam C E hrestC hrestE
    have hdp : 0 < (jacW α β γ δ η lam C E (1 - E + C)).det := by
      rw [hdet]
      have : 0 < E := by linarith
      positivity
    exact ⟨hdp, pos_det_unstable _ hdp⟩

/-! ## The two endings, and the jump -/

/-- Below λc (any α, γ), some start with a self, C(0) > 0, has a path, and on every path from
it the self decays to 0 at a fixed exponential rate. -/
theorem lost_start_below (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam)
    (hlow : (γ < α → β * lam * (α + γ) ^ 2 < δ * α * γ) ∧ (α ≤ γ → 4 * (β * lam) < δ)) :
    ∃ C0 E0 A0 r : ℝ, 0 < C0 ∧ C0 ≤ 1 ∧ 0 ≤ E0 ∧ E0 ≤ 1 ∧ 0 ≤ A0 ∧ A0 ≤ 1 ∧ 0 < r ∧
      (∃ C E A : ℝ → ℝ, C 0 = C0 ∧ E 0 = E0 ∧ A 0 = A0 ∧
        (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t) ∧
        (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t) ∧
        (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)) ∧
      ∀ C E A : ℝ → ℝ, C 0 = C0 → E 0 = E0 → A 0 = A0 →
        (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t) →
        ∀ t, 0 ≤ t → C t ≤ C0 * exp (-r * t) := by
  obtain ⟨C0, E0, A0, hC0, hCE, hE1, hA0, hA1, hV1, hV2⟩ :=
    Return.v_exists α β γ δ lam hα hγ hδ hL hlow
  set a₀ := max A0 (1 - E0 + C0) with ha
  have ha1 : a₀ ≤ 1 := max_le hA1 (by linarith)
  refine ⟨C0, E0, A0, γ * E0 - α * a₀, hC0, by linarith, by linarith, hE1, hA0, hA1,
    by linarith, ?_, ?_⟩
  · obtain ⟨C, E, A, h0, h1, h2, hC, hE, hA, -⟩ := PathExists.path_exists α β γ δ η lam C0 E0 A0
      hα.le hγ hδ hη.le hL.le hC0.le (by linarith) (by linarith) hE1 hA0 hA1
    exact ⟨C, E, A, h0, h1, h2, hC, hE, hA⟩
  · intro C E A h0 h1 h2 hC hE hA t ht
    have hd := Return.no_return_decay α β γ δ η lam C0 E0 a₀ C E A hα.le hγ hδ hη hL.le hC hE hA
      (by rw [h1]; linarith) (by rw [h1]; exact hE1) (by rw [h0]; exact hC0.le)
      (by rw [h0]; linarith) (by rw [h2]; exact hA0) (by rw [h2]; exact hA1) ha1
      (le_max_right _ _) hV1.le hV2 (by rw [h0]) (by rw [h1])
      (by rw [h2]; exact le_max_left _ _) t ht
    rw [h0] at hd
    convert hd using 3

/-- Above λc no path with a self loses it at an exponential rate: every such path comes
home (Return.global_between), so C cannot also fall to 0. -/
theorem none_lost_above (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hno : δ * α * γ < β * lam * (α + γ) ^ 2) (hq : α ≤ γ → δ < 4 * (β * lam))
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) (r : ℝ) (hr : 0 < r) :
    ¬ ∀ t, 0 ≤ t → C t ≤ C 0 * exp (-r * t) := by
  intro hdec
  obtain ⟨s, K, T, hs, hK, hT, hW⟩ := Return.global_between α β γ δ η lam C E A hα hγ hδ hη hL
    hno hq hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
  have hw := Return.walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0.le hC10 hA10
  have hW0 : 0 ≤ (1 - C T) + K * E T + (1 - A T) := by
    obtain ⟨e0, -, a1, c1⟩ := hw T hT
    have := mul_nonneg hK e0
    linarith
  obtain ⟨T₁, hT₁, h₁⟩ := Return.eventually_below _ s (1 / 2) hW0 hs (by norm_num)
  obtain ⟨T₂, hT₂, h₂⟩ := Return.eventually_below (C 0) r (1 / 2) hC0.le hr (by norm_num)
  set t := T₁ + T₂ with htdef
  have ht : 0 ≤ t := by linarith
  have hup := hW t ht
  obtain ⟨e0, -, a1, -⟩ := hw (t + T) (by linarith)
  have hKE : 0 ≤ K * E (t + T) := mul_nonneg hK e0
  have hsmall := h₁ t (by linarith)
  have hlow := hdec (t + T) (by linarith)
  have hsmall2 := h₂ (t + T) (by linarith)
  linarith

/-- Bistability below λc: a start whose self is lost, and every small kick from Asis comes
home. Both endings attract starts. -/
theorem bistable (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam)
    (hlow : (γ < α → β * lam * (α + γ) ^ 2 < δ * α * γ) ∧ (α ≤ γ → 4 * (β * lam) < δ)) :
    (∃ C0 E0 A0 r : ℝ, 0 < C0 ∧ C0 ≤ 1 ∧ 0 ≤ E0 ∧ E0 ≤ 1 ∧ 0 ≤ A0 ∧ A0 ≤ 1 ∧ 0 < r ∧
      ∀ C E A : ℝ → ℝ, C 0 = C0 → E 0 = E0 → A 0 = A0 →
        (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t) →
        ∀ t, 0 ≤ t → C t ≤ C0 * exp (-r * t)) ∧
    (∀ Ek : ℝ, 0 ≤ Ek → Ek * (α + γ) < α → ∀ C E A : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t) →
      C 0 = 1 → E 0 = Ek → A 0 = 1 →
      ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
        (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
          ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t)) := by
  obtain ⟨C0, E0, A0, r, h1, h2, h3, h4, h5, h6, h7, -, h8⟩ :=
    lost_start_below α β γ δ η lam hα hγ hδ hη hL hlow
  refine ⟨⟨C0, E0, A0, r, h1, h2, h3, h4, h5, h6, h7, h8⟩, ?_⟩
  intro Ek hEk0 hEk C E A hC hE hA hC0 hE0 hA0
  exact Return.kick_absorbed α β γ δ η lam Ek C E A hα hγ hδ hη hL hC hE hA hC0 hE0 hA0 hEk0 hEk

/-- The transition (α > γ, positive constants, any force other than λc): a start with a self
whose every path loses that self at an exponential rate exists exactly when λ < λc. -/
theorem lost_iff_below (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α)
    (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hne : β * lam * (α + γ) ^ 2 ≠ δ * α * γ) :
    (∃ C0 E0 A0 r : ℝ, 0 < C0 ∧ C0 ≤ 1 ∧ 0 ≤ E0 ∧ E0 ≤ 1 ∧ 0 ≤ A0 ∧ A0 ≤ 1 ∧ 0 < r ∧
      (∃ C E A : ℝ → ℝ, C 0 = C0 ∧ E 0 = E0 ∧ A 0 = A0 ∧
        (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t) ∧
        (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t) ∧
        (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)) ∧
      ∀ C E A : ℝ → ℝ, C 0 = C0 → E 0 = E0 → A 0 = A0 →
        (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t) →
        ∀ t, 0 ≤ t → C t ≤ C0 * exp (-r * t))
    ↔ β * lam * (α + γ) ^ 2 < δ * α * γ := by
  constructor
  · rintro ⟨C0, E0, A0, r, h1, h2, h3, h4, h5, h6, h7, ⟨C, E, A, e0, e1, e2, hC, hE, hA⟩, h8⟩
    by_contra hc
    have hno : δ * α * γ < β * lam * (α + γ) ^ 2 := lt_of_le_of_ne (not_lt.mp hc) (Ne.symm hne)
    have := h8 C E A e0 e1 e2 hC hE hA
    rw [← e0] at this
    exact none_lost_above α β γ δ η lam C E A hα hγ.le hδ.le hη hL hno
      (fun h => absurd h (not_le.mpr hαγ)) hC hE hA (by rw [e1]; exact h3) (by rw [e1]; exact h4)
      (by rw [e0]; exact h1) (by rw [e0]; exact h2) (by rw [e2]; exact h5) (by rw [e2]; exact h6)
      r h7 this
  · intro h
    exact lost_start_below α β γ δ η lam hα hγ.le hδ.le hη hL
      ⟨fun _ => h, fun h' => absurd h' (not_le.mpr hαγ)⟩

end Transition
