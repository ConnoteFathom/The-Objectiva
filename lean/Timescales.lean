import Return

/-!
# Proposition 4: the time scales near the threshold

The paper marks Proposition 4 as an estimate. This file proves the parts of it that can
be stated exactly.

(a) α ≤ γ, λc = δ/(4β). The two let-go levels merge at E = 1/2 there (`levels_merge`). Write
βλ = δ/4 + δσ², so σ² = (β/δ)(λ − λc). On the let-go line A = 1 − E the outside word follows
the bottleneck equation E' = −δE((E − 1/2)² + σ²) (`normal_form`). Along it the phase
arctan((E − 1/2)/σ) falls at rate exactly δσE (`bottleneck_phase`), so passing from
E = 1/2 + w to 1/2 − w takes a time T with δσ·lo·T ≤ 2 arctan(w/σ) ≤ δσ·hi·T, where lo, hi
bound E on the way (`bottleneck_passage`). As λ → λc, 2 arctan(w/σ) → π, so T grows like
σ^(−1), that is (λ − λc)^(−1/2), the paper's exponent −1/2. Near the bottleneck the self
cannot grow: its rate is at most (α − γ)/2 + αC (`bottleneck_c_rate`).

(b) α > γ. The Vanature level E₂(λ) = (1 + √(1 − 4βλ/δ))/2 and the self's rate there,
μ(λ) = α(1 − E₂) − γE₂. μ(λc) = 0 and its slope at λc is β(α + γ)²/(δ(α − γ)) > 0
(`mu_threshold`): a transcritical crossing, as the paper says. A self that grows at most at
rate m (`c_rate_box` gives m = αa − γe in the box A ≤ a, E ≥ e around the Vanature point)
needs at least ln(c*/c)/m to grow from c to c* (`slow_growth`, `vanature_delay`). Near λc,
m is close to μ, which is small, so the delay grows like ln(1/c)/μ.

Not proved: that generic paths are not slowed when α > γ. That is a claim about almost every
start and stays an engine check.
-/

namespace Timescales

/-- The rate of e^(c x). -/
theorem exp_rate (c u : ℝ) : HasDerivAt (fun x => Real.exp (c * x)) (Real.exp (c * u) * c) u := by
  have hd := ((hasDerivAt_id' u).const_mul c).exp
  simpa using hd

/-- (a) At βλ = δ/4 the two let-go levels δE(1 − E) = βλ merge at E = 1/2. -/
theorem levels_merge (δ E : ℝ) (hδ : 0 < δ) : δ * E * (1 - E) = δ / 4 ↔ E = 1 / 2 := by
  constructor
  · intro h
    have h1 : δ * (E - 1 / 2) ^ 2 = 0 := by linarith
    have h2 : (E - 1 / 2) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h1 with h3 | h3
      · exact absurd h3 hδ.ne'
      · exact h3
    have h3 := (pow_eq_zero_iff two_ne_zero).1 h2
    linarith
  · rintro rfl
    ring

/-- (a) On the let-go line A = 1 − E, with βλ = δ/4 + δσ², the outside word follows the
bottleneck equation E' = −δE((E − 1/2)² + σ²). -/
theorem normal_form (β δ lam σ E : ℝ) (hσ : β * lam = δ / 4 + δ * σ ^ 2) :
    Return.exoE β δ lam E (1 - E) = -δ * E * ((E - 1 / 2) ^ 2 + σ ^ 2) := by
  unfold Return.exoE
  linear_combination (-E) * hσ

/-- The bottleneck phase arctan((E − 1/2)/σ). -/
noncomputable def phase (σ : ℝ) (E : ℝ → ℝ) : ℝ → ℝ := fun x => Real.arctan ((E x - 1 / 2) / σ)

/-- (a) Along the bottleneck equation the phase falls at rate exactly δσE. -/
theorem bottleneck_phase (δ σ : ℝ) (E : ℝ → ℝ) (t : ℝ) (hσ : 0 < σ)
    (hE : HasDerivAt E (-δ * E t * ((E t - 1 / 2) ^ 2 + σ ^ 2)) t) :
    HasDerivAt (phase σ E) (-(δ * σ * E t)) t := by
  have h1 : HasDerivAt (fun x => (E x - 1 / 2) / σ)
      ((-δ * E t * ((E t - 1 / 2) ^ 2 + σ ^ 2)) / σ) t :=
    (hE.sub_const (1 / 2)).div_const σ
  have h2 := h1.arctan
  have hd : (E t - 1 / 2) ^ 2 + σ ^ 2 ≠ 0 := by positivity
  have hd' : σ ^ 2 + (E t - 1 / 2) ^ 2 ≠ 0 := by positivity
  have hs : σ ≠ 0 := hσ.ne'
  unfold phase
  convert h2 using 1
  field_simp
  ring

/-- (a) The passage through the bottleneck, from E = 1/2 + w to 1/2 − w, takes a time T with
δσ·lo·T ≤ 2 arctan(w/σ) ≤ δσ·hi·T, when lo ≤ E ≤ hi on the way. -/
theorem bottleneck_passage (δ σ w lo hi T : ℝ) (E : ℝ → ℝ) (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (hT : 0 ≤ T)
    (hE : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (-δ * E t * ((E t - 1 / 2) ^ 2 + σ ^ 2)) t)
    (hb : ∀ t ∈ Set.Icc 0 T, lo ≤ E t ∧ E t ≤ hi)
    (h0 : E 0 = 1 / 2 + w) (h1 : E T = 1 / 2 - w) :
    δ * σ * lo * T ≤ 2 * Real.arctan (w / σ) ∧ 2 * Real.arctan (w / σ) ≤ δ * σ * hi * T := by
  have hφ : ∀ t ∈ Set.Icc 0 T, HasDerivAt (phase σ E) (-(δ * σ * E t)) t :=
    fun t ht => bottleneck_phase δ σ E t hσ (hE t ht)
  have hdiff : phase σ E 0 - phase σ E T = 2 * Real.arctan (w / σ) := by
    simp only [phase, h0, h1]
    have e1 : (1 / 2 + w - 1 / 2) / σ = w / σ := by ring
    have e2 : (1 / 2 - w - 1 / 2) / σ = -(w / σ) := by ring
    rw [e1, e2, Real.arctan_neg]
    ring
  have hδσ : 0 ≤ δ * σ := mul_nonneg hδ hσ.le
  -- the phase plus δσ·hi·x never falls
  have dhi : ∀ x ∈ Set.Icc 0 T, HasDerivAt (fun x => phase σ E x + δ * σ * hi * x)
      (δ * σ * (hi - E x)) x := fun x hx =>
    ((hφ x hx).add ((hasDerivAt_id' x).const_mul (δ * σ * hi))).congr_deriv (by ring)
  have mhi : MonotoneOn (fun x => phase σ E x + δ * σ * hi * x) (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun x hx => (dhi x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dhi x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => mul_nonneg hδσ (sub_nonneg.2 (hb x (interior_subset hx)).2))
  -- the phase plus δσ·lo·x never rises
  have dlo : ∀ x ∈ Set.Icc 0 T, HasDerivAt (fun x => phase σ E x + δ * σ * lo * x)
      (-(δ * σ * (E x - lo))) x := fun x hx =>
    ((hφ x hx).add ((hasDerivAt_id' x).const_mul (δ * σ * lo))).congr_deriv (by ring)
  have mlo : AntitoneOn (fun x => phase σ E x + δ * σ * lo * x) (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun x hx => (dlo x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dlo x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => neg_nonpos.2 (mul_nonneg hδσ (sub_nonneg.2 (hb x (interior_subset hx)).1)))
  have k1 : phase σ E 0 + δ * σ * hi * 0 ≤ phase σ E T + δ * σ * hi * T :=
    mhi (Set.left_mem_Icc.2 hT) (Set.right_mem_Icc.2 hT) hT
  have k2 : phase σ E T + δ * σ * lo * T ≤ phase σ E 0 + δ * σ * lo * 0 :=
    mlo (Set.left_mem_Icc.2 hT) (Set.right_mem_Icc.2 hT) hT
  constructor <;> linarith

/-- (a) Near the bottleneck (E ≥ 1/2) with α ≤ γ, the self grows at most at rate
(α − γ)/2 + αC, so it does not grow while C is small. -/
theorem bottleneck_c_rate (α γ C E A : ℝ) (hα : 0 ≤ α) (hαγ : α ≤ γ) (hE : 1 / 2 ≤ E)
    (hC0 : 0 ≤ C) (hA0 : 0 ≤ A) (hA : A ≤ 1 - E + C) :
    Return.exoC α γ C E A ≤ ((α - γ) / 2 + α * C) * C := by
  unfold Return.exoC
  have k1 := mul_nonneg (mul_nonneg (mul_nonneg hα hA0) hC0) hC0
  have k2 : α * A * C ≤ α * (1 - E + C) * C :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hα) hC0
  have k3 : 0 ≤ (α + γ) * (E - 1 / 2) * C :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hC0
  linarith

/-- (b) The Vanature level E₂(λ) = (1 + √(1 − 4βλ/δ))/2. -/
noncomputable def e2 (β δ lam : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * β * lam / δ)) / 2

/-- (b) The self's rate at the Vanature level, μ(λ) = α(1 − E₂) − γE₂. -/
noncomputable def mu (α β γ δ lam : ℝ) : ℝ := α * (1 - e2 β δ lam) - γ * e2 β δ lam

/-- (b) E₂ is a let-go level: δE₂(1 − E₂) = βλ. -/
theorem e2_level (β δ lam : ℝ) (hδ : δ ≠ 0) (hq : 0 ≤ 1 - 4 * β * lam / δ) :
    δ * e2 β δ lam * (1 - e2 β δ lam) = β * lam := by
  have hs := Real.sq_sqrt hq
  unfold e2
  have h : δ * ((1 + Real.sqrt (1 - 4 * β * lam / δ)) / 2) *
      (1 - (1 + Real.sqrt (1 - 4 * β * lam / δ)) / 2)
      = δ * (1 - Real.sqrt (1 - 4 * β * lam / δ) ^ 2) / 4 := by ring
  rw [h, hs]
  field_simp
  ring

/-- (b) The slope of E₂ in λ: −β/(δ√(1 − 4βλ/δ)). -/
theorem e2_deriv (β δ lam : ℝ) (hq : 0 < 1 - 4 * β * lam / δ) :
    HasDerivAt (fun l => e2 β δ l) (-(β / (δ * Real.sqrt (1 - 4 * β * lam / δ)))) lam := by
  have h1 : HasDerivAt (fun l => 1 - 4 * β * l / δ) (-(4 * β / δ)) lam := by
    have h := (((hasDerivAt_id' lam).const_mul (4 * β)).div_const δ).const_sub 1
    convert h using 1
    ring
  have h2 := ((h1.sqrt hq.ne').const_add 1).div_const 2
  unfold e2
  convert h2 using 1
  ring

/-- (b) The slope of μ in λ: β(α + γ)/(δ√(1 − 4βλ/δ)). -/
theorem mu_deriv (α β γ δ lam : ℝ) (hq : 0 < 1 - 4 * β * lam / δ) :
    HasDerivAt (fun l => mu α β γ δ l)
      (β * (α + γ) / (δ * Real.sqrt (1 - 4 * β * lam / δ))) lam := by
  have hm := ((e2_deriv β δ lam hq).const_mul (α + γ)).const_sub α
  have hf : (fun l => mu α β γ δ l) = (fun l => α - (α + γ) * e2 β δ l) := by
    funext l
    unfold mu
    ring
  rw [hf]
  convert hm using 1
  ring

/-- (b) At λc = (δ/β)αγ/(α + γ)², 1 − 4βλc/δ = ((α − γ)/(α + γ))². -/
theorem q_threshold (α β γ δ : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 < β) (hδ : 0 < δ) :
    1 - 4 * β * (δ / β * (α * γ / (α + γ) ^ 2)) / δ = ((α - γ) / (α + γ)) ^ 2 := by
  have hb : β ≠ 0 := hβ.ne'
  have hd : δ ≠ 0 := hδ.ne'
  have hs : α + γ ≠ 0 := by linarith
  field_simp
  ring

/-- (b) α > γ: μ(λc) = 0, and μ crosses 0 there with slope β(α + γ)²/(δ(α − γ)) > 0. -/
theorem mu_threshold (α β γ δ : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 < β) (hδ : 0 < δ)
    (hαγ : γ < α) :
    mu α β γ δ (δ / β * (α * γ / (α + γ) ^ 2)) = 0 ∧
    HasDerivAt (fun l => mu α β γ δ l) (β * (α + γ) ^ 2 / (δ * (α - γ)))
      (δ / β * (α * γ / (α + γ) ^ 2)) ∧
    0 < β * (α + γ) ^ 2 / (δ * (α - γ)) := by
  have hq := q_threshold α β γ δ hα hγ hβ hδ
  have hs : α + γ ≠ 0 := by linarith
  have hd : δ ≠ 0 := hδ.ne'
  have hg : α - γ ≠ 0 := by linarith
  have hr : Real.sqrt (1 - 4 * β * (δ / β * (α * γ / (α + γ) ^ 2)) / δ) = (α - γ) / (α + γ) := by
    rw [hq, Real.sqrt_sq]
    exact div_nonneg (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold mu e2
    rw [hr]
    field_simp
    ring
  · have hpos : 0 < 1 - 4 * β * (δ / β * (α * γ / (α + γ) ^ 2)) / δ := by
      rw [hq]
      exact pow_pos (div_pos (by linarith) (by linarith)) 2
    have h := mu_deriv α β γ δ _ hpos
    rw [hr] at h
    convert h using 1
    field_simp
    ring
  · exact div_pos (mul_pos hβ (pow_pos (by linarith) 2)) (mul_pos hδ (by linarith))

/-- (b) In the box A ≤ a, E ≥ e the self grows at most at rate αa − γe. -/
theorem c_rate_box (α γ a e C E A : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (hA0 : 0 ≤ A) (hA : A ≤ a) (hE : e ≤ E) :
    Return.exoC α γ C E A ≤ (α * a - γ * e) * C := by
  unfold Return.exoC
  have h1 : A * (1 - C) ≤ a := by nlinarith
  have k1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hα hC0)
  have k2 : γ * e * C ≤ γ * E * C :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hγ) hC0
  linarith

/-- (b) A self that grows at most at rate m on [0, T] stays below C(0)e^(mT). -/
theorem slow_growth (m T : ℝ) (C C' : ℝ → ℝ) (hT : 0 ≤ T)
    (hC : ∀ t ∈ Set.Icc 0 T, HasDerivAt C (C' t) t)
    (hle : ∀ t ∈ Set.Icc 0 T, C' t ≤ m * C t) :
    C T ≤ C 0 * Real.exp (m * T) := by
  have hd : ∀ x ∈ Set.Icc 0 T, HasDerivAt (fun x => C x * Real.exp (-m * x))
      ((C' x - m * C x) * Real.exp (-m * x)) x := fun x hx =>
    ((hC x hx).mul (exp_rate (-m) x)).congr_deriv (by ring)
  have ha : AntitoneOn (fun x => C x * Real.exp (-m * x)) (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => by
        show (C' x - m * C x) * Real.exp (-m * x) ≤ 0
        have h1 := hle x (interior_subset hx)
        have h2 := Real.exp_pos (-m * x)
        nlinarith)
  have k : C T * Real.exp (-m * T) ≤ C 0 * Real.exp (-m * 0) :=
    ha (Set.left_mem_Icc.2 hT) (Set.right_mem_Icc.2 hT) hT
  rw [mul_zero, Real.exp_zero, mul_one] at k
  have he : Real.exp (-m * T) * Real.exp (m * T) = 1 := by
    rw [← Real.exp_add]
    simp
  calc C T = C T * (Real.exp (-m * T) * Real.exp (m * T)) := by rw [he, mul_one]
    _ = C T * Real.exp (-m * T) * Real.exp (m * T) := by ring
    _ ≤ C 0 * Real.exp (m * T) := mul_le_mul_of_nonneg_right k (Real.exp_pos _).le

/-- (b) So growing from C(0) = c to c* takes at least ln(c*/c)/m. -/
theorem vanature_delay (m T cs : ℝ) (C C' : ℝ → ℝ) (hm : 0 < m) (hT : 0 ≤ T)
    (hC : ∀ t ∈ Set.Icc 0 T, HasDerivAt C (C' t) t)
    (hle : ∀ t ∈ Set.Icc 0 T, C' t ≤ m * C t)
    (hc : 0 < C 0) (hcs : 0 < cs) (hreach : cs ≤ C T) :
    Real.log (cs / C 0) / m ≤ T := by
  have h := slow_growth m T C C' hT hC hle
  have h1 : cs / C 0 ≤ Real.exp (m * T) := by
    rw [div_le_iff₀ hc]
    linarith
  have h2 := Real.log_le_log (div_pos hcs hc) h1
  rw [Real.log_exp] at h2
  rw [div_le_iff₀ hm]
  linarith

end Timescales
