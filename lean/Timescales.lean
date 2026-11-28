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

(a), full path. The let-go line is not followed exactly by the full path, so the delay is
also proved for it: above λc, a path whose self stays at most d keeps 1 − A > E − d once it
starts there (`bottleneck_strip`); there E falls no faster than δE((E − 1/2)² + σ² + d)
(`bottleneck_slow_e`), so crossing from 1/2 + w to 1/2 − w takes at least
2 arctan(w/s)/(δ s hi) with s² = σ² + d (`bottleneck_delay`).

That a path is not slowed when it does not pass the bottleneck or the Vanature point is
`Soundness.not_slowed`: the time to the ε-box never grows as the force rises, so it is at
most its value at λc.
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

/-- The phase arctan((E − 1/2)/σ) for any path E: its rate is σE′/((E − 1/2)² + σ²). -/
theorem phase_rate (σ : ℝ) (E : ℝ → ℝ) (E' t : ℝ) (hσ : 0 < σ) (hE : HasDerivAt E E' t) :
    HasDerivAt (phase σ E) (σ * E' / ((E t - 1 / 2) ^ 2 + σ ^ 2)) t := by
  have h1 : HasDerivAt (fun x => (E x - 1 / 2) / σ) (E' / σ) t :=
    (hE.sub_const (1 / 2)).div_const σ
  have h2 := h1.arctan
  have hd : (E t - 1 / 2) ^ 2 + σ ^ 2 ≠ 0 := by positivity
  have hd' : σ ^ 2 + (E t - 1 / 2) ^ 2 ≠ 0 := by positivity
  have hs : σ ≠ 0 := hσ.ne'
  unfold phase
  convert h2 using 1
  field_simp
  ring

/-- (a), full path: above λc = δ/(4β) a path whose self stays at most d keeps
1 − A > E − d (the slow strip) once it starts there. -/
theorem bottleneck_strip (β δ η lam σ d T : ℝ) (C E A : ℝ → ℝ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hd : 0 ≤ d) (hlam : β * lam = δ / 4 + δ * σ ^ 2)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ 1)
    (hCd : ∀ t, 0 ≤ t → t ≤ T → C t ≤ d) (h0 : E 0 - d < 1 - A 0) :
    ∀ t, 0 ≤ t → t ≤ T → E t - d < 1 - A t := by
  intro t ht htT
  have hEc : ContinuousOn E (Set.Ici 0) := fun x hx => (hE x hx).continuousAt.continuousWithinAt
  have hk : ContinuousOn (fun x => -(η + δ * E x * (1 - E x))) (Set.Ici 0) :=
    (continuousOn_const.add ((continuousOn_const.mul hEc).mul (continuousOn_const.sub hEc))).neg
  have hf : ∀ x, 0 ≤ x → HasDerivAt (fun x => 1 - A x - E x + d)
      (-Return.exoA η (C x) (E x) (A x) - Return.exoE β δ lam (E x) (A x)) x :=
    fun x hx => ((((hA x hx).const_sub 1).sub (hE x hx)).add_const d)
  have hge : ∀ x, 0 ≤ x → x ≤ t → -(η + δ * E x * (1 - E x)) * (1 - A x - E x + d)
      ≤ -Return.exoA η (C x) (E x) (A x) - Return.exoE β δ lam (E x) (A x) := by
    intro x hx hxt
    obtain ⟨e0, e1⟩ := hw x hx
    have hC := hCd x hx (hxt.trans htT)
    have m1 := mul_le_mul_of_nonneg_left (le_max_left (E x - C x) 0) hη.le
    have m2 := mul_nonneg hη.le (sub_nonneg.2 hC)
    have q : δ * E x * (1 - E x) ≤ δ / 4 := by
      have := mul_nonneg hδ (sq_nonneg (E x - 1 / 2))
      linarith
    have p1 := mul_nonneg (mul_nonneg hδ hd) (sub_nonneg.2 e1)
    have p2 := mul_nonneg hδ (sq_nonneg σ)
    have m3 : 0 ≤ E x * (β * lam - δ * E x * (1 - E x) + δ * d * (1 - E x)) :=
      mul_nonneg e0 (by linarith)
    unfold Return.exoA Return.exoE
    linarith
  have h := Return.stays_pos_upto (fun x => 1 - A x - E x + d)
    (fun x => -Return.exoA η (C x) (E x) (A x) - Return.exoE β δ lam (E x) (A x))
    (fun x => -(η + δ * E x * (1 - E x))) t ht hf hk hge (by show 0 < 1 - A 0 - E 0 + d; linarith)
  have h' : 0 < 1 - A t - E t + d := h
  linarith

/-- (a), full path: in the slow strip the outside word falls no faster than
δE((E − 1/2)² + σ² + d). -/
theorem bottleneck_slow_e (β δ lam σ d E A : ℝ) (hδ : 0 ≤ δ) (hd : 0 ≤ d) (hE0 : 0 ≤ E)
    (hE1 : E ≤ 1) (hlam : β * lam = δ / 4 + δ * σ ^ 2) (hs : E - d ≤ 1 - A) :
    -δ * E * ((E - 1 / 2) ^ 2 + σ ^ 2 + d) ≤ Return.exoE β δ lam E A := by
  unfold Return.exoE
  have k1 : 0 ≤ δ * E * (1 - E) * ((1 - A) - (E - d)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hδ hE0) (sub_nonneg.2 hE1)) (by linarith)
  have k2 : 0 ≤ δ * E * d * E := mul_nonneg (mul_nonneg (mul_nonneg hδ hE0) hd) hE0
  have k3 : β * lam * E = (δ / 4 + δ * σ ^ 2) * E := by rw [hlam]
  linarith

/-- (a), full path: the delay. A path that crosses the bottleneck from E = 1/2 + w down to
1/2 − w in the slow strip, with E ≤ hi and its self at most d on the way, takes at least
2 arctan(w/s)/(δ s hi), where s² = σ² + d. With d small next to σ², this grows like
σ^(−1), that is (λ − λc)^(−1/2). -/
theorem bottleneck_delay (β δ η lam σ s d w hi T : ℝ) (C E A : ℝ → ℝ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hd : 0 ≤ d) (hs : 0 < s) (hss : s ^ 2 = σ ^ 2 + d) (hT : 0 ≤ T)
    (hlam : β * lam = δ / 4 + δ * σ ^ 2)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ 1)
    (hCd : ∀ t, 0 ≤ t → t ≤ T → C t ≤ d) (hstart : E 0 - d < 1 - A 0)
    (hhi : ∀ t, 0 ≤ t → t ≤ T → E t ≤ hi)
    (h0 : E 0 = 1 / 2 + w) (h1 : E T = 1 / 2 - w) :
    2 * Real.arctan (w / s) ≤ δ * s * hi * T := by
  have hstrip := bottleneck_strip β δ η lam σ d T C E A hδ hη hd hlam hE hA hw hCd hstart
  have hδs : 0 ≤ δ * s := mul_nonneg hδ hs.le
  have dhi : ∀ x ∈ Set.Icc 0 T, HasDerivAt (fun x => phase s E x + δ * s * hi * x)
      (s * Return.exoE β δ lam (E x) (A x) / ((E x - 1 / 2) ^ 2 + s ^ 2) + δ * s * hi) x :=
    fun x hx => ((phase_rate s E _ x hs (hE x hx.1)).add
      ((hasDerivAt_id' x).const_mul (δ * s * hi))).congr_deriv (by ring)
  have rate : ∀ x ∈ Set.Icc 0 T,
      0 ≤ s * Return.exoE β δ lam (E x) (A x) / ((E x - 1 / 2) ^ 2 + s ^ 2) + δ * s * hi := by
    intro x hx
    obtain ⟨e0, e1⟩ := hw x hx.1
    have hQ : 0 < (E x - 1 / 2) ^ 2 + s ^ 2 := by positivity
    have hlow := bottleneck_slow_e β δ lam σ d (E x) (A x) hδ hd e0 e1 hlam
      (hstrip x hx.1 hx.2).le
    have hQe : (E x - 1 / 2) ^ 2 + s ^ 2 = (E x - 1 / 2) ^ 2 + σ ^ 2 + d := by
      rw [hss]
      ring
    rw [← hQe] at hlow
    have k1 : -(δ * s * E x)
        ≤ s * Return.exoE β δ lam (E x) (A x) / ((E x - 1 / 2) ^ 2 + s ^ 2) := by
      rw [le_div_iff₀ hQ]
      have := mul_le_mul_of_nonneg_left hlow hs.le
      linarith
    have k2 := mul_le_mul_of_nonneg_left (hhi x hx.1 hx.2) hδs
    linarith
  have mhi : MonotoneOn (fun x => phase s E x + δ * s * hi * x) (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun x hx => (dhi x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dhi x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => rate x (interior_subset hx))
  have k : phase s E 0 + δ * s * hi * 0 ≤ phase s E T + δ * s * hi * T :=
    mhi (Set.left_mem_Icc.2 hT) (Set.right_mem_Icc.2 hT) hT
  have hdiff : phase s E 0 - phase s E T = 2 * Real.arctan (w / s) := by
    simp only [phase, h0, h1]
    have e1 : (1 / 2 + w - 1 / 2) / s = w / s := by ring
    have e2 : (1 / 2 - w - 1 / 2) / s = -(w / s) := by ring
    rw [e1, e2, Real.arctan_neg]
    ring
  linarith

/-- The strip condition for the upper bound, at one level E: ηκ ≥ δE(1 − (1 − E)κ)(1 + 2κ(E − 1/2)).
It holds on a small enough window around E = 1/2 for any κ above 2δ/(4η + δ), the slope of
the slow curve. -/
def stripOK (δ η κ E : ℝ) : Prop :=
  δ * E * (1 - (1 - E) * κ) * (1 + 2 * κ * (E - 1 / 2)) ≤ η * κ

/-- (a), full path, from above: while E stays in [lo, hi] and the strip condition holds there,
a path that starts with 1 − A − E < κ((E − 1/2)² + σ²) keeps it: wholeness does not lag far
behind the outside word. -/
theorem strip_up (β δ η lam σ κ lo hi T : ℝ) (C E A : ℝ → ℝ) (hη : 0 < η)
    (hlam : β * lam = δ / 4 + δ * σ ^ 2)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hC : ∀ t, 0 ≤ t → 0 ≤ C t) (hE0 : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hwin : ∀ t, 0 ≤ t → t ≤ T → lo ≤ E t ∧ E t ≤ hi)
    (hok : ∀ e, lo ≤ e → e ≤ hi → stripOK δ η κ e)
    (h0 : 1 - A 0 - E 0 < κ * ((E 0 - 1 / 2) ^ 2 + σ ^ 2)) :
    ∀ t, 0 ≤ t → t ≤ T → 1 - A t - E t < κ * ((E t - 1 / 2) ^ 2 + σ ^ 2) := by
  intro t ht htT
  have hEc : ContinuousOn E (Set.Ici 0) := fun x hx => (hE x hx).continuousAt.continuousWithinAt
  have hk : ContinuousOn
      (fun x => -(η + (1 + 2 * κ * (E x - 1 / 2)) * δ * E x * (1 - E x))) (Set.Ici 0) := by
    have h1 : ContinuousOn (fun x => (1 + 2 * κ * (E x - 1 / 2)) * δ * E x * (1 - E x))
        (Set.Ici 0) :=
      (((continuousOn_const.add (continuousOn_const.mul (hEc.sub continuousOn_const))).mul
        continuousOn_const).mul hEc).mul (continuousOn_const.sub hEc)
    exact (continuousOn_const.add h1).neg
  have hf : ∀ x, 0 ≤ x → HasDerivAt
      (fun x => κ * ((E x - 1 / 2) ^ 2 + σ ^ 2) - (1 - A x - E x))
      (κ * (2 * (E x - 1 / 2) * Return.exoE β δ lam (E x) (A x)) -
        (-Return.exoA η (C x) (E x) (A x) - Return.exoE β δ lam (E x) (A x))) x := by
    intro x hx
    have hs := (hE x hx).sub_const (1 / 2)
    have h2 : HasDerivAt (fun x => (E x - 1 / 2) * (E x - 1 / 2) + σ ^ 2)
        (2 * (E x - 1 / 2) * Return.exoE β δ lam (E x) (A x)) x :=
      ((hs.mul hs).add_const (σ ^ 2)).congr_deriv (by ring)
    have hfun : (fun x => (E x - 1 / 2) ^ 2 + σ ^ 2)
        = (fun x => (E x - 1 / 2) * (E x - 1 / 2) + σ ^ 2) := by
      funext y
      ring
    have hq : HasDerivAt (fun x => (E x - 1 / 2) ^ 2 + σ ^ 2)
        (2 * (E x - 1 / 2) * Return.exoE β δ lam (E x) (A x)) x := by
      rw [hfun]
      exact h2
    exact (hq.const_mul κ).sub (((hA x hx).const_sub 1).sub (hE x hx))
  have hge : ∀ x, 0 ≤ x → x ≤ t →
      -(η + (1 + 2 * κ * (E x - 1 / 2)) * δ * E x * (1 - E x)) *
        (κ * ((E x - 1 / 2) ^ 2 + σ ^ 2) - (1 - A x - E x))
      ≤ κ * (2 * (E x - 1 / 2) * Return.exoE β δ lam (E x) (A x)) -
        (-Return.exoA η (C x) (E x) (A x) - Return.exoE β δ lam (E x) (A x)) := by
    intro x hx hxt
    obtain ⟨hlo, hhi⟩ := hwin x hx (hxt.trans htT)
    have hm : max (E x - C x) 0 ≤ E x := max_le (by linarith [hC x hx]) (hE0 x hx)
    have s1 := mul_nonneg hη.le (sub_nonneg.2 hm)
    have hok' : δ * E x * (1 - (1 - E x) * κ) * (1 + 2 * κ * (E x - 1 / 2)) ≤ η * κ :=
      hok (E x) hlo hhi
    have s2 := mul_nonneg (add_nonneg (sq_nonneg (E x - 1 / 2)) (sq_nonneg σ))
      (sub_nonneg.2 hok')
    have key : κ * (2 * (E x - 1 / 2) * Return.exoE β δ lam (E x) (A x)) -
          (-Return.exoA η (C x) (E x) (A x) - Return.exoE β δ lam (E x) (A x)) -
        -(η + (1 + 2 * κ * (E x - 1 / 2)) * δ * E x * (1 - E x)) *
          (κ * ((E x - 1 / 2) ^ 2 + σ ^ 2) - (1 - A x - E x))
        = η * (E x - max (E x - C x) 0) + ((E x - 1 / 2) ^ 2 + σ ^ 2) *
          (η * κ - δ * E x * (1 - (1 - E x) * κ) * (1 + 2 * κ * (E x - 1 / 2))) := by
      unfold Return.exoA Return.exoE
      linear_combination (-(E x) * (1 + 2 * κ * (E x - 1 / 2))) * hlam
    linarith
  have h := Return.stays_pos_upto (fun x => κ * ((E x - 1 / 2) ^ 2 + σ ^ 2) - (1 - A x - E x))
    (fun x => κ * (2 * (E x - 1 / 2) * Return.exoE β δ lam (E x) (A x)) -
      (-Return.exoA η (C x) (E x) (A x) - Return.exoE β δ lam (E x) (A x)))
    (fun x => -(η + (1 + 2 * κ * (E x - 1 / 2)) * δ * E x * (1 - E x))) t ht hf hk hge
    (by show 0 < κ * ((E 0 - 1 / 2) ^ 2 + σ ^ 2) - (1 - A 0 - E 0); linarith)
  have h' : 0 < κ * ((E t - 1 / 2) ^ 2 + σ ^ 2) - (1 - A t - E t) := h
  linarith

/-- (a), full path, from above: in that strip the outside word falls at least at
δ·lo·r((E − 1/2)² + σ²), when E ≥ lo and 1 − (1 − E)κ ≥ r. -/
theorem bottleneck_fast_e (β δ lam σ κ lo r E A : ℝ) (hδ : 0 ≤ δ) (hlo : lo ≤ E) (hlo0 : 0 ≤ lo)
    (hE1 : E ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ 1 - (1 - E) * κ)
    (hlam : β * lam = δ / 4 + δ * σ ^ 2)
    (hs : 1 - A - E ≤ κ * ((E - 1 / 2) ^ 2 + σ ^ 2)) :
    Return.exoE β δ lam E A ≤ -(δ * lo * r * ((E - 1 / 2) ^ 2 + σ ^ 2)) := by
  unfold Return.exoE
  have hE0 : 0 ≤ E := hlo0.trans hlo
  have hQ : 0 ≤ (E - 1 / 2) ^ 2 + σ ^ 2 := by positivity
  have k1 : 0 ≤ δ * E * (1 - E) * (κ * ((E - 1 / 2) ^ 2 + σ ^ 2) - (1 - A - E)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hδ hE0) (sub_nonneg.2 hE1)) (by linarith)
  have k2 : 0 ≤ δ * ((E - 1 / 2) ^ 2 + σ ^ 2) * (E * (1 - (1 - E) * κ) - lo * r) := by
    have h1 : lo * r ≤ E * r := mul_le_mul_of_nonneg_right hlo hr0
    have h2 : E * r ≤ E * (1 - (1 - E) * κ) := mul_le_mul_of_nonneg_left hr hE0
    exact mul_nonneg (mul_nonneg hδ hQ) (by linarith)
  have k3 : β * lam * E = (δ / 4 + δ * σ ^ 2) * E := by rw [hlam]
  linarith

/-- (a), full path, from above: the crossing time is at most 2 arctan(w/σ)/(δσ·lo·r). A path
that starts at E = 1/2 + w in the strip, and is still in [lo, hi] = [1/2 − w, 1/2 + w] at time
T, has δσ·lo·r·T ≤ 2 arctan(w/σ). With `bottleneck_delay` this pins the delay at order
σ^(−1), (λ − λc)^(−1/2), from both sides; as w shrinks, lo·r tends to 2η/(4η + δ), the true
constant of the full path. -/
theorem bottleneck_upper (β δ η lam σ κ w r T : ℝ) (C E A : ℝ → ℝ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hσ : 0 < σ) (hT : 0 ≤ T) (hw : w ≤ 1 / 2) (hr0 : 0 ≤ r)
    (hlam : β * lam = δ / 4 + δ * σ ^ 2)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hC : ∀ t, 0 ≤ t → 0 ≤ C t) (hE0 : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hwin : ∀ t, 0 ≤ t → t ≤ T → 1 / 2 - w ≤ E t ∧ E t ≤ 1 / 2 + w)
    (hok : ∀ e, 1 / 2 - w ≤ e → e ≤ 1 / 2 + w → stripOK δ η κ e)
    (hr : ∀ e, 1 / 2 - w ≤ e → e ≤ 1 / 2 + w → r ≤ 1 - (1 - e) * κ)
    (hstart : 1 - A 0 - E 0 < κ * ((E 0 - 1 / 2) ^ 2 + σ ^ 2)) (h0 : E 0 = 1 / 2 + w) :
    δ * σ * (1 / 2 - w) * r * T ≤ 2 * Real.arctan (w / σ) := by
  have hstrip := strip_up β δ η lam σ κ (1 / 2 - w) (1 / 2 + w) T C E A hη hlam hE hA hC hE0
    hwin hok hstart
  have hlo0 : 0 ≤ 1 / 2 - w := by linarith
  have dlo : ∀ x ∈ Set.Icc 0 T, HasDerivAt (fun x => phase σ E x + δ * σ * (1 / 2 - w) * r * x)
      (σ * Return.exoE β δ lam (E x) (A x) / ((E x - 1 / 2) ^ 2 + σ ^ 2) +
        δ * σ * (1 / 2 - w) * r) x :=
    fun x hx => ((phase_rate σ E _ x hσ (hE x hx.1)).add
      ((hasDerivAt_id' x).const_mul (δ * σ * (1 / 2 - w) * r))).congr_deriv (by ring)
  have rate : ∀ x ∈ Set.Icc 0 T, σ * Return.exoE β δ lam (E x) (A x) /
      ((E x - 1 / 2) ^ 2 + σ ^ 2) + δ * σ * (1 / 2 - w) * r ≤ 0 := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := hwin x hx.1 hx.2
    have hQ : 0 < (E x - 1 / 2) ^ 2 + σ ^ 2 := by positivity
    have hfast := bottleneck_fast_e β δ lam σ κ (1 / 2 - w) r (E x) (A x) hδ hlo hlo0
      (by linarith) hr0 (hr (E x) hlo hhi) hlam (hstrip x hx.1 hx.2).le
    have k1 : σ * Return.exoE β δ lam (E x) (A x) / ((E x - 1 / 2) ^ 2 + σ ^ 2)
        ≤ -(δ * σ * (1 / 2 - w) * r) := by
      rw [div_le_iff₀ hQ]
      have := mul_le_mul_of_nonneg_left hfast hσ.le
      linarith
    linarith
  have mlo : AntitoneOn (fun x => phase σ E x + δ * σ * (1 / 2 - w) * r * x) (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun x hx => (dlo x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dlo x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => rate x (interior_subset hx))
  have k : phase σ E T + δ * σ * (1 / 2 - w) * r * T
      ≤ phase σ E 0 + δ * σ * (1 / 2 - w) * r * 0 :=
    mlo (Set.left_mem_Icc.2 hT) (Set.right_mem_Icc.2 hT) hT
  have hT0 : Real.arctan (-(w / σ)) ≤ phase σ E T := by
    simp only [phase]
    apply Real.arctan_strictMono.monotone
    have hs : σ ≠ 0 := hσ.ne'
    rw [le_div_iff₀ hσ]
    have := (hwin T hT le_rfl).1
    have e : -(w / σ) * σ = -w := by field_simp
    linarith
  have hP0 : phase σ E 0 = Real.arctan (w / σ) := by
    simp only [phase, h0]
    congr 1
    ring
  rw [Real.arctan_neg] at hT0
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
  · exact div_pos (mul_pos hβ (pow_pos (by linarith) 2)) (mul_pos hδ (by linarith))

/-- (b) In the box A ≤ a, E ≥ e the self grows at most at rate αa − γe. -/
theorem c_rate_box (α γ a e C E A : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hC0 : 0 ≤ C)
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
