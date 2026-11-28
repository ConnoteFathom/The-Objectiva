import Return

/-!
# Hypothesis 1 (b), (c): the late-time rates

Near Asis the paper says the outside word fades at rate βλ and the gap to a full self,
1 − C, closes at rate min(α, βλ). This file proves both, for a path in the cube under a
constant force, once it is close to Asis in the way `Return.lean` shows a path reaches it:
1 − A ≤ M e^(−st) and 1 − C ≤ M e^(−st) from some time on (shift the clock to that time).

(b) E(0) e^(−βλt) ≤ E(t) ≤ E(0) e^κ e^(−βλt), with κ = δM/s. So E fades at exactly βλ.

(c) 1 − C(t) is at least (1 − C(0)) e^(−αt), and at least ν(e^(−βλt) − e^(−αt)) with
ν(α − βλ) = γ c E(0) when C stays at least c. It is at most
e^(κ₂(1 − e^(−st))) · ((1 − C(0)) e^(−αt) + ν'(e^(−βλt) − e^(−αt))), with κ₂ s = 2αM and
ν'(α − βλ) = γK when E ≤ K e^(−βλt). Both sides go like e^(−min(α, βλ)t). C stays at least
C(0) e^(−μ), with μ βλ = γK (`c_floor`), which gives the c.

Each proof compares the path with an explicit solution of a simpler equation, using
`Return.stays_nonneg`: a gap whose rate is at least k(t) times itself stays at least 0.
-/

namespace Rates

/-- The rate of e^(c x). -/
theorem d_exp (c u : ℝ) : HasDerivAt (fun x => Real.exp (c * x)) (Real.exp (c * u) * c) u := by
  have hd := ((hasDerivAt_id' u).const_mul c).exp
  simpa using hd

/-- The rate of κ (1 − e^(−s x)). -/
theorem d_bump (κ s u : ℝ) :
    HasDerivAt (fun x => κ * (1 - Real.exp (-s * x))) (κ * (s * Real.exp (-s * u))) u :=
  (((d_exp (-s) u).const_sub 1).const_mul κ).congr_deriv (by ring)

/-- Hypothesis 1 (b), below: E(t) ≥ E(0) e^(−βλt). -/
theorem e_lower (β δ lam : ℝ) (E A : ℝ → ℝ) (hδ : 0 ≤ δ)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1) :
    ∀ t, 0 ≤ t → E 0 * Real.exp (-(β * lam) * t) ≤ E t := by
  intro t ht
  have hf : ∀ u, 0 ≤ u → HasDerivAt (fun x => E x - E 0 * Real.exp (-(β * lam) * x))
      (Return.exoE β δ lam (E u) (A u) - E 0 * (Real.exp (-(β * lam) * u) * -(β * lam))) u :=
    fun u hu => (hE u hu).sub ((d_exp (-(β * lam)) u).const_mul (E 0))
  have hge : ∀ u, 0 ≤ u → -(β * lam) * (E u - E 0 * Real.exp (-(β * lam) * u))
      ≤ Return.exoE β δ lam (E u) (A u) - E 0 * (Real.exp (-(β * lam) * u) * -(β * lam)) := by
    intro u hu
    obtain ⟨e0, e1, -, a1⟩ := hw u hu
    have hp : 0 ≤ δ * (1 - A u) * (1 - E u) * E u :=
      mul_nonneg (mul_nonneg (mul_nonneg hδ (sub_nonneg.2 a1)) (sub_nonneg.2 e1)) e0
    unfold Return.exoE
    linarith
  have h : 0 ≤ E t - E 0 * Real.exp (-(β * lam) * t) :=
    Return.stays_nonneg (fun x => E x - E 0 * Real.exp (-(β * lam) * x))
    (fun u => Return.exoE β δ lam (E u) (A u) - E 0 * (Real.exp (-(β * lam) * u) * -(β * lam)))
    (fun _ => -(β * lam)) hf continuousOn_const hge (by simp) t ht
  linarith

/-- Hypothesis 1 (b), above: with 1 − A ≤ M e^(−st) and κ s = δ M,
E(t) ≤ E(0) e^κ e^(−βλt). -/
theorem e_upper (β δ lam M s κ : ℝ) (E A : ℝ → ℝ) (hδ : 0 ≤ δ) (hκ0 : 0 ≤ κ)
    (hκ : κ * s = δ * M)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hAm : ∀ t, 0 ≤ t → 1 - A t ≤ M * Real.exp (-s * t)) :
    ∀ t, 0 ≤ t → E t ≤ E 0 * Real.exp κ * Real.exp (-(β * lam) * t) := by
  intro t ht
  have hlin : ∀ u, HasDerivAt (fun x => -(β * lam) * x) (-(β * lam)) u := fun u => by
    simpa using (hasDerivAt_id' u).const_mul (-(β * lam))
  have hI : ∀ u, HasDerivAt (fun x => -(β * lam) * x + κ * (1 - Real.exp (-s * x)))
      (-(β * lam) + κ * (s * Real.exp (-s * u))) u := fun u => (hlin u).add (d_bump κ s u)
  have hf : ∀ u, 0 ≤ u →
      HasDerivAt (fun x => E 0 * Real.exp (-(β * lam) * x + κ * (1 - Real.exp (-s * x))) - E x)
        (E 0 * (Real.exp (-(β * lam) * u + κ * (1 - Real.exp (-s * u))) *
          (-(β * lam) + κ * (s * Real.exp (-s * u)))) - Return.exoE β δ lam (E u) (A u)) u :=
    fun u hu => (((hI u).exp).const_mul (E 0)).sub (hE u hu)
  have hk : ContinuousOn (fun u => -(β * lam) + δ * M * Real.exp (-s * u)) (Set.Ici 0) :=
    (by fun_prop : Continuous (fun u : ℝ => -(β * lam) + δ * M * Real.exp (-s * u))).continuousOn
  have hge : ∀ u, 0 ≤ u → (-(β * lam) + δ * M * Real.exp (-s * u)) *
      (E 0 * Real.exp (-(β * lam) * u + κ * (1 - Real.exp (-s * u))) - E u)
      ≤ E 0 * (Real.exp (-(β * lam) * u + κ * (1 - Real.exp (-s * u))) *
          (-(β * lam) + κ * (s * Real.exp (-s * u)))) - Return.exoE β δ lam (E u) (A u) := by
    intro u hu
    obtain ⟨e0, e1, -, a1⟩ := hw u hu
    have hks : κ * (s * Real.exp (-s * u)) = δ * M * Real.exp (-s * u) := by
      rw [← hκ]
      ring
    have k1 : (1 - A u) * (1 - E u) ≤ M * Real.exp (-s * u) :=
      (mul_le_of_le_one_right (sub_nonneg.2 a1) (by linarith)).trans (hAm u hu)
    have k2 := mul_le_mul_of_nonneg_left k1 (mul_nonneg hδ e0)
    rw [hks]
    unfold Return.exoE
    linarith
  have h : 0 ≤ E 0 * Real.exp (-(β * lam) * t + κ * (1 - Real.exp (-s * t))) - E t :=
    Return.stays_nonneg
    (fun x => E 0 * Real.exp (-(β * lam) * x + κ * (1 - Real.exp (-s * x))) - E x)
    (fun u => E 0 * (Real.exp (-(β * lam) * u + κ * (1 - Real.exp (-s * u))) *
      (-(β * lam) + κ * (s * Real.exp (-s * u)))) - Return.exoE β δ lam (E u) (A u))
    (fun u => -(β * lam) + δ * M * Real.exp (-s * u)) hf hk hge (by simp) t ht
  have hb : -(β * lam) * t + κ * (1 - Real.exp (-s * t)) ≤ κ + -(β * lam) * t := by
    linarith [mul_nonneg hκ0 (Real.exp_pos (-s * t)).le]
  have hX : Real.exp (-(β * lam) * t + κ * (1 - Real.exp (-s * t)))
      ≤ Real.exp κ * Real.exp (-(β * lam) * t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hb
  have hm := mul_le_mul_of_nonneg_left hX (hw 0 le_rfl).1
  linarith

/-- C stays at least C(0) e^(−μ) when E ≤ K e^(−rt) and μ r = γ K. -/
theorem c_floor (α γ K r μ : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hμ0 : 0 ≤ μ)
    (hμ : μ * r = γ * K)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ 0 ≤ A t)
    (hEK : ∀ t, 0 ≤ t → E t ≤ K * Real.exp (-r * t)) :
    ∀ t, 0 ≤ t → C 0 * Real.exp (-μ) ≤ C t := by
  intro t ht
  have hf : ∀ u, 0 ≤ u →
      HasDerivAt (fun x => C x - C 0 * Real.exp (-μ * (1 - Real.exp (-r * x))))
        (Return.exoC α γ (C u) (E u) (A u) - C 0 * (Real.exp (-μ * (1 - Real.exp (-r * u))) *
          (-μ * (r * Real.exp (-r * u))))) u :=
    fun u hu => (hC u hu).sub (((d_bump (-μ) r u).exp).const_mul (C 0))
  have hk : ContinuousOn (fun u => -(γ * K) * Real.exp (-r * u)) (Set.Ici 0) :=
    (by fun_prop : Continuous (fun u : ℝ => -(γ * K) * Real.exp (-r * u))).continuousOn
  have hge : ∀ u, 0 ≤ u → -(γ * K) * Real.exp (-r * u) *
      (C u - C 0 * Real.exp (-μ * (1 - Real.exp (-r * u))))
      ≤ Return.exoC α γ (C u) (E u) (A u) - C 0 * (Real.exp (-μ * (1 - Real.exp (-r * u))) *
          (-μ * (r * Real.exp (-r * u)))) := by
    intro u hu
    obtain ⟨c0, c1, -, a0⟩ := hw u hu
    have hmr : -μ * (r * Real.exp (-r * u)) = -(γ * K) * Real.exp (-r * u) := by
      rw [← hμ]
      ring
    have k1 : 0 ≤ α * A u * C u * (1 - C u) :=
      mul_nonneg (mul_nonneg (mul_nonneg hα a0) c0) (sub_nonneg.2 c1)
    have k2 : γ * E u * C u ≤ γ * (K * Real.exp (-r * u)) * C u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hEK u hu) hγ) c0
    rw [hmr]
    unfold Return.exoC
    linarith
  have h : 0 ≤ C t - C 0 * Real.exp (-μ * (1 - Real.exp (-r * t))) :=
    Return.stays_nonneg
    (fun x => C x - C 0 * Real.exp (-μ * (1 - Real.exp (-r * x))))
    (fun u => Return.exoC α γ (C u) (E u) (A u) - C 0 * (Real.exp (-μ * (1 - Real.exp (-r * u))) *
      (-μ * (r * Real.exp (-r * u)))))
    (fun u => -(γ * K) * Real.exp (-r * u)) hf hk hge (by simp) t ht
  have hb : -μ ≤ -μ * (1 - Real.exp (-r * t)) := by
    linarith [mul_nonneg hμ0 (Real.exp_pos (-r * t)).le]
  have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (hw 0 le_rfl).1
  linarith

/-- Hypothesis 1 (c), below at rate α: 1 − C(t) ≥ (1 − C(0)) e^(−αt). -/
theorem d_lower_alpha (α γ : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ 0 ≤ A t ∧ A t ≤ 1) :
    ∀ t, 0 ≤ t → (1 - C 0) * Real.exp (-α * t) ≤ 1 - C t := by
  intro t ht
  have hf : ∀ u, 0 ≤ u → HasDerivAt (fun x => (1 - C x) - (1 - C 0) * Real.exp (-α * x))
      (-Return.exoC α γ (C u) (E u) (A u) - (1 - C 0) * (Real.exp (-α * u) * -α)) u :=
    fun u hu => ((hC u hu).const_sub 1).sub ((d_exp (-α) u).const_mul (1 - C 0))
  have hge : ∀ u, 0 ≤ u → -α * ((1 - C u) - (1 - C 0) * Real.exp (-α * u))
      ≤ -Return.exoC α γ (C u) (E u) (A u) - (1 - C 0) * (Real.exp (-α * u) * -α) := by
    intro u hu
    obtain ⟨c0, c1, e0, a0, a1⟩ := hw u hu
    have hAC : A u * C u ≤ 1 := by nlinarith
    have k1 := mul_le_mul_of_nonneg_left hAC (mul_nonneg hα (sub_nonneg.2 c1))
    have k2 : 0 ≤ γ * E u * C u := mul_nonneg (mul_nonneg hγ e0) c0
    unfold Return.exoC
    linarith
  have h : 0 ≤ (1 - C t) - (1 - C 0) * Real.exp (-α * t) :=
    Return.stays_nonneg (fun x => (1 - C x) - (1 - C 0) * Real.exp (-α * x))
    (fun u => -Return.exoC α γ (C u) (E u) (A u) - (1 - C 0) * (Real.exp (-α * u) * -α))
    (fun _ => -α) hf continuousOn_const hge (by simp) t ht
  linarith

/-- Hypothesis 1 (c), below at rate βλ: with C ≥ c, E ≥ E(0) e^(−rt) and
ν (α − r) = γ c E(0), 1 − C(t) ≥ ν (e^(−rt) − e^(−αt)). -/
theorem d_lower_rate (α γ r c ν : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (hν : ν * (α - r) = γ * c * E 0)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hCc : ∀ t, 0 ≤ t → c ≤ C t)
    (hEl : ∀ t, 0 ≤ t → E 0 * Real.exp (-r * t) ≤ E t) :
    ∀ t, 0 ≤ t → ν * (Real.exp (-r * t) - Real.exp (-α * t)) ≤ 1 - C t := by
  intro t ht
  have hf : ∀ u, 0 ≤ u →
      HasDerivAt (fun x => (1 - C x) - ν * (Real.exp (-r * x) - Real.exp (-α * x)))
        (-Return.exoC α γ (C u) (E u) (A u) -
          ν * (Real.exp (-r * u) * -r - Real.exp (-α * u) * -α)) u :=
    fun u hu => ((hC u hu).const_sub 1).sub (((d_exp (-r) u).sub (d_exp (-α) u)).const_mul ν)
  have hge : ∀ u, 0 ≤ u → -α *
      ((1 - C u) - ν * (Real.exp (-r * u) - Real.exp (-α * u)))
      ≤ -Return.exoC α γ (C u) (E u) (A u) -
          ν * (Real.exp (-r * u) * -r - Real.exp (-α * u) * -α) := by
    intro u hu
    obtain ⟨c0, c1, e0, a0, a1⟩ := hw u hu
    have hAC : A u * C u ≤ 1 := by nlinarith
    have k1 := mul_le_mul_of_nonneg_left hAC (mul_nonneg hα (sub_nonneg.2 c1))
    have hEC : E 0 * Real.exp (-r * u) * c ≤ E u * C u :=
      mul_le_mul (hEl u hu) (hCc u hu) hc e0
    have k2 := mul_le_mul_of_nonneg_left hEC hγ
    have hνX : ν * (α - r) * Real.exp (-r * u) = γ * c * E 0 * Real.exp (-r * u) := by
      rw [hν]
    unfold Return.exoC
    linarith
  have h : 0 ≤ (1 - C t) - ν * (Real.exp (-r * t) - Real.exp (-α * t)) :=
    Return.stays_nonneg
    (fun x => (1 - C x) - ν * (Real.exp (-r * x) - Real.exp (-α * x)))
    (fun u => -Return.exoC α γ (C u) (E u) (A u) -
      ν * (Real.exp (-r * u) * -r - Real.exp (-α * u) * -α))
    (fun _ => -α) hf continuousOn_const hge
    (by simp only [mul_zero, Real.exp_zero, sub_self, sub_zero]; linarith [(hw 0 le_rfl).2.1]) t ht
  linarith

/-- Hypothesis 1 (c), above: with 1 − A, 1 − C ≤ M e^(−st), E ≤ K e^(−rt), κ₂ s = 2αM and
ν (α − r) = γ K, 1 − C(t) ≤ e^(κ₂(1 − e^(−st))) ((1 − C(0)) e^(−αt) + ν (e^(−rt) − e^(−αt))). -/
theorem d_upper (α γ r M s K κ₂ ν : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hK : 0 ≤ K) (hs : 0 < s) (hκ0 : 0 ≤ κ₂) (hκ : κ₂ * s = 2 * α * M) (hν : ν * (α - r) = γ * K)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hAm : ∀ t, 0 ≤ t → 1 - A t ≤ M * Real.exp (-s * t))
    (hCm : ∀ t, 0 ≤ t → 1 - C t ≤ M * Real.exp (-s * t))
    (hEK : ∀ t, 0 ≤ t → E t ≤ K * Real.exp (-r * t)) :
    ∀ t, 0 ≤ t → 1 - C t ≤ Real.exp (κ₂ * (1 - Real.exp (-s * t))) *
      ((1 - C 0) * Real.exp (-α * t) + ν * (Real.exp (-r * t) - Real.exp (-α * t))) := by
  intro t ht
  have hG : ∀ u, HasDerivAt (fun x => Real.exp (κ₂ * (1 - Real.exp (-s * x))))
      (Real.exp (κ₂ * (1 - Real.exp (-s * u))) * (κ₂ * (s * Real.exp (-s * u)))) u :=
    fun u => (d_bump κ₂ s u).exp
  have hW : ∀ u, HasDerivAt
      (fun x => (1 - C 0) * Real.exp (-α * x) + ν * (Real.exp (-r * x) - Real.exp (-α * x)))
      ((1 - C 0) * (Real.exp (-α * u) * -α) +
        ν * (Real.exp (-r * u) * -r - Real.exp (-α * u) * -α)) u :=
    fun u => ((d_exp (-α) u).const_mul (1 - C 0)).add
      (((d_exp (-r) u).sub (d_exp (-α) u)).const_mul ν)
  have hf : ∀ u, 0 ≤ u → HasDerivAt
      (fun x => Real.exp (κ₂ * (1 - Real.exp (-s * x))) *
        ((1 - C 0) * Real.exp (-α * x) + ν * (Real.exp (-r * x) - Real.exp (-α * x))) - (1 - C x))
      (Real.exp (κ₂ * (1 - Real.exp (-s * u))) * (κ₂ * (s * Real.exp (-s * u))) *
          ((1 - C 0) * Real.exp (-α * u) + ν * (Real.exp (-r * u) - Real.exp (-α * u))) +
        Real.exp (κ₂ * (1 - Real.exp (-s * u))) *
          ((1 - C 0) * (Real.exp (-α * u) * -α) +
            ν * (Real.exp (-r * u) * -r - Real.exp (-α * u) * -α)) -
        -Return.exoC α γ (C u) (E u) (A u)) u :=
    fun u hu => ((hG u).mul (hW u)).sub ((hC u hu).const_sub 1)
  have hk : ContinuousOn (fun u => -α * (1 - 2 * M * Real.exp (-s * u))) (Set.Ici 0) :=
    (by fun_prop : Continuous (fun u : ℝ => -α * (1 - 2 * M * Real.exp (-s * u)))).continuousOn
  have hge : ∀ u, 0 ≤ u → -α * (1 - 2 * M * Real.exp (-s * u)) *
      (Real.exp (κ₂ * (1 - Real.exp (-s * u))) *
        ((1 - C 0) * Real.exp (-α * u) + ν * (Real.exp (-r * u) - Real.exp (-α * u))) - (1 - C u))
      ≤ Real.exp (κ₂ * (1 - Real.exp (-s * u))) * (κ₂ * (s * Real.exp (-s * u))) *
          ((1 - C 0) * Real.exp (-α * u) + ν * (Real.exp (-r * u) - Real.exp (-α * u))) +
        Real.exp (κ₂ * (1 - Real.exp (-s * u))) *
          ((1 - C 0) * (Real.exp (-α * u) * -α) +
            ν * (Real.exp (-r * u) * -r - Real.exp (-α * u) * -α)) -
        -Return.exoC α γ (C u) (E u) (A u) := by
    intro u hu
    obtain ⟨c0, c1, e0, a0, a1⟩ := hw u hu
    have hks : κ₂ * (s * Real.exp (-s * u)) = 2 * α * M * Real.exp (-s * u) := by
      rw [← hκ]
      ring
    have hAC : 1 - 2 * M * Real.exp (-s * u) ≤ A u * C u := by
      nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 c1), hAm u hu, hCm u hu]
    have k1 := mul_le_mul_of_nonneg_left hAC (mul_nonneg hα (sub_nonneg.2 c1))
    have hEC : E u * C u ≤ K * Real.exp (-r * u) := by
      have := mul_le_of_le_one_right e0 c1
      linarith [hEK u hu]
    have k2 := mul_le_mul_of_nonneg_left hEC hγ
    have hG1 : 1 ≤ Real.exp (κ₂ * (1 - Real.exp (-s * u))) := by
      have hx : 0 ≤ κ₂ * (1 - Real.exp (-s * u)) := by
        have : Real.exp (-s * u) ≤ 1 :=
          calc Real.exp (-s * u) ≤ Real.exp 0 :=
                Real.exp_le_exp.mpr (by linarith [mul_nonneg hs.le hu])
            _ = 1 := Real.exp_zero
        exact mul_nonneg hκ0 (by linarith)
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (κ₂ * (1 - Real.exp (-s * u))) := Real.exp_le_exp.mpr hx
    have k3 := le_mul_of_one_le_left (mul_nonneg hγ (mul_nonneg hK (Real.exp_pos (-r * u)).le)) hG1
    have hνX : Real.exp (κ₂ * (1 - Real.exp (-s * u))) * (ν * (α - r) * Real.exp (-r * u))
        = Real.exp (κ₂ * (1 - Real.exp (-s * u))) * (γ * K * Real.exp (-r * u)) := by
      rw [hν]
    rw [hks]
    unfold Return.exoC
    linarith
  have h : 0 ≤ Real.exp (κ₂ * (1 - Real.exp (-s * t))) *
      ((1 - C 0) * Real.exp (-α * t) + ν * (Real.exp (-r * t) - Real.exp (-α * t))) - (1 - C t) :=
    Return.stays_nonneg
    (fun x => Real.exp (κ₂ * (1 - Real.exp (-s * x))) *
      ((1 - C 0) * Real.exp (-α * x) + ν * (Real.exp (-r * x) - Real.exp (-α * x))) - (1 - C x))
    (fun u => Real.exp (κ₂ * (1 - Real.exp (-s * u))) * (κ₂ * (s * Real.exp (-s * u))) *
        ((1 - C 0) * Real.exp (-α * u) + ν * (Real.exp (-r * u) - Real.exp (-α * u))) +
      Real.exp (κ₂ * (1 - Real.exp (-s * u))) *
        ((1 - C 0) * (Real.exp (-α * u) * -α) +
          ν * (Real.exp (-r * u) * -r - Real.exp (-α * u) * -α)) -
      -Return.exoC α γ (C u) (E u) (A u))
    (fun u => -α * (1 - 2 * M * Real.exp (-s * u))) hf hk hge (by simp) t ht
  linarith

end Rates
