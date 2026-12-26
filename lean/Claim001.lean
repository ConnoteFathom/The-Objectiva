import Return
import PathExists
import Logic

/-! # Single-cell non-erasure and fixed-profile resolution -/

namespace Claim001
open Real Set Filter Topology
open scoped NNReal

open MeasureTheory

/-- The paper's single-cell bridge: normalized measurable nonnegative real
profile; supports are pointwise strict-positive sets, not essential supports. -/
theorem fixed_profile_realization {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (φ : Ω → ℝ)
    (hφm : Measurable φ) (hφ : ∀ x, 0 ≤ φ x) (hnorm : (∫ x, φ x ∂ν) = 1) :
    Integrable φ ν ∧ MeasurableSet {x | 0 < φ x} ∧ 0 < ν {x | 0 < φ x} ∧
    (∀ r : ℝ, Integrable (fun x => r * φ x) ν ∧ (∫ x, r * φ x ∂ν) = r) ∧
    (∀ r s : ℝ, (∫ x, |r * φ x - s * φ x| ∂ν) = |r - s|) ∧
    (∀ r : ℝ, 0 < r → {x | 0 < r * φ x} = {x | 0 < φ x}) ∧
    ({x | 0 < (0 : ℝ) * φ x} : Set Ω) = ∅ := by
  have hi : Integrable φ ν := by
    by_contra hn
    rw [integral_undef hn] at hnorm
    norm_num at hnorm
  have hs : Function.support φ = {x | 0 < φ x} := by
    ext x
    change φ x ≠ 0 ↔ 0 < φ x
    exact ⟨fun h => lt_of_le_of_ne (hφ x) h.symm, ne_of_gt⟩
  have hμ : 0 < ν {x | 0 < φ x} := by
    rw [← hs]
    apply (integral_pos_iff_support_of_nonneg hφ hi).mp
    rw [hnorm]
    norm_num
  refine ⟨hi, measurableSet_lt measurable_const hφm, hμ, ?_, ?_, ?_, ?_⟩
  · intro r
    exact ⟨hi.const_mul r, by rw [integral_const_mul, hnorm, mul_one]⟩
  · intro r s
    have heq : (fun x => |r * φ x - s * φ x|) = fun x => |r-s| * φ x := by
      funext x
      rw [← sub_mul, abs_mul, abs_of_nonneg (hφ x)]
    rw [heq, integral_const_mul, hnorm, mul_one]
  · intro r hr
    ext x
    change 0 < r * φ x ↔ 0 < φ x
    exact mul_pos_iff_of_pos_left hr
  · ext x
    simp


/-- Same scalar external-decay theorem on the paper's forward half-line.
The left extension is an auxiliary representation, not a past trajectory. -/
theorem external_decay_halfline (α β γ δ η : ℝ) (lam : ℝ → ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hlc : ContinuousOn lam (Ici 0)) (hβlam : ∀ t, 0 ≤ t → 0 ≤ β * lam t)
    (hC : ∀ t, 0 ≤ t → HasDerivWithinAt C (Return.exoC α γ (C t) (E t) (A t)) (Ici 0) t)
    (hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (Return.exoE β δ (lam t) (E t) (A t)) (Ici 0) t)
    (hA : ∀ t, 0 ≤ t → HasDerivWithinAt A (Return.exoA η (C t) (E t) (A t)) (Ici 0) t)
    (hC0 : 0 < C 0) (hC1 : C 0 ≤ 1) (hE0 : 0 ≤ E 0) (hE1 : E 0 ≤ 1)
    (hA0 : 0 ≤ A 0) (hA1 : A 0 ≤ 1) :
    (∀ t, 0 ≤ t → 0 < C t) ∧
    (Tendsto E atTop (𝓝 0) →
      Tendsto C atTop (𝓝 1) ∧ Tendsto E atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 1)) := by
  -- Continue only the representatives to the left of zero, with their initial slopes.
  -- The extensions need not satisfy the equations at negative times.
  let extend (f d : ℝ → ℝ) (u : ℝ) : ℝ := if u < 0 then f 0 + d 0 * u else f u
  have ext_eq (f d : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
      extend f d t = f t := by simp only [extend, ite_eq_right (not_lt.mpr ht)]
  have ext_deriv (f d : ℝ → ℝ)
      (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (d t) (Set.Ici 0) t) :
      ∀ t, 0 ≤ t → HasDerivAt (extend f d) (d t) t := by
    intro t ht
    rcases eq_or_lt_of_le ht with h | hp
    · subst t
      have hlin : HasDerivAt (fun u : ℝ => f 0 + d 0 * u) (d 0) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (d 0)).const_add (f 0)
      have hl : HasDerivWithinAt (extend f d) (d 0) (Set.Iic 0) 0 := by
        apply hlin.hasDerivWithinAt.congr
        · intro x hx
          by_cases h : x < 0
          · simp only [extend, ite_eq_left h]
          · have hx0 : x = 0 := le_antisymm hx (le_of_not_gt h)
            subst x
            simp [extend]
        · simp [extend]
      have hr : HasDerivWithinAt (extend f d) (d 0) (Set.Ici 0) 0 := by
        apply (hd 0 le_rfl).congr
        · intro x hx
          exact ext_eq f d x (show 0 ≤ x from hx)
        · exact ext_eq f d 0 le_rfl
      have hh := hl.union hr
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hh
    · have hfull := (hd t ht).hasDerivAt (Ici_mem_nhds hp)
      apply hfull.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hp] with u hu
      exact ext_eq f d u (le_of_lt (show 0 < u from hu))
  let Cd : ℝ → ℝ := fun t => Return.exoC α γ (C t) (E t) (A t)
  let Ed : ℝ → ℝ := fun t => Return.exoE β δ (lam t) (E t) (A t)
  let Ad : ℝ → ℝ := fun t => Return.exoA η (C t) (E t) (A t)
  let Cext := extend C Cd
  let Eext := extend E Ed
  let Aext := extend A Ad
  let l : ℝ → ℝ := fun t => lam (max t 0)
  have hc_eq (t : ℝ) (ht : 0 ≤ t) : Cext t = C t := ext_eq C Cd t ht
  have he_eq (t : ℝ) (ht : 0 ≤ t) : Eext t = E t := ext_eq E Ed t ht
  have ha_eq (t : ℝ) (ht : 0 ≤ t) : Aext t = A t := ext_eq A Ad t ht
  have hl_eq (t : ℝ) (ht : 0 ≤ t) : l t = lam t := by
    simp only [l, max_eq_left ht]
  have hl : Continuous l :=
    hlc.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  have hl0 : ∀ t, 0 ≤ β * l t := fun t => hβlam (max t 0) (le_max_right t 0)
  have hC' (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt Cext (Return.exoC α γ (Cext t) (Eext t) (Aext t)) t := by
    rw [hc_eq t ht, he_eq t ht, ha_eq t ht]
    exact ext_deriv C Cd hC t ht
  have hE' (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt Eext (Return.exoE β δ (l t) (Eext t) (Aext t)) t := by
    rw [hl_eq t ht, he_eq t ht, ha_eq t ht]
    exact ext_deriv E Ed hE t ht
  have hA' (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt Aext (Return.exoA η (Cext t) (Eext t) (Aext t)) t := by
    rw [hc_eq t ht, he_eq t ht, ha_eq t ht]
    exact ext_deriv A Ad hA t ht
  have hs := Return.external_decay α β γ δ η l Cext Eext Aext hα hγ hη
    hl.continuousOn (fun t _ => hl0 t) hC' hE' hA'
    (by rw [hc_eq 0 le_rfl]; exact hC0)
    (by rw [hc_eq 0 le_rfl]; exact hC1)
    (by rw [he_eq 0 le_rfl]; exact hE0)
    (by rw [he_eq 0 le_rfl]; exact hE1)
    (by rw [ha_eq 0 le_rfl]; exact hA0)
    (by rw [ha_eq 0 le_rfl]; exact hA1)
  refine ⟨fun t ht => ?_, fun hlim => ?_⟩
  · rw [← hc_eq t ht]
    exact hs.1 t ht
  · have hcEv : Cext =ᶠ[atTop] C := eventually_atTop.2 ⟨0, hc_eq⟩
    have heEv : Eext =ᶠ[atTop] E := eventually_atTop.2 ⟨0, he_eq⟩
    have haEv : Aext =ᶠ[atTop] A := eventually_atTop.2 ⟨0, ha_eq⟩
    obtain ⟨hc, _, ha⟩ := hs.2.1 (hlim.congr' heEv.symm)
    exact ⟨hc.congr' hcEv, hlim, ha.congr' haEv⟩

-- Give the derivative predicate its named, audited typeclass witness. This
-- avoids an anonymous auxiliary proof in the new standalone module.
private theorem real_continuous_smul : ContinuousSMul ℝ ℝ := inferInstance

/-- Forward solution class of the paper: no negative-time equation or later cube
assumption; the derivative at zero is a right derivative. -/
def ForwardPath (α β γ δ η : ℝ) (lam : ℝ → ℝ) (c e a : ℝ)
    (C E A : ℝ → ℝ) : Prop :=
  letI : ContinuousSMul ℝ ℝ := real_continuous_smul
  C 0 = c ∧ E 0 = e ∧ A 0 = a ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt C (Return.exoC α γ (C t) (E t) (A t)) (Ici 0) t) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt E (Return.exoE β δ (lam t) (E t) (A t)) (Ici 0) t) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt A (Return.exoA η (C t) (E t) (A t)) (Ici 0) t)

/-- CLAIM-001 in the fixed-profile realization. Existence plus every-path
non-erasure, conditional scalar and L1 resolution, and the literal contrapositive.
The support is that of a specified representative, not an L1 equivalence class. -/
theorem external_decay_claim001 {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (φ : Ω → ℝ)
    (hφm : Measurable φ) (hφ : ∀ x, 0 ≤ φ x) (hnorm : (∫ x, φ x ∂ν) = 1)
    (α β γ δ η : ℝ) (lam : ℝ → ℝ) (c e a : ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hlc : ContinuousOn lam (Ici 0)) (hβlam : ∀ t, 0 ≤ t → 0 ≤ β * lam t)
    (hc : 0 < c) (hc1 : c ≤ 1) (he : 0 ≤ e) (he1 : e ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∃ C E A, ForwardPath α β γ δ η lam c e a C E A) ∧
    ∀ C E A, ForwardPath α β γ δ η lam c e a C E A →
      (∀ t, 0 ≤ t → 0 < C t ∧
        {x | 0 < C t * φ x} = {x | 0 < φ x} ∧
        ({x | 0 < C t * φ x} : Set Ω).Nonempty) ∧
      (Tendsto E atTop (𝓝 0) →
        Tendsto (fun t => (C t, E t, A t)) atTop (𝓝 ((1, 0, 1) : ℝ × ℝ × ℝ)) ∧
        Tendsto (fun t => ∫ x, |C t * φ x - φ x| ∂ν) atTop (𝓝 0) ∧
        Tendsto (fun t => ∫ x, |E t * φ x| ∂ν) atTop (𝓝 0) ∧
        (∀ x, Tendsto (fun t => C t * φ x) atTop (𝓝 (φ x)) ∧
          Tendsto (fun t => E t * φ x) atTop (𝓝 0)) ∧
        ({x | 0 < (1 : ℝ) * φ x} : Set Ω) = {x | 0 < φ x} ∧
        ({x | 0 < (0 : ℝ) * φ x} : Set Ω) = ∅ ∧
        (∀ x, Logic.kop (decide (0 < (1 : ℝ) * φ x)) (decide (0 < (0 : ℝ) * φ x)) =
          if 0 < φ x then Logic.vT else Logic.vN)) ∧
      (¬ Tendsto (fun t => (C t, E t, A t)) atTop (𝓝 ((1, 0, 1) : ℝ × ℝ × ℝ)) →
        ¬ Tendsto E atTop (𝓝 0)) ∧
      (Tendsto C atTop (𝓝 0) → ¬ Tendsto E atTop (𝓝 0)) := by
  obtain ⟨_, _, hμ, _, hdist, hsupport, hzero⟩ :=
    fixed_profile_realization ν φ hφm hφ hnorm
  have hnonempty : ({x | 0 < φ x} : Set Ω).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty] at hμ
    exact (lt_irrefl _ hμ)
  refine ⟨?_, ?_⟩
  · obtain ⟨C, E, A, hC0, hE0, hA0, hC, hE, hA, _⟩ :=
      PathExists.path_exists_moving α β γ δ η lam c e a hα.le hγ hδ hη.le hlc hβlam
        hc.le hc1 he he1 ha ha1
    exact ⟨C, E, A, hC0, hE0, hA0,
      fun t ht => (hC t ht).hasDerivWithinAt, fun t ht => (hE t ht).hasDerivWithinAt,
      fun t ht => (hA t ht).hasDerivWithinAt⟩
  · intro C E A hp
    obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
    have hs := external_decay_halfline α β γ δ η lam C E A hα hγ hη hlc hβlam hC hE hA
      (by rw [hC0]; exact hc) (by rw [hC0]; exact hc1)
      (by rw [hE0]; exact he) (by rw [hE0]; exact he1)
      (by rw [hA0]; exact ha) (by rw [hA0]; exact ha1)
    have hhome (hlim : Tendsto E atTop (𝓝 0)) :
        Tendsto (fun t => (C t, E t, A t)) atTop (𝓝 ((1, 0, 1) : ℝ × ℝ × ℝ)) := by
      obtain ⟨hcl, hel, hal⟩ := hs.2 hlim
      exact hcl.prodMk_nhds (hel.prodMk_nhds hal)
    refine ⟨?_, ?_, fun hn hl => hn (hhome hl), ?_⟩
    · intro t ht
      have hp := hs.1 t ht
      exact ⟨hp, hsupport _ hp, by rw [hsupport _ hp]; exact hnonempty⟩
    · intro hlim
      obtain ⟨hcl, hel, hal⟩ := hs.2 hlim
      refine ⟨hhome hlim, ?_, ?_, ?_, hsupport 1 zero_lt_one, hzero, ?_⟩
      · have h := (hcl.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
        change Tendsto (fun t => |C t - 1|) atTop (𝓝 |(1 : ℝ) - 1|) at h
        simp only [sub_self, abs_zero] at h
        convert h using 1
        funext t
        simpa only [one_mul] using hdist (C t) 1
      · have h := hel.abs
        simp only [abs_zero] at h
        convert h using 1
        funext t
        simpa only [zero_mul, sub_zero] using hdist (E t) 0
      · intro x
        exact ⟨by simpa only [one_mul] using hcl.mul (tendsto_const_nhds (x := φ x)),
          by simpa only [zero_mul] using hel.mul (tendsto_const_nhds (x := φ x))⟩
      · intro x
        rw [one_mul, zero_mul, decide_eq_false (lt_irrefl (0 : ℝ))]
        by_cases hx : 0 < φ x
        · rw [ite_eq_left hx, decide_eq_true hx]
          exact Logic.knot_regions.2.1
        · rw [ite_eq_right hx, decide_eq_false hx]
          exact Logic.knot_regions.2.2.2
    · intro hzeroC hlim
      exact zero_ne_one (tendsto_nhds_unique hzeroC (hs.2 hlim).1)

/-- A normalized constant profile can retain a knot at every finite time
while the limiting densities have the true-only verdict (Astra:S6.4-01).
All rates are one, the constant external force is two, and the start is (1,1,1),
not the Asis rest (1,0,1). -/
theorem knots_persist_until_limit {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] :
    (∫ _ : Ω, (1 : ℝ) ∂ν) = 1 ∧
    ∃ C E A : ℝ → ℝ, ForwardPath 1 1 1 1 1 (fun _ => 2) 1 1 1 C E A ∧
      Tendsto (fun t => (C t, E t, A t)) atTop (𝓝 ((1, 0, 1) : ℝ × ℝ × ℝ)) ∧
      (∀ t, 0 ≤ t → 0 < C t ∧ 0 < E t ∧
        Logic.kop (decide (0 < C t * (1 : ℝ))) (decide (0 < E t * (1 : ℝ))) = Logic.vB) ∧
      Logic.kop (decide (0 < (1 : ℝ) * 1)) (decide (0 < (0 : ℝ) * 1)) = Logic.vT := by
  refine ⟨by simp, ?_⟩
  have hlc : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Ici 0) := continuousOn_const
  have hforce : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 : ℝ) * 2 := fun _ _ => by norm_num
  obtain ⟨C, E, A, hC0, hE0, hA0, hC, hE, hA, hbox⟩ :=
    PathExists.path_exists_moving 1 1 1 1 1 (fun _ => 2) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlc hforce
      (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) le_rfl
  have hC' : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC 1 1 (C t) (E t) (A t)) t := hC
  have hE' : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE 1 1 2 (E t) (A t)) t := hE
  have hA' : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA 1 (C t) (E t) (A t)) t := hA
  have hposC := Return.c_pos_cube 1 1 C E A (by norm_num) (by norm_num)
    hC' hbox (by rw [hC0]; norm_num)
  have hposE : ∀ t, 0 ≤ t → 0 < E t := by
    intro t ht
    refine Return.stays_pos_upto E (fun t => Return.exoE 1 1 2 (E t) (A t))
      (fun _ => -2) t ht hE' continuousOn_const ?_ (by rw [hE0]; norm_num)
    intro x hx _
    obtain ⟨_, _, he, he1, _, ha1⟩ := hbox x hx
    change -2 * E x ≤ -1 * 2 * E x + 1 * (1 - A x) * (1 - E x) * E x
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr he1)) he]
  have hdecr : ∀ t, 0 ≤ t → Return.exoE 1 1 2 (E t) (A t) ≤ -1 * E t := by
    intro x hx
    obtain ⟨_, _, he, he1, ha, _⟩ := hbox x hx
    have hm : (1 - A x) * (1 - E x) ≤ 1 := by
      calc
        (1 - A x) * (1 - E x) ≤ 1 * 1 :=
          mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr he1) (by norm_num)
        _ = 1 := one_mul 1
    change -1 * 2 * E x + 1 * (1 - A x) * (1 - E x) * E x ≤ -1 * E x
    nlinarith [mul_le_mul_of_nonneg_right hm he]
  have hlimE : Tendsto E atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT, hET⟩ := Return.eventually_below 1 1 ε (by norm_num) (by norm_num) hε
    refine ⟨T, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbox t (hT.trans ht)).2.2.1]
    have hb := Return.decay E (fun t => Return.exoE 1 1 2 (E t) (A t)) 1
      hE' hdecr t (hT.trans ht)
    rw [hE0] at hb
    exact lt_of_le_of_lt hb (hET t ht)
  obtain ⟨_, hresolve, _⟩ := Return.external_decay 1 1 1 1 1 (fun _ => 2) C E A
    (by norm_num) (by norm_num) (by norm_num) hlc hforce hC' hE' hA'
    (by rw [hC0]; norm_num) (by rw [hC0]) (by rw [hE0]; norm_num)
    (by rw [hE0]) (by rw [hA0]; norm_num) (by rw [hA0])
  obtain ⟨hcl, hel, hal⟩ := hresolve hlimE
  refine ⟨C, E, A, ⟨hC0, hE0, hA0, fun t ht => (hC' t ht).hasDerivWithinAt,
    fun t ht => (hE' t ht).hasDerivWithinAt, fun t ht => (hA' t ht).hasDerivWithinAt⟩,
    hcl.prodMk_nhds (hel.prodMk_nhds hal), ?_, ?_⟩
  · intro t ht
    refine ⟨hposC t ht, hposE t ht, ?_⟩
    rw [mul_one, mul_one, decide_eq_true (hposC t ht), decide_eq_true (hposE t ht)]
    exact Logic.knot_regions.1
  · rw [mul_one, mul_one, decide_eq_true (show (0 : ℝ) < 1 by norm_num),
      decide_eq_false (lt_irrefl (0 : ℝ))]
    exact Logic.knot_regions.2.1

end Claim001
