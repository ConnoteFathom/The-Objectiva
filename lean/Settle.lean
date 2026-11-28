import Mathlib

/-!
# Asis truly settles back

Asis.lean proved that Asis (C, E, A) = (1, 0, 1) is stable for tiny nudges (its
three stability numbers are negative). This file goes further: it finds a whole
region around Asis where the self is pulled back, and shows that a path which
stays in that region returns to Asis at a definite exponential rate.

The region, for chosen sizes e, c, m (0 ≤ c, e < c ≤ 1, 0 ≤ m ≤ 1):

  0 ≤ E ≤ e,   c ≤ C ≤ 1,   1 − m ≤ A ≤ 1,

with the force strong enough that β λ > δ m, and γ e ≤ α (1 − m)(1 − c).

Proved here:
* the three distances from Asis, 1 − A, E and 1 − C, each shrink at a definite rate
  in the region (`settle_A_rate`, `settle_E_rate`, `settle_C_rate`);
* at the region's C edges the flow points back in (`keep_C_floor`, `keep_C_ceiling`);
* one combined distance W = (1 − C) + K E + (1 − A) shrinks at rate s
  (`settle_lyapunov`);
* anything that shrinks at rate s is below its start times e^(−s t) (`decay`);
* so a path that stays in the region has W(t) ≤ W(0) e^(−s t) (`settles_back`).

The second half of the file proves that a path which starts inside the region
stays in it (`stays_in_region`), so the return to Asis needs no trusted step
(`settles_back_full`). How:
* four "walls" no path can cross, for any start in the unit box: E ≥ 0, C ≥ 0,
  A ≤ 1, C ≤ 1 (`stays_nonneg`, the integrating-factor argument);
* three edges where the flow pushes strictly inward: E = e, C = c, A = 1 − m;
  a path cannot be the first to touch such an edge (`first_touch_nonneg`,
  `touch_contra`, `barrier3`).

Paths need to follow the equations only from time 0 on (each hypothesis reads
`∀ t, 0 ≤ t → HasDerivAt …`). Run backwards, the equations blow up from almost
every start, so a path that followed them for all real times would cover almost
no starts. Any path that runs forwards from its start meets the t ≥ 0 form (before
time 0, continue it along a straight line with its starting slope).
-/

namespace Settle

open Real Topology Filter

/-- The paper's three equations, as in Asis.lean. -/
def exoC (α γ C E A : ℝ) : ℝ := α * A * C * (1 - C) - γ * E * C
def exoE (β δ lam E A : ℝ) : ℝ := -β * lam * E + δ * (1 - A) * (1 - E) * E
def exoA (η C E A : ℝ) : ℝ := η * (1 - max (E - C) 0 - A)

/-- While E ≤ C, the self's distance from wholeness, 1 − A, shrinks at rate η. -/
theorem settle_A_rate (η C E A : ℝ) (hEC : E ≤ C) : exoA η C E A = η * (1 - A) := by
  unfold exoA
  rw [max_eq_right (by linarith)]
  ring

/-- E shrinks at rate at least β λ − δ m. -/
theorem settle_E_rate (β δ lam m E A : ℝ) (hδ : 0 ≤ δ) (hE0 : 0 ≤ E)
    (hA : 1 - m ≤ A) (hA1 : A ≤ 1) :
    exoE β δ lam E A ≤ -(β * lam - δ * m) * E := by
  unfold exoE
  have h1 : (1 - A) * (1 - E) ≤ m := by
    nlinarith [mul_nonneg (sub_nonneg.2 hA1) hE0]
  nlinarith [mul_nonneg (mul_nonneg hδ hE0) (sub_nonneg.2 h1)]

/-- 1 − C shrinks at rate α (1 − m) c, apart from a push of at most γ E. -/
theorem settle_C_rate (α γ c m C E A : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (hm1 : m ≤ 1) (hE0 : 0 ≤ E) (hcC : c ≤ C) (hC1 : C ≤ 1) (hA : 1 - m ≤ A) :
    -exoC α γ C E A ≤ -(α * (1 - m) * c) * (1 - C) + γ * E := by
  unfold exoC
  have h1 : (1 - m) * c ≤ A * C := by
    nlinarith [mul_nonneg (sub_nonneg.2 hA) (le_trans hc hcC),
      mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 hcC)]
  nlinarith [mul_nonneg (mul_nonneg hα (sub_nonneg.2 hC1)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg hγ hE0) (sub_nonneg.2 hC1)]

/-- At the lower C edge (C = c) the flow pushes C back up. -/
theorem keep_C_floor (α γ c e m E A : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) (hEe : E ≤ e) (hA : 1 - m ≤ A)
    (hroom : γ * e ≤ α * (1 - m) * (1 - c)) :
    0 ≤ exoC α γ c E A := by
  have hk : 0 ≤ α * A * (1 - c) - γ * E := by
    nlinarith [mul_nonneg (mul_nonneg hα (sub_nonneg.2 hc1)) (sub_nonneg.2 hA),
      mul_le_mul_of_nonneg_left hEe hγ]
  have h : exoC α γ c E A = c * (α * A * (1 - c) - γ * E) := by
    unfold exoC; ring
  rw [h]
  exact mul_nonneg hc hk

/-- At the upper C edge (C = 1) the flow cannot push C past 1. -/
theorem keep_C_ceiling (α γ E A : ℝ) (hγ : 0 ≤ γ) (hE0 : 0 ≤ E) :
    exoC α γ 1 E A ≤ 0 := by
  unfold exoC
  nlinarith [mul_nonneg hγ hE0]

/-- The combined distance W = (1 − C) + K E + (1 − A) shrinks at rate s,
where K (β λ − δ m) = 2 γ. -/
theorem settle_lyapunov (α β γ δ η lam c e m s K C E A : ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hm1 : m ≤ 1) (hec : e < c)
    (hK0 : 0 ≤ K) (hK : K * (β * lam - δ * m) = 2 * γ)
    (hs1 : s ≤ α * (1 - m) * c) (hs2 : 2 * s ≤ β * lam - δ * m) (hs3 : s ≤ η)
    (hE0 : 0 ≤ E) (hEe : E ≤ e) (hcC : c ≤ C) (hC1 : C ≤ 1) (hA : 1 - m ≤ A) (hA1 : A ≤ 1) :
    -exoC α γ C E A + K * exoE β δ lam E A - exoA η C E A
      ≤ -s * ((1 - C) + K * E + (1 - A)) := by
  have h1 := settle_C_rate α γ c m C E A hα hγ hc hm1 hE0 hcC hC1 hA
  have h2 := mul_le_mul_of_nonneg_left (settle_E_rate β δ lam m E A hδ hE0 hA hA1) hK0
  have h3 := settle_A_rate η C E A (by linarith)
  have hKE : K * (β * lam - δ * m) * E = 2 * γ * E := by rw [hK]
  rw [h3]
  nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hC1),
    mul_nonneg (sub_nonneg.2 hs3) (sub_nonneg.2 hA1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hs2) hK0) hE0]

/-- Anything that shrinks at rate s is at most its start times e^(−s t). -/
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

/-- A path that follows the paper's equations and stays in the region returns to
Asis: its combined distance W is at most W(0) e^(−s t). -/
theorem settles_back (α β γ δ η lam c e m s K : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hm1 : m ≤ 1) (hec : e < c)
    (hK0 : 0 ≤ K) (hK : K * (β * lam - δ * m) = 2 * γ)
    (hs1 : s ≤ α * (1 - m) * c) (hs2 : 2 * s ≤ β * lam - δ * m) (hs3 : s ≤ η)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hR : ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ e ∧ c ≤ C t ∧ C t ≤ 1 ∧ 1 - m ≤ A t ∧ A t ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (1 - C t) + K * E t + (1 - A t)
      ≤ ((1 - C 0) + K * E 0 + (1 - A 0)) * exp (-s * t) := by
  have hW : ∀ x, 0 ≤ x → HasDerivAt (fun x => (1 - C x) + K * E x + (1 - A x))
      ((0 - exoC α γ (C x) (E x) (A x)) + K * exoE β δ lam (E x) (A x)
        + (0 - exoA η (C x) (E x) (A x))) x := by
    intro x hx
    exact (((hasDerivAt_const x (1 : ℝ)).sub (hC x hx)).add ((hE x hx).const_mul K)).add
      ((hasDerivAt_const x (1 : ℝ)).sub (hA x hx))
  apply decay (fun x => (1 - C x) + K * E x + (1 - A x)) _ s hW _ t ht
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR x hx
  have := settle_lyapunov α β γ δ η lam c e m s K (C x) (E x) (A x)
    hα hγ hδ hc hm1 hec hK0 hK hs1 hs2 hs3 h1 h2 h3 h4 h5 h6
  linarith

/-! ## Staying in the region -/

/-- If f' ≥ k f with k continuous, f cannot go from 0 or above to below 0. -/
theorem stays_nonneg (f f' k : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hk : ContinuousOn k (Set.Ici 0))
    (hge : ∀ t, 0 ≤ t → k t * f t ≤ f' t) (h0 : 0 ≤ f 0) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ f t := by
  -- k frozen at its time-0 value before time 0, so it is continuous everywhere
  have hk2 : Continuous (fun u => k (max u 0)) :=
    hk.comp_continuous (continuous_id.max continuous_const) (fun u => le_max_right u 0)
  set K : ℝ → ℝ := fun u => ∫ x in (0 : ℝ)..u, k (max x 0)
  have hK : ∀ u, HasDerivAt K (k (max u 0)) u :=
    fun u => (hk2.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hh : ∀ u, 0 ≤ u → HasDerivAt (fun u => f u * exp (-K u))
      (f' u * exp (-K u) + f u * (exp (-K u) * -k (max u 0))) u := by
    intro u hu
    exact (hf u hu).mul (hK u).neg.exp
  have hmono : MonotoneOn (fun u => f u * exp (-K u)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun u => f' u * exp (-K u) + f u * (exp (-K u) * -k (max u 0))) (convex_Ici 0)
      ?_ ?_ ?_
    · exact fun x hx => (hh x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hh x (le_of_lt hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [max_eq_left (le_of_lt hx)]
      have h := hge x (le_of_lt hx)
      have he := exp_pos (-K x)
      nlinarith [h, he]
  have h1 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  have hK0 : K 0 = 0 := intervalIntegral.integral_same
  simp only [hK0, neg_zero, exp_zero, mul_one] at h1
  by_contra hneg
  push Not at hneg
  have := mul_neg_of_neg_of_pos hneg (exp_pos (-K t))
  linarith

/-- A continuous g that starts above 0 and stays above 0 before time τ is not below 0 at τ. -/
theorem first_touch_nonneg (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Ici 0)) (h0 : 0 < g 0)
    (τ : ℝ) (hτ : 0 ≤ τ) (hbefore : ∀ s, 0 ≤ s → s < τ → 0 < g s) : 0 ≤ g τ := by
  by_contra hneg
  push Not at hneg
  have hmem : (0 : ℝ) ∈ Set.Icc (g τ) (g 0) := ⟨hneg.le, h0.le⟩
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' hτ (hg.mono Set.Icc_subset_Ici_self) hmem
  rcases hs.2.lt_or_eq with hlt | heq
  · exact (hbefore s hs.1 hlt).ne' hgs
  · rw [heq] at hgs
    linarith

/-- A function above 0 before τ, equal to 0 at τ, cannot have a positive slope at τ. -/
theorem touch_contra (g : ℝ → ℝ) (d τ : ℝ) (hd : HasDerivAt g d τ) (hpos : 0 < d)
    (hz : g τ = 0) (hτ : 0 < τ) (hbefore : ∀ s, 0 ≤ s → s < τ → 0 < g s) : False := by
  have hev : ∀ᶠ y in 𝓝[≠] τ, 0 < slope g τ y :=
    (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hpos)
  have hsub : 𝓝[<] τ ≤ 𝓝[≠] τ := nhdsWithin_mono τ (fun y (hy : y < τ) => ne_of_lt hy)
  have hev' : ∀ᶠ y in 𝓝[<] τ, 0 < slope g τ y := hsub hev
  have hio : ∀ᶠ y in 𝓝[<] τ, y ∈ Set.Ioo 0 τ := Ioo_mem_nhdsLT hτ
  obtain ⟨y, hy1, hy2⟩ := (hev'.and hio).exists
  rw [slope_def_field, hz, sub_zero] at hy1
  have hgy := hbefore y hy2.1.le hy2.2
  have hden : y - τ < 0 := by linarith [hy2.2]
  have := div_neg_of_pos_of_neg hgy hden
  linarith

/-- Three margins that start above 0, and are pushed strictly back up whenever one
of them reaches 0, stay above 0 for all later times. -/
theorem barrier3 (g1 g2 g3 g1' g2' g3' : ℝ → ℝ)
    (hd1 : ∀ t, 0 ≤ t → HasDerivAt g1 (g1' t) t) (hd2 : ∀ t, 0 ≤ t → HasDerivAt g2 (g2' t) t)
    (hd3 : ∀ t, 0 ≤ t → HasDerivAt g3 (g3' t) t)
    (h01 : 0 < g1 0) (h02 : 0 < g2 0) (h03 : 0 < g3 0)
    (hpush : ∀ t, 0 ≤ t → 0 ≤ g1 t → 0 ≤ g2 t → 0 ≤ g3 t →
      (g1 t = 0 → 0 < g1' t) ∧ (g2 t = 0 → 0 < g2' t) ∧ (g3 t = 0 → 0 < g3' t))
    (t1 : ℝ) (ht1 : 0 ≤ t1) : 0 < g1 t1 ∧ 0 < g2 t1 ∧ 0 < g3 t1 := by
  have hc1 : ContinuousOn g1 (Set.Ici 0) := fun t ht => (hd1 t ht).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn g2 (Set.Ici 0) := fun t ht => (hd2 t ht).continuousAt.continuousWithinAt
  have hc3 : ContinuousOn g3 (Set.Ici 0) := fun t ht => (hd3 t ht).continuousAt.continuousWithinAt
  by_contra hcon
  have hbad : g1 t1 ≤ 0 ∨ g2 t1 ≤ 0 ∨ g3 t1 ≤ 0 := by
    by_contra h
    push Not at h
    exact hcon h
  have hm : ∀ t, min (g1 t) (min (g2 t) (g3 t)) ≤ 0 ↔ g1 t ≤ 0 ∨ g2 t ≤ 0 ∨ g3 t ≤ 0 :=
    fun t => by rw [min_le_iff, min_le_iff]
  set S : Set ℝ := Set.Icc 0 t1 ∩ (fun t => min (g1 t) (min (g2 t) (g3 t))) ⁻¹' Set.Iic 0
  have hcl : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) →
      IsClosed (Set.Icc 0 t1 ∩ g ⁻¹' Set.Iic 0) := fun g hg =>
    (hg.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSeq : S = (Set.Icc 0 t1 ∩ g1 ⁻¹' Set.Iic 0 ∪ Set.Icc 0 t1 ∩ g2 ⁻¹' Set.Iic 0) ∪
      Set.Icc 0 t1 ∩ g3 ⁻¹' Set.Iic 0 := by
    ext t
    change (t ∈ Set.Icc 0 t1 ∧ min (g1 t) (min (g2 t) (g3 t)) ≤ 0) ↔
      ((t ∈ Set.Icc 0 t1 ∧ g1 t ≤ 0 ∨ t ∈ Set.Icc 0 t1 ∧ g2 t ≤ 0) ∨
        t ∈ Set.Icc 0 t1 ∧ g3 t ≤ 0)
    rw [hm t]
    tauto
  have hSc : IsClosed S := by
    rw [hSeq]
    exact ((hcl g1 hc1).union (hcl g2 hc2)).union (hcl g3 hc3)
  have hSne : S.Nonempty := ⟨t1, ⟨ht1, le_rfl⟩, (hm t1).2 hbad⟩
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hτS : sInf S ∈ S := hSc.csInf_mem hSne hSb
  set τ := sInf S
  have hτ0 : 0 ≤ τ := hτS.1.1
  have hbefore : ∀ s, 0 ≤ s → s < τ → 0 < g1 s ∧ 0 < g2 s ∧ 0 < g3 s := by
    intro s hs hsτ
    by_contra h
    have hb : g1 s ≤ 0 ∨ g2 s ≤ 0 ∨ g3 s ≤ 0 := by
      by_contra h'
      push Not at h'
      exact h h'
    exact absurd (csInf_le hSb ⟨⟨hs, hsτ.le.trans hτS.1.2⟩, (hm s).2 hb⟩) (not_le.2 hsτ)
  have hat1 := first_touch_nonneg g1 hc1 h01 τ hτ0 (fun s hs hst => (hbefore s hs hst).1)
  have hat2 := first_touch_nonneg g2 hc2 h02 τ hτ0 (fun s hs hst => (hbefore s hs hst).2.1)
  have hat3 := first_touch_nonneg g3 hc3 h03 τ hτ0 (fun s hs hst => (hbefore s hs hst).2.2)
  have hp := hpush τ hτ0 hat1 hat2 hat3
  have hτpos : 0 < τ := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : (0 : ℝ) ∈ S := by rw [h]; exact hτS
      rcases (hm 0).1 hz.2 with h' | h' | h'
      · exact absurd h' (not_le.2 h01)
      · exact absurd h' (not_le.2 h02)
      · exact absurd h' (not_le.2 h03)
  rcases (hm τ).1 hτS.2 with h | h | h
  · have hz : g1 τ = 0 := le_antisymm h hat1
    exact touch_contra g1 _ τ (hd1 τ hτ0) (hp.1 hz) hz hτpos (fun s hs hst => (hbefore s hs hst).1)
  · have hz : g2 τ = 0 := le_antisymm h hat2
    exact touch_contra g2 _ τ (hd2 τ hτ0) (hp.2.1 hz) hz hτpos
      (fun s hs hst => (hbefore s hs hst).2.1)
  · have hz : g3 τ = 0 := le_antisymm h hat3
    exact touch_contra g3 _ τ (hd3 τ hτ0) (hp.2.2 hz) hz hτpos
      (fun s hs hst => (hbefore s hs hst).2.2)

/-- A path that follows the paper's equations and starts strictly inside the region
stays in the region for all later times. -/
theorem stays_in_region (α β γ δ η lam c e m : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hc : 0 < c) (hc1 : c ≤ 1) (he : 0 < e) (hec : e < c) (hm : 0 < m)
    (hforce : δ * m < β * lam) (hroom : γ * e < α * (1 - m) * (1 - c))
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hEe0 : E 0 < e) (hcC0 : c < C 0) (hC10 : C 0 ≤ 1)
    (hA0 : 1 - m < A 0) (hA10 : A 0 ≤ 1) :
    ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ e ∧ c ≤ C t ∧ C t ≤ 1 ∧ 1 - m ≤ A t ∧ A t ≤ 1 := by
  have hCc : ContinuousOn C (Set.Ici 0) := fun t ht => (hC t ht).continuousAt.continuousWithinAt
  have hEc : ContinuousOn E (Set.Ici 0) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Set.Ici 0) := fun t ht => (hA t ht).continuousAt.continuousWithinAt
  -- wall 1: E ≥ 0
  have hEnn : ∀ t, 0 ≤ t → 0 ≤ E t :=
    stays_nonneg E (fun t => exoE β δ lam (E t) (A t))
      (fun t => -β * lam + δ * (1 - A t) * (1 - E t)) hE (by fun_prop)
      (fun t _ => le_of_eq (by simp only [exoE]; ring)) hE0
  -- wall 2: C ≥ 0
  have hCnn : ∀ t, 0 ≤ t → 0 ≤ C t :=
    stays_nonneg C (fun t => exoC α γ (C t) (E t) (A t))
      (fun t => α * A t * (1 - C t) - γ * E t) hC (by fun_prop)
      (fun t _ => le_of_eq (by simp only [exoC]; ring)) (by show 0 ≤ C 0; linarith)
  -- wall 3: A ≤ 1
  have hAle : ∀ t, 0 ≤ t → 0 ≤ 1 - A t := by
    refine stays_nonneg (fun t => 1 - A t) (fun t => 0 - exoA η (C t) (E t) (A t))
      (fun _ => -η) (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hA t ht)) continuousOn_const ?_
      (by show 0 ≤ 1 - A 0; linarith)
    intro t _
    show -η * (1 - A t) ≤ 0 - exoA η (C t) (E t) (A t)
    unfold exoA
    nlinarith [mul_nonneg hη.le (le_max_right (E t - C t) 0)]
  -- wall 4: C ≤ 1
  have hCle : ∀ t, 0 ≤ t → 0 ≤ 1 - C t := by
    refine stays_nonneg (fun t => 1 - C t) (fun t => 0 - exoC α γ (C t) (E t) (A t))
      (fun t => -(α * A t * C t)) (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hC t ht))
      (by fun_prop) ?_ (by show 0 ≤ 1 - C 0; linarith)
    intro t ht
    show -(α * A t * C t) * (1 - C t) ≤ 0 - exoC α γ (C t) (E t) (A t)
    unfold exoC
    nlinarith [mul_nonneg (mul_nonneg hγ (hEnn t ht)) (hCnn t ht)]
  -- the three pushed edges
  have hpush : ∀ t, 0 ≤ t → 0 ≤ e - E t → 0 ≤ C t - c → 0 ≤ A t - (1 - m) →
      (e - E t = 0 → 0 < 0 - exoE β δ lam (E t) (A t)) ∧
      (C t - c = 0 → 0 < exoC α γ (C t) (E t) (A t) - 0) ∧
      (A t - (1 - m) = 0 → 0 < exoA η (C t) (E t) (A t) - 0) := by
    intro t ht hg1 hg2 hg3
    have hA1 := hAle t ht
    refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
    · -- at E = e the flow pushes E down
      have hEt : E t = e := by linarith
      have hq : (1 - A t) * (1 - e) ≤ m := by
        nlinarith [mul_nonneg hA1 he.le]
      unfold exoE
      rw [hEt]
      nlinarith [mul_nonneg (mul_nonneg hδ he.le) (sub_nonneg.2 hq),
        mul_pos (sub_pos.2 hforce) he]
    · -- at C = c the flow pushes C up
      have hCt : C t = c := by linarith
      have hEe : E t ≤ e := by linarith
      have hk : 0 < α * A t * (1 - c) - γ * E t := by
        nlinarith [mul_nonneg (mul_nonneg hα (sub_nonneg.2 hc1)) hg3,
          mul_le_mul_of_nonneg_left hEe hγ]
      have hx : exoC α γ (C t) (E t) (A t) = c * (α * A t * (1 - c) - γ * E t) := by
        unfold exoC; rw [hCt]; ring
      rw [hx, sub_zero]
      exact mul_pos hc hk
    · -- at A = 1 - m the flow pushes A up
      have hAt : A t = 1 - m := by linarith
      have hEC : E t - C t ≤ 0 := by linarith
      unfold exoA
      rw [max_eq_right hEC, hAt]
      nlinarith [mul_pos hη hm]
  have hb := barrier3 (fun t => e - E t) (fun t => C t - c) (fun t => A t - (1 - m))
    (fun t => 0 - exoE β δ lam (E t) (A t)) (fun t => exoC α γ (C t) (E t) (A t) - 0)
    (fun t => exoA η (C t) (E t) (A t) - 0)
    (fun t ht => (hasDerivAt_const t e).sub (hE t ht))
    (fun t ht => (hC t ht).sub (hasDerivAt_const t c))
    (fun t ht => (hA t ht).sub (hasDerivAt_const t (1 - m)))
    (by show 0 < e - E 0; linarith) (by show 0 < C 0 - c; linarith)
    (by show 0 < A 0 - (1 - m); linarith) hpush
  intro t ht
  have h123 : 0 < e - E t ∧ 0 < C t - c ∧ 0 < A t - (1 - m) := hb t ht
  obtain ⟨h1, h2, h3⟩ := h123
  exact ⟨hEnn t ht, by linarith, by linarith, by linarith [hCle t ht], by linarith,
    by linarith [hAle t ht]⟩

/-- The whole result, with no trusted step: a path that starts strictly inside the
region returns to Asis, W(t) ≤ W(0) e^(−s t). -/
theorem settles_back_full (α β γ δ η lam c e m s K : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hc : 0 < c) (hc1 : c ≤ 1) (he : 0 < e) (hec : e < c) (hm : 0 < m) (hm1 : m ≤ 1)
    (hforce : δ * m < β * lam) (hroom : γ * e < α * (1 - m) * (1 - c))
    (hK0 : 0 ≤ K) (hK : K * (β * lam - δ * m) = 2 * γ)
    (hs1 : s ≤ α * (1 - m) * c) (hs2 : 2 * s ≤ β * lam - δ * m) (hs3 : s ≤ η)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hEe0 : E 0 < e) (hcC0 : c < C 0) (hC10 : C 0 ≤ 1)
    (hA0 : 1 - m < A 0) (hA10 : A 0 ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    (1 - C t) + K * E t + (1 - A t)
      ≤ ((1 - C 0) + K * E 0 + (1 - A 0)) * exp (-s * t) :=
  settles_back α β γ δ η lam c e m s K C E A hα hγ hδ hc.le hm1 hec hK0 hK hs1 hs2 hs3
    hC hE hA
    (stays_in_region α β γ δ η lam c e m C E A hα hγ hδ hη hc hc1 he hec hm hforce hroom
      hC hE hA hE0 hEe0 hcC0 hC10 hA0 hA10) t ht

/-! ## Escaping let go -/

/-- Above λc, let go is not a trap. Near the let-go point (C ≈ 0, A ≈ 1 − E*, E ≈ E*)
the told-true part grows at rate α(1 − E*) − γE*, which is above 0 exactly when
λ > λc (LetGo.letgo_trap_iff). So take any window C ≤ c₁, A ≥ a₁, E ≤ e₁ where
the growth rate α a₁ (1 − c₁) − γ e₁ is at least some μ > 0: a path with any
told-true part at all (C(0) > 0) cannot stay in that window forever. -/
theorem letgo_escape (α γ c₁ a₁ e₁ μ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (ha₁ : 0 ≤ a₁) (hc₁ : c₁ ≤ 1) (hμ : 0 < μ)
    (hrate : μ ≤ α * a₁ * (1 - c₁) - γ * e₁)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hEc : ContinuousOn E (Set.Ici 0)) (hAc : ContinuousOn A (Set.Ici 0)) (hC0 : 0 < C 0) :
    ¬ (∀ t, 0 ≤ t → C t ≤ c₁ ∧ a₁ ≤ A t ∧ E t ≤ e₁) := by
  intro hstay
  have hCc : ContinuousOn C (Set.Ici 0) := fun t ht => (hC t ht).continuousAt.continuousWithinAt
  have hCnn : ∀ t, 0 ≤ t → 0 ≤ C t :=
    stays_nonneg C (fun t => exoC α γ (C t) (E t) (A t))
      (fun t => α * A t * (1 - C t) - γ * E t) hC (by fun_prop)
      (fun t _ => le_of_eq (by simp only [exoC]; ring)) hC0.le
  -- while in the window, C grows at least like C(0) e^(μ t)
  have hgrow : ∀ t, 0 ≤ t → 0 ≤ C t - C 0 * exp (μ * t) := by
    have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t => C t - C 0 * exp (μ * t))
        (exoC α γ (C t) (E t) (A t) - C 0 * (exp (μ * t) * μ)) t := by
      intro t ht
      have h1 : HasDerivAt (fun x => μ * x) μ t := by
        simpa using (hasDerivAt_id t).const_mul μ
      exact (hC t ht).sub (h1.exp.const_mul (C 0))
    refine stays_nonneg (fun t => C t - C 0 * exp (μ * t))
      (fun t => exoC α γ (C t) (E t) (A t) - C 0 * (exp (μ * t) * μ))
      (fun _ => μ) hd continuousOn_const ?_ (by show 0 ≤ C 0 - C 0 * exp (μ * 0); simp)
    intro t ht
    show μ * (C t - C 0 * exp (μ * t)) ≤ exoC α γ (C t) (E t) (A t) - C 0 * (exp (μ * t) * μ)
    obtain ⟨h1, h2, h3⟩ := hstay t ht
    have hk : μ ≤ α * A t * (1 - C t) - γ * E t := by
      nlinarith [mul_nonneg (mul_nonneg hα (sub_nonneg.2 h2)) (sub_nonneg.2 (le_trans h1 hc₁)),
        mul_nonneg (mul_nonneg hα ha₁) (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left h3 hγ]
    have hx : exoC α γ (C t) (E t) (A t) = C t * (α * A t * (1 - C t) - γ * E t) := by
      unfold exoC; ring
    rw [hx]
    nlinarith [mul_nonneg (hCnn t ht) (sub_nonneg.2 hk)]
  -- pick a time late enough that C(0) e^(μ t) has passed c₁
  have hp : 0 < C 0 * μ := mul_pos hC0 hμ
  set T := (|c₁| + 1) / (C 0 * μ) with hT
  have hT0 : 0 ≤ T := div_nonneg (by positivity) hp.le
  have hTm : C 0 * μ * T = |c₁| + 1 := by
    rw [hT]
    exact mul_div_cancel₀ _ hp.ne'
  have he : 1 + μ * T ≤ exp (μ * T) := by
    have := add_one_le_exp (μ * T)
    linarith
  have hbig : c₁ < C 0 * exp (μ * T) := by
    have h1 : C 0 * (1 + μ * T) ≤ C 0 * exp (μ * T) := mul_le_mul_of_nonneg_left he hC0.le
    have h2 : c₁ ≤ |c₁| := le_abs_self c₁
    nlinarith [hTm]
  have hg := hgrow T hT0
  have hw := (hstay T hT0).1
  linarith

end Settle
