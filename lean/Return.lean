import Mathlib

/-!
# A path in region R1 reaches Asis

The paper's Proposition 3 (a) for region R1: a start with some told-true part
(C > 0) where the force beats the pull of the outside word, βλ > δ max(1 − A, E),
goes on to reach Asis. Proved for the paper's three equations, with no trusted step.

How, for sizes m₁ < m₂ ≤ 1 with E(0) < m₁, 1 − A(0) < m₂ and δ m₂ < βλ (any start
in R1 with A > 0 has such sizes):
* the box E < m₁, A > 1 − m₂ is never left (`r1_box`), by the same barrier argument
  as Settle.lean;
* the self is never lost: C(t) ≥ C(0) e^(−γ t) > 0 (`c_stays_pos`);
* the outside word and the distance from wholeness fade together:
  W₂ = (1 − A) + K₂ E shrinks at rate s₂ (`w2_decay`), so after some time T₁ both
  E < e and 1 − A < m hold for good (`eventually_below`, `late_small`);
* then the self cannot stay below c forever (Settle.letgo_escape, from T₁ on), so at
  some T it is inside Settle's region, and from there it settles back to Asis at
  rate s (Settle.settles_back_full, from T on): `r1_reaches_asis`.

And Proposition 3 (d): a kick from Asis to (1, E_k, 1) with E_k below α/(α + γ) lands
strictly inside R2, so it comes back, for every force βλ > 0 (`kick_absorbed`). The
sizes the proofs need always exist (`sizes_exist`).

Paths need to follow the equations only from time 0 on (each hypothesis reads
`∀ t, 0 ≤ t → HasDerivAt …`), as in Settle.lean: run backwards, the equations blow
up from almost every start, so the all-time form would cover almost no starts.

The first part of this file repeats Settle.lean word for word (each file is checked
on its own), then the new steps follow. In the engine: `in_return_r1`, `rhs` and
`simulate` in dynamics.py.
-/

namespace Return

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
      (fun _ => -η) (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hA t ht))
      continuousOn_const ?_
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


/-! ## New: from R1 to Settle's region -/

/-- The four walls together: E ≥ 0, C ≥ 0, A ≤ 1, C ≤ 1. -/
theorem walls (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1) (hA10 : A 0 ≤ 1) :
    ∀ t, 0 ≤ t → 0 ≤ E t ∧ 0 ≤ C t ∧ A t ≤ 1 ∧ C t ≤ 1 := by
  have hCc : ContinuousOn C (Set.Ici 0) := fun t ht => (hC t ht).continuousAt.continuousWithinAt
  have hEc : ContinuousOn E (Set.Ici 0) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Set.Ici 0) := fun t ht => (hA t ht).continuousAt.continuousWithinAt
  have hEnn : ∀ t, 0 ≤ t → 0 ≤ E t :=
    stays_nonneg E (fun t => exoE β δ lam (E t) (A t))
      (fun t => -β * lam + δ * (1 - A t) * (1 - E t)) hE (by fun_prop)
      (fun t _ => le_of_eq (by simp only [exoE]; ring)) hE0
  have hCnn : ∀ t, 0 ≤ t → 0 ≤ C t :=
    stays_nonneg C (fun t => exoC α γ (C t) (E t) (A t))
      (fun t => α * A t * (1 - C t) - γ * E t) hC (by fun_prop)
      (fun t _ => le_of_eq (by simp only [exoC]; ring)) hC0
  have hAle : ∀ t, 0 ≤ t → 0 ≤ 1 - A t := by
    refine stays_nonneg (fun t => 1 - A t) (fun t => 0 - exoA η (C t) (E t) (A t))
      (fun _ => -η) (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hA t ht))
      continuousOn_const ?_
      (by show 0 ≤ 1 - A 0; linarith)
    intro t _
    show -η * (1 - A t) ≤ 0 - exoA η (C t) (E t) (A t)
    unfold exoA
    nlinarith [mul_nonneg hη.le (le_max_right (E t - C t) 0)]
  have hCle : ∀ t, 0 ≤ t → 0 ≤ 1 - C t := by
    refine stays_nonneg (fun t => 1 - C t) (fun t => 0 - exoC α γ (C t) (E t) (A t))
      (fun t => -(α * A t * C t)) (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hC t ht))
      (by fun_prop) ?_ (by show 0 ≤ 1 - C 0; linarith)
    intro t ht
    show -(α * A t * C t) * (1 - C t) ≤ 0 - exoC α γ (C t) (E t) (A t)
    unfold exoC
    nlinarith [mul_nonneg (mul_nonneg hγ (hEnn t ht)) (hCnn t ht)]
  intro t ht
  exact ⟨hEnn t ht, hCnn t ht, by linarith [hAle t ht], by linarith [hCle t ht]⟩

/-- The R1 box E < m₁, A > 1 − m₂ is never left. -/
theorem r1_box (α β γ δ η lam m₁ m₂ : ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (_hm₂ : m₂ ≤ 1)
    (hforce : δ * m₂ < β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hEm0 : E 0 < m₁) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA0 : 1 - m₂ < A 0) (hA10 : A 0 ≤ 1) :
    ∀ t, 0 ≤ t → E t < m₁ ∧ 1 - m₂ < A t := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hpush : ∀ t, 0 ≤ t → 0 ≤ m₁ - E t → 0 ≤ A t - (1 - m₂) → 0 ≤ (fun _ => (1 : ℝ)) t →
      (m₁ - E t = 0 → 0 < 0 - exoE β δ lam (E t) (A t)) ∧
      (A t - (1 - m₂) = 0 → 0 < exoA η (C t) (E t) (A t) - 0) ∧
      ((fun _ => (1 : ℝ)) t = 0 → 0 < (fun _ => (0 : ℝ)) t) := by
    intro t ht hg1 hg2 _
    obtain ⟨hEnn, hCnn, hA1, _⟩ := hw t ht
    refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
    · -- at E = m₁ the flow pushes E down
      have hEt : E t = m₁ := by linarith
      have hq : (1 - A t) * (1 - m₁) ≤ m₂ := by
        nlinarith [mul_nonneg (sub_nonneg.2 hA1) hm₁.le]
      unfold exoE
      rw [hEt]
      nlinarith [mul_nonneg (mul_nonneg hδ hm₁.le) (sub_nonneg.2 hq),
        mul_pos (sub_pos.2 hforce) hm₁]
    · -- at A = 1 − m₂ the flow pushes A up
      have hAt : A t = 1 - m₂ := by linarith
      have hmx : max (E t - C t) 0 ≤ m₁ := max_le (by linarith) hm₁.le
      unfold exoA
      rw [hAt]
      nlinarith [mul_pos hη (sub_pos.2 hm₁₂), mul_le_mul_of_nonneg_left hmx hη.le]
    · norm_num at hz
  have hb := barrier3 (fun t => m₁ - E t) (fun t => A t - (1 - m₂)) (fun _ => (1 : ℝ))
    (fun t => 0 - exoE β δ lam (E t) (A t)) (fun t => exoA η (C t) (E t) (A t) - 0)
    (fun _ => (0 : ℝ))
    (fun t ht => (hasDerivAt_const t m₁).sub (hE t ht))
    (fun t ht => (hA t ht).sub (hasDerivAt_const t (1 - m₂)))
    (fun t _ => hasDerivAt_const t (1 : ℝ))
    (by show 0 < m₁ - E 0; linarith) (by show 0 < A 0 - (1 - m₂); linarith)
    (by norm_num) hpush
  intro t ht
  have h123 : 0 < m₁ - E t ∧ 0 < A t - (1 - m₂) ∧ (0 : ℝ) < 1 := hb t ht
  obtain ⟨h1, h2, _⟩ := h123
  exact ⟨by linarith, by linarith⟩

/-- The self is never lost: C(t) ≥ C(0) e^(−γ t). -/
theorem c_stays_pos (α β γ δ η lam m₁ m₂ : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂)
    (hm₂ : m₂ ≤ 1) (hforce : δ * m₂ < β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hEm0 : E 0 < m₁) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA0 : 1 - m₂ < A 0) (hA10 : A 0 ≤ 1) :
    ∀ t, 0 ≤ t → C 0 * exp (-γ * t) ≤ C t := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hbox := r1_box α β γ δ η lam m₁ m₂ C E A hγ hδ hη hm₁ hm₁₂ hm₂ hforce hC hE hA
    hE0 hEm0 hC0 hC10 hA0 hA10
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t => C t - C 0 * exp (-γ * t))
      (exoC α γ (C t) (E t) (A t) - C 0 * (exp (-γ * t) * -γ)) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => -γ * x) (-γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-γ)
    exact (hC t ht).sub (h1.exp.const_mul (C 0))
  have hge : ∀ t, 0 ≤ t → -γ * (C t - C 0 * exp (-γ * t))
      ≤ exoC α γ (C t) (E t) (A t) - C 0 * (exp (-γ * t) * -γ) := by
    intro t ht
    obtain ⟨hEnn, hCnn, _, hC1⟩ := hw t ht
    obtain ⟨hEm, hAm⟩ := hbox t ht
    have hAnn : 0 ≤ A t := by linarith
    have h1 : 0 ≤ α * A t * C t * (1 - C t) :=
      mul_nonneg (mul_nonneg (mul_nonneg hα hAnn) hCnn) (sub_nonneg.2 hC1)
    have h2 : 0 ≤ γ * C t * (1 - E t) := mul_nonneg (mul_nonneg hγ hCnn) (by linarith)
    unfold exoC
    nlinarith [h1, h2]
  have hf := stays_nonneg (fun t => C t - C 0 * exp (-γ * t))
    (fun t => exoC α γ (C t) (E t) (A t) - C 0 * (exp (-γ * t) * -γ))
    (fun _ => -γ) hd continuousOn_const hge (by show 0 ≤ C 0 - C 0 * exp (-γ * 0); simp)
  intro t ht
  have h3 : 0 ≤ C t - C 0 * exp (-γ * t) := hf t ht
  linarith

/-- W₂ = (1 − A) + K₂ E shrinks at rate s₂, so W₂(t) ≤ W₂(0) e^(−s₂ t). -/
theorem w2_decay (α β γ δ η lam m₁ m₂ K₂ s₂ : ℝ) (C E A : ℝ → ℝ)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂)
    (hm₂ : m₂ ≤ 1) (hforce : δ * m₂ < β * lam)
    (hK₂ : 1 ≤ K₂) (hK₂r : 2 * η ≤ K₂ * (β * lam - δ * m₂)) (hs₂η : s₂ ≤ η)
    (hs₂K : s₂ * K₂ ≤ η)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hEm0 : E 0 < m₁) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA0 : 1 - m₂ < A 0) (hA10 : A 0 ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    (1 - A t) + K₂ * E t ≤ ((1 - A 0) + K₂ * E 0) * exp (-s₂ * t) := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hbox := r1_box α β γ δ η lam m₁ m₂ C E A hγ hδ hη hm₁ hm₁₂ hm₂ hforce hC hE hA
    hE0 hEm0 hC0 hC10 hA0 hA10
  have hW : ∀ x, 0 ≤ x → HasDerivAt (fun x => (1 - A x) + K₂ * E x)
      ((0 - exoA η (C x) (E x) (A x)) + K₂ * exoE β δ lam (E x) (A x)) x := by
    intro x hx
    exact ((hasDerivAt_const x (1 : ℝ)).sub (hA x hx)).add ((hE x hx).const_mul K₂)
  apply decay (fun x => (1 - A x) + K₂ * E x) _ s₂ hW _ t ht
  intro x hx
  obtain ⟨hEnn, hCnn, hA1, _⟩ := hw x hx
  obtain ⟨_, hAm⟩ := hbox x hx
  have hK0 : 0 ≤ K₂ := by linarith
  have he := mul_le_mul_of_nonneg_left
    (settle_E_rate β δ lam m₂ (E x) (A x) hδ hEnn hAm.le hA1) hK0
  have hmx : max (E x - C x) 0 ≤ E x := max_le (by linarith) hEnn
  have hm := mul_le_mul_of_nonneg_left hmx hη.le
  have hk := mul_le_mul_of_nonneg_right hK₂r hEnn
  change (0 - exoA η (C x) (E x) (A x)) + K₂ * exoE β δ lam (E x) (A x)
    ≤ -s₂ * ((1 - A x) + K₂ * E x)
  unfold exoA
  nlinarith [mul_nonneg (sub_nonneg.2 hs₂η) (sub_nonneg.2 hA1),
    mul_nonneg (sub_nonneg.2 hs₂K) hEnn]

/-- Anything below W₀ e^(−s t) is below any ε > 0 from some time on. -/
theorem eventually_below (W0 s ε : ℝ) (hW0 : 0 ≤ W0) (hs : 0 < s) (hε : 0 < ε) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → W0 * exp (-s * t) < ε := by
  have hp : 0 < s * ε := mul_pos hs hε
  refine ⟨W0 / (s * ε), div_nonneg hW0 hp.le, fun t ht => ?_⟩
  have hT : s * ε * (W0 / (s * ε)) = W0 := mul_div_cancel₀ _ hp.ne'
  have hst : W0 ≤ s * ε * t := by
    have h := mul_le_mul_of_nonneg_left ht hp.le
    rw [hT] at h
    exact h
  have he : 1 + s * t ≤ exp (s * t) := by
    have := add_one_le_exp (s * t)
    linarith
  have hx : exp (s * t) * exp (-s * t) = 1 := by
    rw [← exp_add, show s * t + -s * t = 0 by ring, exp_zero]
  have h1 : W0 < ε * exp (s * t) := by
    nlinarith [mul_le_mul_of_nonneg_left he hε.le]
  calc W0 * exp (-s * t) < ε * exp (s * t) * exp (-s * t) :=
        mul_lt_mul_of_pos_right h1 (exp_pos _)
    _ = ε := by rw [mul_assoc, hx, mul_one]

/-- A path moved on by a time a still follows the same equations. -/
theorem shift_deriv (f f' : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) :
    ∀ t, 0 ≤ t → HasDerivAt (fun x => f (x + a)) (f' (t + a)) t := by
  intro t ht
  have h := HasDerivAt.comp (h := fun x => x + a) t (hf (t + a) (by linarith))
    ((hasDerivAt_id t).add_const a)
  rw [mul_one] at h
  exact h

/-- A function continuous from time 0 on is still so after a forward time shift. -/
theorem shift_cont (f : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a) (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (fun x => f (x + a)) (Set.Ici 0) := by
  have hc : Continuous (fun x : ℝ => x + a) := by fun_prop
  refine hf.comp hc.continuousOn ?_
  intro x hx
  have hx0 : (0 : ℝ) ≤ x := hx
  change 0 ≤ x + a
  linarith

/-- So from some time T₁ on, both E < e and 1 − A < m hold for good. -/
theorem late_small (α β γ δ η lam m₁ m₂ K₂ s₂ e m : ℝ) (C E A : ℝ → ℝ)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂)
    (hm₂ : m₂ ≤ 1) (hforce : δ * m₂ < β * lam)
    (hK₂ : 1 ≤ K₂) (hK₂r : 2 * η ≤ K₂ * (β * lam - δ * m₂)) (hs₂ : 0 < s₂)
    (hs₂η : s₂ ≤ η) (hs₂K : s₂ * K₂ ≤ η) (he : 0 < e) (hm : 0 < m)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hEm0 : E 0 < m₁) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA0 : 1 - m₂ < A 0) (hA10 : A 0 ≤ 1) :
    ∃ T₁, 0 ≤ T₁ ∧ ∀ t, T₁ ≤ t → E t < e ∧ 1 - A t < m := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hW0 : 0 ≤ (1 - A 0) + K₂ * E 0 := by nlinarith
  obtain ⟨T₁, hT₁, hlate⟩ := eventually_below _ s₂ (min e m) hW0 hs₂ (lt_min he hm)
  refine ⟨T₁, hT₁, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans hT₁ ht
  have hd := w2_decay α β γ δ η lam m₁ m₂ K₂ s₂ C E A hγ hδ hη hm₁ hm₁₂ hm₂ hforce hK₂ hK₂r
    hs₂η hs₂K hC hE hA hE0 hEm0 hC0 hC10 hA0 hA10 t ht0
  have hl := hlate t ht
  obtain ⟨hEnn, _, hA1, _⟩ := hw t ht0
  have h1 := min_le_left e m
  have h2 := min_le_right e m
  have hKE : E t ≤ K₂ * E t := by nlinarith
  constructor <;> nlinarith

/-- A path that starts in the R1 box with some told-true part reaches Asis: from some
time T on it is in Settle's region, and W(t + T) ≤ W(T) e^(−s t). -/
theorem r1_reaches_asis (α β γ δ η lam m₁ m₂ K₂ s₂ c e m s K : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (hm₂ : m₂ ≤ 1) (hforce₂ : δ * m₂ < β * lam)
    (hK₂ : 1 ≤ K₂) (hK₂r : 2 * η ≤ K₂ * (β * lam - δ * m₂)) (hs₂ : 0 < s₂)
    (hs₂η : s₂ ≤ η) (hs₂K : s₂ * K₂ ≤ η)
    (hc : 0 < c) (hc1 : c < 1) (he : 0 < e) (hec : e < c) (hm : 0 < m) (hm1 : m ≤ 1)
    (hforce : δ * m < β * lam) (hroom : γ * e < α * (1 - m) * (1 - c))
    (hK0 : 0 ≤ K) (hK : K * (β * lam - δ * m) = 2 * γ)
    (hs1 : s ≤ α * (1 - m) * c) (hs2 : 2 * s ≤ β * lam - δ * m) (hs3 : s ≤ η)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hEm0 : E 0 < m₁) (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1)
    (hA0 : 1 - m₂ < A 0) (hA10 : A 0 ≤ 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
        ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t) := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0.le hC10 hA10
  have hpos := c_stays_pos α β γ δ η lam m₁ m₂ C E A hα hγ hδ hη hm₁ hm₁₂ hm₂ hforce₂
    hC hE hA hE0 hEm0 hC0.le hC10 hA0 hA10
  obtain ⟨T₁, hT₁, hlate⟩ := late_small α β γ δ η lam m₁ m₂ K₂ s₂ e m C E A hγ hδ hη hm₁
    hm₁₂ hm₂ hforce₂ hK₂ hK₂r hs₂ hs₂η hs₂K he hm hC hE hA hE0 hEm0 hC0.le hC10 hA0 hA10
  -- from T₁ on, the self cannot stay below c (letgo_escape, moved on by T₁)
  have hC₁ := shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) T₁ hT₁ hC
  have hE₁ := shift_deriv E (fun t => exoE β δ lam (E t) (A t)) T₁ hT₁ hE
  have hA₁ := shift_deriv A (fun t => exoA η (C t) (E t) (A t)) T₁ hT₁ hA
  have hCT₁ : 0 < C (0 + T₁) := by
    rw [zero_add]
    exact lt_of_lt_of_le (mul_pos hC0 (exp_pos _)) (hpos T₁ hT₁)
  have hesc := letgo_escape α γ c (1 - m) e (α * (1 - m) * (1 - c) - γ * e)
    (fun t => C (t + T₁)) (fun t => E (t + T₁)) (fun t => A (t + T₁)) hα hγ (by linarith)
    hc1.le (by linarith) le_rfl hC₁
    (fun t ht => (hE₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hA₁ t ht).continuousAt.continuousWithinAt) hCT₁
  have hup : ∃ t, 0 ≤ t ∧ c < C (t + T₁) := by
    by_contra hno
    push Not at hno
    apply hesc
    intro t ht
    have hl := hlate (t + T₁) (by linarith)
    exact ⟨hno t ht, by show 1 - m ≤ A (t + T₁); linarith [hl.2], hl.1.le⟩
  obtain ⟨t₂, ht₂, hcC⟩ := hup
  -- at T = t₂ + T₁ the path is inside Settle's region: settle back from there
  set T := t₂ + T₁ with hTdef
  have hT : 0 ≤ T := by linarith
  have hlT := hlate T (by linarith)
  obtain ⟨hET, _, hAT, hCT⟩ := hw T hT
  refine ⟨T, hT, fun t ht => ?_⟩
  have h := settles_back_full α β γ δ η lam c e m s K
    (fun t => C (t + T)) (fun t => E (t + T)) (fun t => A (t + T))
    hα hγ hδ hη hc hc1.le he hec hm hm1 hforce hroom hK0 hK hs1 hs2 hs3
    (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) T hT hC)
    (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) T hT hE)
    (shift_deriv A (fun t => exoA η (C t) (E t) (A t)) T hT hA)
    (by simpa using hET) (by simpa using hlT.1) (by simpa using hcC)
    (by simpa using hCT) (by simp only [zero_add]; linarith [hlT.2])
    (by simpa using hAT) t ht
  simpa using h

/-! ## New: region R2 reaches Asis

Region R2: the outside word is below the self (E < C), the self can grow against it
(α A (1 − E) > γ E), and the force holds the outside word down
(δ (1 − A)(1 − E) < βλ). Started strictly inside, these three margins stay above 0
for good (`r2_stays`): while all three are at least 0, each one's rate is at least a
multiple of itself (the others only help), so none can be the first to reach 0
(`first_exit3`, `stays_pos_upto`). Then wholeness returns at rate η, the outside word
fades, the path enters the R1 box, and `r1_reaches_asis` takes it home
(`r2_reaches_asis`). -/

/-- Two more walls: E ≤ 1 and A ≥ 0. -/
theorem walls2 (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) :
    ∀ t, 0 ≤ t → E t ≤ 1 ∧ 0 ≤ A t := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hEc : ContinuousOn E (Set.Ici 0) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Set.Ici 0) := fun t ht => (hA t ht).continuousAt.continuousWithinAt
  have hE1 : ∀ t, 0 ≤ t → 0 ≤ 1 - E t := by
    refine stays_nonneg (fun t => 1 - E t) (fun t => 0 - exoE β δ lam (E t) (A t))
      (fun t => -(δ * (1 - A t) * E t))
      (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hE t ht))
      (by fun_prop) ?_ (by show 0 ≤ 1 - E 0; linarith)
    intro t ht
    show -(δ * (1 - A t) * E t) * (1 - E t) ≤ 0 - exoE β δ lam (E t) (A t)
    obtain ⟨hEnn, _, _, _⟩ := hw t ht
    unfold exoE
    nlinarith [mul_nonneg hβlam hEnn]
  have hA0 : ∀ t, 0 ≤ t → 0 ≤ A t := by
    refine stays_nonneg A (fun t => exoA η (C t) (E t) (A t)) (fun _ => -η) hA
      continuousOn_const ?_ hA00
    intro t ht
    show -η * A t ≤ exoA η (C t) (E t) (A t)
    obtain ⟨_, hCnn, _, _⟩ := hw t ht
    have hmx : max (E t - C t) 0 ≤ 1 := max_le (by linarith [hE1 t ht]) zero_le_one
    unfold exoA
    nlinarith [mul_nonneg hη.le (sub_nonneg.2 hmx)]
  intro t ht
  exact ⟨by linarith [hE1 t ht], hA0 t ht⟩

/-- If f' ≥ k f on [0, τ] with k continuous and f(0) > 0, then f(τ) > 0. -/
theorem stays_pos_upto (f f' k : ℝ → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hk : ContinuousOn k (Set.Ici 0))
    (hge : ∀ t, 0 ≤ t → t ≤ τ → k t * f t ≤ f' t) (h0 : 0 < f 0) : 0 < f τ := by
  have hk2 : Continuous (fun u => k (max u 0)) :=
    hk.comp_continuous (continuous_id.max continuous_const) (fun u => le_max_right u 0)
  set K : ℝ → ℝ := fun u => ∫ x in (0 : ℝ)..u, k (max x 0)
  have hK : ∀ u, HasDerivAt K (k (max u 0)) u :=
    fun u => (hk2.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hh : ∀ u, 0 ≤ u → HasDerivAt (fun u => f u * exp (-K u))
      (f' u * exp (-K u) + f u * (exp (-K u) * -k (max u 0))) u := by
    intro u hu
    exact (hf u hu).mul (hK u).neg.exp
  have hmono : MonotoneOn (fun u => f u * exp (-K u)) (Set.Icc 0 τ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun u => f' u * exp (-K u) + f u * (exp (-K u) * -k (max u 0))) (convex_Icc 0 τ)
      ?_ ?_ ?_
    · exact fun x hx => (hh x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hh x (le_of_lt hx.1)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [max_eq_left (le_of_lt hx.1)]
      have h := hge x (le_of_lt hx.1) (le_of_lt hx.2)
      have he := exp_pos (-K x)
      nlinarith [h, he]
  have h1 := hmono (Set.left_mem_Icc.2 hτ) (Set.right_mem_Icc.2 hτ) hτ
  have hK0 : K 0 = 0 := intervalIntegral.integral_same
  simp only [hK0, neg_zero, exp_zero, mul_one] at h1
  by_contra hneg
  push Not at hneg
  have he := exp_pos (-K τ)
  nlinarith [mul_nonneg (neg_nonneg.mpr hneg) he.le]

/-- Three continuous margins that start above 0, and are above 0 at any time τ up to
which all three have stayed at least 0, stay above 0 for good. -/
theorem first_exit3 (g1 g2 g3 : ℝ → ℝ) (hc1 : ContinuousOn g1 (Set.Ici 0))
    (hc2 : ContinuousOn g2 (Set.Ici 0)) (hc3 : ContinuousOn g3 (Set.Ici 0))
    (h01 : 0 < g1 0) (h02 : 0 < g2 0) (h03 : 0 < g3 0)
    (hstep : ∀ τ, 0 ≤ τ → (∀ s, 0 ≤ s → s ≤ τ → 0 ≤ g1 s ∧ 0 ≤ g2 s ∧ 0 ≤ g3 s) →
      0 < g1 τ ∧ 0 < g2 τ ∧ 0 < g3 τ)
    (t1 : ℝ) (ht1 : 0 ≤ t1) : 0 < g1 t1 ∧ 0 < g2 t1 ∧ 0 < g3 t1 := by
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
  have hall : ∀ s, 0 ≤ s → s ≤ τ → 0 ≤ g1 s ∧ 0 ≤ g2 s ∧ 0 ≤ g3 s := by
    intro s hs hsτ
    rcases hsτ.lt_or_eq with h | h
    · obtain ⟨a, b, c⟩ := hbefore s hs h
      exact ⟨a.le, b.le, c.le⟩
    · rw [h]
      exact ⟨hat1, hat2, hat3⟩
  have hp := hstep τ hτ0 hall
  rcases (hm τ).1 hτS.2 with h | h | h
  · exact absurd h (not_le.2 hp.1)
  · exact absurd h (not_le.2 hp.2.1)
  · exact absurd h (not_le.2 hp.2.2)

/-- Started strictly inside R2, a path stays strictly inside R2 for good. -/
theorem r2_stays (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (h1 : 0 < C 0 - E 0) (h2 : 0 < α * A 0 * (1 - E 0) - γ * E 0)
    (h3 : 0 < β * lam - δ * (1 - A 0) * (1 - E 0)) :
    ∀ t, 0 ≤ t → 0 < C t - E t ∧ 0 < α * A t * (1 - E t) - γ * E t ∧
      0 < β * lam - δ * (1 - A t) * (1 - E t) := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
  have hCc : ContinuousOn C (Set.Ici 0) := fun t ht => (hC t ht).continuousAt.continuousWithinAt
  have hEc : ContinuousOn E (Set.Ici 0) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Set.Ici 0) := fun t ht => (hA t ht).continuousAt.continuousWithinAt
  have hd1 : ∀ t, 0 ≤ t → HasDerivAt (fun t => C t - E t)
      (exoC α γ (C t) (E t) (A t) - exoE β δ lam (E t) (A t)) t :=
    fun t ht => (hC t ht).sub (hE t ht)
  have hd2 : ∀ t, 0 ≤ t → HasDerivAt (fun t => α * A t * (1 - E t) - γ * E t)
      (α * exoA η (C t) (E t) (A t) * (1 - E t)
        + α * A t * (0 - exoE β δ lam (E t) (A t)) - γ * exoE β δ lam (E t) (A t)) t :=
    fun t ht => (((hA t ht).const_mul α).mul ((hasDerivAt_const t (1 : ℝ)).sub (hE t ht))).sub
      ((hE t ht).const_mul γ)
  have hd3 : ∀ t, 0 ≤ t → HasDerivAt (fun t => β * lam - δ * (1 - A t) * (1 - E t))
      (0 - (δ * (0 - exoA η (C t) (E t) (A t)) * (1 - E t)
        + δ * (1 - A t) * (0 - exoE β δ lam (E t) (A t)))) t :=
    fun t ht => (hasDerivAt_const t (β * lam)).sub
      ((((hasDerivAt_const t (1 : ℝ)).sub (hA t ht)).const_mul δ).mul
        ((hasDerivAt_const t (1 : ℝ)).sub (hE t ht)))
  refine first_exit3 (fun t => C t - E t) (fun t => α * A t * (1 - E t) - γ * E t)
    (fun t => β * lam - δ * (1 - A t) * (1 - E t)) (by fun_prop) (by fun_prop) (by fun_prop)
    h1 h2 h3 ?_
  intro τ hτ hall
  -- on [0, τ] all three margins are at least 0, so each one's rate is at least a
  -- multiple of itself
  have facts : ∀ t, 0 ≤ t → t ≤ τ → 0 ≤ E t ∧ 0 ≤ C t ∧ A t ≤ 1 ∧ E t ≤ 1 ∧ 0 ≤ A t ∧
      0 ≤ C t - E t ∧ 0 ≤ α * A t * (1 - E t) - γ * E t ∧
      0 ≤ β * lam - δ * (1 - A t) * (1 - E t) ∧ max (E t - C t) 0 = 0 := by
    intro t ht htτ
    obtain ⟨g1, g2, g3⟩ := hall t ht htτ
    have g1' : 0 ≤ C t - E t := g1
    obtain ⟨hEnn, hCnn, hA1, _⟩ := hw t ht
    obtain ⟨hE1, hAnn⟩ := hw2 t ht
    exact ⟨hEnn, hCnn, hA1, hE1, hAnn, g1', g2, g3, max_eq_right (by linarith)⟩
  refine ⟨stays_pos_upto (fun t => C t - E t) _ (fun t => -(α * A t * C t)) τ hτ hd1
    (by fun_prop) ?_ h1, stays_pos_upto (fun t => α * A t * (1 - E t) - γ * E t) _
    (fun _ => 0) τ hτ hd2 continuousOn_const ?_ h2,
    stays_pos_upto (fun t => β * lam - δ * (1 - A t) * (1 - E t)) _
    (fun t => -(δ * (1 - A t) * E t)) τ hτ hd3 (by fun_prop) ?_ h3⟩
  · intro t ht htτ
    obtain ⟨hEnn, hCnn, _, _, _, _, g2, g3, _⟩ := facts t ht htτ
    unfold exoC exoE
    nlinarith [mul_nonneg hCnn g2, mul_nonneg hEnn g3]
  · intro t ht htτ
    obtain ⟨hEnn, _, hA1, hE1, hAnn, _, _, g3, hmax⟩ := facts t ht htτ
    have hk : 0 ≤ α * A t + γ := by nlinarith [mul_nonneg hα hAnn]
    unfold exoA exoE
    rw [hmax]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hα hη.le) (sub_nonneg.2 hA1))
      (sub_nonneg.2 hE1), mul_nonneg (mul_nonneg hk hEnn) g3]
  · intro t ht htτ
    obtain ⟨hEnn, _, hA1, hE1, _, _, _, g3, hmax⟩ := facts t ht htτ
    unfold exoA exoE
    rw [hmax]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hδ hη.le) (sub_nonneg.2 hA1))
      (sub_nonneg.2 hE1)]

/-- A path that starts strictly inside R2 reaches Asis: from some time T on,
W(t + T) ≤ W(T) e^(−s t). The sizes are those of `r1_reaches_asis`. -/
theorem r2_reaches_asis (α β γ δ η lam m₁ m₂ K₂ s₂ c e m s K : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (hm₂ : m₂ ≤ 1) (hforce₂ : δ * m₂ < β * lam)
    (hK₂ : 1 ≤ K₂) (hK₂r : 2 * η ≤ K₂ * (β * lam - δ * m₂)) (hs₂ : 0 < s₂)
    (hs₂η : s₂ ≤ η) (hs₂K : s₂ * K₂ ≤ η)
    (hc : 0 < c) (hc1 : c < 1) (he : 0 < e) (hec : e < c) (hm : 0 < m) (hm1 : m ≤ 1)
    (hforce : δ * m < β * lam) (hroom : γ * e < α * (1 - m) * (1 - c))
    (hK0 : 0 ≤ K) (hK : K * (β * lam - δ * m) = 2 * γ)
    (hs1 : s ≤ α * (1 - m) * c) (hs2 : 2 * s ≤ β * lam - δ * m) (hs3 : s ≤ η)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (h1 : 0 < C 0 - E 0) (h2 : 0 < α * A 0 * (1 - E 0) - γ * E 0)
    (h3 : 0 < β * lam - δ * (1 - A 0) * (1 - E 0)) :
    ∃ T, 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
        ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t) := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hin := r2_stays α β γ δ η lam C E A hα hγ hδ hη hβlam hC hE hA hE0 hE10 hC0 hC10
    hA00 hA10 h1 h2 h3
  -- wholeness returns at rate η
  have hAdec : ∀ t, 0 ≤ t → 1 - A t ≤ (1 - A 0) * exp (-η * t) := by
    intro t ht
    refine decay (fun x => 1 - A x) (fun x => 0 - exoA η (C x) (E x) (A x)) η
      (fun x hx => (hasDerivAt_const x (1 : ℝ)).sub (hA x hx)) ?_ t ht
    intro x hx
    have hmax : max (E x - C x) 0 = 0 := max_eq_right (by linarith [(hin x hx).1])
    unfold exoA
    rw [hmax]
    linarith
  obtain ⟨T₁, hT₁, hlate⟩ := eventually_below (1 - A 0) η m₂ (by linarith) hη (by linarith)
  have hAlate : ∀ t, T₁ ≤ t → 1 - m₂ < A t := by
    intro t ht
    have := hAdec t (le_trans hT₁ ht)
    have := hlate t ht
    linarith
  -- then the outside word fades at rate r = βλ − δ m₂
  have hEdec : ∀ t, 0 ≤ t → E (t + T₁) ≤ E (0 + T₁) * exp (-(β * lam - δ * m₂) * t) := by
    intro t ht
    refine decay (fun x => E (x + T₁)) (fun x => exoE β δ lam (E (x + T₁)) (A (x + T₁)))
      (β * lam - δ * m₂) (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) T₁ hT₁ hE) ?_ t ht
    intro x hx
    have hx1 : 0 ≤ x + T₁ := by linarith
    exact settle_E_rate β δ lam m₂ (E (x + T₁)) (A (x + T₁)) hδ (hw _ hx1).1
      (hAlate (x + T₁) (by linarith)).le (hw _ hx1).2.2.1
  have hET₁ : 0 ≤ E (0 + T₁) := by
    rw [zero_add]
    exact (hw T₁ hT₁).1
  obtain ⟨T', hT', hlate'⟩ := eventually_below (E (0 + T₁)) (β * lam - δ * m₂) m₁ hET₁
    (by linarith) hm₁
  -- at T₂ = T' + T₁ the path is in the R1 box: from there r1_reaches_asis
  set T₂ := T' + T₁ with hT₂def
  have hT₂ : 0 ≤ T₂ := by linarith
  have hEm : E T₂ < m₁ := lt_of_le_of_lt (hEdec T' hT') (hlate' T' le_rfl)
  have hAm : 1 - m₂ < A T₂ := hAlate T₂ (by linarith)
  obtain ⟨hEnn, _, hA1, hC1⟩ := hw T₂ hT₂
  have hCpos : 0 < C T₂ := by linarith [(hin T₂ hT₂).1]
  obtain ⟨T, hT, hb⟩ := r1_reaches_asis α β γ δ η lam m₁ m₂ K₂ s₂ c e m s K
    (fun t => C (t + T₂)) (fun t => E (t + T₂)) (fun t => A (t + T₂))
    hα hγ hδ hη hm₁ hm₁₂ hm₂ hforce₂ hK₂ hK₂r hs₂ hs₂η hs₂K hc hc1 he hec hm hm1
    hforce hroom hK0 hK hs1 hs2 hs3
    (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) T₂ hT₂ hC)
    (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) T₂ hT₂ hE)
    (shift_deriv A (fun t => exoA η (C t) (E t) (A t)) T₂ hT₂ hA)
    (by simpa using hEnn) (by simpa using hEm) (by simpa using hCpos)
    (by simpa using hC1) (by simpa using hAm) (by simpa using hA1)
  refine ⟨T + T₂, by linarith, fun t ht => ?_⟩
  have h := hb t ht
  have key : ∀ x, x + T + T₂ = x + (T + T₂) := fun x => add_assoc x T T₂
  simp only [key] at h
  exact h

/-! ## New: kicks out of Asis (Proposition 3 (d))

A kick from Asis to (1, E_k, 1) with E_k below α/(α + γ) lands strictly inside R2,
so it comes back, for every outside force βλ > 0. The sizes the R1 and R2 proofs
need always exist (`sizes_exist`), so nothing is assumed: `kick_absorbed`. -/

/-- For any constants (α > 0) and any force βλ > 0 there are sizes that meet every
condition of `r1_reaches_asis` and `r2_reaches_asis`. -/
theorem sizes_exist (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam) :
    ∃ m₁ m₂ K₂ s₂ c e m s K : ℝ,
      0 < m₁ ∧ m₁ < m₂ ∧ m₂ ≤ 1 ∧ δ * m₂ < β * lam ∧
      1 ≤ K₂ ∧ 2 * η ≤ K₂ * (β * lam - δ * m₂) ∧ 0 < s₂ ∧ s₂ ≤ η ∧ s₂ * K₂ ≤ η ∧
      0 < c ∧ c < 1 ∧ 0 < e ∧ e < c ∧ 0 < m ∧ m ≤ 1 ∧
      δ * m < β * lam ∧ γ * e < α * (1 - m) * (1 - c) ∧
      0 ≤ K ∧ K * (β * lam - δ * m) = 2 * γ ∧
      0 < s ∧ s ≤ α * (1 - m) * c ∧ 2 * s ≤ β * lam - δ * m ∧ s ≤ η := by
  -- m₂ = βλ/(βλ + δ)
  have hLd : 0 < β * lam + δ := by linarith
  obtain ⟨m₂, hm₂id, hm₂0⟩ : ∃ x : ℝ, (β * lam + δ) * x = β * lam ∧ 0 < x :=
    ⟨β * lam / (β * lam + δ), mul_div_cancel₀ _ hLd.ne', div_pos hL hLd⟩
  have hm₂1 : m₂ ≤ 1 := by nlinarith [mul_nonneg hδ hm₂0.le]
  have hf₂ : δ * m₂ < β * lam := by nlinarith [mul_pos hL hm₂0]
  have hr₂ : 0 < β * lam - δ * m₂ := by linarith
  -- K₂ = 1 + x with x = 2η/(βλ − δ m₂)
  obtain ⟨x, hxid, hx0⟩ : ∃ x : ℝ, (β * lam - δ * m₂) * x = 2 * η ∧ 0 ≤ x :=
    ⟨2 * η / (β * lam - δ * m₂), mul_div_cancel₀ _ hr₂.ne', div_nonneg (by linarith) hr₂.le⟩
  have hK₂r : 2 * η ≤ (1 + x) * (β * lam - δ * m₂) := by nlinarith
  -- s₂ = η/(2(1 + x))
  have h2K : 0 < 2 * (1 + x) := by linarith
  obtain ⟨y, hyid, hy0⟩ : ∃ y : ℝ, 2 * (1 + x) * y = η ∧ 0 < y :=
    ⟨η / (2 * (1 + x)), mul_div_cancel₀ _ h2K.ne', div_pos hη h2K⟩
  have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0.le
  have hyη : y ≤ η := by nlinarith
  have hyK : y * (1 + x) ≤ η := by nlinarith
  -- Settle's region: c = 1/2, m = m₂/2, e = α/(8(α + γ))
  have hag : 0 < 8 * (α + γ) := by linarith
  obtain ⟨e, heid, he0⟩ : ∃ z : ℝ, 8 * (α + γ) * z = α ∧ 0 < z :=
    ⟨α / (8 * (α + γ)), mul_div_cancel₀ _ hag.ne', div_pos hα hag⟩
  have hγe : 0 ≤ γ * e := mul_nonneg hγ he0.le
  have hαe : 0 < α * e := mul_pos hα he0
  have hec : e < 1 / 2 := by nlinarith
  have hαm : 0 ≤ α * (1 - m₂) := mul_nonneg hα.le (by linarith)
  have hroom : γ * e < α * (1 - m₂ / 2) * (1 - 1 / 2) := by nlinarith
  have hδm : 0 ≤ δ * m₂ := mul_nonneg hδ hm₂0.le
  have hfm : δ * (m₂ / 2) < β * lam := by nlinarith
  have hr : 0 < β * lam - δ * (m₂ / 2) := by linarith
  obtain ⟨K, hKid, hK0⟩ : ∃ k : ℝ, (β * lam - δ * (m₂ / 2)) * k = 2 * γ ∧ 0 ≤ k :=
    ⟨2 * γ / (β * lam - δ * (m₂ / 2)), mul_div_cancel₀ _ hr.ne',
      div_nonneg (by linarith) hr.le⟩
  have hKr : K * (β * lam - δ * (m₂ / 2)) = 2 * γ := by linarith
  have hsα : 0 < α * (1 - m₂ / 2) * (1 / 2) := by
    have h : 0 < 1 - m₂ / 2 := by linarith
    exact mul_pos (mul_pos hα h) (by norm_num)
  have hs0 : 0 < min (α * (1 - m₂ / 2) * (1 / 2)) (min ((β * lam - δ * (m₂ / 2)) / 2) η) :=
    lt_min hsα (lt_min (by linarith) hη)
  have hs1 : min (α * (1 - m₂ / 2) * (1 / 2)) (min ((β * lam - δ * (m₂ / 2)) / 2) η)
      ≤ α * (1 - m₂ / 2) * (1 / 2) := min_le_left _ _
  have hs2 : min (α * (1 - m₂ / 2) * (1 / 2)) (min ((β * lam - δ * (m₂ / 2)) / 2) η)
      ≤ (β * lam - δ * (m₂ / 2)) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hs3 : min (α * (1 - m₂ / 2) * (1 / 2)) (min ((β * lam - δ * (m₂ / 2)) / 2) η)
      ≤ η := le_trans (min_le_right _ _) (min_le_right _ _)
  exact ⟨m₂ / 2, m₂, 1 + x, y, 1 / 2, e, m₂ / 2,
    min (α * (1 - m₂ / 2) * (1 / 2)) (min ((β * lam - δ * (m₂ / 2)) / 2) η), K,
    by linarith, by linarith, hm₂1, hf₂, by linarith, hK₂r, hy0, hyη, hyK,
    by norm_num, by norm_num, he0, hec, by linarith, by linarith, hfm, hroom,
    hK0, hKr, hs0, hs1, by linarith, hs3⟩

/-- Proposition 3 (d): a kick from Asis to (1, E_k, 1) with E_k (α + γ) < α (that is,
E_k below α/(α + γ)) comes back to Asis, for every force βλ > 0: from some time T on,
the distance W = (1 − C) + K E + (1 − A) shrinks at a rate s > 0. -/
theorem kick_absorbed (α β γ δ η lam Ek : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hC0 : C 0 = 1) (hE0 : E 0 = Ek) (hA0 : A 0 = 1) (hEk0 : 0 ≤ Ek)
    (hEk : Ek * (α + γ) < α) :
    ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
        ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t) := by
  obtain ⟨m₁, m₂, K₂, s₂, c, e, m, s, K, hm₁, hm₁₂, hm₂, hforce₂, hK₂, hK₂r, hs₂, hs₂η, hs₂K,
    hc, hc1, he, hec, hm, hm1, hforce, hroom, hK0, hK, hs0, hs1, hs2, hs3⟩ :=
    sizes_exist α β γ δ η lam hα hγ hδ hη hL
  have hEk1 : Ek < 1 := by nlinarith [mul_nonneg hEk0 hγ]
  obtain ⟨T, hT, hb⟩ := r2_reaches_asis α β γ δ η lam m₁ m₂ K₂ s₂ c e m s K C E A
    hα.le hγ hδ hη hL.le hm₁ hm₁₂ hm₂ hforce₂ hK₂ hK₂r hs₂ hs₂η hs₂K hc hc1 he hec hm hm1
    hforce hroom hK0 hK hs1 hs2 hs3 hC hE hA
    (by rw [hE0]; exact hEk0) (by rw [hE0]; linarith) (by rw [hC0]; norm_num)
    (le_of_eq hC0) (by rw [hA0]; norm_num) (le_of_eq hA0)
    (by rw [hC0, hE0]; linarith) (by rw [hA0, hE0]; nlinarith)
    (by rw [hA0]; nlinarith)
  exact ⟨s, K, T, hs0, hK0, hT, hb⟩

/-! ## New: R2 starts on its edge

The engine's R2 lets the force condition hold with equality,
δ(1 − A)(1 − E) = βλ. Started there (with βλ > 0), that margin's rate is ηβλ > 0,
so a moment later the path is strictly inside R2 (`edge_moves_in`), and from there
`r2_reaches_asis` takes it home. So every start in the engine's R2 reaches Asis
(`r2_closed_reaches_asis`). -/

/-- Started on the edge of R2 (the other two margins above 0, βλ > 0), the path is
strictly inside R2 a moment later. -/
theorem edge_moves_in (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hη : 0 < η) (hL : 0 < β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (h1 : 0 < C 0 - E 0) (h2 : 0 < α * A 0 * (1 - E 0) - γ * E 0)
    (h3 : β * lam - δ * (1 - A 0) * (1 - E 0) = 0) :
    ∃ τ, 0 < τ ∧ 0 < C τ - E τ ∧ 0 < α * A τ * (1 - E τ) - γ * E τ ∧
      0 < β * lam - δ * (1 - A τ) * (1 - E τ) := by
  have hCc : ContinuousAt C 0 := (hC 0 le_rfl).continuousAt
  have hEc : ContinuousAt E 0 := (hE 0 le_rfl).continuousAt
  have hAc : ContinuousAt A 0 := (hA 0 le_rfl).continuousAt
  -- the margin's rate while E < C
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ → ℝ, P = fun t => δ * η * (1 - A t) * (1 - E t)
      - δ * (1 - A t) * E t * (β * lam - δ * (1 - A t) * (1 - E t)) := ⟨_, rfl⟩
  have hPc : ContinuousAt P 0 := by
    rw [hPdef]
    fun_prop
  have hηL : δ * η * (1 - A 0) * (1 - E 0) = η * (β * lam) := by
    linear_combination (-η) * h3
  have hP0 : 0 < P 0 := by
    rw [hPdef]
    change 0 < δ * η * (1 - A 0) * (1 - E 0)
      - δ * (1 - A 0) * E 0 * (β * lam - δ * (1 - A 0) * (1 - E 0))
    rw [h3, mul_zero, sub_zero, hηL]
    exact mul_pos hη hL
  have hg1c : ContinuousAt (fun t => C t - E t) 0 := by fun_prop
  have hg2c : ContinuousAt (fun t => α * A t * (1 - E t) - γ * E t) 0 := by fun_prop
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < C t - E t ∧ 0 < α * A t * (1 - E t) - γ * E t ∧ 0 < P t :=
    ((hg1c.tendsto).eventually (lt_mem_nhds h1)).and
      (((hg2c.tendsto).eventually (lt_mem_nhds h2)).and
        ((hPc.tendsto).eventually (lt_mem_nhds hP0)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ev
  have hin : ∀ x : ℝ, 0 ≤ x → x ≤ ε / 2 →
      0 < C x - E x ∧ 0 < α * A x * (1 - E x) - γ * E x ∧ 0 < P x := by
    intro x hx0 hx1
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
    linarith
  have hd3 : ∀ t, 0 ≤ t → HasDerivAt (fun t => β * lam - δ * (1 - A t) * (1 - E t))
      (0 - (δ * (0 - exoA η (C t) (E t) (A t)) * (1 - E t)
        + δ * (1 - A t) * (0 - exoE β δ lam (E t) (A t)))) t :=
    fun t ht => (hasDerivAt_const t (β * lam)).sub
      ((((hasDerivAt_const t (1 : ℝ)).sub (hA t ht)).const_mul δ).mul
        ((hasDerivAt_const t (1 : ℝ)).sub (hE t ht)))
  have hmono : StrictMonoOn (fun t => β * lam - δ * (1 - A t) * (1 - E t))
      (Set.Icc 0 (ε / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (ε / 2))
    · exact fun x hx => (hd3 x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd3 x hx.1.le).deriv]
      obtain ⟨g1, _, hPx⟩ := hin x hx.1.le hx.2.le
      have hmax : max (E x - C x) 0 = 0 := max_eq_right (by linarith)
      have hPx' : 0 < δ * η * (1 - A x) * (1 - E x)
          - δ * (1 - A x) * E x * (β * lam - δ * (1 - A x) * (1 - E x)) := by
        rw [hPdef] at hPx
        exact hPx
      unfold exoA exoE
      rw [hmax]
      linarith
  have hτ : (0 : ℝ) < ε / 2 := by linarith
  have hup : β * lam - δ * (1 - A 0) * (1 - E 0)
      < β * lam - δ * (1 - A (ε / 2)) * (1 - E (ε / 2)) :=
    hmono (Set.left_mem_Icc.2 hτ.le) (Set.right_mem_Icc.2 hτ.le) hτ
  obtain ⟨g1, g2, _⟩ := hin (ε / 2) hτ.le le_rfl
  exact ⟨ε / 2, hτ, g1, g2, by linarith⟩

/-- Every start in the engine's R2 (E < C, αA(1 − E) > γE, δ(1 − A)(1 − E) ≤ βλ,
with βλ > 0), the edge included, reaches Asis: from some time T on, the distance
W = (1 − C) + K E + (1 − A) shrinks at a rate s > 0. -/
theorem r2_closed_reaches_asis (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (h1 : 0 < C 0 - E 0) (h2 : 0 < α * A 0 * (1 - E 0) - γ * E 0)
    (h3 : 0 ≤ β * lam - δ * (1 - A 0) * (1 - E 0)) :
    ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
        ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t) := by
  obtain ⟨m₁, m₂, K₂, s₂, c, e, m, s, K, hm₁, hm₁₂, hm₂, hforce₂, hK₂, hK₂r, hs₂, hs₂η, hs₂K,
    hc, hc1, he, hec, hm, hm1, hforce, hroom, hK0, hK, hs0, hs1, hs2, hs3⟩ :=
    sizes_exist α β γ δ η lam hα hγ hδ hη hL
  rcases h3.lt_or_eq with h3s | h3e
  · obtain ⟨T, hT, hb⟩ := r2_reaches_asis α β γ δ η lam m₁ m₂ K₂ s₂ c e m s K C E A
      hα.le hγ hδ hη hL.le hm₁ hm₁₂ hm₂ hforce₂ hK₂ hK₂r hs₂ hs₂η hs₂K hc hc1 he hec hm hm1
      hforce hroom hK0 hK hs1 hs2 hs3 hC hE hA hE0 hE10 hC0 hC10 hA00 hA10 h1 h2 h3s
    exact ⟨s, K, T, hs0, hK0, hT, hb⟩
  · obtain ⟨τ, hτ, g1, g2, g3⟩ :=
      edge_moves_in α β γ δ η lam C E A hη hL hC hE hA h1 h2 h3e.symm
    have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
    have hw2 := walls2 α β γ δ η lam C E A hγ hη hL.le hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
    obtain ⟨hEnn, hCnn, hA1, hC1⟩ := hw τ hτ.le
    obtain ⟨hE1, hAnn⟩ := hw2 τ hτ.le
    obtain ⟨T, hT, hb⟩ := r2_reaches_asis α β γ δ η lam m₁ m₂ K₂ s₂ c e m s K
      (fun t => C (t + τ)) (fun t => E (t + τ)) (fun t => A (t + τ))
      hα.le hγ hδ hη hL.le hm₁ hm₁₂ hm₂ hforce₂ hK₂ hK₂r hs₂ hs₂η hs₂K hc hc1 he hec hm hm1
      hforce hroom hK0 hK hs1 hs2 hs3
      (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) τ hτ.le hC)
      (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) τ hτ.le hE)
      (shift_deriv A (fun t => exoA η (C t) (E t) (A t)) τ hτ.le hA)
      (by simpa using hEnn) (by simpa using hE1) (by simpa using hCnn) (by simpa using hC1)
      (by simpa using hAnn) (by simpa using hA1) (by simpa using g1) (by simpa using g2)
      (by simpa using g3)
    refine ⟨s, K, T + τ, hs0, hK0, by linarith, fun t ht => ?_⟩
    have h := hb t ht
    have key : ∀ x, x + T + τ = x + (T + τ) := fun x => add_assoc x T τ
    simp only [key] at h
    exact h

/-! ## New: the a priori box and time bound

Started in R1 with E(0) < 1 and A(0) > 0, write M = max(1 − A(0), E(0)) and suppose
δM < βλ. Then for good E(t) ≤ E(0) and A(t) ≥ 1 − M (`apriori_box`; the R1 box holds
for every slightly larger size, so it holds at M itself). So E(t) ≤ E(0) e^(−r t)
with r = βλ − δM (`e_decay_a_priori`), and E is below ε from t = ln(E(0)/ε)/r on
(`t_eps_a_priori`). In the engine: `t_eps_a_priori` in dynamics.py. -/

/-- The a priori box: E never rises above E(0), and A never falls below 1 − M. -/
theorem apriori_box (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE01 : E 0 < 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 < A 0) (hA10 : A 0 ≤ 1)
    (hforce : δ * max (1 - A 0) (E 0) < β * lam) :
    ∀ t, 0 ≤ t → E t ≤ E 0 ∧ 1 - max (1 - A 0) (E 0) ≤ A t := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max (1 - A 0) (E 0) := ⟨_, rfl⟩
  rw [← hMdef] at hforce ⊢
  have hMA : 1 - A 0 ≤ M := by
    rw [hMdef]
    exact le_max_left _ _
  have hME : E 0 ≤ M := by
    rw [hMdef]
    exact le_max_right _ _
  have hM1 : M < 1 := by
    rw [hMdef]
    exact max_lt (by linarith) hE01
  have h4 : 0 < 4 * (δ + 1) := by linarith
  obtain ⟨q, hqid, hq0⟩ : ∃ q : ℝ, 4 * (δ + 1) * q = β * lam - δ * M ∧ 0 < q :=
    ⟨(β * lam - δ * M) / (4 * (δ + 1)), mul_div_cancel₀ _ h4.ne', div_pos (by linarith) h4⟩
  have key : ∀ ε, 0 < ε → ε ≤ q → ε ≤ (1 - M) / 4 → ∀ t, 0 ≤ t →
      E t < E 0 + ε ∧ 1 - (M + 2 * ε) < A t := by
    intro ε hε hεq hε1
    have hδε : δ * ε ≤ δ * q := mul_le_mul_of_nonneg_left hεq hδ
    have hδq : 0 ≤ δ * q := mul_nonneg hδ hq0.le
    exact r1_box α β γ δ η lam (E 0 + ε) (M + 2 * ε) C E A hγ hδ hη (by linarith)
      (by linarith) (by linarith) (by nlinarith) hC hE hA hE0 (by linarith) hC0 hC10
      (by linarith) hA10
  intro t ht
  have hroom : 0 < (1 - M) / 4 := by linarith
  constructor
  · by_contra h
    push Not at h
    have hd : 0 < (E t - E 0) / 2 := by linarith
    have hpos : 0 < min (min ((E t - E 0) / 2) q) ((1 - M) / 4) :=
      lt_min (lt_min hd hq0) hroom
    have hk := (key _ hpos (le_trans (min_le_left _ _) (min_le_right _ _))
      (min_le_right _ _) t ht).1
    have hm : min (min ((E t - E 0) / 2) q) ((1 - M) / 4) ≤ (E t - E 0) / 2 :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  · by_contra h
    push Not at h
    have hd : 0 < (1 - M - A t) / 4 := by linarith
    have hpos : 0 < min (min ((1 - M - A t) / 4) q) ((1 - M) / 4) :=
      lt_min (lt_min hd hq0) hroom
    have hk := (key _ hpos (le_trans (min_le_left _ _) (min_le_right _ _))
      (min_le_right _ _) t ht).2
    have hm : min (min ((1 - M - A t) / 4) q) ((1 - M) / 4) ≤ (1 - M - A t) / 4 :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    linarith

/-- So E(t) ≤ E(0) e^(−r t) with r = βλ − δ max(1 − A(0), E(0)). -/
theorem e_decay_a_priori (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE01 : E 0 < 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 < A 0) (hA10 : A 0 ≤ 1)
    (hforce : δ * max (1 - A 0) (E 0) < β * lam) (t : ℝ) (ht : 0 ≤ t) :
    E t ≤ E 0 * exp (-(β * lam - δ * max (1 - A 0) (E 0)) * t) := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hbox := apriori_box α β γ δ η lam C E A hγ hδ hη hC hE hA hE0 hE01 hC0 hC10 hA00
    hA10 hforce
  refine decay E (fun t => exoE β δ lam (E t) (A t)) _ hE ?_ t ht
  intro x hx
  exact settle_E_rate β δ lam (max (1 - A 0) (E 0)) (E x) (A x) hδ (hw x hx).1
    (hbox x hx).2 (hw x hx).2.2.1

/-- From t = ln(E(0)/ε)/r on, E(0) e^(−r t) is at most ε (as in Regions.lean). -/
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

/-- The a priori finite-tolerance bound: E is below ε from t = ln(E(0)/ε)/r on, with
r = βλ − δ max(1 − A(0), E(0)), knowing only the start. -/
theorem t_eps_a_priori (α β γ δ η lam ε : ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 < E 0) (hE01 : E 0 < 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 < A 0) (hA10 : A 0 ≤ 1)
    (hforce : δ * max (1 - A 0) (E 0) < β * lam) (hε : 0 < ε) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : Real.log (E 0 / ε) / (β * lam - δ * max (1 - A 0) (E 0)) ≤ t) : E t ≤ ε :=
  (e_decay_a_priori α β γ δ η lam C E A hγ hδ hη hC hE hA hE0.le hE01 hC0 hC10 hA00 hA10
    hforce t ht0).trans (t_eps_bound _ (E 0) ε t (by linarith) hE0 hε ht)

/-! ## New: Theorem 3, global convergence when βλ > δ/4

For a constant force with βλ > δ/4, every start in the cube with C(0) > 0 reaches
Asis. The paper compares with the face C = 0 (Kamke's theorem); here the same fact is
shown directly. Pick κ > 0 with δ(1 + κ)/4 < βλ. Then the larger of 1 − A and (1 + κ)E
shrinks at a rate ρ > 0: while 1 − A is the larger, wholeness returns faster than the
outside word can hold it back; while (1 + κ)E is the larger, (1 − A)(1 − E) is at most
(1 + κ)E(1 − E) ≤ (1 + κ)/4 < βλ/δ, so the outside word fades (`quarter_box`). The self
is never lost (`c_pos`), so the path enters the R1 box and `r1_reaches_asis` takes it
home (`global_quarter`). -/

/-- The self is never lost: from C(0) > 0, C(t) > 0 for every t ≥ 0. -/
theorem c_pos (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) :
    ∀ t, 0 ≤ t → 0 < C t := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0.le hC10 hA10
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0.le hC10 hA00 hA10
  intro t ht
  refine stays_pos_upto C (fun t => exoC α γ (C t) (E t) (A t)) (fun _ => -γ) t ht hC
    continuousOn_const ?_ hC0
  intro x hx _
  obtain ⟨hEnn, hCnn, _, hC1⟩ := hw x hx
  obtain ⟨hE1, hAnn⟩ := hw2 x hx
  unfold exoC
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hα hAnn) hCnn) (sub_nonneg.2 hC1),
    mul_nonneg (mul_nonneg hγ hCnn) (sub_nonneg.2 hE1)]

/-- With δ(1 + κ)/4 < βλ and ρ below both rates, 1 − A and (1 + κ)E both stay below
M e^(−ρ t) once they start below M. -/
theorem quarter_box (α β γ δ η lam κ ρ x M : ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hβlam : 0 ≤ β * lam) (hκ : 0 ≤ κ)
    (hxid : (1 + κ) * x = η * κ) (hρx : ρ < x)
    (hρR : ρ < β * lam - δ * (1 + κ) / 4)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hM1 : 1 - A 0 < M) (hM2 : (1 + κ) * E 0 < M) :
    ∀ t, 0 ≤ t → 1 - A t < M * exp (-ρ * t) ∧ (1 + κ) * E t < M * exp (-ρ * t) := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
  have h1κ : 0 < 1 + κ := by linarith
  have hM : 0 < M := by linarith [mul_nonneg h1κ.le hE0]
  have hlin : ∀ t, HasDerivAt (fun x => -ρ * x) (-ρ) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (-ρ)
  have hexp : ∀ t, HasDerivAt (fun x => M * exp (-ρ * x)) (M * (exp (-ρ * t) * -ρ)) t :=
    fun t => ((hlin t).exp).const_mul M
  have hpush : ∀ t, 0 ≤ t → 0 ≤ M * exp (-ρ * t) - (1 - A t) →
      0 ≤ M * exp (-ρ * t) - (1 + κ) * E t → 0 ≤ (fun _ => (1 : ℝ)) t →
      (M * exp (-ρ * t) - (1 - A t) = 0 →
        0 < M * (exp (-ρ * t) * -ρ) - (0 - exoA η (C t) (E t) (A t))) ∧
      (M * exp (-ρ * t) - (1 + κ) * E t = 0 →
        0 < M * (exp (-ρ * t) * -ρ) - (1 + κ) * exoE β δ lam (E t) (A t)) ∧
      ((fun _ => (1 : ℝ)) t = 0 → 0 < (fun _ => (0 : ℝ)) t) := by
    intro t ht hg1 hg2 _
    obtain ⟨hEnn, hCnn, hA1, _⟩ := hw t ht
    obtain ⟨hE1, _⟩ := hw2 t ht
    have hX : 0 < M * exp (-ρ * t) := mul_pos hM (exp_pos _)
    refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
    · -- 1 − A is at the bound: wholeness returns faster than the bound falls
      have hAt : A t = 1 - M * exp (-ρ * t) := by linarith
      have hmx : max (E t - C t) 0 ≤ E t := max_le (by linarith) hEnn
      have h1 : η * (M * exp (-ρ * t) - E t) ≤ exoA η (C t) (E t) (A t) := by
        unfold exoA
        rw [hAt]
        nlinarith [mul_le_mul_of_nonneg_left hmx hη.le]
      have h2 : η * κ * (M * exp (-ρ * t)) ≤ (1 + κ) * (η * (M * exp (-ρ * t) - E t)) := by
        nlinarith [mul_nonneg hη.le hg2]
      have h3 : (1 + κ) * ρ * (M * exp (-ρ * t)) < η * κ * (M * exp (-ρ * t)) := by
        have hxX : (1 + κ) * x * (M * exp (-ρ * t)) = η * κ * (M * exp (-ρ * t)) := by
          rw [hxid]
        nlinarith [mul_pos (mul_pos h1κ (sub_pos.2 hρx)) hX]
      have h1' := mul_le_mul_of_nonneg_left h1 h1κ.le
      by_contra hneg
      push Not at hneg
      have h4 := mul_le_mul_of_nonneg_left hneg h1κ.le
      nlinarith
    · -- (1 + κ)E is at the bound: the outside word fades faster than the bound falls
      have hEX : (1 + κ) * E t = M * exp (-ρ * t) := by linarith
      have hEpos : 0 < E t := by
        by_contra h
        push Not at h
        nlinarith
      have hg1' : 1 - A t ≤ (1 + κ) * E t := by linarith
      have hq : (1 - A t) * (1 - E t) ≤ (1 + κ) / 4 := by
        nlinarith [mul_le_mul_of_nonneg_right hg1' (sub_nonneg.2 hE1),
          mul_nonneg h1κ.le (sq_nonneg (2 * E t - 1))]
      have hE' : exoE β δ lam (E t) (A t) ≤ -(β * lam - δ * (1 + κ) / 4) * E t := by
        unfold exoE
        nlinarith [mul_le_mul_of_nonneg_left hq (mul_nonneg hδ hEnn)]
      have hρX : ρ * (M * exp (-ρ * t)) = ρ * ((1 + κ) * E t) := by rw [hEX]
      nlinarith [mul_le_mul_of_nonneg_left hE' h1κ.le,
        mul_pos (mul_pos h1κ hEpos) (sub_pos.2 hρR)]
    · norm_num at hz
  have hb := barrier3 (fun t => M * exp (-ρ * t) - (1 - A t))
    (fun t => M * exp (-ρ * t) - (1 + κ) * E t) (fun _ => (1 : ℝ))
    (fun t => M * (exp (-ρ * t) * -ρ) - (0 - exoA η (C t) (E t) (A t)))
    (fun t => M * (exp (-ρ * t) * -ρ) - (1 + κ) * exoE β δ lam (E t) (A t))
    (fun _ => (0 : ℝ))
    (fun t ht => (hexp t).sub ((hasDerivAt_const t (1 : ℝ)).sub (hA t ht)))
    (fun t ht => (hexp t).sub ((hE t ht).const_mul (1 + κ)))
    (fun t _ => hasDerivAt_const t (1 : ℝ))
    (by simp only [mul_zero, exp_zero, mul_one]; linarith)
    (by simp only [mul_zero, exp_zero, mul_one]; linarith)
    (by norm_num) hpush
  intro t ht
  have h123 : 0 < M * exp (-ρ * t) - (1 - A t) ∧ 0 < M * exp (-ρ * t) - (1 + κ) * E t ∧
      (0 : ℝ) < 1 := hb t ht
  obtain ⟨h1, h2, _⟩ := h123
  exact ⟨by linarith, by linarith⟩

/-- Theorem 3 (global convergence, βλ > δ/4, constant force): every start in the cube
with C(0) > 0 reaches Asis: from some time T on, the distance
W = (1 − C) + K E + (1 − A) shrinks at a rate s > 0. -/
theorem global_quarter (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hq : δ / 4 < β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) :
    ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
        ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t) := by
  have hL : 0 < β * lam := by linarith
  obtain ⟨m₁, m₂, K₂, s₂, c, e, m, s, K, hm₁, hm₁₂, hm₂, hforce₂, hK₂, hK₂r, hs₂, hs₂η, hs₂K,
    hc, hc1, he, hec, hm, hm1, hforce, hroom, hK0, hK, hs0, hs1, hs2, hs3⟩ :=
    sizes_exist α β γ δ η lam hα hγ hδ hη hL
  -- κ with δ κ < 4βλ − δ, then x = ηκ/(1 + κ) and ρ below both rates
  have hD : 0 < 4 * (β * lam) - δ := by linarith
  have h2d : 0 < 2 * δ + 2 := by linarith
  obtain ⟨κ, hκid, hκ0⟩ : ∃ k : ℝ, (2 * δ + 2) * k = 4 * (β * lam) - δ ∧ 0 < k :=
    ⟨(4 * (β * lam) - δ) / (2 * δ + 2), mul_div_cancel₀ _ h2d.ne', div_pos hD h2d⟩
  have hδκ : 0 ≤ δ * κ := mul_nonneg hδ hκ0.le
  have hR : 0 < β * lam - δ * (1 + κ) / 4 := by nlinarith
  have h1κ : 0 < 1 + κ := by linarith
  obtain ⟨x, hxid, hx0⟩ : ∃ y : ℝ, (1 + κ) * y = η * κ ∧ 0 < y :=
    ⟨η * κ / (1 + κ), mul_div_cancel₀ _ h1κ.ne', div_pos (mul_pos hη hκ0) h1κ⟩
  have hρ0 : 0 < min (x / 2) ((β * lam - δ * (1 + κ) / 4) / 2) :=
    lt_min (by linarith) (by linarith)
  have hρx : min (x / 2) ((β * lam - δ * (1 + κ) / 4) / 2) < x :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρR : min (x / 2) ((β * lam - δ * (1 + κ) / 4) / 2) < β * lam - δ * (1 + κ) / 4 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hbox := quarter_box α β γ δ η lam κ (min (x / 2) ((β * lam - δ * (1 + κ) / 4) / 2)) x
    ((1 - A 0) + (1 + κ) * E 0 + 1) C E A hγ hδ hη hL.le hκ0.le hxid hρx hρR hC hE hA
    hE0 hE10 hC0.le hC10 hA00 hA10 (by nlinarith [mul_nonneg h1κ.le hE0]) (by linarith)
  have hpos := c_pos α β γ δ η lam C E A hα.le hγ hη hL.le hC hE hA hE0 hE10 hC0 hC10
    hA00 hA10
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0.le hC10 hA10
  obtain ⟨T₁, hT₁, hlate⟩ := eventually_below ((1 - A 0) + (1 + κ) * E 0 + 1)
    (min (x / 2) ((β * lam - δ * (1 + κ) / 4) / 2)) m₁ (by nlinarith [mul_nonneg h1κ.le hE0])
    hρ0 hm₁
  obtain ⟨hb1, hb2⟩ := hbox T₁ hT₁
  have hl := hlate T₁ le_rfl
  obtain ⟨hEnn, hCnn, hA1, hC1⟩ := hw T₁ hT₁
  have hEm : E T₁ < m₁ := by nlinarith [mul_nonneg hκ0.le hEnn]
  have hAm : 1 - m₂ < A T₁ := by linarith
  have hCT : 0 < C T₁ := hpos T₁ hT₁
  obtain ⟨T, hT, hb⟩ := r1_reaches_asis α β γ δ η lam m₁ m₂ K₂ s₂ c e m s K
    (fun t => C (t + T₁)) (fun t => E (t + T₁)) (fun t => A (t + T₁))
    hα.le hγ hδ hη hm₁ hm₁₂ hm₂ hforce₂ hK₂ hK₂r hs₂ hs₂η hs₂K hc hc1 he hec hm hm1
    hforce hroom hK0 hK hs1 hs2 hs3
    (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) T₁ hT₁ hC)
    (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) T₁ hT₁ hE)
    (shift_deriv A (fun t => exoA η (C t) (E t) (A t)) T₁ hT₁ hA)
    (by simpa using hEnn) (by simpa using hEm) (by simpa using hCT)
    (by simpa using hC1) (by simpa using hAm) (by simpa using hA1)
  refine ⟨s, K, T + T₁, hs0, hK0, by linarith, fun t ht => ?_⟩
  have h := hb t ht
  have key : ∀ y, y + T + T₁ = y + (T + T₁) := fun y => add_assoc y T T₁
  simp only [key] at h
  exact h

/-! ## New: Theorem 3 with a force that changes in time

The paper's Theorem 3 also allows a continuous force λ(t) ≥ λ₀ with βλ₀ > δ/4. Then
E' = exoE β δ (λ t) E A. The walls still hold (`walls_t`), the same barrier keeps
1 − A and (1 + κ)E below M e^(−ρ t) (`quarter_box_t`), and once E is that small the
self comes back whatever the force does next (Theorem 2 (b): `resolve`, which uses
only how fast E falls, not E's equation). So C, E and A all reach Asis
(`global_quarter_t`). -/

/-- The walls with a force that changes in time: E, C, A stay in [0, 1]. -/
theorem walls_t (α β γ δ η : ℝ) (lam : ℝ → ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hlc : Continuous lam) (hβlam : ∀ t, 0 ≤ β * lam t)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ (lam t) (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) :
    ∀ t, 0 ≤ t → 0 ≤ E t ∧ 0 ≤ C t ∧ A t ≤ 1 ∧ C t ≤ 1 ∧ E t ≤ 1 ∧ 0 ≤ A t := by
  have hCc : ContinuousOn C (Set.Ici 0) := fun t ht => (hC t ht).continuousAt.continuousWithinAt
  have hEc : ContinuousOn E (Set.Ici 0) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Set.Ici 0) := fun t ht => (hA t ht).continuousAt.continuousWithinAt
  have hEnn : ∀ t, 0 ≤ t → 0 ≤ E t :=
    stays_nonneg E (fun t => exoE β δ (lam t) (E t) (A t))
      (fun t => -β * lam t + δ * (1 - A t) * (1 - E t)) hE (by fun_prop)
      (fun t _ => le_of_eq (by simp only [exoE]; ring)) hE0
  have hCnn : ∀ t, 0 ≤ t → 0 ≤ C t :=
    stays_nonneg C (fun t => exoC α γ (C t) (E t) (A t))
      (fun t => α * A t * (1 - C t) - γ * E t) hC (by fun_prop)
      (fun t _ => le_of_eq (by simp only [exoC]; ring)) hC0
  have hAle : ∀ t, 0 ≤ t → 0 ≤ 1 - A t := by
    refine stays_nonneg (fun t => 1 - A t) (fun t => 0 - exoA η (C t) (E t) (A t))
      (fun _ => -η) (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hA t ht))
      continuousOn_const ?_
      (by show 0 ≤ 1 - A 0; linarith)
    intro t _
    show -η * (1 - A t) ≤ 0 - exoA η (C t) (E t) (A t)
    unfold exoA
    nlinarith [mul_nonneg hη.le (le_max_right (E t - C t) 0)]
  have hCle : ∀ t, 0 ≤ t → 0 ≤ 1 - C t := by
    refine stays_nonneg (fun t => 1 - C t) (fun t => 0 - exoC α γ (C t) (E t) (A t))
      (fun t => -(α * A t * C t)) (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hC t ht))
      (by fun_prop) ?_ (by show 0 ≤ 1 - C 0; linarith)
    intro t ht
    show -(α * A t * C t) * (1 - C t) ≤ 0 - exoC α γ (C t) (E t) (A t)
    unfold exoC
    nlinarith [mul_nonneg (mul_nonneg hγ (hEnn t ht)) (hCnn t ht)]
  have hE1 : ∀ t, 0 ≤ t → 0 ≤ 1 - E t := by
    refine stays_nonneg (fun t => 1 - E t) (fun t => 0 - exoE β δ (lam t) (E t) (A t))
      (fun t => -(δ * (1 - A t) * E t))
      (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hE t ht))
      (by fun_prop) ?_ (by show 0 ≤ 1 - E 0; linarith)
    intro t ht
    show -(δ * (1 - A t) * E t) * (1 - E t) ≤ 0 - exoE β δ (lam t) (E t) (A t)
    unfold exoE
    nlinarith [mul_nonneg (hβlam t) (hEnn t ht)]
  have hA0 : ∀ t, 0 ≤ t → 0 ≤ A t := by
    refine stays_nonneg A (fun t => exoA η (C t) (E t) (A t)) (fun _ => -η) hA
      continuousOn_const ?_ hA00
    intro t ht
    show -η * A t ≤ exoA η (C t) (E t) (A t)
    have hmx : max (E t - C t) 0 ≤ 1 := max_le (by linarith [hE1 t ht, hCnn t ht]) zero_le_one
    unfold exoA
    nlinarith [mul_nonneg hη.le (sub_nonneg.2 hmx)]
  intro t ht
  exact ⟨hEnn t ht, hCnn t ht, by linarith [hAle t ht], by linarith [hCle t ht],
    by linarith [hE1 t ht], hA0 t ht⟩

/-- `quarter_box` with a force λ(t) ≥ λ₀: 1 − A and (1 + κ)E stay below M e^(−ρ t). -/
theorem quarter_box_t (α β γ δ η lam0 κ ρ x M : ℝ) (lam : ℝ → ℝ) (C E A : ℝ → ℝ)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hlc : Continuous lam)
    (hβlam : ∀ t, 0 ≤ β * lam t) (hL : ∀ t, β * lam0 ≤ β * lam t) (hκ : 0 ≤ κ)
    (hxid : (1 + κ) * x = η * κ) (hρx : ρ < x)
    (hρR : ρ < β * lam0 - δ * (1 + κ) / 4)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ (lam t) (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hM1 : 1 - A 0 < M) (hM2 : (1 + κ) * E 0 < M) :
    ∀ t, 0 ≤ t → 1 - A t < M * exp (-ρ * t) ∧ (1 + κ) * E t < M * exp (-ρ * t) := by
  have hw := walls_t α β γ δ η lam C E A hγ hη hlc hβlam hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
  have h1κ : 0 < 1 + κ := by linarith
  have hM : 0 < M := by linarith [mul_nonneg h1κ.le hE0]
  have hlin : ∀ t, HasDerivAt (fun x => -ρ * x) (-ρ) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (-ρ)
  have hexp : ∀ t, HasDerivAt (fun x => M * exp (-ρ * x)) (M * (exp (-ρ * t) * -ρ)) t :=
    fun t => ((hlin t).exp).const_mul M
  have hpush : ∀ t, 0 ≤ t → 0 ≤ M * exp (-ρ * t) - (1 - A t) →
      0 ≤ M * exp (-ρ * t) - (1 + κ) * E t → 0 ≤ (fun _ => (1 : ℝ)) t →
      (M * exp (-ρ * t) - (1 - A t) = 0 →
        0 < M * (exp (-ρ * t) * -ρ) - (0 - exoA η (C t) (E t) (A t))) ∧
      (M * exp (-ρ * t) - (1 + κ) * E t = 0 →
        0 < M * (exp (-ρ * t) * -ρ) - (1 + κ) * exoE β δ (lam t) (E t) (A t)) ∧
      ((fun _ => (1 : ℝ)) t = 0 → 0 < (fun _ => (0 : ℝ)) t) := by
    intro t ht hg1 hg2 _
    obtain ⟨hEnn, hCnn, hA1, _, hE1, _⟩ := hw t ht
    have hX : 0 < M * exp (-ρ * t) := mul_pos hM (exp_pos _)
    refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
    · have hAt : A t = 1 - M * exp (-ρ * t) := by linarith
      have hmx : max (E t - C t) 0 ≤ E t := max_le (by linarith) hEnn
      have h1 : η * (M * exp (-ρ * t) - E t) ≤ exoA η (C t) (E t) (A t) := by
        unfold exoA
        rw [hAt]
        nlinarith [mul_le_mul_of_nonneg_left hmx hη.le]
      have h2 : η * κ * (M * exp (-ρ * t)) ≤ (1 + κ) * (η * (M * exp (-ρ * t) - E t)) := by
        nlinarith [mul_nonneg hη.le hg2]
      have h3 : (1 + κ) * ρ * (M * exp (-ρ * t)) < η * κ * (M * exp (-ρ * t)) := by
        have hxX : (1 + κ) * x * (M * exp (-ρ * t)) = η * κ * (M * exp (-ρ * t)) := by
          rw [hxid]
        nlinarith [mul_pos (mul_pos h1κ (sub_pos.2 hρx)) hX]
      have h1' := mul_le_mul_of_nonneg_left h1 h1κ.le
      by_contra hneg
      push Not at hneg
      have h4 := mul_le_mul_of_nonneg_left hneg h1κ.le
      nlinarith
    · have hEX : (1 + κ) * E t = M * exp (-ρ * t) := by linarith
      have hEpos : 0 < E t := by
        by_contra h
        push Not at h
        nlinarith
      have hg1' : 1 - A t ≤ (1 + κ) * E t := by linarith
      have hq : (1 - A t) * (1 - E t) ≤ (1 + κ) / 4 := by
        nlinarith [mul_le_mul_of_nonneg_right hg1' (sub_nonneg.2 hE1),
          mul_nonneg h1κ.le (sq_nonneg (2 * E t - 1))]
      have hE' : exoE β δ (lam t) (E t) (A t) ≤ -(β * lam0 - δ * (1 + κ) / 4) * E t := by
        unfold exoE
        nlinarith [mul_le_mul_of_nonneg_left hq (mul_nonneg hδ hEnn),
          mul_le_mul_of_nonneg_right (hL t) hEnn]
      have hρX : ρ * (M * exp (-ρ * t)) = ρ * ((1 + κ) * E t) := by rw [hEX]
      nlinarith [mul_le_mul_of_nonneg_left hE' h1κ.le,
        mul_pos (mul_pos h1κ hEpos) (sub_pos.2 hρR)]
    · norm_num at hz
  have hb := barrier3 (fun t => M * exp (-ρ * t) - (1 - A t))
    (fun t => M * exp (-ρ * t) - (1 + κ) * E t) (fun _ => (1 : ℝ))
    (fun t => M * (exp (-ρ * t) * -ρ) - (0 - exoA η (C t) (E t) (A t)))
    (fun t => M * (exp (-ρ * t) * -ρ) - (1 + κ) * exoE β δ (lam t) (E t) (A t))
    (fun _ => (0 : ℝ))
    (fun t ht => (hexp t).sub ((hasDerivAt_const t (1 : ℝ)).sub (hA t ht)))
    (fun t ht => (hexp t).sub ((hE t ht).const_mul (1 + κ)))
    (fun t _ => hasDerivAt_const t (1 : ℝ))
    (by simp only [mul_zero, exp_zero, mul_one]; linarith)
    (by simp only [mul_zero, exp_zero, mul_one]; linarith)
    (by norm_num) hpush
  intro t ht
  have h123 : 0 < M * exp (-ρ * t) - (1 - A t) ∧ 0 < M * exp (-ρ * t) - (1 + κ) * E t ∧
      (0 : ℝ) < 1 := hb t ht
  obtain ⟨h1, h2, _⟩ := h123
  exact ⟨by linarith, by linarith⟩

/-- Theorem 2 (b), in the form used here: if E stays below e and below B e^(−r t), A
stays at least 1 − m, and C starts above c (with γe < α(1 − m)(1 − c)), then C stays
above c and 1 − C falls at rate s = min(α(1 − m)c, r/2). Only E's size is used, not
its equation, so the force may do anything. -/
theorem resolve (α γ c m e r B : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hc : 0 < c) (hc1 : c < 1) (hm1 : m ≤ 1) (hr : 0 < r) (hB : 0 ≤ B)
    (hroom : γ * e < α * (1 - m) * (1 - c))
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hbox : ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ e ∧ E t ≤ B * exp (-r * t) ∧ 1 - m ≤ A t ∧ C t ≤ 1)
    (hcC0 : c < C 0) :
    ∀ t, 0 ≤ t →
      1 - C t ≤ (1 - C 0 + 2 * γ / r * B) * exp (-(min (α * (1 - m) * c) (r / 2)) * t) := by
  -- C stays above c
  have hpush : ∀ t, 0 ≤ t → 0 ≤ C t - c → 0 ≤ (fun _ => (1 : ℝ)) t →
      0 ≤ (fun _ => (1 : ℝ)) t →
      (C t - c = 0 → 0 < exoC α γ (C t) (E t) (A t) - 0) ∧
      ((fun _ => (1 : ℝ)) t = 0 → 0 < (fun _ => (0 : ℝ)) t) ∧
      ((fun _ => (1 : ℝ)) t = 0 → 0 < (fun _ => (0 : ℝ)) t) := by
    intro t ht _ _ _
    obtain ⟨_, hEe, _, hA, _⟩ := hbox t ht
    refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
    · have hCt : C t = c := by linarith
      have h1 : α * (1 - m) * (1 - c) ≤ α * A t * (1 - c) := by
        nlinarith [mul_nonneg (mul_nonneg hα (sub_nonneg.2 hc1.le)) (sub_nonneg.2 hA)]
      have h2 : γ * E t ≤ γ * e := mul_le_mul_of_nonneg_left hEe hγ
      have h3 : 0 < α * A t * (1 - c) - γ * E t := by linarith
      unfold exoC
      rw [hCt]
      nlinarith [mul_pos hc h3]
    · norm_num at hz
    · norm_num at hz
  have hb := barrier3 (fun t => C t - c) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (fun t => exoC α γ (C t) (E t) (A t) - 0) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ))
    (fun t ht => (hC t ht).sub (hasDerivAt_const t c))
    (fun t _ => hasDerivAt_const t (1 : ℝ)) (fun t _ => hasDerivAt_const t (1 : ℝ))
    (by show 0 < C 0 - c; linarith) (by norm_num) (by norm_num) hpush
  have hcC : ∀ t, 0 ≤ t → c < C t := by
    intro t ht
    have h : 0 < C t - c ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := hb t ht
    linarith [h.1]
  -- then W = (1 − C) + K B e^(−r t) shrinks at rate s
  have hK0 : 0 ≤ 2 * γ / r := div_nonneg (by linarith) hr.le
  have hKr : r * (2 * γ / r) = 2 * γ := mul_div_cancel₀ _ hr.ne'
  have hs1 : min (α * (1 - m) * c) (r / 2) ≤ α * (1 - m) * c := min_le_left _ _
  have hs2 : min (α * (1 - m) * c) (r / 2) ≤ r / 2 := min_le_right _ _
  have hsK : min (α * (1 - m) * c) (r / 2) * (2 * γ / r) ≤ γ := by
    nlinarith [mul_le_mul_of_nonneg_right hs2 hK0]
  have hlin : ∀ t, HasDerivAt (fun x => -r * x) (-r) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (-r)
  have hW : ∀ t, 0 ≤ t → HasDerivAt (fun t => (1 - C t) + 2 * γ / r * (B * exp (-r * t)))
      ((0 - exoC α γ (C t) (E t) (A t)) + 2 * γ / r * (B * (exp (-r * t) * -r))) t :=
    fun t ht => ((hasDerivAt_const t (1 : ℝ)).sub (hC t ht)).add
      (((hlin t).exp.const_mul B).const_mul (2 * γ / r))
  have hdecr : ∀ x, 0 ≤ x →
      (0 - exoC α γ (C x) (E x) (A x)) + 2 * γ / r * (B * (exp (-r * x) * -r))
        ≤ -(min (α * (1 - m) * c) (r / 2)) * ((1 - C x) + 2 * γ / r * (B * exp (-r * x))) := by
    intro x hx
    obtain ⟨hEnn, _, hEB, hA, hC1⟩ := hbox x hx
    have hcx := hcC x hx
    have he := exp_pos (-r * x)
    have hm0 : 0 ≤ 1 - m := by linarith
    have hAC : (1 - m) * c ≤ A x * C x :=
      mul_le_mul hA hcx.le hc.le (le_trans hm0 hA)
    have hAC' := mul_le_mul_of_nonneg_left hAC (mul_nonneg hα (sub_nonneg.2 hC1))
    have hEC : E x * C x ≤ E x := by nlinarith [mul_nonneg hEnn (sub_nonneg.2 hC1)]
    have hEC' := mul_le_mul_of_nonneg_left hEC hγ
    have hEB' := mul_le_mul_of_nonneg_left hEB hγ
    have hKB : r * (2 * γ / r) * (B * exp (-r * x)) = 2 * γ * (B * exp (-r * x)) := by
      rw [hKr]
    unfold exoC
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hC1),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hsK) hB) he.le]
  intro t ht
  have hdec := decay (fun t => (1 - C t) + 2 * γ / r * (B * exp (-r * t)))
    (fun t => (0 - exoC α γ (C t) (E t) (A t)) + 2 * γ / r * (B * (exp (-r * t) * -r)))
    (min (α * (1 - m) * c) (r / 2)) hW hdecr t ht
  have hpos : 0 ≤ 2 * γ / r * (B * exp (-r * t)) :=
    mul_nonneg hK0 (mul_nonneg hB (exp_pos _).le)
  simp only [mul_zero, exp_zero, mul_one] at hdec
  linarith

/-- Theorem 3 (global convergence) for a continuous force λ(t) ≥ λ₀ with βλ₀ > δ/4:
from every start in the cube with C(0) > 0, 1 − A and E fall below M e^(−ρ t), and
from some time T on 1 − C falls at a rate s > 0, so the path reaches Asis. -/
theorem global_quarter_t (α β γ δ η lam0 : ℝ) (lam : ℝ → ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hq : δ / 4 < β * lam0)
    (hlc : Continuous lam) (hL : ∀ t, β * lam0 ≤ β * lam t)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ (lam t) (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) :
    ∃ s ρ M K' T : ℝ, 0 < s ∧ 0 < ρ ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      1 - A t ≤ M * exp (-ρ * t) ∧ E t ≤ M * exp (-ρ * t) ∧
      1 - C (t + T) ≤ K' * exp (-s * t) := by
  have hL0 : 0 < β * lam0 := by linarith
  have hβlam : ∀ t, 0 ≤ β * lam t := fun t => le_trans hL0.le (hL t)
  have hw := walls_t α β γ δ η lam C E A hγ hη hlc hβlam hC hE hA hE0 hE10 hC0.le hC10
    hA00 hA10
  have hEc : ContinuousOn E (Set.Ici 0) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Set.Ici 0) := fun t ht => (hA t ht).continuousAt.continuousWithinAt
  -- the self is never lost
  have hpos : ∀ t, 0 ≤ t → 0 < C t := by
    intro t ht
    refine stays_pos_upto C (fun t => exoC α γ (C t) (E t) (A t)) (fun _ => -γ) t ht hC
      continuousOn_const ?_ hC0
    intro x hx _
    obtain ⟨hEnn, hCnn, _, hC1, hE1, hAnn⟩ := hw x hx
    unfold exoC
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hα.le hAnn) hCnn) (sub_nonneg.2 hC1),
      mul_nonneg (mul_nonneg hγ hCnn) (sub_nonneg.2 hE1)]
  -- κ, x and ρ as in global_quarter
  have hD : 0 < 4 * (β * lam0) - δ := by linarith
  have h2d : 0 < 2 * δ + 2 := by linarith
  obtain ⟨κ, hκid, hκ0⟩ : ∃ k : ℝ, (2 * δ + 2) * k = 4 * (β * lam0) - δ ∧ 0 < k :=
    ⟨(4 * (β * lam0) - δ) / (2 * δ + 2), mul_div_cancel₀ _ h2d.ne', div_pos hD h2d⟩
  have hδκ : 0 ≤ δ * κ := mul_nonneg hδ hκ0.le
  have hR : 0 < β * lam0 - δ * (1 + κ) / 4 := by nlinarith
  have h1κ : 0 < 1 + κ := by linarith
  obtain ⟨x, hxid, hx0⟩ : ∃ y : ℝ, (1 + κ) * y = η * κ ∧ 0 < y :=
    ⟨η * κ / (1 + κ), mul_div_cancel₀ _ h1κ.ne', div_pos (mul_pos hη hκ0) h1κ⟩
  obtain ⟨ρ, hρdef⟩ : ∃ r : ℝ, r = min (x / 2) ((β * lam0 - δ * (1 + κ) / 4) / 2) :=
    ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    exact lt_min (by linarith) (by linarith)
  have hρx : ρ < x := by
    rw [hρdef]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρR : ρ < β * lam0 - δ * (1 + κ) / 4 := by
    rw [hρdef]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (1 - A 0) + (1 + κ) * E 0 + 1 := ⟨_, rfl⟩
  have hbox := quarter_box_t α β γ δ η lam0 κ ρ x M lam C E A hγ hδ hη hlc hβlam hL
    hκ0.le hxid hρx hρR hC hE hA hE0 hE10 hC0.le hC10 hA00 hA10
    (by rw [hMdef]; nlinarith [mul_nonneg h1κ.le hE0]) (by rw [hMdef]; linarith)
  have hM0 : 0 ≤ M := by rw [hMdef]; nlinarith [mul_nonneg h1κ.le hE0]
  -- the window for letting go and for coming back: c = 1/2, m = 1/2, e = α/(16(α + γ))
  have hag : 0 < 16 * (α + γ) := by linarith
  obtain ⟨e, heid, he0⟩ : ∃ z : ℝ, 16 * (α + γ) * z = α ∧ 0 < z :=
    ⟨α / (16 * (α + γ)), mul_div_cancel₀ _ hag.ne', div_pos hα hag⟩
  have hγe : 16 * (γ * e) ≤ α := by nlinarith [mul_pos hα he0]
  have hε : 0 < min e (1 / 2) := lt_min he0 (by norm_num)
  obtain ⟨T₁, hT₁, hlate⟩ := eventually_below M ρ (min e (1 / 2)) hM0 hρ0 hε
  have hElate : ∀ u, T₁ ≤ u → E u ≤ e := by
    intro u hu
    have h1 := (hbox u (le_trans hT₁ hu)).2
    have h2 := hlate u hu
    have h3 : min e (1 / 2) ≤ e := min_le_left _ _
    have hEnn := (hw u (le_trans hT₁ hu)).1
    nlinarith [mul_nonneg hκ0.le hEnn]
  have hAlate : ∀ u, T₁ ≤ u → 1 / 2 ≤ A u := by
    intro u hu
    have h1 := (hbox u (le_trans hT₁ hu)).1
    have h2 := hlate u hu
    have h3 : min e (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  -- the self cannot stay at or below 1/2 for good
  have hesc := letgo_escape α γ (1 / 2) (1 / 2) e (α / 8)
    (fun t => C (t + T₁)) (fun t => E (t + T₁)) (fun t => A (t + T₁)) hα.le hγ (by norm_num)
    (by norm_num) (by linarith) (by nlinarith)
    (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) T₁ hT₁ hC)
    (shift_cont E T₁ hT₁ hEc) (shift_cont A T₁ hT₁ hAc)
    (by simpa using hpos T₁ hT₁)
  have hgo : ∃ t₂, 0 ≤ t₂ ∧ 1 / 2 < C (t₂ + T₁) := by
    by_contra hno
    apply hesc
    intro t ht
    have hn : C (t + T₁) ≤ 1 / 2 := by
      by_contra h
      push Not at h
      exact hno ⟨t, ht, h⟩
    exact ⟨hn, hAlate (t + T₁) (by linarith), hElate (t + T₁) (by linarith)⟩
  obtain ⟨t₂, ht₂, hCup⟩ := hgo
  -- from T₂ = t₂ + T₁ on, Theorem 2 (b) brings the self back
  have hexp : ∀ t, exp (-ρ * (t + (t₂ + T₁))) = exp (-ρ * (t₂ + T₁)) * exp (-ρ * t) := by
    intro t
    rw [← Real.exp_add]
    congr 1
    ring
  have hbox2 : ∀ t, 0 ≤ t → 0 ≤ E (t + (t₂ + T₁)) ∧ E (t + (t₂ + T₁)) ≤ e ∧
      E (t + (t₂ + T₁)) ≤ M * exp (-ρ * (t₂ + T₁)) * exp (-ρ * t) ∧
      1 - 1 / 2 ≤ A (t + (t₂ + T₁)) ∧ C (t + (t₂ + T₁)) ≤ 1 := by
    intro t ht
    have hu : T₁ ≤ t + (t₂ + T₁) := by linarith
    have hu0 : 0 ≤ t + (t₂ + T₁) := by linarith
    obtain ⟨hEnn, _, _, hC1, _, _⟩ := hw _ hu0
    have hb2 := (hbox _ hu0).2
    rw [hexp t] at hb2
    refine ⟨hEnn, hElate _ hu, ?_, by linarith [hAlate _ hu], hC1⟩
    nlinarith [mul_nonneg hκ0.le hEnn]
  have hres := resolve α γ (1 / 2) (1 / 2) e ρ (M * exp (-ρ * (t₂ + T₁)))
    (fun t => C (t + (t₂ + T₁))) (fun t => E (t + (t₂ + T₁))) (fun t => A (t + (t₂ + T₁)))
    hα.le hγ (by norm_num) (by norm_num) (by norm_num) hρ0
    (mul_nonneg hM0 (exp_pos _).le) (by nlinarith)
    (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) (t₂ + T₁) (by linarith) hC) hbox2
    (by simpa using hCup)
  refine ⟨min (α * (1 - 1 / 2) * (1 / 2)) (ρ / 2), ρ, M,
    1 - C (0 + (t₂ + T₁)) + 2 * γ / ρ * (M * exp (-ρ * (t₂ + T₁))), t₂ + T₁,
    lt_min (by linarith) (by linarith), hρ0, by linarith, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hbox t ht
  have hEnn := (hw t ht).1
  refine ⟨h1.le, by nlinarith [mul_nonneg hκ0.le hEnn], ?_⟩
  exact hres t ht

/-! ## New: corner boxes (groundwork for λc < λ ≤ δ/(4β))

Order states by C up, E down, A up. A box "above the corner (c, e, a)",
{C > c, E < e, A > a}, is never left when at the corner itself the flow points into
the box on every face: the self grows (γe < αa(1 − c)), the outside word fades
(δ(1 − a)(1 − e) < βλ), and wholeness rises (a + max(e − c, 0) < 1). On each face
the other two coordinates can only help, so checking the corner is enough
(`corner_box`). This is the step the staircase to Asis is built from. -/

/-- A box above a rising corner is never left. -/
theorem corner_box (α β γ δ η lam c e a : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hc : 0 < c) (hc1 : c < 1) (he : 0 < e) (he1 : e ≤ 1)
    (h1 : γ * e < α * a * (1 - c)) (h2 : δ * (1 - a) * (1 - e) < β * lam)
    (h3 : a + max (e - c) 0 < 1)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hC0 : c < C 0) (hE0 : E 0 < e) (hA0 : a < A 0) :
    ∀ t, 0 ≤ t → c < C t ∧ E t < e ∧ a < A t := by
  have hpush : ∀ t, 0 ≤ t → 0 ≤ C t - c → 0 ≤ e - E t → 0 ≤ A t - a →
      (C t - c = 0 → 0 < exoC α γ (C t) (E t) (A t) - 0) ∧
      (e - E t = 0 → 0 < 0 - exoE β δ lam (E t) (A t)) ∧
      (A t - a = 0 → 0 < exoA η (C t) (E t) (A t) - 0) := by
    intro t _ hg1 hg2 hg3
    refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
    · -- at C = c the self grows
      have hCt : C t = c := by linarith
      have hk1 : α * a * (1 - c) ≤ α * A t * (1 - c) := by
        nlinarith [mul_nonneg (mul_nonneg hα (sub_nonneg.2 hc1.le)) hg3]
      have hk2 : γ * E t ≤ γ * e := mul_le_mul_of_nonneg_left (by linarith) hγ
      have hk : 0 < α * A t * (1 - c) - γ * E t := by linarith
      unfold exoC
      rw [hCt]
      nlinarith [mul_pos hc hk]
    · -- at E = e the outside word fades
      have hEt : E t = e := by linarith
      have hk1 : δ * (1 - A t) * (1 - e) ≤ δ * (1 - a) * (1 - e) := by
        nlinarith [mul_nonneg (mul_nonneg hδ (sub_nonneg.2 he1)) hg3]
      have hk : 0 < β * lam - δ * (1 - A t) * (1 - e) := by linarith
      unfold exoE
      rw [hEt]
      nlinarith [mul_pos he hk]
    · -- at A = a wholeness rises
      have hAt : A t = a := by linarith
      have hmx : max (E t - C t) 0 ≤ max (e - c) 0 := max_le_max (by linarith) le_rfl
      unfold exoA
      rw [hAt]
      nlinarith [mul_le_mul_of_nonneg_left hmx hη.le,
        mul_pos hη (by linarith : 0 < 1 - max (e - c) 0 - a)]
  have hb := barrier3 (fun t => C t - c) (fun t => e - E t) (fun t => A t - a)
    (fun t => exoC α γ (C t) (E t) (A t) - 0) (fun t => 0 - exoE β δ lam (E t) (A t))
    (fun t => exoA η (C t) (E t) (A t) - 0)
    (fun t ht => (hC t ht).sub (hasDerivAt_const t c))
    (fun t ht => (hasDerivAt_const t e).sub (hE t ht))
    (fun t ht => (hA t ht).sub (hasDerivAt_const t a))
    (by show 0 < C 0 - c; linarith) (by show 0 < e - E 0; linarith)
    (by show 0 < A 0 - a; linarith) hpush
  intro t ht
  have h : 0 < C t - c ∧ 0 < e - E t ∧ 0 < A t - a := hb t ht
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩

/-! ## New: Theorem 3 between the two thresholds, λc < λ ≤ δ/(4β)

The paper orders the states and uses Kamke's theorem. Here, instead, look at the
best eventual bounds: c* (C is eventually above anything below c*), e* (E is
eventually below anything above e*) and a* (A likewise). If any of the three could be
pushed further, the flow would push it there (`c_up`, `e_down`, `a_up`), so they
obey the three rest conditions as inequalities. Above λc no state with C > 0 other
than Asis can rest, and the same algebra shows those inequalities cannot hold with
e* > 0 (`no_limit_box`). So e* = 0 and a* = 1: the path enters R1 and goes home
(`global_between`). This covers every λ > λc, not only those up to δ/(4β). -/

/-- The best eventual bounds cannot be a "resting box" when λ > λc:
δαγ < βλ(α + γ)² (and βλ > δ/4 when α ≤ γ). -/
theorem no_limit_box (α β γ δ lam c e a : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam))
    (hc : 0 ≤ c) (he1 : e ≤ 1) (ha1 : a ≤ 1)
    (hI : α * a * (1 - c) ≤ γ * e) (hII : β * lam ≤ δ * (1 - a) * (1 - e))
    (hIII : 1 - a ≤ max (e - c) 0) : False := by
  have h1a : 0 < 1 - a := by
    rcases (sub_nonneg.2 ha1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : δ * (1 - a) * (1 - e) = 0 := by rw [← h]; ring
      linarith
  have h1e : 0 < 1 - e := by
    rcases (sub_nonneg.2 he1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : δ * (1 - a) * (1 - e) = 0 := by rw [← h]; ring
      linarith
  have hue : 0 < e - c := by
    by_contra h
    push Not at h
    rw [max_eq_right h] at hIII
    linarith
  rw [max_eq_left hue.le] at hIII
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = e - c := ⟨_, rfl⟩
  rw [← hudef] at hIII hue
  have he : e = u + c := by linarith
  have hu1 : u < 1 := by linarith
  have hue' : u ≤ e := by linarith
  -- βλ ≤ δ u (1 − e)
  have hE2 : β * lam ≤ δ * u * (1 - e) := by
    nlinarith [mul_nonneg (mul_nonneg hδ (sub_nonneg.2 hIII)) h1e.le]
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = α + γ := ⟨_, rfl⟩
  rw [← hsdef] at hno
  have hs : 0 < s := by rw [hsdef]; linarith
  by_cases hcase : s * u ≤ α
  · -- the told-true part's floor is what keeps the outside word up: G(u) ≤ αγ/(α + γ)²
    have hαu := mul_pos hα (sub_pos.2 hu1)
    have hD : 0 < α * (1 - u) + γ := by linarith
    have hc1 : 0 ≤ 1 - c := by linarith
    have hIa : α * (1 - u) * (1 - c) ≤ α * a * (1 - c) := by
      nlinarith [mul_nonneg (mul_nonneg hα.le hc1) (by linarith : (0 : ℝ) ≤ a - (1 - u))]
    have hcD : α * (1 - u) - γ * u ≤ c * (α * (1 - u) + γ) := by
      rw [he] at hI
      nlinarith
    have hkey : (1 - u - c) * (α * (1 - u) + γ) ≤ γ - α * u * (1 - u) := by nlinarith
    have hE3 : β * lam * (α * (1 - u) + γ) ≤ δ * u * (γ - α * u * (1 - u)) := by
      have h1 : 1 - e = 1 - u - c := by linarith
      rw [h1] at hE2
      have h3 := mul_le_mul_of_nonneg_right hE2 hD.le
      have h2 := mul_le_mul_of_nonneg_left hkey (mul_nonneg hδ hue.le)
      nlinarith
    have hαs : α ≤ s := by rw [hsdef]; linarith
    have hγs : γ ≤ s := by rw [hsdef]; linarith
    have hss : α * γ ≤ s * s := mul_le_mul hαs hγs hγ hs.le
    have h4 : 0 ≤ 4 * s ^ 2 - α * γ := by nlinarith
    have hQ : 0 ≤ α * s * u ^ 2 - α * γ * u + γ * s := by
      nlinarith [sq_nonneg (2 * α * s * u - α * γ), mul_nonneg (mul_nonneg hα.le hγ) h4,
        mul_pos hα hs]
    have hid : α * γ * (α * (1 - u) + γ) - s ^ 2 * (u * (γ - α * u * (1 - u)))
        = (α - s * u) * (α * s * u ^ 2 - α * γ * u + γ * s) := by
      rw [hsdef]
      ring
    have h7 : 0 ≤ δ * (α * γ * (α * (1 - u) + γ) - s ^ 2 * (u * (γ - α * u * (1 - u)))) := by
      rw [hid]
      exact mul_nonneg hδ (mul_nonneg (by linarith) hQ)
    have h5 := mul_le_mul_of_nonneg_left hE3 (sq_nonneg s)
    nlinarith [mul_pos (sub_pos.2 hno) hD]
  · -- the outside word alone is above the let-go level
    push Not at hcase
    have hse : α < s * e := by nlinarith [mul_le_mul_of_nonneg_left hue' hs.le]
    have hE4 : β * lam ≤ δ * e * (1 - e) := by
      nlinarith [mul_le_mul_of_nonneg_right hue' (mul_nonneg hδ h1e.le)]
    by_cases hg : γ ≤ s * e
    · have hprod : 0 ≤ (s * e - α) * (s * e - γ) := mul_nonneg (by linarith) (by linarith)
      have hid : s ^ 2 * (e * (1 - e)) - α * γ = -((s * e - α) * (s * e - γ)) := by
        rw [hsdef]
        ring
      have h1 : s ^ 2 * (e * (1 - e)) ≤ α * γ := by linarith
      have h2 := mul_le_mul_of_nonneg_left hE4 (sq_nonneg s)
      have h3 := mul_le_mul_of_nonneg_left h1 hδ
      nlinarith
    · push Not at hg
      have hαγ : α ≤ γ := by linarith
      have h4 := hq hαγ
      nlinarith [mul_nonneg hδ (sq_nonneg (2 * e - 1))]

/-- If A stays above a from time T on and δ(1 − a)(1 − e) < βλ, the outside word
eventually falls below e and stays there. -/
theorem e_down (β δ lam a e T : ℝ) (E A : ℝ → ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (he : 0 < e) (he1 : e ≤ 1) (hgap : δ * (1 - a) * (1 - e) < β * lam)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ E t ∧ A t ≤ 1)
    (hA : ∀ t, T ≤ t → a < A t) :
    ∃ T', T ≤ T' ∧ ∀ t, T' ≤ t → E t < e := by
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = β * lam - δ * (1 - a) * (1 - e) := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμdef]; linarith
  have hrate : ∀ t, T ≤ t → e ≤ E t → exoE β δ lam (E t) (A t) ≤ -μ * E t := by
    intro t ht hEt
    obtain ⟨hEnn, hA1⟩ := hw t (le_trans hT ht)
    have hAa := hA t ht
    have hq1 : (1 - A t) * (1 - E t) ≤ (1 - A t) * (1 - e) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hq2 : (1 - A t) * (1 - e) ≤ (1 - a) * (1 - e) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hq : (1 - A t) * (1 - E t) ≤ (1 - a) * (1 - e) := le_trans hq1 hq2
    rw [hμdef]
    unfold exoE
    nlinarith [mul_le_mul_of_nonneg_left hq (mul_nonneg hδ hEnn)]
  -- it cannot stay at or above e
  have hfirst : ∃ t₁, T ≤ t₁ ∧ E t₁ < e := by
    by_contra hno
    push Not at hno
    have hdec : ∀ x, 0 ≤ x → E (x + T) ≤ E (0 + T) * exp (-μ * x) := by
      intro x hx
      refine decay (fun x => E (x + T)) (fun x => exoE β δ lam (E (x + T)) (A (x + T))) μ
        (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) T hT hE) ?_ x hx
      intro y hy
      exact hrate (y + T) (by linarith) (hno (y + T) (by linarith))
    have hE0 : 0 ≤ E (0 + T) := by
      rw [zero_add]
      exact (hw T hT).1
    obtain ⟨x, hx, hlt⟩ := eventually_below (E (0 + T)) μ e hE0 hμ he
    have h1 := hdec x hx
    have h2 := hlt x le_rfl
    have h3 := hno (x + T) (by linarith)
    linarith
  obtain ⟨t₁, ht₁, hEt₁⟩ := hfirst
  -- and once below e it stays below
  have hpush : ∀ x, 0 ≤ x → 0 ≤ e - E (x + t₁) → 0 ≤ (fun _ => (1 : ℝ)) x →
      0 ≤ (fun _ => (1 : ℝ)) x →
      (e - E (x + t₁) = 0 → 0 < 0 - exoE β δ lam (E (x + t₁)) (A (x + t₁))) ∧
      ((fun _ => (1 : ℝ)) x = 0 → 0 < (fun _ => (0 : ℝ)) x) ∧
      ((fun _ => (1 : ℝ)) x = 0 → 0 < (fun _ => (0 : ℝ)) x) := by
    intro x hx _ _ _
    refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
    · have hEx : E (x + t₁) = e := by linarith
      have h := hrate (x + t₁) (by linarith) (le_of_eq hEx.symm)
      rw [hEx] at h ⊢
      nlinarith [mul_pos hμ he]
    · norm_num at hz
    · norm_num at hz
  have hb := barrier3 (fun x => e - E (x + t₁)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (fun x => 0 - exoE β δ lam (E (x + t₁)) (A (x + t₁))) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ))
    (fun x hx => (hasDerivAt_const x e).sub
      (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) t₁ (by linarith) hE x hx))
    (fun x _ => hasDerivAt_const x (1 : ℝ)) (fun x _ => hasDerivAt_const x (1 : ℝ))
    (by show 0 < e - E (0 + t₁); rw [zero_add]; linarith) (by norm_num) (by norm_num) hpush
  refine ⟨t₁, ht₁, fun t ht => ?_⟩
  have h : 0 < e - E ((t - t₁) + t₁) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := hb (t - t₁) (by linarith)
  rw [sub_add_cancel] at h
  linarith [h.1]

/-- If from time T on E stays below e and A above a, with γe < αa(1 − c), the self
eventually rises above c and stays there. -/
theorem c_up (α γ c e a T : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hT : 0 ≤ T)
    (hc : 0 < c) (hc1 : c < 1) (ha : 0 ≤ a) (hgap : γ * e < α * a * (1 - c))
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hEc : ContinuousOn E (Set.Ici 0)) (hAc : ContinuousOn A (Set.Ici 0)) (hCT : 0 < C T)
    (hE : ∀ t, T ≤ t → E t < e) (hA : ∀ t, T ≤ t → a < A t) :
    ∃ T', T ≤ T' ∧ ∀ t, T' ≤ t → c < C t := by
  have hesc := letgo_escape α γ c a e (α * a * (1 - c) - γ * e)
    (fun t => C (t + T)) (fun t => E (t + T)) (fun t => A (t + T)) hα hγ ha hc1.le
    (by linarith) le_rfl (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) T hT hC)
    (shift_cont E T hT hEc) (shift_cont A T hT hAc)
    (by simpa using hCT)
  have hfirst : ∃ t₁, T ≤ t₁ ∧ c < C t₁ := by
    by_contra hno
    push Not at hno
    apply hesc
    intro t ht
    exact ⟨hno (t + T) (by linarith), (hA (t + T) (by linarith)).le,
      (hE (t + T) (by linarith)).le⟩
  obtain ⟨t₁, ht₁, hCt₁⟩ := hfirst
  have hpush : ∀ x, 0 ≤ x → 0 ≤ C (x + t₁) - c → 0 ≤ (fun _ => (1 : ℝ)) x →
      0 ≤ (fun _ => (1 : ℝ)) x →
      (C (x + t₁) - c = 0 → 0 < exoC α γ (C (x + t₁)) (E (x + t₁)) (A (x + t₁)) - 0) ∧
      ((fun _ => (1 : ℝ)) x = 0 → 0 < (fun _ => (0 : ℝ)) x) ∧
      ((fun _ => (1 : ℝ)) x = 0 → 0 < (fun _ => (0 : ℝ)) x) := by
    intro x hx _ _ _
    refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
    · have hCx : C (x + t₁) = c := by linarith
      have hAx := hA (x + t₁) (by linarith)
      have hEx := hE (x + t₁) (by linarith)
      have hk1 : α * a * (1 - c) ≤ α * A (x + t₁) * (1 - c) := by
        nlinarith [mul_nonneg (mul_nonneg hα (sub_nonneg.2 hc1.le)) (sub_nonneg.2 hAx.le)]
      have hk2 : γ * E (x + t₁) ≤ γ * e := mul_le_mul_of_nonneg_left hEx.le hγ
      have hk : 0 < α * A (x + t₁) * (1 - c) - γ * E (x + t₁) := by linarith
      unfold exoC
      rw [hCx]
      nlinarith [mul_pos hc hk]
    · norm_num at hz
    · norm_num at hz
  have hb := barrier3 (fun x => C (x + t₁) - c) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (fun x => exoC α γ (C (x + t₁)) (E (x + t₁)) (A (x + t₁)) - 0) (fun _ => (0 : ℝ))
    (fun _ => (0 : ℝ))
    (fun x hx => (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) t₁ (by linarith) hC
      x hx).sub (hasDerivAt_const x c))
    (fun x _ => hasDerivAt_const x (1 : ℝ)) (fun x _ => hasDerivAt_const x (1 : ℝ))
    (by show 0 < C (0 + t₁) - c; rw [zero_add]; linarith) (by norm_num) (by norm_num) hpush
  refine ⟨t₁, ht₁, fun t ht => ?_⟩
  have h : 0 < C ((t - t₁) + t₁) - c ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := hb (t - t₁) (by linarith)
  rw [sub_add_cancel] at h
  linarith [h.1]

/-- If from time T on E stays below e and C at least c, with a < 1 − max(e − c, 0),
wholeness eventually rises above a and stays there. -/
theorem a_up (η c e a T : ℝ) (C E A : ℝ → ℝ) (hη : 0 < η) (hT : 0 ≤ T)
    (hgap : a < 1 - max (e - c) 0)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE : ∀ t, T ≤ t → E t < e) (hC : ∀ t, T ≤ t → c ≤ C t) :
    ∃ T', T ≤ T' ∧ ∀ t, T' ≤ t → a < A t := by
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = 1 - max (e - c) 0 := ⟨_, rfl⟩
  rw [← hbdef] at hgap
  have hdec : ∀ x, 0 ≤ x → b - A (x + T) ≤ (b - A (0 + T)) * exp (-η * x) := by
    intro x hx
    refine decay (fun x => b - A (x + T))
      (fun x => 0 - exoA η (C (x + T)) (E (x + T)) (A (x + T))) η
      (fun y hy => (hasDerivAt_const y b).sub
        (shift_deriv A (fun t => exoA η (C t) (E t) (A t)) T hT hA y hy)) ?_ x hx
    intro y hy
    have hmx : max (E (y + T) - C (y + T)) 0 ≤ max (e - c) 0 :=
      max_le_max (by linarith [hE (y + T) (by linarith), hC (y + T) (by linarith)]) le_rfl
    change 0 - exoA η (C (y + T)) (E (y + T)) (A (y + T)) ≤ -η * (b - A (y + T))
    unfold exoA
    rw [hbdef]
    nlinarith [mul_le_mul_of_nonneg_left hmx hη.le]
  have hW0 : 0 ≤ max (b - A (0 + T)) 0 := le_max_right _ _
  obtain ⟨x₀, hx₀, hlt⟩ := eventually_below (max (b - A (0 + T)) 0) η (b - a) hW0 hη
    (by linarith)
  refine ⟨x₀ + T, by linarith, fun t ht => ?_⟩
  have h1 := hdec (t - T) (by linarith)
  rw [sub_add_cancel] at h1
  have h2 := hlt (t - T) (by linarith)
  have h3 : (b - A (0 + T)) * exp (-η * (t - T)) ≤ max (b - A (0 + T)) 0 * exp (-η * (t - T)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  linarith

/-- Theorem 3 (global convergence) for every constant force above λc: from every start
in the cube with C(0) > 0 the path reaches Asis. Here λ > λc is written as
δαγ < βλ(α + γ)², and βλ > δ/4 when α ≤ γ. -/
theorem global_between (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hno : δ * α * γ < β * lam * (α + γ) ^ 2) (hq : α ≤ γ → δ < 4 * (β * lam))
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) :
    ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
        ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t) := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0.le hC10 hA10
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hL.le hC hE hA hE0 hE10 hC0.le hC10 hA00 hA10
  have hpos := c_pos α β γ δ η lam C E A hα.le hγ hη hL.le hC hE hA hE0 hE10 hC0 hC10
    hA00 hA10
  have hEc : ContinuousOn E (Set.Ici 0) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Set.Ici 0) := fun t ht => (hA t ht).continuousAt.continuousWithinAt
  -- the eventual bounds
  set SC : Set ℝ := {c | ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → c < C t}
  set SE : Set ℝ := {e | ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → E t < e}
  set SA : Set ℝ := {a | ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → a < A t}
  have h0C : (0 : ℝ) ∈ SC := ⟨0, le_rfl, fun t ht => hpos t ht⟩
  have h2E : (2 : ℝ) ∈ SE := ⟨0, le_rfl, fun t ht => by linarith [(hw2 t ht).1]⟩
  have hmA : (-1 : ℝ) ∈ SA := ⟨0, le_rfl, fun t ht => by linarith [(hw2 t ht).2]⟩
  have hSC1 : ∀ c ∈ SC, c ≤ 1 := by
    intro c hc
    obtain ⟨T, hT, h⟩ := hc
    exact le_of_lt (lt_of_lt_of_le (h T le_rfl) (hw T hT).2.2.2)
  have hSE0 : ∀ e ∈ SE, 0 ≤ e := by
    intro e he
    obtain ⟨T, hT, h⟩ := he
    exact le_of_lt (lt_of_le_of_lt (hw T hT).1 (h T le_rfl))
  have hSA1 : ∀ a ∈ SA, a ≤ 1 := by
    intro a ha
    obtain ⟨T, hT, h⟩ := ha
    exact le_of_lt (lt_of_lt_of_le (h T le_rfl) (hw T hT).2.2.1)
  have hbC : BddAbove SC := ⟨1, fun c hc => hSC1 c hc⟩
  have hbE : BddBelow SE := ⟨0, fun e he => hSE0 e he⟩
  have hbA : BddAbove SA := ⟨1, fun a ha => hSA1 a ha⟩
  obtain ⟨cs, hcs⟩ : ∃ x : ℝ, x = sSup SC := ⟨_, rfl⟩
  obtain ⟨es, hes⟩ : ∃ x : ℝ, x = sInf SE := ⟨_, rfl⟩
  obtain ⟨as, has⟩ : ∃ x : ℝ, x = sSup SA := ⟨_, rfl⟩
  have hCle : ∀ c ∈ SC, c ≤ cs := fun c hc => by rw [hcs]; exact le_csSup hbC hc
  have hEge : ∀ e ∈ SE, es ≤ e := fun e he => by rw [hes]; exact csInf_le hbE he
  have hAle : ∀ a ∈ SA, a ≤ as := fun a ha => by rw [has]; exact le_csSup hbA ha
  have hCin : ∀ c, c < cs → c ∈ SC := by
    intro c hc
    rw [hcs] at hc
    obtain ⟨c', hc'S, hcc'⟩ := exists_lt_of_lt_csSup ⟨0, h0C⟩ hc
    obtain ⟨T, hT, h⟩ := hc'S
    exact ⟨T, hT, fun t ht => lt_trans hcc' (h t ht)⟩
  have hEin : ∀ e, es < e → e ∈ SE := by
    intro e he
    rw [hes] at he
    obtain ⟨e', he'S, he'e⟩ := exists_lt_of_csInf_lt ⟨2, h2E⟩ he
    obtain ⟨T, hT, h⟩ := he'S
    exact ⟨T, hT, fun t ht => lt_trans (h t ht) he'e⟩
  have hAin : ∀ a, a < as → a ∈ SA := by
    intro a ha
    rw [has] at ha
    obtain ⟨a', ha'S, haa'⟩ := exists_lt_of_lt_csSup ⟨-1, hmA⟩ ha
    obtain ⟨T, hT, h⟩ := ha'S
    exact ⟨T, hT, fun t ht => lt_trans haa' (h t ht)⟩
  have hcs0 : 0 ≤ cs := hCle 0 h0C
  have hes0 : 0 ≤ es := by rw [hes]; exact le_csInf ⟨2, h2E⟩ hSE0
  have has1 : as ≤ 1 := by rw [has]; exact csSup_le ⟨-1, hmA⟩ hSA1
  have hes1 : es ≤ 1 := by
    by_contra h
    push Not at h
    have hm : (1 + es) / 2 ∈ SE := ⟨0, le_rfl, fun t ht => by linarith [(hw2 t ht).1]⟩
    have := hEge _ hm
    linarith
  have has0 : 0 ≤ as := by
    by_contra h
    push Not at h
    have hm : as / 2 ∈ SA := ⟨0, le_rfl, fun t ht => by linarith [(hw2 t ht).2]⟩
    have := hAle _ hm
    linarith
  -- (I) the self's bound: α a* (1 − c*) ≤ γ e*
  have hI : α * as * (1 - cs) ≤ γ * es := by
    by_contra h
    push Not at h
    have hg : 0 < α * as * (1 - cs) - γ * es := by linarith
    have hγes : 0 ≤ γ * es := mul_nonneg hγ hes0
    have hcs1 : cs < 1 := by
      by_contra h'
      push Not at h'
      nlinarith [mul_nonneg (mul_nonneg hα.le has0) (by linarith : (0 : ℝ) ≤ cs - 1)]
    have has0' : 0 < as := by
      by_contra h'
      push Not at h'
      have h0 : as = 0 := le_antisymm h' has0
      rw [h0] at h
      nlinarith
    have h4 : 0 < 4 * (2 * α + γ + 1) := by linarith
    obtain ⟨q, hqid, hq0⟩ : ∃ q : ℝ, 4 * (2 * α + γ + 1) * q = α * as * (1 - cs) - γ * es ∧
        0 < q := ⟨(α * as * (1 - cs) - γ * es) / (4 * (2 * α + γ + 1)),
          mul_div_cancel₀ _ h4.ne', div_pos hg h4⟩
    obtain ⟨ε, hε0, hεq, hεa, hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ q ∧ ε ≤ as / 2 ∧ ε ≤ (1 - cs) / 2 :=
      ⟨min (min q (as / 2)) ((1 - cs) / 2), lt_min (lt_min hq0 (by linarith)) (by linarith),
        le_trans (min_le_left _ _) (min_le_left _ _),
        le_trans (min_le_left _ _) (min_le_right _ _), min_le_right _ _⟩
    have hgap' : γ * (es + ε) < α * (as - ε) * (1 - (cs + ε)) := by
      nlinarith [mul_nonneg hα.le (sq_nonneg ε),
        mul_le_mul_of_nonneg_left hεq (by linarith : (0 : ℝ) ≤ 2 * α + γ),
        mul_nonneg (mul_nonneg hα.le hε0.le) (by linarith : (0 : ℝ) ≤ 1 - as + cs),
        mul_nonneg hα.le hq0.le, mul_nonneg hγ hq0.le]
    obtain ⟨T₁, hT₁, h₁⟩ := hEin (es + ε) (by linarith)
    obtain ⟨T₂, hT₂, h₂⟩ := hAin (as - ε) (by linarith)
    obtain ⟨T', hT', h'⟩ := c_up α γ (cs + ε) (es + ε) (as - ε) (max T₁ T₂) C E A hα.le hγ
      (le_max_of_le_left hT₁) (by linarith) (by linarith) (by linarith) hgap' hC hEc hAc
      (hpos _ (le_max_of_le_left hT₁)) (fun t ht => h₁ t (le_trans (le_max_left _ _) ht))
      (fun t ht => h₂ t (le_trans (le_max_right _ _) ht))
    have := hCle (cs + ε) ⟨T', le_trans (le_max_of_le_left hT₁) hT', h'⟩
    linarith
  -- (II) the outside word's bound: if e* > 0, βλ ≤ δ(1 − a*)(1 − e*)
  have hII : 0 < es → β * lam ≤ δ * (1 - as) * (1 - es) := by
    intro hes'
    by_contra h
    push Not at h
    have hg : 0 < β * lam - δ * (1 - as) * (1 - es) := by linarith
    have h6 : 0 < 6 * (δ + 1) := by linarith
    obtain ⟨q, hqid, hq0⟩ : ∃ q : ℝ, 6 * (δ + 1) * q = β * lam - δ * (1 - as) * (1 - es) ∧
        0 < q := ⟨(β * lam - δ * (1 - as) * (1 - es)) / (6 * (δ + 1)),
          mul_div_cancel₀ _ h6.ne', div_pos hg h6⟩
    obtain ⟨ε, hε0, hεq, hεe, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ q ∧ ε ≤ es / 2 ∧ ε ≤ 1 :=
      ⟨min (min q (es / 2)) 1, lt_min (lt_min hq0 (by linarith)) one_pos,
        le_trans (min_le_left _ _) (min_le_left _ _),
        le_trans (min_le_left _ _) (min_le_right _ _), min_le_right _ _⟩
    have hδε : 0 ≤ δ * ε := mul_nonneg hδ hε0.le
    have hεε : ε * ε ≤ ε * 1 := mul_le_mul_of_nonneg_left hε1 hε0.le
    have hgap' : δ * (1 - (as - ε)) * (1 - (es - ε)) < β * lam := by
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - as ≤ 1) hδε,
        mul_le_mul_of_nonneg_left (by linarith : 1 - es ≤ 1) hδε,
        mul_le_mul_of_nonneg_left hεε hδ, mul_le_mul_of_nonneg_left hεq hδ,
        mul_nonneg hδ hq0.le]
    obtain ⟨T₂, hT₂, h₂⟩ := hAin (as - ε) (by linarith)
    obtain ⟨T', hT', h'⟩ := e_down β δ lam (as - ε) (es - ε) T₂ E A hδ hT₂ (by linarith)
      (by linarith) hgap' hE (fun t ht => ⟨(hw t ht).1, (hw t ht).2.2.1⟩) h₂
    have := hEge (es - ε) ⟨T', le_trans hT₂ hT', h'⟩
    linarith
  -- (III) wholeness's bound: 1 − a* ≤ max(e* − c*, 0)
  have hIII : 1 - as ≤ max (es - cs) 0 := by
    by_contra h
    push Not at h
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (1 - as - max (es - cs) 0) / 4 := ⟨_, rfl⟩
    have hε0 : 0 < ε := by rw [hεdef]; linarith
    have hmx : max ((es + ε) - (cs - ε)) 0 ≤ max (es - cs) 0 + 2 * ε :=
      max_le (by linarith [le_max_left (es - cs) 0]) (by linarith [le_max_right (es - cs) 0])
    have hgap' : as + ε < 1 - max ((es + ε) - (cs - ε)) 0 := by linarith
    obtain ⟨T₁, hT₁, h₁⟩ := hEin (es + ε) (by linarith)
    obtain ⟨T₂, hT₂, h₂⟩ := hCin (cs - ε) (by linarith)
    obtain ⟨T', hT', h'⟩ := a_up η (cs - ε) (es + ε) (as + ε) (max T₁ T₂) C E A hη
      (le_max_of_le_left hT₁) hgap' hA (fun t ht => h₁ t (le_trans (le_max_left _ _) ht))
      (fun t ht => (h₂ t (le_trans (le_max_right _ _) ht)).le)
    have := hAle (as + ε) ⟨T', le_trans (le_max_of_le_left hT₁) hT', h'⟩
    linarith
  -- so the outside word goes and wholeness returns: e* = 0 and a* = 1
  have hes00 : es = 0 := by
    by_contra h
    have hes' : 0 < es := lt_of_le_of_ne hes0 (Ne.symm h)
    exact no_limit_box α β γ δ lam cs es as hα hγ hδ hL hno hq hcs0 hes1 has1 hI
      (hII hes') hIII
  have has11 : as = 1 := by
    rw [hes00] at hIII
    have h0 : max (0 - cs) 0 = 0 := max_eq_right (by linarith)
    rw [h0] at hIII
    linarith
  -- so the path enters the R1 box, and r1_reaches_asis takes it home
  obtain ⟨m₁, m₂, K₂, s₂, c, e, m, s, K, hm₁, hm₁₂, hm₂, hforce₂, hK₂, hK₂r, hs₂, hs₂η, hs₂K,
    hc, hc1, he, hec, hm, hm1, hforce, hroom, hK0, hK, hs0, hs1, hs2, hs3⟩ :=
    sizes_exist α β γ δ η lam hα hγ hδ hη hL
  obtain ⟨T₁, hT₁, h₁⟩ := hEin m₁ (by linarith)
  obtain ⟨T₂, hT₂, h₂⟩ := hAin (1 - m₂) (by linarith)
  have hT₃ : 0 ≤ max T₁ T₂ := le_max_of_le_left hT₁
  obtain ⟨hEnn, _, hA1, hC1⟩ := hw (max T₁ T₂) hT₃
  have hEm : E (max T₁ T₂) < m₁ := h₁ _ (le_max_left _ _)
  have hAm : 1 - m₂ < A (max T₁ T₂) := h₂ _ (le_max_right _ _)
  have hCT : 0 < C (max T₁ T₂) := hpos _ hT₃
  obtain ⟨T, hT, hb⟩ := r1_reaches_asis α β γ δ η lam m₁ m₂ K₂ s₂ c e m s K
    (fun t => C (t + max T₁ T₂)) (fun t => E (t + max T₁ T₂)) (fun t => A (t + max T₁ T₂))
    hα.le hγ hδ hη hm₁ hm₁₂ hm₂ hforce₂ hK₂ hK₂r hs₂ hs₂η hs₂K hc hc1 he hec hm hm1
    hforce hroom hK0 hK hs1 hs2 hs3
    (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) (max T₁ T₂) hT₃ hC)
    (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) (max T₁ T₂) hT₃ hE)
    (shift_deriv A (fun t => exoA η (C t) (E t) (A t)) (max T₁ T₂) hT₃ hA)
    (by simpa using hEnn) (by simpa using hEm) (by simpa using hCT)
    (by simpa using hC1) (by simpa using hAm) (by simpa using hA1)
  refine ⟨s, K, T + max T₁ T₂, hs0, hK0, by linarith, fun t ht => ?_⟩
  have h := hb t ht
  have key : ∀ y, y + T + max T₁ T₂ = y + (T + max T₁ T₂) := fun y => add_assoc y T _
  simp only [key] at h
  exact h

/-! ## New: the rest of Proposition 3, and the order of states (Kamke)

The paper's region of no return and its order arguments use boxes whose faces are
pushed only weakly (rate ≥ 0, not > 0). `barrier3_weak` handles those: if, whenever a
margin sits at −d with the others at least −d, its rate is at least −L d, then margins
that start at 0 or above stay there. (Shift each margin up by ε e^((L+1)t), use
`barrier3`, and let ε go to 0.)

* Proposition 3 (b): the no-return box {C ≤ c, E ≥ e, A ≤ a₀} is never left
  (`no_return_box`), and in it C(t) ≤ C(0) e^(−(γe − αa₀)t) (`no_return_decay`).
  Every state below a (V) state lies in its box, so this covers them too. (V) states
  with C > 0 exist exactly when λ < λc (`v_needs_low_force`, `v_exists`).
* Proposition 3 (c): a path at Asis stays home for every force βλ > 0 (`no_relapse`).
* The order of states: C up, E down, A up. Two paths that start in order stay in
  order (`order_kept`), Kamke's theorem for this system. So a path that starts above
  a path that reaches Asis reaches Asis at least as fast (`above_reaches_asis`): every
  state above an R2 state comes home (Proposition 3 (a)). -/

/-- A weak barrier: margins pushed back at least at rate −L d when at −d stay ≥ 0. -/
theorem barrier3_weak (g1 g2 g3 g1' g2' g3' : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hd1 : ∀ t, 0 ≤ t → HasDerivAt g1 (g1' t) t) (hd2 : ∀ t, 0 ≤ t → HasDerivAt g2 (g2' t) t)
    (hd3 : ∀ t, 0 ≤ t → HasDerivAt g3 (g3' t) t)
    (h01 : 0 ≤ g1 0) (h02 : 0 ≤ g2 0) (h03 : 0 ≤ g3 0)
    (hpush : ∀ t, 0 ≤ t → ∀ d, 0 < d → -d ≤ g1 t → -d ≤ g2 t → -d ≤ g3 t →
      (g1 t = -d → -(L * d) ≤ g1' t) ∧ (g2 t = -d → -(L * d) ≤ g2' t) ∧
      (g3 t = -d → -(L * d) ≤ g3' t))
    (t1 : ℝ) (ht1 : 0 ≤ t1) : 0 ≤ g1 t1 ∧ 0 ≤ g2 t1 ∧ 0 ≤ g3 t1 := by
  have hlin : ∀ t, HasDerivAt (fun x => (L + 1) * x) (L + 1) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (L + 1)
  have key : ∀ ε, 0 < ε → 0 < g1 t1 + ε * exp ((L + 1) * t1) ∧
      0 < g2 t1 + ε * exp ((L + 1) * t1) ∧ 0 < g3 t1 + ε * exp ((L + 1) * t1) := by
    intro ε hε
    have hexp : ∀ t, HasDerivAt (fun x => ε * exp ((L + 1) * x))
        (ε * (exp ((L + 1) * t) * (L + 1))) t := fun t => ((hlin t).exp).const_mul ε
    have hp : ∀ t, 0 ≤ t → 0 ≤ g1 t + ε * exp ((L + 1) * t) →
        0 ≤ g2 t + ε * exp ((L + 1) * t) → 0 ≤ g3 t + ε * exp ((L + 1) * t) →
        (g1 t + ε * exp ((L + 1) * t) = 0 → 0 < g1' t + ε * (exp ((L + 1) * t) * (L + 1))) ∧
        (g2 t + ε * exp ((L + 1) * t) = 0 → 0 < g2' t + ε * (exp ((L + 1) * t) * (L + 1))) ∧
        (g3 t + ε * exp ((L + 1) * t) = 0 →
          0 < g3' t + ε * (exp ((L + 1) * t) * (L + 1))) := by
      intro t ht h1 h2 h3
      have hd : 0 < ε * exp ((L + 1) * t) := mul_pos hε (exp_pos _)
      obtain ⟨p1, p2, p3⟩ := hpush t ht _ hd (by linarith) (by linarith) (by linarith)
      have hLd : 0 ≤ L * (ε * exp ((L + 1) * t)) := mul_nonneg hL hd.le
      refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
      · have h := p1 (by linarith)
        nlinarith
      · have h := p2 (by linarith)
        nlinarith
      · have h := p3 (by linarith)
        nlinarith
    exact barrier3 (fun t => g1 t + ε * exp ((L + 1) * t))
      (fun t => g2 t + ε * exp ((L + 1) * t)) (fun t => g3 t + ε * exp ((L + 1) * t))
      (fun t => g1' t + ε * (exp ((L + 1) * t) * (L + 1)))
      (fun t => g2' t + ε * (exp ((L + 1) * t) * (L + 1)))
      (fun t => g3' t + ε * (exp ((L + 1) * t) * (L + 1)))
      (fun t ht => (hd1 t ht).add (hexp t)) (fun t ht => (hd2 t ht).add (hexp t))
      (fun t ht => (hd3 t ht).add (hexp t))
      (by simp only [mul_zero, exp_zero, mul_one]; linarith)
      (by simp only [mul_zero, exp_zero, mul_one]; linarith)
      (by simp only [mul_zero, exp_zero, mul_one]; linarith) hp t1 ht1
  have fin : ∀ x : ℝ, (∀ ε, 0 < ε → 0 < x + ε * exp ((L + 1) * t1)) → 0 ≤ x := by
    intro x hx
    by_contra h
    push Not at h
    have he : (-x * exp (-((L + 1) * t1))) * exp ((L + 1) * t1) = -x := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    have h' := hx (-x * exp (-((L + 1) * t1))) (mul_pos (by linarith) (exp_pos _))
    rw [he] at h'
    linarith
  exact ⟨fin _ (fun ε hε => (key ε hε).1), fin _ (fun ε hε => (key ε hε).2.1),
    fin _ (fun ε hε => (key ε hε).2.2)⟩

/-- Proposition 3 (b): the box of no return {C ≤ c, E ≥ e, A ≤ a₀} is never left,
when αa₀ ≤ γe, βλ ≤ δ(1 − a₀)(1 − e), 1 − e + c ≤ a₀ ≤ 1. -/
theorem no_return_box (α β γ δ η lam c e a₀ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (ha₁ : a₀ ≤ 1) (ha₀ : 1 - e + c ≤ a₀) (hV1 : α * a₀ ≤ γ * e)
    (hV2 : β * lam ≤ δ * (1 - a₀) * (1 - e))
    (hCc0 : C 0 ≤ c) (hEe0 : e ≤ E 0) (hAa0 : A 0 ≤ a₀) :
    ∀ t, 0 ≤ t → C t ≤ c ∧ e ≤ E t ∧ A t ≤ a₀ := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
  have hL : 0 ≤ α + γ + δ + η := by linarith
  have hpush : ∀ t, 0 ≤ t → ∀ d, 0 < d → -d ≤ c - C t → -d ≤ E t - e → -d ≤ a₀ - A t →
      (c - C t = -d → -((α + γ + δ + η) * d) ≤ 0 - exoC α γ (C t) (E t) (A t)) ∧
      (E t - e = -d → -((α + γ + δ + η) * d) ≤ exoE β δ lam (E t) (A t) - 0) ∧
      (a₀ - A t = -d → -((α + γ + δ + η) * d) ≤ 0 - exoA η (C t) (E t) (A t)) := by
    intro t ht d hd h1 h2 h3
    obtain ⟨hEnn, hCnn, hA1, hC1⟩ := hw t ht
    obtain ⟨hE1, hAnn⟩ := hw2 t ht
    have hαd := mul_nonneg hα hd.le
    have hγd := mul_nonneg hγ hd.le
    have hδd := mul_nonneg hδ hd.le
    have hηd := mul_nonneg hη.le hd.le
    refine ⟨fun _ => ?_, fun hz => ?_, fun hz => ?_⟩
    · -- C at c + d: the self's bracket is at most (α + γ) d
      have hA' : A t * (1 - C t) ≤ a₀ + d := by nlinarith [mul_nonneg hAnn hCnn]
      have hb : α * A t * (1 - C t) - γ * E t ≤ (α + γ) * d := by
        nlinarith [mul_le_mul_of_nonneg_left hA' hα,
          mul_le_mul_of_nonneg_left (by linarith : e - d ≤ E t) hγ]
      have hx : exoC α γ (C t) (E t) (A t) = C t * (α * A t * (1 - C t) - γ * E t) := by
        unfold exoC
        ring
      rw [hx]
      nlinarith [mul_le_mul_of_nonneg_left hb hCnn,
        mul_le_mul_of_nonneg_right hC1 (add_nonneg hαd hγd)]
    · -- E at e − d: the outside word's bracket is at least −δ d
      have hq : -d ≤ (1 - A t) * (1 - E t) - (1 - a₀) * (1 - e) := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a₀ - A t + d) (sub_nonneg.2 hE1),
          mul_nonneg (sub_nonneg.2 ha₁) (by linarith : (0 : ℝ) ≤ e - E t),
          mul_nonneg hd.le hEnn]
      have hbr : -(δ * d) ≤ -β * lam + δ * (1 - A t) * (1 - E t) := by
        nlinarith [mul_le_mul_of_nonneg_left hq hδ]
      have hx : exoE β δ lam (E t) (A t) = E t * (-β * lam + δ * (1 - A t) * (1 - E t)) := by
        unfold exoE
        ring
      rw [hx]
      nlinarith [mul_le_mul_of_nonneg_left hbr hEnn,
        mul_nonneg (sub_nonneg.2 hE1) hδd]
    · -- A at a₀ + d: wholeness's rate is at most η d
      have hmx : E t - C t ≤ max (E t - C t) 0 := le_max_left _ _
      have hk : 1 - max (E t - C t) 0 - A t ≤ d := by linarith
      unfold exoA
      nlinarith [mul_le_mul_of_nonneg_left hk hη.le]
  intro t ht
  have hb := barrier3_weak (fun t => c - C t) (fun t => E t - e) (fun t => a₀ - A t)
    (fun t => 0 - exoC α γ (C t) (E t) (A t)) (fun t => exoE β δ lam (E t) (A t) - 0)
    (fun t => 0 - exoA η (C t) (E t) (A t)) (α + γ + δ + η) hL
    (fun t ht => (hasDerivAt_const t c).sub (hC t ht))
    (fun t ht => (hE t ht).sub (hasDerivAt_const t e))
    (fun t ht => (hasDerivAt_const t a₀).sub (hA t ht))
    (by show 0 ≤ c - C 0; linarith) (by show 0 ≤ E 0 - e; linarith)
    (by show 0 ≤ a₀ - A 0; linarith) hpush t ht
  have h : 0 ≤ c - C t ∧ 0 ≤ E t - e ∧ 0 ≤ a₀ - A t := hb
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩

/-- Proposition 3 (b), the decay: in the box of no return,
C(t) ≤ C(0) e^(−(γe − αa₀)t). -/
theorem no_return_decay (α β γ δ η lam c e a₀ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (ha₁ : a₀ ≤ 1) (ha₀ : 1 - e + c ≤ a₀) (hV1 : α * a₀ ≤ γ * e)
    (hV2 : β * lam ≤ δ * (1 - a₀) * (1 - e))
    (hCc0 : C 0 ≤ c) (hEe0 : e ≤ E 0) (hAa0 : A 0 ≤ a₀) :
    ∀ t, 0 ≤ t → C t ≤ C 0 * exp (-(γ * e - α * a₀) * t) := by
  have hbox := no_return_box α β γ δ η lam c e a₀ C E A hα hγ hδ hη hβlam hC hE hA hE0 hE10
    hC0 hC10 hA00 hA10 ha₁ ha₀ hV1 hV2 hCc0 hEe0 hAa0
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
  refine decay C (fun t => exoC α γ (C t) (E t) (A t)) (γ * e - α * a₀) hC ?_
  intro t ht
  obtain ⟨_, he, ha⟩ := hbox t ht
  obtain ⟨_, hCnn, _, _⟩ := hw t ht
  obtain ⟨_, hAnn⟩ := hw2 t ht
  have hA' : A t * (1 - C t) ≤ a₀ := by nlinarith [mul_nonneg hAnn hCnn]
  have hb : α * A t * (1 - C t) - γ * E t ≤ α * a₀ - γ * e := by
    nlinarith [mul_le_mul_of_nonneg_left hA' hα, mul_le_mul_of_nonneg_left he hγ]
  have hx : exoC α γ (C t) (E t) (A t) = C t * (α * A t * (1 - C t) - γ * E t) := by
    unfold exoC
    ring
  change exoC α γ (C t) (E t) (A t) ≤ -(γ * e - α * a₀) * C t
  rw [hx]
  nlinarith [mul_le_mul_of_nonneg_left hb hCnn]

/-- Proposition 3 (b), existence, one way: a (V) state with C > 0 needs λ < λc,
that is βλ(α + γ)² < δαγ when α > γ, and 4βλ < δ when α ≤ γ. -/
theorem v_needs_low_force (α β γ δ lam C E A : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hL : 0 < β * lam) (hC : 0 < C) (hE1 : E ≤ 1)
    (hV1 : α * max A (1 - E + C) < γ * E)
    (hV2 : β * lam ≤ δ * (1 - max A (1 - E + C)) * (1 - E)) :
    (γ < α → β * lam * (α + γ) ^ 2 < δ * α * γ) ∧ (α ≤ γ → 4 * (β * lam) < δ) := by
  have hm1 : 1 - E + C ≤ max A (1 - E + C) := le_max_right _ _
  have h1E : 0 < 1 - E := by
    rcases (sub_nonneg.2 hE1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : δ * (1 - max A (1 - E + C)) * (1 - E) = 0 := by rw [← h]; ring
      linarith
  have hδ' : 0 < δ := by
    rcases hδ.lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : δ * (1 - max A (1 - E + C)) * (1 - E) = 0 := by rw [← h]; ring
      linarith
  -- βλ < δE(1 − E), since 1 − a₀ ≤ E − C < E
  have hlt : β * lam < δ * E * (1 - E) := by
    nlinarith [mul_pos (mul_pos hδ' hC) h1E,
      mul_le_mul_of_nonneg_left hm1 (mul_nonneg hδ h1E.le)]
  -- E > α/(α + γ): α(1 − E) < γE
  have hs : α < (α + γ) * E := by
    nlinarith [mul_le_mul_of_nonneg_left hm1 hα.le, mul_pos hα hC]
  refine ⟨fun hga => ?_, fun _ => ?_⟩
  · have hprod : 0 ≤ ((α + γ) * E - α) * ((α + γ) * E - γ) :=
      mul_nonneg (by linarith) (by linarith)
    have hid : (α + γ) ^ 2 * (E * (1 - E)) - α * γ
        = -(((α + γ) * E - α) * ((α + γ) * E - γ)) := by
      ring
    have h2 := mul_lt_mul_of_pos_left hlt (pow_pos (by linarith : (0 : ℝ) < α + γ) 2)
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (α + γ) ^ 2 * (E * (1 - E)) ≤ α * γ)
      hδ]
  · nlinarith [mul_nonneg hδ (sq_nonneg (2 * E - 1))]

/-- Proposition 3 (b), existence, the other way: for λ < λc there is a (V) state with
C > 0 in the cube. -/
theorem v_exists (α β γ δ lam : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hL : 0 < β * lam)
    (hlow : (γ < α → β * lam * (α + γ) ^ 2 < δ * α * γ) ∧ (α ≤ γ → 4 * (β * lam) < δ)) :
    ∃ C E A : ℝ, 0 < C ∧ C < E ∧ E ≤ 1 ∧ 0 ≤ A ∧ A ≤ 1 ∧
      α * max A (1 - E + C) < γ * E ∧ β * lam ≤ δ * (1 - max A (1 - E + C)) * (1 - E) := by
  have hs : 0 < α + γ := by linarith
  -- a level e₀ with (α + γ) e₀ ≥ α and δ e₀ (1 − e₀) > βλ
  obtain ⟨e₀, hse, hgap⟩ : ∃ e₀ : ℝ, α ≤ (α + γ) * e₀ ∧ β * lam < δ * e₀ * (1 - e₀) := by
    by_cases hga : γ < α
    · obtain ⟨x, hx, -⟩ : ∃ x : ℝ, (α + γ) * x = α ∧ 0 < x :=
        ⟨α / (α + γ), mul_div_cancel₀ _ hs.ne', div_pos hα hs⟩
      refine ⟨x, hx.ge, ?_⟩
      have h := hlow.1 hga
      have hid : δ * x * (1 - x) * (α + γ) ^ 2 = δ * α * γ := by
        have h3 : δ * x * (1 - x) * (α + γ) ^ 2
            = δ * ((α + γ) * x) * ((α + γ) - (α + γ) * x) := by ring
        rw [h3, hx]
        ring
      have h2 : 0 < (α + γ) ^ 2 := pow_pos hs 2
      by_contra h'
      push Not at h'
      nlinarith [mul_le_mul_of_nonneg_right h' h2.le]
    · push Not at hga
      exact ⟨1 / 2, by linarith, by nlinarith [hlow.2 hga]⟩
  have hδ0 : 0 < δ * e₀ * (1 - e₀) := lt_trans hL hgap
  have he₀1 : e₀ < 1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (mul_nonneg hδ (by linarith : (0 : ℝ) ≤ e₀))
      (by linarith : (0 : ℝ) ≤ e₀ - 1)]
  have he₀0 : 0 < e₀ := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (mul_nonneg hδ (by linarith : (0 : ℝ) ≤ -e₀))
      (by linarith : (0 : ℝ) ≤ 1 - e₀)]
  -- a small step τ
  have hk : 0 < 2 * δ + 1 := by linarith
  obtain ⟨q, hqid, hq0⟩ : ∃ q : ℝ, (2 * δ + 1) * q = δ * e₀ * (1 - e₀) - β * lam ∧ 0 < q :=
    ⟨(δ * e₀ * (1 - e₀) - β * lam) / (2 * δ + 1), mul_div_cancel₀ _ hk.ne',
      div_pos (by linarith) hk⟩
  obtain ⟨τ, hτ0, hτq, hτe⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ q ∧ τ ≤ (1 - e₀) / 4 :=
    ⟨min q ((1 - e₀) / 4), lt_min hq0 (by linarith), min_le_left _ _, min_le_right _ _⟩
  refine ⟨τ, e₀ + 2 * τ, 1 - (e₀ + 2 * τ) + τ, hτ0, by linarith, by linarith, by linarith,
    by linarith, ?_, ?_⟩
  · rw [max_self]
    nlinarith [mul_pos hα hτ0, mul_le_mul_of_nonneg_left (by linarith : α ≤ α + γ) hτ0.le]
  · rw [max_self]
    have h1 : 0 ≤ τ * (1 - e₀ - 2 * τ) := mul_nonneg hτ0.le (by linarith)
    have h2 : δ * (2 * τ * e₀) ≤ δ * (2 * τ) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδ
    nlinarith [mul_le_mul_of_nonneg_left hτq (by linarith : (0 : ℝ) ≤ 2 * δ),
      mul_nonneg hδ h1]

/-- Proposition 3 (c): a path at Asis stays home for every force βλ > 0. -/
theorem no_relapse (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hC0 : C 0 = 1) (hE0 : E 0 = 0) (hA0 : A 0 = 1) :
    ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
        ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t) :=
  kick_absorbed α β γ δ η lam 0 C E A hα hγ hδ hη hL hC hE hA hC0 hE0 hA0 le_rfl
    (by rw [zero_mul]; exact hα)

/-- Kamke, the self's face: with both states in the cube, C₂ = C₁ − d, E₂ ≤ E₁ + d and
A₂ ≥ A₁ − d, the gap C₂ − C₁ is pushed back at least at rate −(2α + γ) d. -/
theorem kamke_C (α γ C₁ E₁ A₁ C₂ E₂ A₂ d : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hd : 0 < d)
    (hC₂n : 0 ≤ C₂) (hC₂1 : C₂ ≤ 1) (hE₁n : 0 ≤ E₁)
    (hA₁n : 0 ≤ A₁) (hA₁1 : A₁ ≤ 1)
    (h2 : -d ≤ E₁ - E₂) (h3 : -d ≤ A₂ - A₁) (hz : C₂ - C₁ = -d) :
    -((2 * α + γ) * d) ≤ exoC α γ C₂ E₂ A₂ - exoC α γ C₁ E₁ A₁ := by
  have hid : exoC α γ C₂ E₂ A₂ - exoC α γ C₁ E₁ A₁
      = α * (C₂ * (1 - C₂)) * (A₂ - A₁) + γ * C₂ * (E₁ - E₂)
        + (C₂ - C₁) * (α * A₁ * (1 - C₁ - C₂) - γ * E₁) := by
    unfold exoC
    ring
  rw [hid, hz]
  have hq : 0 ≤ C₂ * (1 - C₂) := mul_nonneg hC₂n (by linarith)
  have hq1 : C₂ * (1 - C₂) ≤ 1 := by
    have : C₂ * C₂ ≥ 0 := mul_nonneg hC₂n hC₂n
    linarith [show C₂ * (1 - C₂) = C₂ - C₂ * C₂ by ring]
  have p1a := mul_le_mul_of_nonneg_left h3 (mul_nonneg hα hq)
  have p1b := mul_le_mul_of_nonneg_left hq1 (mul_nonneg hα hd.le)
  have p2a := mul_le_mul_of_nonneg_left h2 (mul_nonneg hγ hC₂n)
  have p2b := mul_le_mul_of_nonneg_left hC₂1 (mul_nonneg hγ hd.le)
  have hy : A₁ * (1 - C₁ - C₂) ≤ 1 := by
    have : 0 ≤ A₁ * (C₁ + C₂) := mul_nonneg hA₁n (by linarith)
    linarith [show A₁ * (1 - C₁ - C₂) = A₁ - A₁ * (C₁ + C₂) by ring]
  have hX : α * A₁ * (1 - C₁ - C₂) - γ * E₁ ≤ α := by
    have h1 := mul_le_mul_of_nonneg_left hy hα
    have h2 : 0 ≤ γ * E₁ := mul_nonneg hγ hE₁n
    linarith [show α * A₁ * (1 - C₁ - C₂) = α * (A₁ * (1 - C₁ - C₂)) by ring]
  have p3 := mul_le_mul_of_nonneg_left hX hd.le
  have e1 : α * (C₂ * (1 - C₂)) * -d = -(α * d * (C₂ * (1 - C₂))) := by ring
  have e2 : γ * C₂ * -d = -(γ * d * C₂) := by ring
  have e3 : -d * (α * A₁ * (1 - C₁ - C₂) - γ * E₁)
      = -(d * (α * A₁ * (1 - C₁ - C₂) - γ * E₁)) := by ring
  rw [e3]
  linarith

/-- Kamke, the outside word's face: with E₁ = E₂ − d and A₂ ≥ A₁ − d, the gap E₁ − E₂ is
pushed back at least at rate −2δ d. -/
theorem kamke_E (β δ lam E₁ A₁ E₂ A₂ d : ℝ) (hδ : 0 ≤ δ) (hβlam : 0 ≤ β * lam) (hd : 0 < d)
    (hE₁n : 0 ≤ E₁) (hE₁1 : E₁ ≤ 1) (hA₂n : 0 ≤ A₂) (hA₂1 : A₂ ≤ 1)
    (h3 : -d ≤ A₂ - A₁) (hz : E₁ - E₂ = -d) :
    -((2 * δ) * d) ≤ exoE β δ lam E₁ A₁ - exoE β δ lam E₂ A₂ := by
  have hid : exoE β δ lam E₁ A₁ - exoE β δ lam E₂ A₂
      = δ * (E₁ * (1 - E₁)) * (A₂ - A₁)
        + (E₁ - E₂) * (-(β * lam) + δ * ((1 - A₂) * (1 - E₁ - E₂))) := by
    unfold exoE
    ring
  rw [hid, hz]
  have hq : 0 ≤ E₁ * (1 - E₁) := mul_nonneg hE₁n (by linarith)
  have hq1 : E₁ * (1 - E₁) ≤ 1 := by
    have : E₁ * E₁ ≥ 0 := mul_nonneg hE₁n hE₁n
    linarith [show E₁ * (1 - E₁) = E₁ - E₁ * E₁ by ring]
  have p1a := mul_le_mul_of_nonneg_left h3 (mul_nonneg hδ hq)
  have p1b := mul_le_mul_of_nonneg_left hq1 (mul_nonneg hδ hd.le)
  have hy : (1 - A₂) * (1 - E₁ - E₂) ≤ 1 := by
    have h1 : 0 ≤ (1 - A₂) * (E₁ + E₂) := mul_nonneg (by linarith) (by linarith)
    linarith [show (1 - A₂) * (1 - E₁ - E₂) = 1 - A₂ - (1 - A₂) * (E₁ + E₂) by ring]
  have hY : -(β * lam) + δ * ((1 - A₂) * (1 - E₁ - E₂)) ≤ δ := by
    have := mul_le_mul_of_nonneg_left hy hδ
    linarith
  have p2 := mul_le_mul_of_nonneg_left hY hd.le
  have e1 : δ * (E₁ * (1 - E₁)) * -d = -(δ * d * (E₁ * (1 - E₁))) := by ring
  have e3 : -d * (-(β * lam) + δ * ((1 - A₂) * (1 - E₁ - E₂)))
      = -(d * (-(β * lam) + δ * ((1 - A₂) * (1 - E₁ - E₂)))) := by ring
  rw [e3]
  linarith

/-- Kamke, wholeness's face: with A₂ = A₁ − d, C₂ ≥ C₁ − d and E₂ ≤ E₁ + d, the gap
A₂ − A₁ is pushed back at least at rate −η d. -/
theorem kamke_A (η C₁ E₁ A₁ C₂ E₂ A₂ d : ℝ) (hη : 0 < η) (hd : 0 < d)
    (h1 : -d ≤ C₂ - C₁) (h2 : -d ≤ E₁ - E₂) (hz : A₂ - A₁ = -d) :
    -(η * d) ≤ exoA η C₂ E₂ A₂ - exoA η C₁ E₁ A₁ := by
  have hm : max (E₂ - C₂) 0 ≤ max (E₁ - C₁) 0 + 2 * d :=
    max_le (by linarith [le_max_left (E₁ - C₁) 0])
      (by linarith [le_max_right (E₁ - C₁) 0, hd])
  have hk : -d ≤ (1 - max (E₂ - C₂) 0 - A₂) - (1 - max (E₁ - C₁) 0 - A₁) := by linarith
  have h := mul_le_mul_of_nonneg_left hk hη.le
  unfold exoA
  linarith [show η * (1 - max (E₂ - C₂) 0 - A₂) - η * (1 - max (E₁ - C₁) 0 - A₁)
    = η * ((1 - max (E₂ - C₂) 0 - A₂) - (1 - max (E₁ - C₁) 0 - A₁)) by ring]

/-- Kamke's theorem for this system: two paths that start in the order of states
(C up, E down, A up) stay in that order. -/
theorem order_kept (α β γ δ η lam : ℝ) (C₁ E₁ A₁ C₂ E₂ A₂ : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC₁ : ∀ t, 0 ≤ t → HasDerivAt C₁ (exoC α γ (C₁ t) (E₁ t) (A₁ t)) t)
    (hE₁ : ∀ t, 0 ≤ t → HasDerivAt E₁ (exoE β δ lam (E₁ t) (A₁ t)) t)
    (hA₁ : ∀ t, 0 ≤ t → HasDerivAt A₁ (exoA η (C₁ t) (E₁ t) (A₁ t)) t)
    (hC₂ : ∀ t, 0 ≤ t → HasDerivAt C₂ (exoC α γ (C₂ t) (E₂ t) (A₂ t)) t)
    (hE₂ : ∀ t, 0 ≤ t → HasDerivAt E₂ (exoE β δ lam (E₂ t) (A₂ t)) t)
    (hA₂ : ∀ t, 0 ≤ t → HasDerivAt A₂ (exoA η (C₂ t) (E₂ t) (A₂ t)) t)
    (hE₁0 : 0 ≤ E₁ 0) (hE₁10 : E₁ 0 ≤ 1) (hC₁0 : 0 ≤ C₁ 0) (hC₁10 : C₁ 0 ≤ 1)
    (hA₁00 : 0 ≤ A₁ 0) (hA₁10 : A₁ 0 ≤ 1)
    (hE₂0 : 0 ≤ E₂ 0) (hE₂10 : E₂ 0 ≤ 1) (hC₂0 : 0 ≤ C₂ 0) (hC₂10 : C₂ 0 ≤ 1)
    (hA₂00 : 0 ≤ A₂ 0) (hA₂10 : A₂ 0 ≤ 1)
    (hoC : C₁ 0 ≤ C₂ 0) (hoE : E₂ 0 ≤ E₁ 0) (hoA : A₁ 0 ≤ A₂ 0) :
    ∀ t, 0 ≤ t → C₁ t ≤ C₂ t ∧ E₂ t ≤ E₁ t ∧ A₁ t ≤ A₂ t := by
  have hw₁ := walls α β γ δ η lam C₁ E₁ A₁ hγ hη hC₁ hE₁ hA₁ hE₁0 hC₁0 hC₁10 hA₁10
  have hv₁ := walls2 α β γ δ η lam C₁ E₁ A₁ hγ hη hβlam hC₁ hE₁ hA₁ hE₁0 hE₁10 hC₁0 hC₁10
    hA₁00 hA₁10
  have hw₂ := walls α β γ δ η lam C₂ E₂ A₂ hγ hη hC₂ hE₂ hA₂ hE₂0 hC₂0 hC₂10 hA₂10
  have hv₂ := walls2 α β γ δ η lam C₂ E₂ A₂ hγ hη hβlam hC₂ hE₂ hA₂ hE₂0 hE₂10 hC₂0 hC₂10
    hA₂00 hA₂10
  have hL : 0 ≤ 2 * α + γ + 2 * δ + η := by linarith
  have hpush : ∀ t, 0 ≤ t → ∀ d, 0 < d → -d ≤ C₂ t - C₁ t → -d ≤ E₁ t - E₂ t →
      -d ≤ A₂ t - A₁ t →
      (C₂ t - C₁ t = -d → -((2 * α + γ + 2 * δ + η) * d) ≤
        exoC α γ (C₂ t) (E₂ t) (A₂ t) - exoC α γ (C₁ t) (E₁ t) (A₁ t)) ∧
      (E₁ t - E₂ t = -d → -((2 * α + γ + 2 * δ + η) * d) ≤
        exoE β δ lam (E₁ t) (A₁ t) - exoE β δ lam (E₂ t) (A₂ t)) ∧
      (A₂ t - A₁ t = -d → -((2 * α + γ + 2 * δ + η) * d) ≤
        exoA η (C₂ t) (E₂ t) (A₂ t) - exoA η (C₁ t) (E₁ t) (A₁ t)) := by
    intro t ht d hd h1 h2 h3
    obtain ⟨hE₁n, _, hA₁1, _⟩ := hw₁ t ht
    obtain ⟨hE₁1, hA₁n⟩ := hv₁ t ht
    obtain ⟨_, hC₂n, hA₂1, hC₂1⟩ := hw₂ t ht
    obtain ⟨_, hA₂n⟩ := hv₂ t ht
    have hαd := mul_nonneg hα hd.le
    have hγd := mul_nonneg hγ hd.le
    have hδd := mul_nonneg hδ hd.le
    have hηd := mul_nonneg hη.le hd.le
    refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
    · have k := kamke_C α γ (C₁ t) (E₁ t) (A₁ t) (C₂ t) (E₂ t) (A₂ t) d hα hγ hd
        hC₂n hC₂1 hE₁n hA₁n hA₁1 h2 h3 hz
      linarith
    · have k := kamke_E β δ lam (E₁ t) (A₁ t) (E₂ t) (A₂ t) d hδ hβlam hd hE₁n hE₁1
        hA₂n hA₂1 h3 hz
      linarith
    · have k := kamke_A η (C₁ t) (E₁ t) (A₁ t) (C₂ t) (E₂ t) (A₂ t) d hη hd h1 h2 hz
      linarith
  intro t ht
  have hb := barrier3_weak (fun t => C₂ t - C₁ t) (fun t => E₁ t - E₂ t) (fun t => A₂ t - A₁ t)
    (fun t => exoC α γ (C₂ t) (E₂ t) (A₂ t) - exoC α γ (C₁ t) (E₁ t) (A₁ t))
    (fun t => exoE β δ lam (E₁ t) (A₁ t) - exoE β δ lam (E₂ t) (A₂ t))
    (fun t => exoA η (C₂ t) (E₂ t) (A₂ t) - exoA η (C₁ t) (E₁ t) (A₁ t))
    (2 * α + γ + 2 * δ + η) hL
    (fun t ht => (hC₂ t ht).sub (hC₁ t ht)) (fun t ht => (hE₁ t ht).sub (hE₂ t ht))
    (fun t ht => (hA₂ t ht).sub (hA₁ t ht))
    (by show 0 ≤ C₂ 0 - C₁ 0; linarith) (by show 0 ≤ E₁ 0 - E₂ 0; linarith)
    (by show 0 ≤ A₂ 0 - A₁ 0; linarith) hpush t ht
  have h : 0 ≤ C₂ t - C₁ t ∧ 0 ≤ E₁ t - E₂ t ∧ 0 ≤ A₂ t - A₁ t := hb
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩

/-- Proposition 3 (a), every state above: a path that starts above a path that
reaches Asis reaches it at least as fast. -/
theorem above_reaches_asis (α β γ δ η lam s K T : ℝ) (C₁ E₁ A₁ C₂ E₂ A₂ : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hC₁ : ∀ t, 0 ≤ t → HasDerivAt C₁ (exoC α γ (C₁ t) (E₁ t) (A₁ t)) t)
    (hE₁ : ∀ t, 0 ≤ t → HasDerivAt E₁ (exoE β δ lam (E₁ t) (A₁ t)) t)
    (hA₁ : ∀ t, 0 ≤ t → HasDerivAt A₁ (exoA η (C₁ t) (E₁ t) (A₁ t)) t)
    (hC₂ : ∀ t, 0 ≤ t → HasDerivAt C₂ (exoC α γ (C₂ t) (E₂ t) (A₂ t)) t)
    (hE₂ : ∀ t, 0 ≤ t → HasDerivAt E₂ (exoE β δ lam (E₂ t) (A₂ t)) t)
    (hA₂ : ∀ t, 0 ≤ t → HasDerivAt A₂ (exoA η (C₂ t) (E₂ t) (A₂ t)) t)
    (hE₁0 : 0 ≤ E₁ 0) (hE₁10 : E₁ 0 ≤ 1) (hC₁0 : 0 ≤ C₁ 0) (hC₁10 : C₁ 0 ≤ 1)
    (hA₁00 : 0 ≤ A₁ 0) (hA₁10 : A₁ 0 ≤ 1)
    (hE₂0 : 0 ≤ E₂ 0) (hE₂10 : E₂ 0 ≤ 1) (hC₂0 : 0 ≤ C₂ 0) (hC₂10 : C₂ 0 ≤ 1)
    (hA₂00 : 0 ≤ A₂ 0) (hA₂10 : A₂ 0 ≤ 1)
    (hoC : C₁ 0 ≤ C₂ 0) (hoE : E₂ 0 ≤ E₁ 0) (hoA : A₁ 0 ≤ A₂ 0)
    (hreach : ∀ t, 0 ≤ t → (1 - C₁ (t + T)) + K * E₁ (t + T) + (1 - A₁ (t + T))
        ≤ ((1 - C₁ T) + K * E₁ T + (1 - A₁ T)) * exp (-s * t)) :
    ∀ t, 0 ≤ t → (1 - C₂ (t + T)) + K * E₂ (t + T) + (1 - A₂ (t + T))
        ≤ ((1 - C₁ T) + K * E₁ T + (1 - A₁ T)) * exp (-s * t) := by
  intro t ht
  have ho := order_kept α β γ δ η lam C₁ E₁ A₁ C₂ E₂ A₂ hα hγ hδ hη hβlam hC₁ hE₁ hA₁ hC₂ hE₂
    hA₂ hE₁0 hE₁10 hC₁0 hC₁10 hA₁00 hA₁10 hE₂0 hE₂10 hC₂0 hC₂10 hA₂00 hA₂10 hoC hoE hoA
    (t + T) (by linarith)
  have h := hreach t ht
  nlinarith [mul_le_mul_of_nonneg_left ho.2.1 hK]

/-- A nonnegative scalar with positive constant damping and a vanishing input
tends to zero. The differential inequality need only hold eventually; the
input need not be integrable, monotone or exponentially bounded. -/
theorem vanishing_input (y y' b : ℝ → ℝ) (k T₀ : ℝ) (hk : 0 < k)
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (y' t) t)
    (hy0 : ∀ t, 0 ≤ t → 0 ≤ y t)
    (hb : Tendsto b atTop (𝓝 0))
    (hd : ∀ t, 0 ≤ t → T₀ ≤ t → y' t ≤ -k * y t + b t) :
    Tendsto y atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall : 0 < k * (ε / 2) := mul_pos hk (by linarith)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds hsmall))
  let T := max (max T₀ T₁) 0
  have hT : 0 ≤ T := le_max_right _ _
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT1 : T₁ ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hz : ∀ u, 0 ≤ u → HasDerivAt (fun x => y (x + T) - ε / 2)
      (y' (u + T) - 0) u := fun u hu =>
    (shift_deriv y y' T hT hy u hu).sub (hasDerivAt_const u (ε / 2))
  have hzd : ∀ u, 0 ≤ u → y' (u + T) - 0 ≤ -k * (y (u + T) - ε / 2) := by
    intro u hu
    have h₁ := hd (u + T) (by linarith) (by linarith)
    have h₂ := hT₁ (u + T) (by linarith)
    linarith
  let B := max (y T - ε / 2) 0
  have hB : 0 ≤ B := le_max_right _ _
  obtain ⟨S, hS, hlim⟩ := eventually_below B k (ε / 2) hB hk (by linarith)
  refine ⟨S + T, fun t ht => ?_⟩
  have hu : 0 ≤ t - T := by linarith
  have hbound := decay (fun x => y (x + T) - ε / 2)
    (fun x => y' (x + T) - 0) k hz hzd (t - T) hu
  rw [sub_add_cancel, zero_add] at hbound
  have hBbound := mul_le_mul_of_nonneg_right (le_max_left (y T - ε / 2) 0)
    (exp_pos (-k * (t - T))).le
  have htail := hlim (t - T) (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hy0 t (by linarith))]
  change (y T - ε / 2) * exp (-k * (t - T)) ≤ B * exp (-k * (t - T)) at hBbound
  linarith

/-- Finite-time positivity of C on any cube-valued path, with arbitrary force.
Only the C equation and the cube are needed. -/
theorem c_pos_cube (α γ : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hbox : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : 0 < C 0) : ∀ t, 0 ≤ t → 0 < C t := by
  intro t ht
  refine stays_pos_upto C (fun s => exoC α γ (C s) (E s) (A s)) (fun _ => -γ)
    t ht hC continuousOn_const ?_ hC0
  intro s hs _
  obtain ⟨hc, hc1, _, he1, ha, _⟩ := hbox s hs
  unfold exoC
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hα ha) hc) (sub_nonneg.2 hc1),
    mul_nonneg (mul_nonneg hγ hc) (sub_nonneg.2 he1)]

/-- If E tends to zero, the A filter tends to one, without a rate assumption. -/
theorem a_of_external_decay (η : ℝ) (C E A : ℝ → ℝ) (hη : 0 < η)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hbox : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hlim : Tendsto E atTop (𝓝 0)) : Tendsto A atTop (𝓝 1) := by
  have hb : Tendsto (fun t => η * E t) atTop (𝓝 (η * 0)) :=
    tendsto_const_nhds.mul hlim
  rw [mul_zero] at hb
  have hy := vanishing_input (fun t => 1 - A t) (fun t => 0 - exoA η (C t) (E t) (A t))
    (fun t => η * E t) η 0 hη
    (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hA t ht))
    (fun t ht => sub_nonneg.2 (hbox t ht).2.2.2.2.2) hb (by
      intro t ht _
      obtain ⟨hc, _, he, _, _, _⟩ := hbox t ht
      have hmax : max (E t - C t) 0 ≤ E t := max_le (by linarith) he
      unfold exoA
      linarith [mul_le_mul_of_nonneg_left hmax hη.le])
  have h : Tendsto (fun t => 1 - (1 - A t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hy
  simpa only [sub_zero, sub_sub_cancel] using h

/-- Theorem 2(b), scalar part, for a given cube-valued path. The E equation
and force do not enter this argument: E → 0 is the premise. -/
theorem resolve_external_decay_cube (α γ η : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hbox : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : 0 < C 0) (hlim : Tendsto E atTop (𝓝 0)) :
    Tendsto C atTop (𝓝 1) ∧ Tendsto E atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 1) := by
  have hpos := c_pos_cube α γ C E A hα.le hγ hC hbox hC0
  have hAlim := a_of_external_decay η C E A hη hA hbox hlim
  let w : ℝ → ℝ := fun t => (C t)⁻¹ - 1
  have hw0 : ∀ t, 0 ≤ t → 0 ≤ w t := by
    intro t ht
    change 0 ≤ (C t)⁻¹ - 1
    rw [← one_div]
    exact sub_nonneg.2 ((le_div_iff₀ (hpos t ht)).2 (by simpa using (hbox t ht).2.1))
  have hw : ∀ t, 0 ≤ t → HasDerivAt w
      (-(α * A t - γ * E t) * w t + γ * E t) t := by
    intro t ht
    have h := ((hC t ht).inv (hpos t ht).ne').sub (hasDerivAt_const t (1 : ℝ))
    change HasDerivAt w (-exoC α γ (C t) (E t) (A t) / C t ^ 2 - 0) t at h
    convert h using 1
    dsimp [w, exoC]
    field_simp [(hpos t ht).ne']
    <;> ring
  have hb : Tendsto (fun t => γ * E t) atTop (𝓝 (γ * 0)) :=
    tendsto_const_nhds.mul hlim
  have hdamp : Tendsto (fun t => α * A t - γ * E t) atTop (𝓝 (α * 1 - γ * 0)) :=
    (tendsto_const_nhds.mul hAlim).sub hb
  rw [mul_zero] at hb
  rw [mul_one, mul_zero, sub_zero] at hdamp
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (hdamp.eventually (lt_mem_nhds (show α / 2 < α by linarith)))
  have hWlim := vanishing_input w (fun t => -(α * A t - γ * E t) * w t + γ * E t)
    (fun t => γ * E t) (α / 2) T (by linarith) hw hw0 hb (by
      intro t ht hTt
      have hbound := hT t hTt
      nlinarith [mul_nonneg (sub_nonneg.2 hbound.le) (hw0 t ht)])
  refine ⟨?_, hlim, hAlim⟩
  rw [Metric.tendsto_atTop] at hWlim ⊢
  intro ε hε
  obtain ⟨S, hS⟩ := hWlim ε hε
  refine ⟨max S 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have hts : S ≤ t := le_trans (le_max_left _ _) ht
  have hsmall := hS t hts
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw0 t ht0)] at hsmall
  have hc1 := (hbox t ht0).2.1
  have heq : 1 - C t = C t * w t := by
    dsimp [w]
    field_simp [(hpos t ht0).ne']
    <;> ring
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hc1)]
  linarith [mul_le_mul_of_nonneg_right hc1 (hw0 t ht0)]

/-- Theorem 2(a,b,c), scalar part, for every path with its initial state in the
cube and continuous nonnegative product βλ on forward time. No limit of λ is
assumed. The full derivative hypotheses apply from time zero; fixed density
profiles and support are separate from this scalar statement. -/
theorem external_decay (α β γ δ η : ℝ) (lam : ℝ → ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hlc : ContinuousOn lam (Set.Ici 0)) (hβlam : ∀ t, 0 ≤ t → 0 ≤ β * lam t)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ (lam t) (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hC0 : 0 < C 0) (hC1 : C 0 ≤ 1) (hE0 : 0 ≤ E 0) (hE1 : E 0 ≤ 1)
    (hA0 : 0 ≤ A 0) (hA1 : A 0 ≤ 1) :
    (∀ t, 0 ≤ t → 0 < C t) ∧
    (Tendsto E atTop (𝓝 0) →
      Tendsto C atTop (𝓝 1) ∧ Tendsto E atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 1)) ∧
    (¬ (Tendsto C atTop (𝓝 1) ∧ Tendsto E atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 1)) →
      ¬ Tendsto E atTop (𝓝 0)) := by
  let l : ℝ → ℝ := fun t => lam (max t 0)
  have hl : Continuous l :=
    hlc.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  have hl0 : ∀ t, 0 ≤ β * l t := fun t => hβlam (max t 0) (le_max_right t 0)
  have hE' : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ (l t) (E t) (A t)) t := by
    intro t ht
    simpa only [l, max_eq_left ht] using hE t ht
  have hwall := walls_t α β γ δ η l C E A hγ hη hl hl0 hC hE' hA hE0 hE1 hC0.le
    hC1 hA0 hA1
  have hbox : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 := by
    intro t ht
    obtain ⟨he, hc, ha1, hc1, he1, ha⟩ := hwall t ht
    exact ⟨hc, hc1, he, he1, ha, ha1⟩
  have hpos := c_pos_cube α γ C E A hα.le hγ hC hbox hC0
  have hhome := resolve_external_decay_cube α γ η C E A hα hγ hη hC hA hbox hC0
  exact ⟨hpos, hhome, fun hn he => hn (hhome he)⟩

/-- A strict inward derivative at every touching face also handles starts
on the boundary. Enter all three positive margins at one small positive
time, then apply the strictly interior barrier for the remaining interval. -/
theorem barrier3_closed_strict (g1 g2 g3 g1' g2' g3' : ℝ → ℝ)
    (hd1 : ∀ t, 0 ≤ t → HasDerivAt g1 (g1' t) t)
    (hd2 : ∀ t, 0 ≤ t → HasDerivAt g2 (g2' t) t)
    (hd3 : ∀ t, 0 ≤ t → HasDerivAt g3 (g3' t) t)
    (h01 : 0 ≤ g1 0) (h02 : 0 ≤ g2 0) (h03 : 0 ≤ g3 0)
    (hpush : ∀ t, 0 ≤ t → 0 ≤ g1 t → 0 ≤ g2 t → 0 ≤ g3 t →
      (g1 t = 0 → 0 < g1' t) ∧ (g2 t = 0 → 0 < g2' t) ∧ (g3 t = 0 → 0 < g3' t))
    (t1 : ℝ) (ht1 : 0 ≤ t1) : 0 ≤ g1 t1 ∧ 0 ≤ g2 t1 ∧ 0 ≤ g3 t1 := by
  rcases ht1.lt_or_eq with htpos | htzero
  · have hnear (g : ℝ → ℝ) (d : ℝ) (hg : HasDerivAt g d 0)
        (h0 : 0 ≤ g 0) (hp : g 0 = 0 → 0 < d) :
        ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
      rcases h0.lt_or_eq with h0p | hz
      · exact nhdsWithin_le_nhds (hg.continuousAt.eventually (lt_mem_nhds h0p))
      · have hpos := hp hz.symm
        have hev : ∀ᶠ y in 𝓝[≠] (0 : ℝ), 0 < slope g 0 y :=
          (hasDerivAt_iff_tendsto_slope.1 hg).eventually (lt_mem_nhds hpos)
        have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
          nhdsWithin_mono 0 (fun y (hy : 0 < y) => ne_of_gt hy)
        filter_upwards [hsub hev, self_mem_nhdsWithin] with y hy hy0
        change 0 < y at hy0
        simp only [slope_def_field, ← hz, sub_zero] at hy
        exact (div_pos_iff_of_pos_right hy0).1 hy
    have hp := hpush 0 le_rfl h01 h02 h03
    have h₁ := hnear g1 (g1' 0) (hd1 0 le_rfl) h01 hp.1
    have h₂ := hnear g2 (g2' 0) (hd2 0 le_rfl) h02 hp.2.1
    have h₃ := hnear g3 (g3' 0) (hd3 0 le_rfl) h03 hp.2.2
    have hi : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioo 0 t1 := Ioo_mem_nhdsGT htpos
    obtain ⟨u, hgu, hu⟩ := ((h₁.and (h₂.and h₃)).and hi).exists
    have hs := barrier3 (fun t => g1 (t + u)) (fun t => g2 (t + u)) (fun t => g3 (t + u))
      (fun t => g1' (t + u)) (fun t => g2' (t + u)) (fun t => g3' (t + u))
      (shift_deriv g1 g1' u hu.1.le hd1) (shift_deriv g2 g2' u hu.1.le hd2)
      (shift_deriv g3 g3' u hu.1.le hd3)
      (by simpa only [zero_add] using hgu.1)
      (by simpa only [zero_add] using hgu.2.1)
      (by simpa only [zero_add] using hgu.2.2)
      (fun t ht h1 h2 h3 => hpush (t + u) (by linarith [hu.1]) h1 h2 h3)
      (t1 - u) (by linarith [hu.2])
    rw [sub_add_cancel] at hs
    exact ⟨hs.1.le, hs.2.1.le, hs.2.2.le⟩
  · rw [← htzero]
    exact ⟨h01, h02, h03⟩

/-- The moving scale for the critical-force example of CLAIM-006. -/
noncomputable def critical_q (t : ℝ) : ℝ := (10 + 4 * t)⁻¹

/-- On the forward half-line the scale is positive, at most 1/10, and
satisfies q' = -4q². -/
theorem critical_q_bounds (t : ℝ) (ht : 0 ≤ t) :
    0 < critical_q t ∧ critical_q t ≤ 1 / 10 ∧
    (10 + 4 * t) * critical_q t = 1 ∧
    HasDerivAt critical_q (-4 * critical_q t ^ 2) t := by
  have hd : 0 < 10 + 4 * t := by linarith
  have hq : 0 < critical_q t := inv_pos.mpr hd
  have hq1 : critical_q t ≤ 1 / 10 := by
    rw [critical_q, ← one_div]
    exact (div_le_iff₀ hd).2 (by linarith)
  have hprod : (10 + 4 * t) * critical_q t = 1 := by
    unfold critical_q
    field_simp [hd.ne']
  have hlin : HasDerivAt (fun x : ℝ => 10 + 4 * x) 4 t := by
    simpa only [zero_add, mul_one, Pi.add_def, id_eq] using
      (hasDerivAt_const t (10 : ℝ)).add ((hasDerivAt_id t).const_mul 4)
  refine ⟨hq, hq1, hprod, ?_⟩
  have h := hlin.inv hd.ne'
  change HasDerivAt critical_q (-(4 : ℝ) / (10 + 4 * t) ^ 2) t at h
  convert h using 1
  unfold critical_q
  field_simp [hd.ne'] <;> ring

/-- The stronger C differential inequality holds everywhere in the
critical-force moving region, not just on its faces. -/
theorem critical_c_rate (q C E A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hElo : 1 / 2 + q ≤ E) (hAhi : A ≤ 1 / 2 - q) :
    exoC 1 3 C E A ≤ (-1 - 4 * q) * C := by
  have hAC : A * (1 - C) ≤ A := by nlinarith [mul_nonneg hA hC]
  have hrate : A * (1 - C) - 3 * E ≤ -1 - 4 * q := by linarith
  have h := mul_le_mul_of_nonneg_right hrate hC
  unfold exoC
  nlinarith

/-- For the fixed parameter set (1,1,3,4,1) at force 1, all three moving
walls point strictly inward whenever the state in the cube touches them. -/
theorem critical_wall_push (q C E A : ℝ) (hq : 0 < q) (hq1 : q ≤ 1 / 10)
    (hC0 : 0 ≤ C) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hA0 : 0 ≤ A)
    (hChi : C ≤ q ^ 2) (hElo : 1 / 2 + q ≤ E) (hAhi : A ≤ 1 / 2 - q) :
    (C = q ^ 2 → exoC 1 3 C E A < -8 * q ^ 3) ∧
    (E = 1 / 2 + q → -4 * q ^ 2 < exoE 1 4 1 E A) ∧
    (A = 1 / 2 - q → exoA 1 C E A < 4 * q ^ 2) := by
  have hq2 : 0 < q ^ 2 := pow_pos hq 2
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hc := critical_c_rate q C E A hC0 hA0 hElo hAhi
    rw [heq] at hc ⊢
    have h₁ : 0 < 1 - 8 * q := by linarith
    nlinarith [mul_pos hq2 h₁, mul_nonneg hq.le hq2.le]
  · intro heq
    have ha : 1 / 2 + q ≤ 1 - A := by linarith
    have hp := mul_le_mul_of_nonneg_right ha (mul_nonneg (sub_nonneg.2 hE1) hE0)
    have hlow : -4 * q ^ 2 * E ≤ exoE 1 4 1 E A := by
      calc
        -4 * q ^ 2 * E = -E + 4 * ((1 / 2 + q) * ((1 - E) * E)) := by
          rw [heq]
          ring
        _ ≤ exoE 1 4 1 E A := by unfold exoE; nlinarith
    have he : 0 < 1 - E := by linarith
    nlinarith [mul_pos hq2 he]
  · intro heq
    have hqsmall : q ^ 2 ≤ q := by nlinarith [mul_nonneg hq.le (show 0 ≤ 1 - q by linarith)]
    have hEC : 0 ≤ E - C := by linarith
    unfold exoA
    rw [max_eq_left hEC]
    nlinarith

/-- The moving region is forward invariant for any cube-valued trajectory
of the stated equations starting on or inside its three moving walls. -/
theorem critical_region (C E A : ℝ → ℝ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC 1 3 (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE 1 4 1 (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA 1 (C t) (E t) (A t)) t)
    (hbox : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : C 0 ≤ 1 / 100) (hE0 : 3 / 5 ≤ E 0) (hA0 : A 0 ≤ 2 / 5) :
    ∀ t, 0 ≤ t → C t ≤ critical_q t ^ 2 ∧
      1 / 2 + critical_q t ≤ E t ∧ A t ≤ 1 / 2 - critical_q t := by
  have hq (t : ℝ) (ht : 0 ≤ t) := (critical_q_bounds t ht).2.2.2
  have hq2 (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s => critical_q s ^ 2) (-8 * critical_q t ^ 3) t := by
    convert (hq t ht).pow 2 using 1 <;> norm_num <;> ring
  have hd1 : ∀ t, 0 ≤ t → HasDerivAt (fun s => critical_q s ^ 2 - C s)
      (-8 * critical_q t ^ 3 - exoC 1 3 (C t) (E t) (A t)) t :=
    fun t ht => (hq2 t ht).sub (hC t ht)
  have hd2 : ∀ t, 0 ≤ t → HasDerivAt (fun s => E s - (1 / 2 + critical_q s))
      (exoE 1 4 1 (E t) (A t) - (-4 * critical_q t ^ 2)) t := by
    intro t ht
    exact (hE t ht).sub (by
      exact (hq t ht).const_add (1 / 2 : ℝ))
  have hd3 : ∀ t, 0 ≤ t → HasDerivAt (fun s => 1 / 2 - critical_q s - A s)
      (4 * critical_q t ^ 2 - exoA 1 (C t) (E t) (A t)) t := by
    intro t ht
    have hh : HasDerivAt (fun s => 1 / 2 - critical_q s) (4 * critical_q t ^ 2) t := by
      convert (hasDerivAt_const t (1 / 2 : ℝ)).sub (hq t ht) using 1 <;> ring
    exact hh.sub (hA t ht)
  intro t ht
  have hb := barrier3_closed_strict
    (fun s => critical_q s ^ 2 - C s) (fun s => E s - (1 / 2 + critical_q s))
    (fun s => 1 / 2 - critical_q s - A s)
    (fun s => -8 * critical_q s ^ 3 - exoC 1 3 (C s) (E s) (A s))
    (fun s => exoE 1 4 1 (E s) (A s) - (-4 * critical_q s ^ 2))
    (fun s => 4 * critical_q s ^ 2 - exoA 1 (C s) (E s) (A s))
    hd1 hd2 hd3
    (by norm_num [critical_q]; linarith) (by norm_num [critical_q]; linarith)
    (by norm_num [critical_q]; linarith)
    (by
      intro s hs h1 h2 h3
      obtain ⟨hqpos, hqhi, _, _⟩ := critical_q_bounds s hs
      obtain ⟨hc, _, he, he1, ha, _⟩ := hbox s hs
      obtain ⟨p1, p2, p3⟩ := critical_wall_push (critical_q s) (C s) (E s) (A s)
        hqpos hqhi hc he he1 ha (by linarith) (by linarith) (by linarith)
      exact ⟨fun hz => sub_pos.2 (p1 (by linarith)),
        fun hz => sub_pos.2 (p2 (by linarith)), fun hz => sub_pos.2 (p3 (by linarith))⟩)
    t ht
  exact ⟨sub_nonneg.1 hb.1, sub_nonneg.1 hb.2.1, sub_nonneg.1 hb.2.2⟩

/-- CLAIM-006: at force 1 for constants (1,1,3,4,1), every full forward
trajectory from (1/100,3/5,2/5) has positive C bounded above by
exp(-t)/(100+40t), and C tends to zero. This is an upper bound,
not an asymptotic equivalent. Path existence is in PathExists.path_exists. -/
theorem critical_boundary (C E A : ℝ → ℝ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC 1 3 (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE 1 4 1 (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA 1 (C t) (E t) (A t)) t)
    (hC0 : C 0 = 1 / 100) (hE0 : E 0 = 3 / 5) (hA0 : A 0 = 2 / 5) :
    (∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ exp (-t) / (100 + 40 * t)) ∧
    Tendsto C atTop (𝓝 0) ∧ ¬ Tendsto C atTop (𝓝 1) := by
  have hw := walls (1 : ℝ) 1 3 4 1 1 C E A (by norm_num) (by norm_num)
    hC hE hA (by rw [hE0]; norm_num) (by rw [hC0]; norm_num)
    (by rw [hC0]; norm_num) (by rw [hA0]; norm_num)
  have hw2 := walls2 (1 : ℝ) 1 3 4 1 1 C E A (by norm_num) (by norm_num)
    (by norm_num) hC hE hA (by rw [hE0]; norm_num) (by rw [hE0]; norm_num)
    (by rw [hC0]; norm_num) (by rw [hC0]; norm_num)
    (by rw [hA0]; norm_num) (by rw [hA0]; norm_num)
  have hbox : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 := by
    intro t ht
    obtain ⟨he, hc, ha1, hc1⟩ := hw t ht
    obtain ⟨he1, ha⟩ := hw2 t ht
    exact ⟨hc, hc1, he, he1, ha, ha1⟩
  have hpos := c_pos_cube 1 3 C E A (by norm_num) (by norm_num) hC hbox
    (by rw [hC0]; norm_num)
  have hreg := critical_region C E A hC hE hA hbox (le_of_eq hC0) (le_of_eq hE0.symm) (le_of_eq hA0)
  let W : ℝ → ℝ := fun t => (10 + 4 * t) * C t
  let W' : ℝ → ℝ := fun t => 4 * C t + (10 + 4 * t) * exoC 1 3 (C t) (E t) (A t)
  have hW : ∀ t, 0 ≤ t → HasDerivAt W (W' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun x : ℝ => 10 + 4 * x) 4 t := by
      simpa only [zero_add, mul_one, Pi.add_def, id_eq] using
        (hasDerivAt_const t (10 : ℝ)).add ((hasDerivAt_id t).const_mul 4)
    exact hlin.mul (hC t ht)
  have hd : ∀ t, 0 ≤ t → W' t ≤ -(1 : ℝ) * W t := by
    intro t ht
    obtain ⟨_, he, ha⟩ := hreg t ht
    obtain ⟨hc, _, _, _, ha0, _⟩ := hbox t ht
    have hrate := critical_c_rate (critical_q t) (C t) (E t) (A t) hc ha0 he ha
    have hp : 0 ≤ 10 + 4 * t := by linarith
    have hqprod := (critical_q_bounds t ht).2.2.1
    have hscaled := mul_le_mul_of_nonneg_left hrate hp
    have hrewrite : (10 + 4 * t) * ((-1 - 4 * critical_q t) * C t) =
        -(10 + 4 * t) * C t - 4 * C t := by
      calc
        _ = -(10 + 4 * t) * C t - 4 * ((10 + 4 * t) * critical_q t) * C t := by ring
        _ = _ := by rw [hqprod]; ring
    rw [hrewrite] at hscaled
    dsimp [W, W']
    linarith
  have hbound : ∀ t, 0 ≤ t → C t ≤ exp (-t) / (100 + 40 * t) := by
    intro t ht
    have h := decay W W' 1 hW hd t ht
    dsimp [W] at h
    rw [hC0] at h
    have hden : 0 < 100 + 40 * t := by linarith
    apply (le_div_iff₀ hden).2
    norm_num at h
    linarith
  have hlim : Tendsto C atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT, hsmall⟩ := eventually_below (1 / 100) 1 ε (by norm_num) (by norm_num) hε
    refine ⟨T, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := hT.trans ht
    have hs := hsmall t ht
    have hden : 0 < 100 + 40 * t := by linarith
    have hle : exp (-t) / (100 + 40 * t) ≤ (1 / 100) * exp (-t) := by
      apply (div_le_iff₀ hden).2
      nlinarith [mul_nonneg ht0 (exp_pos (-t)).le]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos t ht0).le]
    norm_num at hs
    exact lt_of_le_of_lt ((hbound t ht0).trans hle) hs
  exact ⟨fun t ht => ⟨hpos t ht, hbound t ht⟩, hlim,
    fun hh => zero_ne_one (tendsto_nhds_unique hlim hh)⟩

/-- CLAIM-004: every forward solution from the cube stays there for a continuous
half-line force. Derivatives are taken within the half-line, so at zero
only the right derivative is required. No cube membership of the path
after the initial time is assumed. -/
theorem walls_halfline (α β γ δ η : ℝ) (lam : ℝ → ℝ) (C E A : ℝ → ℝ)
    (hγ : 0 ≤ γ) (hη : 0 < η)
    (hlc : ContinuousOn lam (Set.Ici 0)) (hβlam : ∀ t, 0 ≤ t → 0 ≤ β * lam t)
    (hC : ∀ t, 0 ≤ t → HasDerivWithinAt C (exoC α γ (C t) (E t) (A t)) (Set.Ici 0) t)
    (hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (exoE β δ (lam t) (E t) (A t)) (Set.Ici 0) t)
    (hA : ∀ t, 0 ≤ t → HasDerivWithinAt A (exoA η (C t) (E t) (A t)) (Set.Ici 0) t)
    (hC0 : 0 ≤ C 0) (hC1 : C 0 ≤ 1) (hE0 : 0 ≤ E 0) (hE1 : E 0 ≤ 1)
    (hA0 : 0 ≤ A 0) (hA1 : A 0 ≤ 1) :
    ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 := by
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
  let Cd : ℝ → ℝ := fun t => exoC α γ (C t) (E t) (A t)
  let Ed : ℝ → ℝ := fun t => exoE β δ (lam t) (E t) (A t)
  let Ad : ℝ → ℝ := fun t => exoA η (C t) (E t) (A t)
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
      HasDerivAt Cext (exoC α γ (Cext t) (Eext t) (Aext t)) t := by
    rw [hc_eq t ht, he_eq t ht, ha_eq t ht]
    exact ext_deriv C Cd hC t ht
  have hE' (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt Eext (exoE β δ (l t) (Eext t) (Aext t)) t := by
    rw [hl_eq t ht, he_eq t ht, ha_eq t ht]
    exact ext_deriv E Ed hE t ht
  have hA' (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt Aext (exoA η (Cext t) (Eext t) (Aext t)) t := by
    rw [hc_eq t ht, he_eq t ht, ha_eq t ht]
    exact ext_deriv A Ad hA t ht
  have hw := walls_t α β γ δ η l Cext Eext Aext hγ hη hl hl0 hC' hE' hA'
    (by rw [he_eq 0 le_rfl]; exact hE0) (by rw [he_eq 0 le_rfl]; exact hE1)
    (by rw [hc_eq 0 le_rfl]; exact hC0) (by rw [hc_eq 0 le_rfl]; exact hC1)
    (by rw [ha_eq 0 le_rfl]; exact hA0) (by rw [ha_eq 0 le_rfl]; exact hA1)
  intro t ht
  obtain ⟨he, hc, ha1, hc1, he1, ha⟩ := hw t ht
  rw [← hc_eq t ht, ← he_eq t ht, ← ha_eq t ht]
  exact ⟨hc, hc1, he, he1, ha, ha1⟩

end Return
