import Return
import Cycles
import PathExists

/-!
# A loop's heading is never in Kamke's order

A first piece of the long build toward "no loops below λc".

`Cycles.loop_unordered` says two points of a loop are never in Kamke's order
(C up, E down, A up) unless they are the same point. This file proves the same for the
loop's *heading*, the direction it moves in: at no moment does a loop move with C not
falling, E not rising and A not falling (or the reverse), unless it is a resting point
(`heading_up_still`, `heading_down_still`). In particular a loop that is not a resting
point never stops (`heading_nonzero`), and at every moment two of its three rates have
opposite signs in the order (`heading_mixed`).

How: if the heading is in the order at time t₀, then a moment h later the loop is in the
order with its own earlier point, up to a slack εh. Kamke's order with slack
(`order_slack`: the slack grows at most like e^(Lt)) carries this forward, so at every
later time s the rates are at least −ε e^(L(s − t₀)); letting ε go to 0, the rates keep
their signs from t₀ on. Each coordinate is then monotone and periodic, so constant.

Nothing here needs the app's constants or a force below λc: it holds for every loop in
the cube.
-/

namespace Heading

open Return Real Filter Topology Set

/-- The Lipschitz-type rate used for Kamke's order. -/
noncomputable def kL (α γ δ η : ℝ) : ℝ := 2 * α + γ + 2 * δ + η

/-- **Kamke's order with slack.** Two paths that start in order up to a slack ρ stay in
order up to the slack ρ e^(Lt), with L = 2α + γ + 2δ + η. -/
theorem order_slack (α β γ δ η lam ρ : ℝ) (C₁ E₁ A₁ C₂ E₂ A₂ : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam) (hρ : 0 ≤ ρ)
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
    (hoC : C₁ 0 ≤ C₂ 0 + ρ) (hoE : E₂ 0 ≤ E₁ 0 + ρ) (hoA : A₁ 0 ≤ A₂ 0 + ρ) :
    ∀ t, 0 ≤ t → C₁ t ≤ C₂ t + ρ * exp (kL α γ δ η * t) ∧
      E₂ t ≤ E₁ t + ρ * exp (kL α γ δ η * t) ∧ A₁ t ≤ A₂ t + ρ * exp (kL α γ δ η * t) := by
  have hw₁ := walls α β γ δ η lam C₁ E₁ A₁ hγ hη hC₁ hE₁ hA₁ hE₁0 hC₁0 hC₁10 hA₁10
  have hv₁ := walls2 α β γ δ η lam C₁ E₁ A₁ hγ hη hβlam hC₁ hE₁ hA₁ hE₁0 hE₁10 hC₁0 hC₁10
    hA₁00 hA₁10
  have hw₂ := walls α β γ δ η lam C₂ E₂ A₂ hγ hη hC₂ hE₂ hA₂ hE₂0 hC₂0 hC₂10 hA₂10
  have hv₂ := walls2 α β γ δ η lam C₂ E₂ A₂ hγ hη hβlam hC₂ hE₂ hA₂ hE₂0 hE₂10 hC₂0 hC₂10
    hA₂00 hA₂10
  set L := kL α γ δ η with hLdef
  have hL : 0 ≤ L := by rw [hLdef, kL]; linarith
  -- Kamke's push, as in `Return.order_kept`.
  have hpush : ∀ t, 0 ≤ t → ∀ d, 0 < d → -d ≤ C₂ t - C₁ t → -d ≤ E₁ t - E₂ t →
      -d ≤ A₂ t - A₁ t →
      (C₂ t - C₁ t = -d → -(L * d) ≤
        exoC α γ (C₂ t) (E₂ t) (A₂ t) - exoC α γ (C₁ t) (E₁ t) (A₁ t)) ∧
      (E₁ t - E₂ t = -d → -(L * d) ≤
        exoE β δ lam (E₁ t) (A₁ t) - exoE β δ lam (E₂ t) (A₂ t)) ∧
      (A₂ t - A₁ t = -d → -(L * d) ≤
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
    rw [hLdef, kL]
    refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
    · have k := kamke_C α γ (C₁ t) (E₁ t) (A₁ t) (C₂ t) (E₂ t) (A₂ t) d hα hγ hd
        hC₂n hC₂1 hE₁n hA₁n hA₁1 h2 h3 hz
      linarith
    · have k := kamke_E β δ lam (E₁ t) (A₁ t) (E₂ t) (A₂ t) d hδ hβlam hd hE₁n hE₁1
        hA₂n hA₂1 h3 hz
      linarith
    · have k := kamke_A η (C₁ t) (E₁ t) (A₁ t) (C₂ t) (E₂ t) (A₂ t) d hη hd h1 h2 hz
      linarith
  -- The slack ρ e^(Lt) and its rate.
  have hs : ∀ t, HasDerivAt (fun x => ρ * exp (L * x)) (ρ * (exp (L * t) * L)) t := by
    intro t
    have hlin : HasDerivAt (fun x => L * x) L t := by
      simpa using (hasDerivAt_id t).const_mul L
    exact (hlin.exp).const_mul ρ
  have hspos : ∀ t, 0 ≤ ρ * exp (L * t) := fun t => mul_nonneg hρ (exp_pos _).le
  intro t ht
  have hb := barrier3_weak (fun t => C₂ t - C₁ t + ρ * exp (L * t))
    (fun t => E₁ t - E₂ t + ρ * exp (L * t)) (fun t => A₂ t - A₁ t + ρ * exp (L * t))
    (fun t => exoC α γ (C₂ t) (E₂ t) (A₂ t) - exoC α γ (C₁ t) (E₁ t) (A₁ t)
      + ρ * (exp (L * t) * L))
    (fun t => exoE β δ lam (E₁ t) (A₁ t) - exoE β δ lam (E₂ t) (A₂ t) + ρ * (exp (L * t) * L))
    (fun t => exoA η (C₂ t) (E₂ t) (A₂ t) - exoA η (C₁ t) (E₁ t) (A₁ t) + ρ * (exp (L * t) * L))
    L hL
    (fun t ht => ((hC₂ t ht).sub (hC₁ t ht)).add (hs t))
    (fun t ht => ((hE₁ t ht).sub (hE₂ t ht)).add (hs t))
    (fun t ht => ((hA₂ t ht).sub (hA₁ t ht)).add (hs t))
    (by simp only [mul_zero, exp_zero, mul_one]; linarith)
    (by simp only [mul_zero, exp_zero, mul_one]; linarith)
    (by simp only [mul_zero, exp_zero, mul_one]; linarith)
    (by
      intro t ht d hd h1 h2 h3
      have hD : 0 < d + ρ * exp (L * t) := by linarith [hspos t]
      obtain ⟨k1, k2, k3⟩ := hpush t ht (d + ρ * exp (L * t)) hD
        (by linarith) (by linarith) (by linarith)
      refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
      · have := k1 (by linarith)
        nlinarith
      · have := k2 (by linarith)
        nlinarith
      · have := k3 (by linarith)
        nlinarith)
    t ht
  obtain ⟨b1, b2, b3⟩ := hb
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A function that follows a rate from time 0 on and repeats with period P > 0 is
continuous at every time (as `Cycles`' own private lemma). -/
theorem loop_cont (f f' : ℝ → ℝ) (P : ℝ) (hP : 0 < P)
    (hp : Function.Periodic f P) (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt (-x / P)
  have hxn : 0 ≤ x + n * P := by
    have := (div_lt_iff₀ hP).1 hn
    linarith
  have hadd : Continuous (fun y : ℝ => y + n * P) := by fun_prop
  have hshift : ContinuousAt (fun y => f (y + n * P)) x :=
    ContinuousAt.comp (g := f) (f := fun y : ℝ => y + n * P) (hf (x + n * P) hxn).continuousAt
      hadd.continuousAt
  exact (continuousAt_congr (Filter.Eventually.of_forall fun y => hp.nat_mul n y)).1 hshift

/-- A rate seen from the right: for small h > 0, f(s + h) − f(s) ≥ (f' − ε)h. -/
private theorem slope_lower {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ → (f' - ε) * h ≤ f (s + h) - f s := by
  have ht := hf.tendsto_slope_zero_right
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (f (s + h) - f s)) f' < ε :=
    ht (Metric.ball_mem_nhds f' hε)
  obtain ⟨h₀, hh₀, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  refine ⟨h₀, hh₀, fun h hh hh₀' => ?_⟩
  have hd := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; exact hh₀') hh
  rw [Real.dist_eq, smul_eq_mul] at hd
  have hd' := (abs_lt.1 hd).1
  have key : h⁻¹ * (f (s + h) - f s) * h = f (s + h) - f s := by field_simp
  nlinarith [mul_lt_mul_of_pos_right hd' hh]

/-- A rate seen from the right: for small h > 0, f(s + h) − f(s) ≤ (f' + ε)h. -/
private theorem slope_upper {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ → f (s + h) - f s ≤ (f' + ε) * h := by
  obtain ⟨h₀, hh₀, hb⟩ := slope_lower hf.neg hε
  refine ⟨h₀, hh₀, fun h hh hh₀' => ?_⟩
  have := hb h hh hh₀'
  simp only [Pi.neg_apply] at this
  linarith

/-- If f(s + h) − f(s) ≥ −c·h for all small h > 0, then f'(s) ≥ −c. -/
private theorem rate_ge_of_slope {f : ℝ → ℝ} {f' s c h₀ : ℝ} (hf : HasDerivAt f f' s) (hh₀ : 0 < h₀)
    (hb : ∀ h, 0 < h → h < h₀ → -(c * h) ≤ f (s + h) - f s) : -c ≤ f' := by
  by_contra hlt
  push Not at hlt
  obtain ⟨h₁, hh₁, hu⟩ := slope_upper hf (ε := (-c - f') / 2) (by linarith)
  have hm : 0 < min h₀ h₁ / 2 := by positivity
  have h1 := hb (min h₀ h₁ / 2) hm (by linarith [min_le_left h₀ h₁])
  have h2 := hu (min h₀ h₁ / 2) hm (by linarith [min_le_right h₀ h₁])
  nlinarith

/-- A number at least −εK for every ε > 0 is at least 0. -/
private theorem nonneg_of_all {x K : ℝ} (hK : 0 ≤ K) (h : ∀ ε, 0 < ε → -(ε * K) ≤ x) : 0 ≤ x := by
  by_contra hx
  push Not at hx
  have := h (-x / (2 * (K + 1))) (by
    apply div_pos (by linarith); linarith)
  have hK1 : 0 < K + 1 := by linarith
  have key : -x / (2 * (K + 1)) * K ≤ -x / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- Monotone from t₀ on and periodic means constant. -/
private theorem const_of_mono_periodic (f : ℝ → ℝ) (P t₀ : ℝ) (hP : 0 < P)
    (hp : Function.Periodic f P)
    (hm : MonotoneOn f (Ici t₀)) : ∀ t, f t = f t₀ := by
  have hge : ∀ t, t₀ ≤ t → f t = f t₀ := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - t₀) / P)
    have hn' : t ≤ t₀ + n * P := by
      have := (div_lt_iff₀ hP).1 hn
      linarith
    have h1 := hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    have h2 := hm (mem_Ici.2 ht) (mem_Ici.2 (by nlinarith [n.cast_nonneg (α := ℝ)])) hn'
    have h3 : f (t₀ + n * P) = f t₀ := (hp.nat_mul n) t₀
    linarith
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt ((t₀ - t) / P)
  have hn' : t₀ ≤ t + n * P := by
    have := (div_lt_iff₀ hP).1 hn
    linarith
  have h := hge (t + n * P) hn'
  rw [(hp.nat_mul n) t] at h
  exact h

/-- Constant from t₀ on: a function with a nonnegative rate from t₀ on, periodic, is
constant. -/
private theorem const_of_rate_nonneg (f f' : ℝ → ℝ) (P t₀ : ℝ) (hP : 0 < P) (ht₀ : 0 ≤ t₀)
    (hp : Function.Periodic f P) (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (h0 : ∀ s, t₀ ≤ s → 0 ≤ f' s) : ∀ t, f t = f t₀ := by
  apply const_of_mono_periodic f P t₀ hP hp
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀)
  · exact fun x hx => (hf x (le_trans ht₀ hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (hf x (le_trans ht₀ (le_of_lt hx))).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact h0 x (le_of_lt hx)

/-- **A loop whose heading is in Kamke's order at some moment is a resting point.** If at
time t₀ the loop's self is not falling, its outside word is not rising and its wholeness is
not falling, then C, E and A are constant. -/
theorem heading_up_still (α β γ δ η lam P t₀ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) (ht₀ : 0 ≤ t₀)
    (hvC : 0 ≤ exoC α γ (C t₀) (E t₀) (A t₀)) (hvE : exoE β δ lam (E t₀) (A t₀) ≤ 0)
    (hvA : 0 ≤ exoA η (C t₀) (E t₀) (A t₀)) :
    ∀ t, C t = C t₀ ∧ E t = E t₀ ∧ A t = A t₀ := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
  set L := kL α γ δ η with hLdef
  -- From t₀ on, each rate is at least −ε e^(L(s − t₀)), for every ε > 0.
  have key : ∀ s, t₀ ≤ s → ∀ ε, 0 < ε →
      -(ε * exp (L * (s - t₀))) ≤ exoC α γ (C s) (E s) (A s) ∧
      -(ε * exp (L * (s - t₀))) ≤ -exoE β δ lam (E s) (A s) ∧
      -(ε * exp (L * (s - t₀))) ≤ exoA η (C s) (E s) (A s) := by
    intro s hs ε hε
    have hs0 : 0 ≤ s := le_trans ht₀ hs
    obtain ⟨h₁, hh₁, b1⟩ := slope_lower (hC t₀ ht₀) hε
    obtain ⟨h₂, hh₂, b2⟩ := slope_upper (hE t₀ ht₀) hε
    obtain ⟨h₃, hh₃, b3⟩ := slope_lower (hA t₀ ht₀) hε
    have hh₀ : 0 < min h₁ (min h₂ h₃) := lt_min hh₁ (lt_min hh₂ hh₃)
    have shifted : ∀ h, 0 < h → h < min h₁ (min h₂ h₃) →
        C s ≤ C (s + h) + ε * h * exp (L * (s - t₀)) ∧
        E (s + h) ≤ E s + ε * h * exp (L * (s - t₀)) ∧
        A s ≤ A (s + h) + ε * h * exp (L * (s - t₀)) := by
      intro h hh hhm
      have hm1 : h < h₁ := lt_of_lt_of_le hhm (min_le_left _ _)
      have hm2 : h < h₂ := lt_of_lt_of_le hhm (le_trans (min_le_right _ _) (min_le_left _ _))
      have hm3 : h < h₃ := lt_of_lt_of_le hhm (le_trans (min_le_right _ _) (min_le_right _ _))
      have c1 := b1 h hh hm1
      have c2 := b2 h hh hm2
      have c3 := b3 h hh hm3
      have hth : 0 ≤ t₀ + h := by linarith
      obtain ⟨wE, wC, wA1, wC1⟩ := hw t₀ ht₀
      obtain ⟨wE1, wA⟩ := hw2 t₀ ht₀
      obtain ⟨wE', wC', wA1', wC1'⟩ := hw (t₀ + h) hth
      obtain ⟨wE1', wA'⟩ := hw2 (t₀ + h) hth
      have hk := order_slack α β γ δ η lam (ε * h)
        (fun t => C (t + t₀)) (fun t => E (t + t₀)) (fun t => A (t + t₀))
        (fun t => C (t + (t₀ + h))) (fun t => E (t + (t₀ + h))) (fun t => A (t + (t₀ + h)))
        hα hγ hδ hη hβlam (by positivity)
        (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) t₀ ht₀ hC)
        (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) t₀ ht₀ hE)
        (shift_deriv A (fun t => exoA η (C t) (E t) (A t)) t₀ ht₀ hA)
        (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) (t₀ + h) hth hC)
        (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) (t₀ + h) hth hE)
        (shift_deriv A (fun t => exoA η (C t) (E t) (A t)) (t₀ + h) hth hA)
        (by simpa using wE) (by simpa using wE1) (by simpa using wC) (by simpa using wC1)
        (by simpa using wA) (by simpa using wA1)
        (by simpa using wE') (by simpa using wE1') (by simpa using wC') (by simpa using wC1')
        (by simpa using wA') (by simpa using wA1')
        (by simp only [zero_add]; nlinarith) (by simp only [zero_add]; nlinarith)
        (by simp only [zero_add]; nlinarith)
        (s - t₀) (by linarith)
      have e1 : s - t₀ + t₀ = s := by ring
      have e2 : s - t₀ + (t₀ + h) = s + h := by ring
      simp only [e1, e2] at hk
      obtain ⟨k1, k2, k3⟩ := hk
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    have hK := exp_pos (L * (s - t₀))
    refine ⟨?_, ?_, ?_⟩
    · apply rate_ge_of_slope (hC s hs0) hh₀
      intro h hh hhm
      have := (shifted h hh hhm).1
      nlinarith
    · apply rate_ge_of_slope (hE s hs0).neg hh₀
      intro h hh hhm
      have := (shifted h hh hhm).2.1
      simp only [Pi.neg_apply]
      nlinarith
    · apply rate_ge_of_slope (hA s hs0) hh₀
      intro h hh hhm
      have := (shifted h hh hhm).2.2
      nlinarith
  have hK : ∀ s, 0 ≤ exp (L * (s - t₀)) := fun s => (exp_pos _).le
  have cC := const_of_rate_nonneg C (fun t => exoC α γ (C t) (E t) (A t)) P t₀ hP ht₀ hpC hC
    (fun s hs => nonneg_of_all (hK s) (fun ε hε => (key s hs ε hε).1))
  have cE := const_of_rate_nonneg (fun t => -E t) (fun t => -exoE β δ lam (E t) (A t)) P t₀ hP
    ht₀ (fun t => by simp only [hpE t]) (fun t ht => (hE t ht).neg)
    (fun s hs => nonneg_of_all (hK s) (fun ε hε => (key s hs ε hε).2.1))
  have cA := const_of_rate_nonneg A (fun t => exoA η (C t) (E t) (A t)) P t₀ hP ht₀ hpA hA
    (fun s hs => nonneg_of_all (hK s) (fun ε hε => (key s hs ε hε).2.2))
  intro t
  exact ⟨cC t, by have := cE t; simp only [neg_inj] at this; exact this, cA t⟩

/-- **The same with the order reversed.** If at time t₀ the loop's self is not rising, its
outside word is not falling and its wholeness is not rising, then C, E and A are
constant. -/
theorem heading_down_still (α β γ δ η lam P t₀ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) (ht₀ : 0 ≤ t₀)
    (hvC : exoC α γ (C t₀) (E t₀) (A t₀) ≤ 0) (hvE : 0 ≤ exoE β δ lam (E t₀) (A t₀))
    (hvA : exoA η (C t₀) (E t₀) (A t₀) ≤ 0) :
    ∀ t, C t = C t₀ ∧ E t = E t₀ ∧ A t = A t₀ := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
  set L := kL α γ δ η with hLdef
  -- From t₀ on, each rate is at least −ε e^(L(s − t₀)), for every ε > 0.
  have key : ∀ s, t₀ ≤ s → ∀ ε, 0 < ε →
      -(ε * exp (L * (s - t₀))) ≤ -exoC α γ (C s) (E s) (A s) ∧
      -(ε * exp (L * (s - t₀))) ≤ exoE β δ lam (E s) (A s) ∧
      -(ε * exp (L * (s - t₀))) ≤ -exoA η (C s) (E s) (A s) := by
    intro s hs ε hε
    have hs0 : 0 ≤ s := le_trans ht₀ hs
    obtain ⟨h₁, hh₁, b1⟩ := slope_upper (hC t₀ ht₀) hε
    obtain ⟨h₂, hh₂, b2⟩ := slope_lower (hE t₀ ht₀) hε
    obtain ⟨h₃, hh₃, b3⟩ := slope_upper (hA t₀ ht₀) hε
    have hh₀ : 0 < min h₁ (min h₂ h₃) := lt_min hh₁ (lt_min hh₂ hh₃)
    have shifted : ∀ h, 0 < h → h < min h₁ (min h₂ h₃) →
        C (s + h) ≤ C s + ε * h * exp (L * (s - t₀)) ∧
        E s ≤ E (s + h) + ε * h * exp (L * (s - t₀)) ∧
        A (s + h) ≤ A s + ε * h * exp (L * (s - t₀)) := by
      intro h hh hhm
      have hm1 : h < h₁ := lt_of_lt_of_le hhm (min_le_left _ _)
      have hm2 : h < h₂ := lt_of_lt_of_le hhm (le_trans (min_le_right _ _) (min_le_left _ _))
      have hm3 : h < h₃ := lt_of_lt_of_le hhm (le_trans (min_le_right _ _) (min_le_right _ _))
      have c1 := b1 h hh hm1
      have c2 := b2 h hh hm2
      have c3 := b3 h hh hm3
      have hth : 0 ≤ t₀ + h := by linarith
      obtain ⟨wE, wC, wA1, wC1⟩ := hw t₀ ht₀
      obtain ⟨wE1, wA⟩ := hw2 t₀ ht₀
      obtain ⟨wE', wC', wA1', wC1'⟩ := hw (t₀ + h) hth
      obtain ⟨wE1', wA'⟩ := hw2 (t₀ + h) hth
      have hk := order_slack α β γ δ η lam (ε * h)
        (fun t => C (t + (t₀ + h))) (fun t => E (t + (t₀ + h))) (fun t => A (t + (t₀ + h)))
        (fun t => C (t + t₀)) (fun t => E (t + t₀)) (fun t => A (t + t₀))
        hα hγ hδ hη hβlam (by positivity)
        (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) (t₀ + h) hth hC)
        (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) (t₀ + h) hth hE)
        (shift_deriv A (fun t => exoA η (C t) (E t) (A t)) (t₀ + h) hth hA)
        (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) t₀ ht₀ hC)
        (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) t₀ ht₀ hE)
        (shift_deriv A (fun t => exoA η (C t) (E t) (A t)) t₀ ht₀ hA)
        (by simpa using wE') (by simpa using wE1') (by simpa using wC') (by simpa using wC1')
        (by simpa using wA') (by simpa using wA1')
        (by simpa using wE) (by simpa using wE1) (by simpa using wC) (by simpa using wC1)
        (by simpa using wA) (by simpa using wA1)
        (by simp only [zero_add]; nlinarith) (by simp only [zero_add]; nlinarith)
        (by simp only [zero_add]; nlinarith)
        (s - t₀) (by linarith)
      have e1 : s - t₀ + t₀ = s := by ring
      have e2 : s - t₀ + (t₀ + h) = s + h := by ring
      simp only [e1, e2] at hk
      obtain ⟨k1, k2, k3⟩ := hk
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    have hK := exp_pos (L * (s - t₀))
    refine ⟨?_, ?_, ?_⟩
    · apply rate_ge_of_slope (hC s hs0).neg hh₀
      intro h hh hhm
      have := (shifted h hh hhm).1
      simp only [Pi.neg_apply]
      nlinarith
    · apply rate_ge_of_slope (hE s hs0) hh₀
      intro h hh hhm
      have := (shifted h hh hhm).2.1
      nlinarith
    · apply rate_ge_of_slope (hA s hs0).neg hh₀
      intro h hh hhm
      have := (shifted h hh hhm).2.2
      simp only [Pi.neg_apply]
      nlinarith
  have hK : ∀ s, 0 ≤ exp (L * (s - t₀)) := fun s => (exp_pos _).le
  have cC := const_of_rate_nonneg (fun t => -C t) (fun t => -exoC α γ (C t) (E t) (A t)) P t₀ hP
    ht₀ (fun t => by simp only [hpC t]) (fun t ht => (hC t ht).neg)
    (fun s hs => nonneg_of_all (hK s) (fun ε hε => (key s hs ε hε).1))
  have cE := const_of_rate_nonneg E (fun t => exoE β δ lam (E t) (A t)) P t₀ hP ht₀ hpE hE
    (fun s hs => nonneg_of_all (hK s) (fun ε hε => (key s hs ε hε).2.1))
  have cA := const_of_rate_nonneg (fun t => -A t) (fun t => -exoA η (C t) (E t) (A t)) P t₀ hP
    ht₀ (fun t => by simp only [hpA t]) (fun t ht => (hA t ht).neg)
    (fun s hs => nonneg_of_all (hK s) (fun ε hε => (key s hs ε hε).2.2))
  intro t
  exact ⟨by have := cC t; simp only [neg_inj] at this; exact this, cE t,
    by have := cA t; simp only [neg_inj] at this; exact this⟩

/-- **A loop's heading is mixed.** At every moment, unless the loop is a resting point, its
heading is in neither order: some rate goes up the order and another goes down it. In
particular a loop that is not a resting point never stops. -/
theorem heading_mixed (α β γ δ η lam P t₀ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) (ht₀ : 0 ≤ t₀)
    (hmove : ∃ t, C t ≠ C t₀ ∨ E t ≠ E t₀ ∨ A t ≠ A t₀) :
    ¬ (0 ≤ exoC α γ (C t₀) (E t₀) (A t₀) ∧ exoE β δ lam (E t₀) (A t₀) ≤ 0 ∧
        0 ≤ exoA η (C t₀) (E t₀) (A t₀)) ∧
      ¬ (exoC α γ (C t₀) (E t₀) (A t₀) ≤ 0 ∧ 0 ≤ exoE β δ lam (E t₀) (A t₀) ∧
        exoA η (C t₀) (E t₀) (A t₀) ≤ 0) := by
  obtain ⟨t, ht⟩ := hmove
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · have := heading_up_still α β γ δ η lam P t₀ C E A hα hγ hδ hη hβlam hC hE hA hE0 hE10 hC0
      hC10 hA00 hA10 hP hpC hpE hpA ht₀ h1 h2 h3 t
    rcases ht with h | h | h
    · exact h this.1
    · exact h this.2.1
    · exact h this.2.2
  · have := heading_down_still α β γ δ η lam P t₀ C E A hα hγ hδ hη hβlam hC hE hA hE0 hE10 hC0
      hC10 hA00 hA10 hP hpC hpE hpA ht₀ h1 h2 h3 t
    rcases ht with h | h | h
    · exact h this.1
    · exact h this.2.1
    · exact h this.2.2

/-! ## How far a heading is from the order

`mix v` measures how far a heading v = (C', E', A') is from Kamke's order: it is the largest
m such that one rate goes up the order by at least m and another goes down it by at least m.
It is above 0 exactly when the heading is mixed. If it is at least m, then for every k in
the order cone (k_C ≥ 0, k_E ≤ 0, k_A ≥ 0) the parallelogram spanned by v and k has a face
of size at least m·|k| (`wedge_ge`): v and k are never close to parallel. -/

/-- How mixed a heading (C', E', A') is: the largest m with one rate at least m up the order
(C up, E down, A up) and another at least m down it. -/
noncomputable def mix (vC vE vA : ℝ) : ℝ :=
  max (min vC vE) (max (min (-vE) (-vC)) (max (min vC (-vA))
    (max (min vA (-vC)) (max (min (-vE) (-vA)) (min vA vE)))))

/-- The parallelogram bound in the order's own coordinates: if yᵢ ≥ m, yⱼ ≤ −m and
k ≥ 0, a face of y ∧ k is at least m times each part of k. -/
private theorem wedge_generic (m yi yj yl ki kj kl : ℝ) (hm : 0 ≤ m) (hi : m ≤ yi) (hj : yj ≤ -m)
    (hki : 0 ≤ ki) (hkj : 0 ≤ kj) (hkl : 0 ≤ kl) :
    m * max ki (max kj kl) ≤
      max |yi * kj - yj * ki| (max |yi * kl - yl * ki| |yj * kl - yl * kj|) := by
  have h1 : m * ki + m * kj ≤ yi * kj - yj * ki := by nlinarith
  have hij : m * max ki kj ≤ |yi * kj - yj * ki| := by
    have := le_abs_self (yi * kj - yj * ki)
    rcases le_total ki kj with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hl : m * kl ≤ max |yi * kl - yl * ki| |yj * kl - yl * kj| := by
    rcases le_total 0 yl with h | h
    · have : m * kl ≤ |yj * kl - yl * kj| := by
        have := neg_abs_le (yj * kl - yl * kj)
        nlinarith
      exact le_trans this (le_max_right _ _)
    · have : m * kl ≤ |yi * kl - yl * ki| := by
        have := le_abs_self (yi * kl - yl * ki)
        nlinarith
      exact le_trans this (le_max_left _ _)
  rcases le_total (max ki kj) kl with h | h
  · rw [show max ki (max kj kl) = kl by
      rw [← max_assoc]; exact max_eq_right h]
    exact le_trans hl (le_max_right _ _)
  · rw [show max ki (max kj kl) = max ki kj by
      rw [← max_assoc]; exact max_eq_left h]
    exact le_trans hij (le_max_left _ _)

/-- **A mixed heading is never close to the order cone.** If `mix v ≥ m ≥ 0` and k is in
the order cone, the largest face of the parallelogram v ∧ k is at least m times the largest
part of k. -/
theorem wedge_ge (m vC vE vA kC kE kA : ℝ) (hm : 0 ≤ m) (hmix : m ≤ mix vC vE vA)
    (hkC : 0 ≤ kC) (hkE : kE ≤ 0) (hkA : 0 ≤ kA) :
    m * max |kC| (max |kE| |kA|) ≤
      max |vC * kE - vE * kC| (max |vC * kA - vA * kC| |vE * kA - vA * kE|) := by
  unfold mix at hmix
  rcases le_max_iff.1 hmix with hc | hmix
  · -- y1 ≥ m and y2 ≤ -m
    have g := wedge_generic m vC (-vE) vA kC (-kE) kA hm
      (by linarith [(le_min_iff.1 hc).1]) (by linarith [(le_min_iff.1 hc).2])
      (by linarith) (by linarith) (by linarith)
    have e1 : |vC * (-kE) - (-vE) * kC| = |vC * kE - vE * kC| :=
      abs_eq_abs.2 (Or.inr (by ring))
    have e3 : |(-vE) * kA - vA * (-kE)| = |vE * kA - vA * kE| :=
      abs_eq_abs.2 (Or.inr (by ring))
    rw [e1, e3] at g
    have hk : max |kC| (max |kE| |kA|) ≤ max kC (max (-kE) kA) := by
      rw [abs_of_nonneg hkC, abs_of_nonpos hkE, abs_of_nonneg hkA]
    calc m * max |kC| (max |kE| |kA|) ≤ m * max kC (max (-kE) kA) :=
          mul_le_mul_of_nonneg_left hk hm
      _ ≤ _ := g
      _ ≤ _ := by
        refine max_le ?_ (max_le ?_ ?_) <;> simp only [le_max_iff, le_refl, true_or, or_true]
  rcases le_max_iff.1 hmix with hc | hmix
  · -- y2 ≥ m and y1 ≤ -m
    have g := wedge_generic m (-vE) vC vA (-kE) kC kA hm
      (by linarith [(le_min_iff.1 hc).1]) (by linarith [(le_min_iff.1 hc).2])
      (by linarith) (by linarith) (by linarith)
    have e1 : |(-vE) * kC - vC * (-kE)| = |vC * kE - vE * kC| :=
      abs_eq_abs.2 (Or.inl (by ring))
    have e2 : |(-vE) * kA - vA * (-kE)| = |vE * kA - vA * kE| :=
      abs_eq_abs.2 (Or.inr (by ring))
    rw [e1, e2] at g
    have hk : max |kC| (max |kE| |kA|) ≤ max (-kE) (max kC kA) := by
      rw [abs_of_nonneg hkC, abs_of_nonpos hkE, abs_of_nonneg hkA]
      refine max_le ?_ (max_le ?_ ?_) <;> simp only [le_max_iff, le_refl, true_or, or_true]
    calc m * max |kC| (max |kE| |kA|) ≤ m * max (-kE) (max kC kA) :=
          mul_le_mul_of_nonneg_left hk hm
      _ ≤ _ := g
      _ ≤ _ := by
        refine max_le ?_ (max_le ?_ ?_) <;> simp only [le_max_iff, le_refl, true_or, or_true]
  rcases le_max_iff.1 hmix with hc | hmix
  · -- y1 ≥ m and y3 ≤ -m
    have g := wedge_generic m vC vA (-vE) kC kA (-kE) hm
      (by linarith [(le_min_iff.1 hc).1]) (by linarith [(le_min_iff.1 hc).2])
      (by linarith) (by linarith) (by linarith)
    have e2 : |vC * (-kE) - (-vE) * kC| = |vC * kE - vE * kC| :=
      abs_eq_abs.2 (Or.inr (by ring))
    have e3 : |vA * (-kE) - (-vE) * kA| = |vE * kA - vA * kE| :=
      abs_eq_abs.2 (Or.inl (by ring))
    rw [e2, e3] at g
    have hk : max |kC| (max |kE| |kA|) ≤ max kC (max kA (-kE)) := by
      rw [abs_of_nonneg hkC, abs_of_nonpos hkE, abs_of_nonneg hkA]
      refine max_le ?_ (max_le ?_ ?_) <;> simp only [le_max_iff, le_refl, true_or, or_true]
    calc m * max |kC| (max |kE| |kA|) ≤ m * max kC (max kA (-kE)) :=
          mul_le_mul_of_nonneg_left hk hm
      _ ≤ _ := g
      _ ≤ _ := by
        refine max_le ?_ (max_le ?_ ?_) <;> simp only [le_max_iff, le_refl, true_or, or_true]
  rcases le_max_iff.1 hmix with hc | hmix
  · -- y3 ≥ m and y1 ≤ -m
    have g := wedge_generic m vA vC (-vE) kA kC (-kE) hm
      (by linarith [(le_min_iff.1 hc).1]) (by linarith [(le_min_iff.1 hc).2])
      (by linarith) (by linarith) (by linarith)
    have e1 : |vA * kC - vC * kA| = |vC * kA - vA * kC| :=
      abs_eq_abs.2 (Or.inr (by ring))
    have e2 : |vA * (-kE) - (-vE) * kA| = |vE * kA - vA * kE| :=
      abs_eq_abs.2 (Or.inl (by ring))
    have e3 : |vC * (-kE) - (-vE) * kC| = |vC * kE - vE * kC| :=
      abs_eq_abs.2 (Or.inr (by ring))
    rw [e1, e2, e3] at g
    have hk : max |kC| (max |kE| |kA|) ≤ max kA (max kC (-kE)) := by
      rw [abs_of_nonneg hkC, abs_of_nonpos hkE, abs_of_nonneg hkA]
      refine max_le ?_ (max_le ?_ ?_) <;> simp only [le_max_iff, le_refl, true_or, or_true]
    calc m * max |kC| (max |kE| |kA|) ≤ m * max kA (max kC (-kE)) :=
          mul_le_mul_of_nonneg_left hk hm
      _ ≤ _ := g
      _ ≤ _ := by
        refine max_le ?_ (max_le ?_ ?_) <;> simp only [le_max_iff, le_refl, true_or, or_true]
  rcases le_max_iff.1 hmix with hc | hmix
  · -- y2 ≥ m and y3 ≤ -m
    have g := wedge_generic m (-vE) vA vC (-kE) kA kC hm
      (by linarith [(le_min_iff.1 hc).1]) (by linarith [(le_min_iff.1 hc).2])
      (by linarith) (by linarith) (by linarith)
    have e1 : |(-vE) * kA - vA * (-kE)| = |vE * kA - vA * kE| :=
      abs_eq_abs.2 (Or.inr (by ring))
    have e2 : |(-vE) * kC - vC * (-kE)| = |vC * kE - vE * kC| :=
      abs_eq_abs.2 (Or.inl (by ring))
    have e3 : |vA * kC - vC * kA| = |vC * kA - vA * kC| :=
      abs_eq_abs.2 (Or.inr (by ring))
    rw [e1, e2, e3] at g
    have hk : max |kC| (max |kE| |kA|) ≤ max (-kE) (max kA kC) := by
      rw [abs_of_nonneg hkC, abs_of_nonpos hkE, abs_of_nonneg hkA]
      refine max_le ?_ (max_le ?_ ?_) <;> simp only [le_max_iff, le_refl, true_or, or_true]
    calc m * max |kC| (max |kE| |kA|) ≤ m * max (-kE) (max kA kC) :=
          mul_le_mul_of_nonneg_left hk hm
      _ ≤ _ := g
      _ ≤ _ := by
        refine max_le ?_ (max_le ?_ ?_) <;> simp only [le_max_iff, le_refl, true_or, or_true]
  have hc := hmix
  · -- y3 ≥ m and y2 ≤ -m
    have g := wedge_generic m vA (-vE) vC kA (-kE) kC hm
      (by linarith [(le_min_iff.1 hc).1]) (by linarith [(le_min_iff.1 hc).2])
      (by linarith) (by linarith) (by linarith)
    have e1 : |vA * (-kE) - (-vE) * kA| = |vE * kA - vA * kE| :=
      abs_eq_abs.2 (Or.inl (by ring))
    have e2 : |vA * kC - vC * kA| = |vC * kA - vA * kC| :=
      abs_eq_abs.2 (Or.inr (by ring))
    have e3 : |(-vE) * kC - vC * (-kE)| = |vC * kE - vE * kC| :=
      abs_eq_abs.2 (Or.inl (by ring))
    rw [e1, e2, e3] at g
    have hk : max |kC| (max |kE| |kA|) ≤ max kA (max (-kE) kC) := by
      rw [abs_of_nonneg hkC, abs_of_nonpos hkE, abs_of_nonneg hkA]
      refine max_le ?_ (max_le ?_ ?_) <;> simp only [le_max_iff, le_refl, true_or, or_true]
    calc m * max |kC| (max |kE| |kA|) ≤ m * max kA (max (-kE) kC) :=
          mul_le_mul_of_nonneg_left hk hm
      _ ≤ _ := g
      _ ≤ _ := by
        refine max_le ?_ (max_le ?_ ?_) <;> simp only [le_max_iff, le_refl, true_or, or_true]

/-- A mixed heading has `mix` above 0. -/
theorem mix_pos (vC vE vA : ℝ) (h1 : ¬ (0 ≤ vC ∧ vE ≤ 0 ∧ 0 ≤ vA))
    (h2 : ¬ (vC ≤ 0 ∧ 0 ≤ vE ∧ vA ≤ 0)) : 0 < mix vC vE vA := by
  have d : vC < 0 ∨ 0 < vE ∨ vA < 0 := by
    by_contra h
    push Not at h
    exact h1 ⟨h.1, h.2.1, h.2.2⟩
  have u : 0 < vC ∨ vE < 0 ∨ 0 < vA := by
    by_contra h
    push Not at h
    exact h2 ⟨h.1, h.2.1, h.2.2⟩
  unfold mix
  simp only [lt_max_iff, lt_min_iff]
  rcases d with d | d | d <;> rcases u with u | u | u
  all_goals first
    | (exfalso; linarith)
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))))

/-- Scaling a heading by h ≥ 0 scales `mix` by h. -/
theorem mix_smul (h vC vE vA : ℝ) (hh : 0 ≤ h) :
    mix (h * vC) (h * vE) (h * vA) = h * mix vC vE vA := by
  unfold mix
  simp only [← mul_neg, ← mul_min_of_nonneg _ _ hh, ← mul_max_of_nonneg _ _ hh]

/-- Moving each rate by at most δ moves `mix` down by at most δ. -/
theorem mix_sub (vC vE vA wC wE wA δ : ℝ) (hC : |wC - vC| ≤ δ) (hE : |wE - vE| ≤ δ)
    (hA : |wA - vA| ≤ δ) : mix vC vE vA - δ ≤ mix wC wE wA := by
  obtain ⟨hC1, hC2⟩ := abs_le.1 hC
  obtain ⟨hE1, hE2⟩ := abs_le.1 hE
  obtain ⟨hA1, hA2⟩ := abs_le.1 hA
  have mn : ∀ x y x' y' : ℝ, x - δ ≤ x' → y - δ ≤ y' → min x y - δ ≤ min x' y' :=
    fun x y x' y' hx hy => le_min (by linarith [min_le_left x y]) (by linarith [min_le_right x y])
  have mx : ∀ x y x' y' : ℝ, x - δ ≤ x' → y - δ ≤ y' → max x y - δ ≤ max x' y' := by
    intro x y x' y' hx hy
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith [le_max_right x' y']
    · rw [max_eq_left h]; linarith [le_max_left x' y']
  unfold mix
  refine mx _ _ _ _ (mn _ _ _ _ (by linarith) (by linarith)) (mx _ _ _ _
    (mn _ _ _ _ (by linarith) (by linarith)) (mx _ _ _ _ (mn _ _ _ _ (by linarith) (by linarith))
    (mx _ _ _ _ (mn _ _ _ _ (by linarith) (by linarith)) (mx _ _ _ _
    (mn _ _ _ _ (by linarith) (by linarith)) (mn _ _ _ _ (by linarith) (by linarith))))))

/-- A loop that is not a resting point moves away from each of its points. -/
private theorem moves_from (C E A : ℝ → ℝ) (hmove : ∃ t s, C t ≠ C s ∨ E t ≠ E s ∨ A t ≠ A s)
    (t₀ : ℝ) : ∃ t, C t ≠ C t₀ ∨ E t ≠ E t₀ ∨ A t ≠ A t₀ := by
  obtain ⟨t, s, h⟩ := hmove
  by_contra hc
  push Not at hc
  rcases h with h | h | h
  · exact h ((hc t).1.trans (hc s).1.symm)
  · exact h ((hc t).2.1.trans (hc s).2.1.symm)
  · exact h ((hc t).2.2.trans (hc s).2.2.symm)

/-- **A uniform margin.** A loop that is not a resting point has a heading that is mixed by
at least a fixed m₀ > 0 at every moment. -/
theorem heading_margin (α β γ δ η lam P : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) (hmove : ∃ t s, C t ≠ C s ∨ E t ≠ E s ∨ A t ≠ A s) :
    ∃ m₀, 0 < m₀ ∧ ∀ t, m₀ ≤ mix (exoC α γ (C t) (E t) (A t)) (exoE β δ lam (E t) (A t))
      (exoA η (C t) (E t) (A t)) := by
  have hCc := loop_cont C _ P hP hpC hC
  have hEc := loop_cont E _ P hP hpE hE
  have hAc := loop_cont A _ P hP hpA hA
  set g : ℝ → ℝ := fun t => mix (exoC α γ (C t) (E t) (A t)) (exoE β δ lam (E t) (A t))
      (exoA η (C t) (E t) (A t)) with hgdef
  have hg : Continuous g := by
    simp only [hgdef, mix, exoC, exoE, exoA]
    fun_prop
  have hgP : Function.Periodic g P := by
    intro t
    simp only [hgdef, hpC t, hpE t, hpA t]
  obtain ⟨ts, hts, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hP.le)
    hg.continuousOn
  refine ⟨g ts, ?_, fun t => ?_⟩
  · obtain ⟨n1, n2⟩ := heading_mixed α β γ δ η lam P ts C E A hα hγ hδ hη hβlam hC hE hA hE0
      hE10 hC0 hC10 hA00 hA10 hP hpC hpE hpA hts.1 (moves_from C E A hmove ts)
    exact mix_pos _ _ _ n1 n2
  · obtain ⟨y, hy, hgy⟩ := hgP.exists_mem_Ico₀ hP t
    have := hmin ⟨hy.1, hy.2.le⟩
    change g ts ≤ g t
    rw [hgy]
    exact this

/-! ## Chords of a loop

A short chord p(t + h) − p(t) of the loop points almost along the heading: the difference is
at most K F h², with F the largest rate on the cube and K the rates' Lipschitz constant. So
for short chords the margin carries over: `mix` of the chord is at least h m₀ / 2. -/

/-- The rates' largest size on the cube. -/
noncomputable def kF (α β γ δ η lam : ℝ) : ℝ := α + γ + β * lam + δ + η

/-- The rates' Lipschitz constant on the cube (as in `PathExists.flowF_dist_le`). -/
noncomputable def kLip (α β γ δ η lam : ℝ) : ℝ := 3 * α + 2 * γ + β * lam + 3 * δ + 3 * η

/-- On the cube each rate is at most F in size. -/
theorem rate_le_F (α β γ δ η lam c e a : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |exoC α γ c e a| ≤ kF α β γ δ η lam ∧ |exoE β δ lam e a| ≤ kF α β γ δ η lam ∧
      |exoA η c e a| ≤ kF α β γ δ η lam := by
  obtain ⟨b1, b2, b3⟩ := PathExists.exo_bounds α β γ δ η lam c e a hα hγ hδ hη hβlam hc0 hc1
    he0 he1 ha0 ha1
  have e1 : PathExists.exoC α γ c e a = exoC α γ c e a := rfl
  have e2 : PathExists.exoE β δ lam e a = exoE β δ lam e a := rfl
  have e3 : PathExists.exoA η c e a = exoA η c e a := rfl
  rw [e1] at b1
  rw [e2] at b2
  rw [e3] at b3
  unfold kF
  exact ⟨by linarith, by linarith, by linarith⟩

/-- On the cube the rates are Lipschitz: states at most M apart in each coordinate have
rates at most K M apart. -/
theorem rates_lip (α β γ δ η lam c e a c' e' a' M : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hc0' : 0 ≤ c') (hc1' : c' ≤ 1) (he0' : 0 ≤ e') (he1' : e' ≤ 1) (ha0' : 0 ≤ a')
    (ha1' : a' ≤ 1) (hc : |c - c'| ≤ M) (he : |e - e'| ≤ M) (ha : |a - a'| ≤ M) :
    |exoC α γ c e a - exoC α γ c' e' a'| ≤ kLip α β γ δ η lam * M ∧
      |exoE β δ lam e a - exoE β δ lam e' a'| ≤ kLip α β γ δ η lam * M ∧
      |exoA η c e a - exoA η c' e' a'| ≤ kLip α β γ δ η lam * M := by
  have h := PathExists.flowF_dist_le α β γ δ η lam hα hγ hδ hη hβlam (c, e, a) (c', e', a')
  simp only [PathExists.flowF, PathExists.cl_of_mem _ hc0 hc1, PathExists.cl_of_mem _ he0 he1,
    PathExists.cl_of_mem _ ha0 ha1, PathExists.cl_of_mem _ hc0' hc1',
    PathExists.cl_of_mem _ he0' he1', PathExists.cl_of_mem _ ha0' ha1'] at h
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq] at h
  simp only [Real.dist_eq] at h
  have e1 : ∀ c e a, PathExists.exoC α γ c e a = exoC α γ c e a := fun _ _ _ => rfl
  have e2 : ∀ e a, PathExists.exoE β δ lam e a = exoE β δ lam e a := fun _ _ => rfl
  have e3 : ∀ c e a, PathExists.exoA η c e a = exoA η c e a := fun _ _ _ => rfl
  simp only [e1, e2, e3] at h
  have hK : 0 ≤ kLip α β γ δ η lam := by unfold kLip; linarith
  have hM : max |c - c'| (max |e - e'| |a - a'|) ≤ M := max_le hc (max_le he ha)
  have hR : max |exoC α γ c e a - exoC α γ c' e' a'|
      (max |exoE β δ lam e a - exoE β δ lam e' a'| |exoA η c e a - exoA η c' e' a'|) ≤
      kLip α β γ δ η lam * M := le_trans h (mul_le_mul_of_nonneg_left hM hK)
  exact ⟨le_trans (le_max_left _ _) hR, le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) hR, le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR⟩

/-- A path in the cube moves at most F per unit of time in each coordinate. -/
theorem speed (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) (t s : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) :
    |C s - C t| ≤ kF α β γ δ η lam * (s - t) ∧ |E s - E t| ≤ kF α β γ δ η lam * (s - t) ∧
      |A s - A t| ≤ kF α β γ δ η lam * (s - t) := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
  have hb : ∀ x ∈ Icc t s, |exoC α γ (C x) (E x) (A x)| ≤ kF α β γ δ η lam ∧
      |exoE β δ lam (E x) (A x)| ≤ kF α β γ δ η lam ∧
      |exoA η (C x) (E x) (A x)| ≤ kF α β γ δ η lam := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans ht hx.1
    obtain ⟨a1, a2, a3, a4⟩ := hw x hx0
    obtain ⟨a5, a6⟩ := hw2 x hx0
    exact rate_le_F α β γ δ η lam _ _ _ hα hγ hδ hη.le hβlam a2 a4 a1 a5 a6 a3
  have hst : ‖s - t‖ = s - t := by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have mv : ∀ f f' : ℝ → ℝ, (∀ x, 0 ≤ x → HasDerivAt f (f' x) x) →
      (∀ x ∈ Icc t s, |f' x| ≤ kF α β γ δ η lam) →
      |f s - f t| ≤ kF α β γ δ η lam * (s - t) := by
    intro f f' hf hb'
    have := (convex_Icc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (s := Icc t s)
      (fun x hx => (hf x (le_trans ht hx.1)).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hb' x hx) (left_mem_Icc.2 hts)
      (right_mem_Icc.2 hts)
    rw [hst, Real.norm_eq_abs] at this
    exact this
  exact ⟨mv C _ hC (fun x hx => (hb x hx).1), mv E _ hE (fun x hx => (hb x hx).2.1),
    mv A _ hA (fun x hx => (hb x hx).2.2)⟩

/-- **A short chord points along the heading.** For t ≥ 0 and h ≥ 0 each coordinate of the
chord p(t + h) − p(t) is within K F h² of h times the rate at t. -/
theorem chord_close (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) (t h : ℝ) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    |(C (t + h) - C t) - h * exoC α γ (C t) (E t) (A t)| ≤
        kLip α β γ δ η lam * kF α β γ δ η lam * h * h ∧
      |(E (t + h) - E t) - h * exoE β δ lam (E t) (A t)| ≤
        kLip α β γ δ η lam * kF α β γ δ η lam * h * h ∧
      |(A (t + h) - A t) - h * exoA η (C t) (E t) (A t)| ≤
        kLip α β γ δ η lam * kF α β γ δ η lam * h * h := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
  have hF : 0 ≤ kF α β γ δ η lam := by unfold kF; linarith
  have hK : 0 ≤ kLip α β γ δ η lam := by unfold kLip; linarith
  obtain ⟨t1, t2, t3, t4⟩ := hw t ht
  obtain ⟨t5, t6⟩ := hw2 t ht
  -- the rates at x ∈ [t, t + h] are within K F h of the rates at t
  have hr : ∀ x ∈ Icc t (t + h),
      |exoC α γ (C x) (E x) (A x) - exoC α γ (C t) (E t) (A t)| ≤
          kLip α β γ δ η lam * (kF α β γ δ η lam * h) ∧
        |exoE β δ lam (E x) (A x) - exoE β δ lam (E t) (A t)| ≤
          kLip α β γ δ η lam * (kF α β γ δ η lam * h) ∧
        |exoA η (C x) (E x) (A x) - exoA η (C t) (E t) (A t)| ≤
          kLip α β γ δ η lam * (kF α β γ δ η lam * h) := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans ht hx.1
    obtain ⟨x1, x2, x3, x4⟩ := hw x hx0
    obtain ⟨x5, x6⟩ := hw2 x hx0
    obtain ⟨s1, s2, s3⟩ := speed α β γ δ η lam C E A hα hγ hδ hη hβlam hC hE hA hE0 hE10 hC0
      hC10 hA00 hA10 t x ht hx.1
    have hxh : kF α β γ δ η lam * (x - t) ≤ kF α β γ δ η lam * h :=
      mul_le_mul_of_nonneg_left (by linarith [hx.2]) hF
    exact rates_lip α β γ δ η lam (C x) (E x) (A x) (C t) (E t) (A t) (kF α β γ δ η lam * h)
      hα hγ hδ hη.le hβlam x2 x4 x1 x5 x6 x3 t2 t4 t1 t5 t6 t3 (le_trans s1 hxh)
      (le_trans s2 hxh) (le_trans s3 hxh)
  have hth : t ≤ t + h := by linarith
  have hst : ‖t + h - t‖ = h := by rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh]
  have mv : ∀ f f' : ℝ → ℝ, (∀ x, 0 ≤ x → HasDerivAt f (f' x) x) →
      (∀ x ∈ Icc t (t + h), |f' x - f' t| ≤ kLip α β γ δ η lam * (kF α β γ δ η lam * h)) →
      |(f (t + h) - f t) - h * f' t| ≤ kLip α β γ δ η lam * kF α β γ δ η lam * h * h := by
    intro f f' hf hb'
    have hg : ∀ x ∈ Icc t (t + h), HasDerivWithinAt (fun y => f y - y * f' t) (f' x - f' t)
        (Icc t (t + h)) x := by
      intro x hx
      have := ((hf x (le_trans ht hx.1)).sub ((hasDerivAt_id x).mul_const (f' t)))
      simp only [id, one_mul] at this
      exact this.hasDerivWithinAt
    have := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Icc t (t + h)) hg (fun x hx => by rw [Real.norm_eq_abs]; exact hb' x hx)
      (left_mem_Icc.2 hth) (right_mem_Icc.2 hth)
    rw [hst, Real.norm_eq_abs] at this
    have e : f (t + h) - (t + h) * f' t - (f t - t * f' t) = (f (t + h) - f t) - h * f' t := by
      ring
    rw [e] at this
    linarith
  refine ⟨mv C (fun x => exoC α γ (C x) (E x) (A x)) hC (fun x hx => (hr x hx).1),
    mv E (fun x => exoE β δ lam (E x) (A x)) hE (fun x hx => (hr x hx).2.1),
    mv A (fun x => exoA η (C x) (E x) (A x)) hA (fun x hx => (hr x hx).2.2)⟩

/-- **Short chords are mixed.** A loop that is not a resting point has m₀ > 0 and h₀ > 0 with:
for every 0 < h ≤ h₀ and every t ≥ 0 the chord p(t + h) − p(t) has `mix` at least h m₀ / 2.
With `wedge_ge`, such a chord is never close to parallel to a vector of the order cone. -/
theorem chord_margin (α β γ δ η lam P : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) (hmove : ∃ t s, C t ≠ C s ∨ E t ≠ E s ∨ A t ≠ A s) :
    ∃ m₀, 0 < m₀ ∧ ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ t, 0 ≤ t →
      h * m₀ / 2 ≤ mix (C (t + h) - C t) (E (t + h) - E t) (A (t + h) - A t) := by
  obtain ⟨m₀, hm₀, hm⟩ := heading_margin α β γ δ η lam P C E A hα hγ hδ hη hβlam hC hE hA hE0
    hE10 hC0 hC10 hA00 hA10 hP hpC hpE hpA hmove
  have hF : 0 ≤ kF α β γ δ η lam := by unfold kF; linarith
  have hK : 0 ≤ kLip α β γ δ η lam := by unfold kLip; linarith
  set Kc := kLip α β γ δ η lam * kF α β γ δ η lam + 1 with hKc
  have hKc0 : 0 < Kc := by rw [hKc]; nlinarith
  refine ⟨m₀, hm₀, m₀ / (2 * Kc), by positivity, fun h hh hh₀ t ht => ?_⟩
  obtain ⟨c1, c2, c3⟩ := chord_close α β γ δ η lam C E A hα hγ hδ hη hβlam hC hE hA hE0 hE10
    hC0 hC10 hA00 hA10 t h ht hh.le
  have hs := mix_sub _ _ _ _ _ _ _ c1 c2 c3
  rw [mix_smul h _ _ _ hh.le] at hs
  have h1 := mul_le_mul_of_nonneg_left (hm t) hh.le
  have hKh : Kc * h ≤ m₀ / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Kc)).1 hh₀
    linarith
  have h2 : kLip α β γ δ η lam * kF α β γ δ η lam * h * h ≤ h * (m₀ / 2) := by
    have : kLip α β γ δ η lam * kF α β γ δ η lam * h ≤ Kc * h := by
      rw [hKc]; nlinarith
    nlinarith
  linarith

end Heading
