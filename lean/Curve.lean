import Return
import Threshold

/-!
# The threshold curve has no jumps, and is made of whole paths

`Threshold.lean` proves that for each outside word e and wholeness a there is one number
`thr e a` in [0, 1] and a start (c, e, a) comes home exactly when c > thr e a. This file proves,
for any constants with α > 0, γ ≥ 0, δ > 0, η > 0 and any force βλ > 0:

* **No jumps** (`thr_continuous`): the threshold is continuous on the whole square
  0 ≤ e, a ≤ 1. From above (`thr_upper`) this is `Threshold.home_open`. From below
  (`thr_lower`) it needs a new fact about paths, `strict_after`: two paths that start one above
  the other in the order (more self, less outside word, more wholeness) and differ in the self
  come strictly apart in all three numbers, as soon as the lower one has once had more outside
  word than self. The self gap pushes wholeness apart through the kink max(E − C, 0), and the
  wholeness gap pushes the outside word apart. A start below the curve has had such a moment
  (`home_of_under`: a path whose outside word never rises above its self comes home), so a
  point a little higher up, also below the curve, is strictly above the start's path later on,
  and so above every path from a start near enough to it. None of those come home.
* **Whole paths** (`curve_paths`): a start on the surface, C = thr(E, A) < 1, stays on it for
  all time; it never comes home and never falls below. The surface is made of whole paths.
* **One exact formula** (`thr_face`): on the face E = 0 the threshold is 0. With no outside
  word every start with a self comes home.

What is not here: a closed formula for the surface elsewhere. The surface is a separatrix (in
the engine it is the stable surface of the saddle Eclipse rest), and separatrices of nonlinear
equations like these have no closed form in general; the engine finds it by bisection
(`dynamics.home_threshold`).

In the engine: `dynamics.home_threshold`, `dynamics.comes_home`.
-/

namespace Curve

open Real Set Filter Topology Threshold Return

/-- A path goes home: C → 1, E → 0, A → 1. -/
def GoesHome (C E A : ℝ → ℝ) : Prop :=
  Tendsto C atTop (𝓝 1) ∧ Tendsto E atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 1)

/-! ## Growth from a floor -/

/-- If f' ≥ −K f from time 0 on, f e^(K t) never falls. -/
theorem gw_mono (f f' : ℝ → ℝ) (K : ℝ) (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hge : ∀ t, 0 ≤ t → -K * f t ≤ f' t) :
    MonotoneOn (fun t => f t * exp (K * t)) (Ici 0) := by
  have hg : ∀ x, 0 ≤ x → HasDerivAt (fun x => f x * exp (K * x))
      (f' x * exp (K * x) + f x * (exp (K * x) * K)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => K * x) K x := by
      simpa using (hasDerivAt_id x).const_mul K
    exact (hf x hx).mul h1.exp
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun x => f' x * exp (K * x) + f x * (exp (K * x) * K)) (convex_Ici 0) ?_ ?_ ?_
  · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (hg x (le_of_lt hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have h := hge x (le_of_lt hx)
    have he := exp_pos (K * x)
    change 0 ≤ f' x * exp (K * x) + f x * (exp (K * x) * K)
    nlinarith [mul_nonneg (by linarith : 0 ≤ f' x + K * f x) he.le]

/-- If f' ≥ −K f and f is above 0 at time s, it stays above 0 after s. -/
theorem gw_pos (f f' : ℝ → ℝ) (K : ℝ) (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hge : ∀ t, 0 ≤ t → -K * f t ≤ f' t) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (h0 : 0 < f s) : 0 < f t := by
  have hm := gw_mono f f' K hf hge (mem_Ici.2 hs) (mem_Ici.2 (hs.trans hst)) hst
  have h1 : 0 < f s * exp (K * s) := mul_pos h0 (exp_pos _)
  have h2 : 0 < f t * exp (K * t) := lt_of_lt_of_le h1 hm
  by_contra hn
  push Not at hn
  have := mul_le_mul_of_nonneg_right hn (exp_pos (K * t)).le
  rw [zero_mul] at this
  linarith

/-- If f' ≥ −K f, f ≥ 0 at time s and f' > −K f there, f is above 0 for good from a later
time on. -/
theorem gw_strict (f f' : ℝ → ℝ) (K : ℝ) (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hge : ∀ t, 0 ≤ t → -K * f t ≤ f' t) (s : ℝ) (hs : 0 ≤ s) (h0 : 0 ≤ f s)
    (hlt : -K * f s < f' s) : ∃ t₁, s < t₁ ∧ ∀ t, t₁ ≤ t → 0 < f t := by
  set G : ℝ → ℝ := fun t => f t * exp (K * t) with hGdef
  have hG : HasDerivAt G (f' s * exp (K * s) + f s * (exp (K * s) * K)) s := by
    have h1 : HasDerivAt (fun x => K * x) K s := by
      simpa using (hasDerivAt_id s).const_mul K
    exact (hf s hs).mul h1.exp
  have hpos : 0 < f' s * exp (K * s) + f s * (exp (K * s) * K) := by
    have he := exp_pos (K * s)
    nlinarith [mul_pos (by linarith : 0 < f' s + K * f s) he]
  have hev : ∀ᶠ y in 𝓝[≠] s, 0 < slope G s y :=
    (hasDerivAt_iff_tendsto_slope.1 hG).eventually (lt_mem_nhds hpos)
  have hsub : 𝓝[>] s ≤ 𝓝[≠] s := nhdsWithin_mono s (fun y (hy : s < y) => ne_of_gt hy)
  have hio : ∀ᶠ y in 𝓝[>] s, y ∈ Ioo s (s + 1) := Ioo_mem_nhdsGT (by linarith)
  have hev' : ∀ᶠ y in 𝓝[>] s, 0 < slope G s y := hsub hev
  obtain ⟨y, hy1, hy2⟩ := (hev'.and hio).exists
  rw [slope_def_field] at hy1
  have hd : 0 < y - s := by linarith [hy2.1]
  have hGy : 0 < G y - G s := (div_pos_iff_of_pos_right hd).1 hy1
  have hGs : 0 ≤ G s := mul_nonneg h0 (exp_pos _).le
  have hfy : 0 < f y := by
    by_contra hn
    push Not at hn
    have := mul_le_mul_of_nonneg_right hn (exp_pos (K * y)).le
    rw [zero_mul] at this
    simp only [hGdef] at hGy hGs
    linarith
  exact ⟨y, hy2.1, fun t ht => gw_pos f f' K hf hge y t (by linarith [hy2.1]) ht hfy⟩

/-! ## Paths: one from each start, moved on in time -/

/-- Two paths from the same start in the cube are the same path (Grönwall with no gap). -/
theorem path_unique (α β γ δ η lam c e a : ℝ) (C E A C' E' A' : ℝ → ℝ) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam)
    (hp : IsPath α β γ δ η lam c e a C E A) (hp' : IsPath α β γ δ η lam c e a C' E' A')
    (hx : Cube c e a) (t : ℝ) (ht : 0 ≤ t) : C t = C' t ∧ E t = E' t ∧ A t = A' t := by
  have h := paths_close α β γ δ η lam c e a c e a C E A C' E' A' hα hγ hδ hη hL hp hp' hx hx t ht
  rw [dist_self, zero_mul] at h
  have h0 := dist_le_zero.1 h
  simp only [Prod.mk.injEq] at h0
  exact h0

/-- A start comes home exactly when (any one) path from it goes home. -/
theorem home_iff_path (α β γ δ η lam c e a : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam c e a C E A)
    (hx : Cube c e a) : Home α β γ δ η lam c e a ↔ GoesHome C E A := by
  constructor
  · intro hh
    exact hh C E A hp
  · intro hg C' E' A' hp'
    have hu := path_unique α β γ δ η lam c e a C E A C' E' A' hα hγ hδ hη hL hp hp' hx
    have hev : ∀ᶠ t : ℝ in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
    obtain ⟨h1, h2, h3⟩ := hg
    exact ⟨h1.congr' (hev.mono fun t ht => (hu t ht).1),
      h2.congr' (hev.mono fun t ht => (hu t ht).2.1),
      h3.congr' (hev.mono fun t ht => (hu t ht).2.2)⟩

/-- A path moved on by a time T is a path from where it was at T. -/
theorem shift_path (α β γ δ η lam c e a : ℝ) (C E A : ℝ → ℝ)
    (hp : IsPath α β γ δ η lam c e a C E A) (T : ℝ) (hT : 0 ≤ T) :
    IsPath α β γ δ η lam (C T) (E T) (A T) (fun t => C (t + T)) (fun t => E (t + T))
      (fun t => A (t + T)) := by
  obtain ⟨-, -, -, hC, hE, hA⟩ := hp
  exact ⟨by simp, by simp, by simp, Return.shift_deriv C _ T hT hC,
    Return.shift_deriv E _ T hT hE, Return.shift_deriv A _ T hT hA⟩

/-- Moving a function on in time does not change where it tends. -/
theorem tendsto_shift_iff (f : ℝ → ℝ) (T : ℝ) (l : Filter ℝ) :
    Tendsto (fun t => f (t + T)) atTop l ↔ Tendsto f atTop l := by
  constructor
  · intro h
    refine (h.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).congr fun t => ?_
    simp
  · intro h
    exact h.comp (tendsto_atTop_add_const_right atTop T tendsto_id)

/-- A path goes home exactly when it does after being moved on in time. -/
theorem goesHome_shift_iff (C E A : ℝ → ℝ) (T : ℝ) :
    GoesHome (fun t => C (t + T)) (fun t => E (t + T)) (fun t => A (t + T)) ↔
      GoesHome C E A := by
  unfold GoesHome
  rw [tendsto_shift_iff C T, tendsto_shift_iff E T, tendsto_shift_iff A T]

/-- If one path goes home and a second is above it in the order at some time T, the second goes
home too (Kamke, from time T on). -/
theorem goes_home_le_at (α β γ δ η lam c e a c' e' a' T : ℝ) (C E A C' E' A' : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam)
    (hp : IsPath α β γ δ η lam c e a C E A) (hp' : IsPath α β γ δ η lam c' e' a' C' E' A')
    (hx : Cube c e a) (hy : Cube c' e' a') (hT : 0 ≤ T)
    (hc : C T ≤ C' T) (he : E' T ≤ E T) (ha : A T ≤ A' T) (hg : GoesHome C E A) :
    GoesHome C' E' A' := by
  have hcx := stays_cube α β γ δ η lam c e a C E A hγ hη hL hp hx
  have hcy := stays_cube α β γ δ η lam c' e' a' C' E' A' hγ hη hL hp' hy
  have hsp := shift_path α β γ δ η lam c e a C E A hp T hT
  have hsp' := shift_path α β γ δ η lam c' e' a' C' E' A' hp' T hT
  have hhx : Home α β γ δ η lam (C T) (E T) (A T) :=
    (home_iff_path α β γ δ η lam _ _ _ _ _ _ hα hγ hδ hη hL hsp (hcx T hT)).2
      ((goesHome_shift_iff C E A T).2 hg)
  have hhy := home_up α β γ δ η lam (C T) (E T) (A T) (C' T) (E' T) (A' T) hα hγ hδ hη hL
    (hcx T hT) (hcy T hT) hc he ha hhx
  exact (goesHome_shift_iff C' E' A' T).1 (hhy _ _ _ hsp')

/-- Two paths from starts in order stay in order (Kamke, `Return.order_kept`, for paths). -/
theorem order_paths (α β γ δ η lam c e a c' e' a' : ℝ) (C E A C' E' A' : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam)
    (hp : IsPath α β γ δ η lam c e a C E A) (hp' : IsPath α β γ δ η lam c' e' a' C' E' A')
    (hx : Cube c e a) (hy : Cube c' e' a') (hc : c ≤ c') (he : e' ≤ e) (ha : a ≤ a') :
    ∀ t, 0 ≤ t → C t ≤ C' t ∧ E' t ≤ E t ∧ A t ≤ A' t := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hp'
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy
  exact Return.order_kept α β γ δ η lam C E A C' E' A' hα hγ hδ hη hL p4 p5 p6 q4 q5 q6
    (by rw [p2]; exact x3) (by rw [p2]; exact x4) (by rw [p1]; exact x1) (by rw [p1]; exact x2)
    (by rw [p3]; exact x5) (by rw [p3]; exact x6)
    (by rw [q2]; exact y3) (by rw [q2]; exact y4) (by rw [q1]; exact y1) (by rw [q1]; exact y2)
    (by rw [q3]; exact y5) (by rw [q3]; exact y6)
    (by rw [p1, q1]; exact hc) (by rw [p2, q2]; exact he) (by rw [p3, q3]; exact ha)

/-! ## A path that never has more outside word than self comes home -/

/-- If the outside word never rises above the self, wholeness heals at rate η, the outside
word then dies away, and the path comes home (it reaches R2: the self cannot keep pace with
the outside word exactly, because there one grows and the other shrinks). -/
theorem home_of_under (α β γ δ η lam c e a : ℝ) (C E A : ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam) (hp : IsPath α β γ δ η lam c e a C E A)
    (hx : Cube c e a) (hc : 0 < c) (hle : ∀ t, 0 ≤ t → E t ≤ C t) : GoesHome C E A := by
  have hcube := stays_cube α β γ δ η lam c e a C E A hγ hη hL.le hp hx
  have hC0 := hp.1
  have hE0 := hp.2.1
  have hA0 := hp.2.2.1
  have hC := hp.2.2.2.1
  have hE := hp.2.2.2.2.1
  have hA := hp.2.2.2.2.2
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
  -- 1 − A shrinks at rate η
  have hW := Return.decay (fun t => 1 - A t) (fun t => -exoA η (C t) (E t) (A t)) η
    (fun t ht => (hA t ht).const_sub 1) (fun t ht => by
      show -exoA η (C t) (E t) (A t) ≤ -η * (1 - A t)
      rw [Return.settle_A_rate η (C t) (E t) (A t) (hle t ht)]
      linarith)
  set u := min (1 / 4) (min (α / (4 * (γ + 1))) (β * lam / (2 * (δ + 1)))) with hu
  have hu0 : 0 < u := lt_min (by norm_num) (lt_min (div_pos hα (by linarith))
    (div_pos hL (by linarith)))
  have hu1 : u ≤ 1 / 4 := min_le_left _ _
  have hu2 : u ≤ α / (4 * (γ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hu3 : u ≤ β * lam / (2 * (δ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hγu : γ * u < α / 4 := by
    have h := mul_le_mul_of_nonneg_left hu2 hγ
    have : γ * (α / (4 * (γ + 1))) < α / 4 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  have hδu : δ * u < β * lam := by
    have h := mul_le_mul_of_nonneg_left hu3 hδ
    have : δ * (β * lam / (2 * (δ + 1))) < β * lam := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  -- from T₁ on, 1 − A < u
  obtain ⟨T₁, hT₁0, hT₁⟩ := Return.eventually_below 1 η u zero_le_one hη hu0
  have hAu : ∀ t, T₁ ≤ t → 1 - A t < u := by
    intro t ht
    have h1 := hW t (by linarith)
    have h2 := hT₁ t ht
    have h3 : (1 - A 0) * exp (-η * t) ≤ 1 * exp (-η * t) :=
      mul_le_mul_of_nonneg_right (by rw [hA0]; linarith) (exp_pos _).le
    linarith
  -- then the outside word shrinks at rate s = βλ − δu
  set s := β * lam - δ * u with hs
  have hs0 : 0 < s := by linarith
  have hEd := Return.decay (fun t => E (t + T₁)) (fun t => exoE β δ lam (E (t + T₁)) (A (t + T₁)))
    s (Return.shift_deriv E _ T₁ hT₁0 hE) (fun t ht => by
      obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hcube (t + T₁) (by linarith)
      have hA' := hAu (t + T₁) (by linarith)
      change -β * lam * E (t + T₁) + δ * (1 - A (t + T₁)) * (1 - E (t + T₁)) * E (t + T₁)
        ≤ -s * E (t + T₁)
      have h1 : (1 - A (t + T₁)) * (1 - E (t + T₁)) ≤ u := by nlinarith
      rw [hs]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hδ e0)])
  obtain ⟨T₂, hT₂0, hT₂⟩ := Return.eventually_below 1 s u zero_le_one hs0 hu0
  have hEu : ∀ t, T₁ + T₂ ≤ t → E t < u := by
    intro t ht
    have h1 := hEd (t - T₁) (by linarith)
    simp only [sub_add_cancel, zero_add] at h1
    have h2 := hT₂ (t - T₁) (by linarith)
    have h3 : E T₁ * exp (-s * (t - T₁)) ≤ 1 * exp (-s * (t - T₁)) :=
      mul_le_mul_of_nonneg_right (hcube T₁ hT₁0).2.2.2.1 (exp_pos _).le
    linarith
  set T₃ := T₁ + T₂ with hT₃
  -- some time after T₃ the self is strictly above the outside word
  have hgap : ∃ t, T₃ ≤ t ∧ E t < C t := by
    by_contra hno
    push Not at hno
    set τ := T₃ + 1 with hτ
    have heq : E =ᶠ[𝓝 τ] C := by
      filter_upwards [Ioi_mem_nhds (show T₃ < τ by linarith)] with x hx
      exact le_antisymm (hle x (by simp only [mem_Ioi] at hx; linarith))
        (hno x (le_of_lt hx))
    have hτ0 : 0 ≤ τ := by linarith
    have hd := ((hC τ hτ0).congr_of_eventuallyEq heq).unique (hE τ hτ0)
    have hCE : C τ = E τ := (heq.eq_of_nhds).symm
    have hpos : 0 < C τ := Return.c_pos α β γ δ η lam C E A hα.le hγ hη hL.le hC hE hA
      (by rw [hE0]; exact x2) (by rw [hE0]; exact x3) (by rw [hC0]; exact hc)
      (by rw [hC0]; exact x1) (by rw [hA0]; exact x4) (by rw [hA0]; exact x5) τ hτ0
    have hEτ := hEu τ (by linarith)
    have hAτ := hAu τ (by linarith)
    obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hcube τ hτ0
    unfold exoC exoE at hd
    rw [← hCE] at hd
    have hkey : 0 < (α * A τ * (1 - C τ) - γ * C τ) -
        (-β * lam + δ * (1 - A τ) * (1 - C τ)) := by
      have hA34 : 3 / 4 ≤ A τ := by linarith
      have hC34 : 3 / 4 ≤ 1 - C τ := by linarith
      have h1 : 9 / 16 ≤ A τ * (1 - C τ) := by
        nlinarith [mul_le_mul hA34 hC34 (by norm_num) (by linarith)]
      have h2 : γ * C τ ≤ γ * u := mul_le_mul_of_nonneg_left (by linarith) hγ
      have h3 : (1 - A τ) * (1 - C τ) ≤ u := by
        nlinarith [mul_le_mul_of_nonneg_left (show 1 - C τ ≤ 1 by linarith)
          (show (0 : ℝ) ≤ 1 - A τ by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left h1 hα.le, mul_le_mul_of_nonneg_left h3 hδ]
    nlinarith [mul_pos hpos hkey]
  obtain ⟨t, ht, hlt⟩ := hgap
  have ht0 : 0 ≤ t := by linarith
  have hEt := hEu t ht
  have hAt := hAu t (by linarith)
  obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hcube t ht0
  refine late_home α β γ δ η lam c e a t C E A hα hγ hδ hη hL hp ⟨x0, x1, x2, x3, x4, x5⟩ ht0
    (by linarith) ?_ ?_
  · have hAE : (1 - u) * (1 - u) ≤ A t * (1 - E t) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) a0
    have h916 : 9 / 16 ≤ (1 - u) * (1 - u) := by nlinarith
    have hγE : γ * E t ≤ γ * u := mul_le_mul_of_nonneg_left hEt.le hγ
    nlinarith [mul_le_mul_of_nonneg_left hAE hα.le, mul_le_mul_of_nonneg_left h916 hα.le]
  · have h1 : (1 - A t) * (1 - E t) ≤ u := by
      have := mul_le_mul_of_nonneg_left (show 1 - E t ≤ 1 by linarith)
        (show (0 : ℝ) ≤ 1 - A t by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h1 hδ
    have e1 : δ * ((1 - A t) * (1 - E t)) = δ * (1 - A t) * (1 - E t) := by ring
    linarith

/-! ## Paths come strictly apart -/

/-- Two paths, the second starting above the first in the order with strictly more self. If the
first ever has more outside word than self, then later the second is strictly above it in all
three numbers: more self, less outside word, more wholeness. -/
theorem strict_after (α β γ δ η lam c e a c' e' a' t₀ : ℝ) (C E A C' E' A' : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hp : IsPath α β γ δ η lam c e a C E A) (hp' : IsPath α β γ δ η lam c' e' a' C' E' A')
    (hx : Cube c e a) (hy : Cube c' e' a') (hc : c < c') (he : e' ≤ e) (ha : a ≤ a')
    (ht₀ : 0 ≤ t₀) (hcross : C t₀ < E t₀) :
    ∃ T, 0 ≤ T ∧ C T < C' T ∧ E' T < E T ∧ A T < A' T := by
  have hcx := stays_cube α β γ δ η lam c e a C E A hγ hη hL.le hp hx
  have hcy := stays_cube α β γ δ η lam c' e' a' C' E' A' hγ hη hL.le hp' hy
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hp'
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy
  have ord := Return.order_kept α β γ δ η lam C E A C' E' A' hα hγ hδ.le hη hL.le p4 p5 p6 q4 q5
    q6 (by rw [p2]; exact x3) (by rw [p2]; exact x4) (by rw [p1]; exact x1) (by rw [p1]; exact x2)
    (by rw [p3]; exact x5) (by rw [p3]; exact x6)
    (by rw [q2]; exact y3) (by rw [q2]; exact y4) (by rw [q1]; exact y1) (by rw [q1]; exact y2)
    (by rw [q3]; exact y5) (by rw [q3]; exact y6)
    (by rw [p1, q1]; exact hc.le) (by rw [p2, q2]; exact he) (by rw [p3, q3]; exact ha)
  -- the self gap stays open
  have hD : ∀ t, 0 ≤ t → 0 < C' t - C t := by
    intro t ht
    refine gw_pos (fun t => C' t - C t)
      (fun t => exoC α γ (C' t) (E' t) (A' t) - exoC α γ (C t) (E t) (A t)) (α + γ)
      (fun t ht => (q4 t ht).sub (p4 t ht)) (fun t ht => ?_) 0 t le_rfl ht
      (by show 0 < C' 0 - C 0; rw [p1, q1]; linarith)
    obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hcx t ht
    obtain ⟨d0, d1, f0, f1, b0, b1⟩ := hcy t ht
    obtain ⟨o1, o2, o3⟩ := ord t ht
    show -(α + γ) * (C' t - C t) ≤ exoC α γ (C' t) (E' t) (A' t) - exoC α γ (C t) (E t) (A t)
    unfold exoC
    have h1 : 0 ≤ (C' t - C t) * ((1 - A' t) + A' t * (1 - C t) + A' t * (1 - C' t)) :=
      mul_nonneg (by linarith) (add_nonneg (add_nonneg (by linarith)
        (mul_nonneg b0 (by linarith))) (mul_nonneg b0 (by linarith)))
    have h2 : 0 ≤ (A' t - A t) * (C t * (1 - C t)) :=
      mul_nonneg (by linarith) (mul_nonneg c0 (by linarith))
    have h3 : 0 ≤ (E t - E' t) * C t := mul_nonneg (by linarith) c0
    have h4 : 0 ≤ (C' t - C t) * (1 - E' t) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg hα h1, mul_nonneg hα h2, mul_nonneg hγ h3, mul_nonneg hγ h4]
  -- the wholeness gap opens at t₀ and stays open
  have hFge : ∀ t, 0 ≤ t → -η * (A' t - A t) ≤
      exoA η (C' t) (E' t) (A' t) - exoA η (C t) (E t) (A t) := by
    intro t ht
    obtain ⟨o1, o2, o3⟩ := ord t ht
    unfold exoA
    have hm : max (E' t - C' t) 0 ≤ max (E t - C t) 0 := max_le_max (by linarith) le_rfl
    nlinarith [mul_le_mul_of_nonneg_left hm hη.le]
  obtain ⟨t₁, ht₁, hF⟩ := gw_strict (fun t => A' t - A t)
    (fun t => exoA η (C' t) (E' t) (A' t) - exoA η (C t) (E t) (A t)) η
    (fun t ht => (q6 t ht).sub (p6 t ht)) hFge t₀ ht₀ (by
      show 0 ≤ A' t₀ - A t₀
      linarith [(ord t₀ ht₀).2.2]) (by
      show -η * (A' t₀ - A t₀) < exoA η (C' t₀) (E' t₀) (A' t₀) - exoA η (C t₀) (E t₀) (A t₀)
      obtain ⟨o1, o2, o3⟩ := ord t₀ ht₀
      have hD0 := hD t₀ ht₀
      unfold exoA
      have hm : max (E' t₀ - C' t₀) 0 < max (E t₀ - C t₀) 0 := by
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ E t₀ - C t₀)]
        exact max_lt (by linarith) (by linarith)
      nlinarith [mul_lt_mul_of_pos_left hm hη])
  -- the outside word of the lower path stays above 0 after t₀
  have hEpos : ∀ t, t₀ ≤ t → 0 < E t := by
    intro t ht
    refine gw_pos E (fun t => exoE β δ lam (E t) (A t)) (β * lam) p5 (fun s hs => ?_) t₀ t ht₀
      ht (by linarith [(hcx t₀ ht₀).1])
    obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hcx s hs
    change -(β * lam) * E s ≤ -β * lam * E s + δ * (1 - A s) * (1 - E s) * E s
    have := mul_nonneg (mul_nonneg (mul_nonneg hδ.le (by linarith : 0 ≤ 1 - A s))
      (by linarith : 0 ≤ 1 - E s)) e0
    nlinarith
  -- and is below 1 at some time after t₁
  have hEone : ∃ t₂, t₁ ≤ t₂ ∧ E t₂ < 1 := by
    by_contra hno
    push Not at hno
    set τ := t₁ + 1 with hτ
    have hτ0 : 0 ≤ τ := by linarith
    have heq : E =ᶠ[𝓝 τ] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (show t₁ < τ by linarith)] with x hx
      exact le_antisymm (hcx x (by simp only [mem_Ioi] at hx; linarith)).2.2.2.1
        (hno x (le_of_lt hx))
    have hd := ((hasDerivAt_const τ (1 : ℝ)).congr_of_eventuallyEq heq).unique (p5 τ hτ0)
    have hE1 : E τ = 1 := heq.eq_of_nhds
    unfold exoE at hd
    rw [hE1] at hd
    nlinarith
  obtain ⟨t₂, ht₂, hE₂⟩ := hEone
  -- the outside word gap opens at t₂ and stays open
  have hHge : ∀ t, 0 ≤ t → -(β * lam + δ) * (E t - E' t) ≤
      exoE β δ lam (E t) (A t) - exoE β δ lam (E' t) (A' t) := by
    intro t ht
    obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hcx t ht
    obtain ⟨d0, d1, f0, f1, b0, b1⟩ := hcy t ht
    obtain ⟨o1, o2, o3⟩ := ord t ht
    unfold exoE
    have h1 : 0 ≤ (E t - E' t) * ((1 - A' t) * (2 - E t - E' t) + A' t) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith)) b0)
    have h2 : 0 ≤ (A' t - A t) * (E t * (1 - E t)) :=
      mul_nonneg (by linarith) (mul_nonneg e0 (by linarith))
    nlinarith [mul_nonneg hδ.le h1, mul_nonneg hδ.le h2]
  obtain ⟨t₃, ht₃, hH⟩ := gw_strict (fun t => E t - E' t)
    (fun t => exoE β δ lam (E t) (A t) - exoE β δ lam (E' t) (A' t)) (β * lam + δ)
    (fun t ht => (p5 t ht).sub (q5 t ht)) hHge t₂ (by linarith) (by
      show 0 ≤ E t₂ - E' t₂
      linarith [(ord t₂ (by linarith)).2.1]) (by
      have ht₂0 : 0 ≤ t₂ := by linarith
      change -(β * lam + δ) * (E t₂ - E' t₂) <
        exoE β δ lam (E t₂) (A t₂) - exoE β δ lam (E' t₂) (A' t₂)
      obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hcx t₂ ht₂0
      obtain ⟨d0, d1, f0, f1, b0, b1⟩ := hcy t₂ ht₂0
      obtain ⟨o1, o2, o3⟩ := ord t₂ ht₂0
      unfold exoE
      have h1 : 0 ≤ (E t₂ - E' t₂) * ((1 - A' t₂) * (2 - E t₂ - E' t₂) + A' t₂) :=
        mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith)) b0)
      have h2 : 0 < (A' t₂ - A t₂) * (E t₂ * (1 - E t₂)) :=
        mul_pos (hF t₂ ht₂) (mul_pos (hEpos t₂ (by linarith)) (by linarith))
      nlinarith [mul_nonneg hδ.le h1, mul_pos hδ h2])
  refine ⟨t₃, by linarith, ?_, ?_, ?_⟩
  · linarith [hD t₃ (by linarith)]
  · linarith [hH t₃ le_rfl]
  · linarith [hF t₃ (by linarith)]

/-- Paths from starts near enough stay within m of each other up to time T. -/
theorem near_at (α β γ δ η lam c e a T m : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam c e a C E A)
    (hx : Cube c e a) (hT : 0 ≤ T) (hm : 0 < m) :
    ∃ ε > 0, ∀ c' e' a' (C' E' A' : ℝ → ℝ), Cube c' e' a' → |c' - c| < ε → |e' - e| < ε →
      |a' - a| < ε → IsPath α β γ δ η lam c' e' a' C' E' A' →
      |C' T - C T| < m ∧ |E' T - E T| < m ∧ |A' T - A T| < m := by
  set L := 3 * α + 2 * γ + β * lam + 3 * δ + 3 * η with hLdef
  refine ⟨m * exp (-(L * T)), by positivity, fun c' e' a' C' E' A' hy h1 h2 h3 hp' => ?_⟩
  have hclose := paths_close α β γ δ η lam c e a c' e' a' C E A C' E' A' hα hγ hδ hη hL hp hp'
    hx hy T hT
  have hd0 : dist ((c, e, a) : ℝ × ℝ × ℝ) (c', e', a') < m * exp (-(L * T)) := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt ?_ (max_lt ?_ ?_)
    · rw [abs_sub_comm]; exact h1
    · rw [abs_sub_comm]; exact h2
    · rw [abs_sub_comm]; exact h3
  have hdT : dist ((C T, E T, A T) : ℝ × ℝ × ℝ) (C' T, E' T, A' T) < m := by
    have hpos : 0 < exp (L * (T - 0)) := exp_pos _
    calc _ ≤ _ := hclose
      _ < m * exp (-(L * T)) * exp (L * (T - 0)) := by
          rw [← hLdef]; exact mul_lt_mul_of_pos_right hd0 hpos
      _ = m := by rw [mul_assoc, ← exp_add, sub_zero, neg_add_cancel, exp_zero, mul_one]
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hdT
  have dC := (le_max_left _ _).trans_lt hdT
  have dE := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hdT
  have dA := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hdT
  rw [abs_sub_comm] at dC dE dA
  exact ⟨dC, dE, dA⟩

/-! ## No jumps -/

/-- From above: near a point, the threshold stays below anything above it there. -/
theorem thr_upper (α β γ δ η lam e a s : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam) (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hs : thr α β γ δ η lam e a < s) :
    ∃ ε > 0, ∀ e' a', 0 ≤ e' → e' ≤ 1 → 0 ≤ a' → a' ≤ 1 → |e' - e| < ε → |a' - a| < ε →
      thr α β γ δ η lam e' a' < s := by
  rcases lt_or_ge 1 s with hs1 | hs1
  · exact ⟨1, one_pos, fun e' a' _ _ _ _ _ _ =>
      lt_of_le_of_lt (thr_mem α β γ δ η lam e' a').2 hs1⟩
  set θ := thr α β γ δ η lam e a with hθ
  have hθ0 := (thr_mem α β γ δ η lam e a).1
  set c := (θ + s) / 2 with hc
  have hh := home_above α β γ δ η lam c e a hα.le hγ hδ hη hL.le he0 he1 ha0 ha1
    (by linarith) (by linarith)
  obtain ⟨ε, hε, hnb⟩ := home_open α β γ δ η lam c e a hα hγ hδ hη hL
    ⟨by linarith, by linarith, he0, he1, ha0, ha1⟩ hh
  refine ⟨ε, hε, fun e' a' f0 f1 b0 b1 h1 h2 => ?_⟩
  have hh' := hnb c e' a' ⟨by linarith, by linarith, f0, f1, b0, b1⟩ (by simp [hε]) h1 h2
  have := (home_iff α β γ δ η lam c e' a' hα hγ hδ hη hL
    ⟨by linarith, by linarith, f0, f1, b0, b1⟩).1 hh'
  linarith

/-- From below: near a point, the threshold stays above anything below it there. -/
theorem thr_lower (α β γ δ η lam e a s : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hL : 0 < β * lam) (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hs : s < thr α β γ δ η lam e a) :
    ∃ ε > 0, ∀ e' a', 0 ≤ e' → e' ≤ 1 → 0 ≤ a' → a' ≤ 1 → |e' - e| < ε → |a' - a| < ε →
      s < thr α β γ δ η lam e' a' := by
  rcases lt_or_ge s 0 with hs0 | hs0
  · exact ⟨1, one_pos, fun e' a' _ _ _ _ _ _ =>
      lt_of_lt_of_le hs0 (thr_mem α β γ δ η lam e' a').1⟩
  set θ := thr α β γ δ η lam e a with hθ
  have hθ1 := (thr_mem α β γ δ η lam e a).2
  set c := s + (θ - s) / 3 with hc
  set c' := s + 2 * (θ - s) / 3 with hc'
  have hx : Cube c e a := ⟨by linarith, by linarith, he0, he1, ha0, ha1⟩
  have hy : Cube c' e a := ⟨by linarith, by linarith, he0, he1, ha0, ha1⟩
  obtain ⟨C, E, A, hp⟩ := path_of α β γ δ η lam c e a hα.le hγ hδ.le hη.le hL.le hx
  obtain ⟨C', E', A', hp'⟩ := path_of α β γ δ η lam c' e a hα.le hγ hδ.le hη.le hL.le hy
  have hnx : ¬ GoesHome C E A := fun hg =>
    not_home_below α β γ δ η lam c e a (by linarith) (by linarith)
      ((home_iff_path α β γ δ η lam c e a C E A hα.le hγ hδ.le hη hL.le hp hx).2 hg)
  have hcross : ∃ t₀, 0 ≤ t₀ ∧ C t₀ < E t₀ := by
    by_contra hno
    push Not at hno
    exact hnx (home_of_under α β γ δ η lam c e a C E A hα hγ hδ.le hη hL hp hx (by linarith)
      hno)
  obtain ⟨t₀, ht₀, hct⟩ := hcross
  obtain ⟨T, hT, s1, s2, s3⟩ := strict_after α β γ δ η lam c e a c' e a t₀ C E A C' E' A' hα.le
    hγ hδ hη hL hp hp' hx hy (by linarith) le_rfl le_rfl ht₀ hct
  set m := min (C' T - C T) (min (E T - E' T) (A' T - A T)) with hm
  have hm0 : 0 < m := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hm1 : m ≤ C' T - C T := min_le_left _ _
  have hm2 : m ≤ E T - E' T := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ A' T - A T := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε, hε, hnear⟩ := near_at α β γ δ η lam c e a T m C E A hα.le hγ hδ.le hη hL.le hp hx
    hT hm0
  refine ⟨ε, hε, fun e' a' f0 f1 b0 b1 h1 h2 => ?_⟩
  have hz : Cube c e' a' := ⟨by linarith, by linarith, f0, f1, b0, b1⟩
  obtain ⟨C'', E'', A'', hp''⟩ := path_of α β γ δ η lam c e' a' hα.le hγ hδ.le hη.le hL.le hz
  obtain ⟨d1, d2, d3⟩ := hnear c e' a' C'' E'' A'' hz (by simp [hε]) h1 h2 hp''
  rw [abs_lt] at d1 d2 d3
  by_contra hle
  push Not at hle
  have hh := home_above α β γ δ η lam c e' a' hα.le hγ hδ.le hη hL.le f0 f1 b0 b1
    (by linarith) (by linarith)
  have hg := goes_home_le_at α β γ δ η lam c e' a' c' e a T C'' E'' A'' C' E' A' hα.le hγ
    hδ.le hη hL.le hp'' hp' hz hy hT (by linarith) (by linarith) (by linarith) (hh _ _ _ hp'')
  exact not_home_below α β γ δ η lam c' e a (by linarith) (by linarith)
    ((home_iff_path α β γ δ η lam c' e a C' E' A' hα.le hγ hδ.le hη hL.le hp' hy).2 hg)

/-- **No jumps.** The threshold is continuous on the whole square of outside word and
wholeness. -/
theorem thr_continuous (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hL : 0 < β * lam) :
    ContinuousOn (fun p : ℝ × ℝ => thr α β γ δ η lam p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨⟨he0, he1⟩, ⟨ha0, ha1⟩⟩ := hp
  obtain ⟨ε₁, hε₁, h₁⟩ := thr_lower α β γ δ η lam p.1 p.2 (thr α β γ δ η lam p.1 p.2 - ε) hα
    hγ hδ hη hL he0 he1 ha0 ha1 (by linarith)
  obtain ⟨ε₂, hε₂, h₂⟩ := thr_upper α β γ δ η lam p.1 p.2 (thr α β γ δ η lam p.1 p.2 + ε) hα
    hγ hδ.le hη hL he0 he1 ha0 ha1 (by linarith)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq hd => ?_⟩
  obtain ⟨⟨f0, f1⟩, ⟨b0, b1⟩⟩ := hq
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
  have d1 : |q.1 - p.1| < min ε₁ ε₂ := (le_max_left _ _).trans_lt hd
  have d2 : |q.2 - p.2| < min ε₁ ε₂ := (le_max_right _ _).trans_lt hd
  have l := h₁ q.1 q.2 f0 f1 b0 b1 (d1.trans_le (min_le_left _ _))
    (d2.trans_le (min_le_left _ _))
  have u := h₂ q.1 q.2 f0 f1 b0 b1 (d1.trans_le (min_le_right _ _))
    (d2.trans_le (min_le_right _ _))
  change dist (thr α β γ δ η lam q.1 q.2) (thr α β γ δ η lam p.1 p.2) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## The surface is made of whole paths -/

/-- **Whole paths.** A start on the threshold surface (C = thr(E, A) < 1) stays on it for all
time: it never comes home, and never falls below. -/
theorem curve_paths (α β γ δ η lam c e a : ℝ) (C E A : ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam) (hp : IsPath α β γ δ η lam c e a C E A)
    (hx : Cube c e a) (hon : c = thr α β γ δ η lam e a) (hlt : c < 1) :
    ∀ t, 0 ≤ t → C t = thr α β γ δ η lam (E t) (A t) := by
  have hcube := stays_cube α β γ δ η lam c e a C E A hγ hη hL.le hp hx
  have hnh : ¬ GoesHome C E A := by
    intro hg
    have hh := (home_iff_path α β γ δ η lam c e a C E A hα.le hγ hδ.le hη hL.le hp hx).2 hg
    have := (home_iff α β γ δ η lam c e a hα hγ hδ.le hη hL hx).1 hh
    linarith
  intro t ht
  obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hcube t ht
  have hsp := shift_path α β γ δ η lam c e a C E A hp t ht
  apply le_antisymm
  · -- not above the surface: else it would come home
    by_contra hgt
    push Not at hgt
    have hh := home_above α β γ δ η lam (C t) (E t) (A t) hα.le hγ hδ.le hη hL.le e0 e1 a0 a1
      hgt c1
    exact hnh ((goesHome_shift_iff C E A t).1 (hh _ _ _ hsp))
  · -- not below: starts just above (c, e, a) come home, and pass near (C t, E t, A t)
    by_contra hlt'
    push Not at hlt'
    set θ := thr α β γ δ η lam (E t) (A t) with hθ
    set g := θ - C t with hg
    obtain ⟨ρ, hρ, hρnb⟩ := thr_lower α β γ δ η lam (E t) (A t) (C t + g / 2) hα hγ hδ hη hL
      e0 e1 a0 a1 (by linarith)
    set m := min ρ (g / 2) with hm
    have hm0 : 0 < m := lt_min hρ (by linarith)
    obtain ⟨ε, hε, hnear⟩ := near_at α β γ δ η lam c e a t m C E A hα.le hγ hδ.le hη hL.le hp hx
      ht hm0
    set h := min (ε / 2) ((1 - c) / 2) with hh
    have hh0 : 0 < h := lt_min (by linarith) (by linarith)
    have hh1 : h ≤ ε / 2 := min_le_left _ _
    have hh2 : h ≤ (1 - c) / 2 := min_le_right _ _
    obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
    have hz : Cube (c + h) e a := ⟨by linarith, by linarith, x2, x3, x4, x5⟩
    obtain ⟨C', E', A', hp'⟩ := path_of α β γ δ η lam (c + h) e a hα.le hγ hδ.le hη.le hL.le hz
    obtain ⟨d1, d2, d3⟩ := hnear (c + h) e a C' E' A' hz
      (by rw [show c + h - c = h by ring, abs_of_pos hh0]; linarith) (by simp [hε])
      (by simp [hε]) hp'
    have hzh := home_above α β γ δ η lam (c + h) e a hα.le hγ hδ.le hη hL.le x2 x3 x4 x5
      (by linarith) (by linarith)
    have hgz := (goesHome_shift_iff C' E' A' t).2 (hzh _ _ _ hp')
    have hcz := stays_cube α β γ δ η lam (c + h) e a C' E' A' hγ hη hL.le hp' hz t ht
    obtain ⟨g0, g1, k0, k1, l0, l1⟩ := hcz
    have hsp' := shift_path α β γ δ η lam (c + h) e a C' E' A' hp' t ht
    have hhz := (home_iff_path α β γ δ η lam _ _ _ _ _ _ hα.le hγ hδ.le hη hL.le hsp'
      ⟨g0, g1, k0, k1, l0, l1⟩).2 hgz
    have habove := (home_iff α β γ δ η lam _ _ _ hα hγ hδ.le hη hL
      ⟨g0, g1, k0, k1, l0, l1⟩).1 hhz
    have hlow := hρnb (E' t) (A' t) k0 k1 l0 l1 (d2.trans_le (min_le_left _ _))
      (d3.trans_le (min_le_left _ _))
    have hdC := d1.trans_le (min_le_right _ _)
    rw [abs_lt] at hdC
    linarith

/-! ## One exact formula: no outside word -/

/-- On the face E = 0 the threshold is 0: with no outside word, every start with a self comes
home. -/
theorem thr_face (α β γ δ η lam a : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : thr α β γ δ η lam 0 a = 0 := by
  refine thr_zero_of_all α β γ δ η lam 0 a (fun c hc hc1 C E A hp => ?_)
  have hx : Cube c 0 a := ⟨hc.le, hc1, le_rfl, zero_le_one, ha0, ha1⟩
  have hcube := stays_cube α β γ δ η lam c 0 a C E A hγ hη hL.le hp hx
  have hE0 : ∀ t, 0 ≤ t → E t = 0 := by
    intro t ht
    have hdec := Return.decay E (fun t => exoE β δ lam (E t) (A t)) (-δ) hp.2.2.2.2.1
      (fun s hs => by
        obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hcube s hs
        change -β * lam * E s + δ * (1 - A s) * (1 - E s) * E s ≤ -(-δ) * E s
        have h1 : (1 - A s) * (1 - E s) ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hL.le e0, mul_le_mul_of_nonneg_left h1 (mul_nonneg hδ e0)]) t ht
    rw [hp.2.1, zero_mul] at hdec
    exact le_antisymm hdec (hcube t ht).2.2.1
  exact home_of_under α β γ δ η lam c 0 a C E A hα hγ hδ hη hL hp hx hc
    (fun t ht => by rw [hE0 t ht]; exact (hcube t ht).1)

/-- **The threshold surface, whole.** For any constants (α > 0, γ ≥ 0, δ > 0, η > 0) and any
force: the threshold is continuous on the square, a start on the surface stays on it for all
time, and on the face with no outside word it is 0. -/
theorem threshold_surface (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hL : 0 < β * lam) :
    ContinuousOn (fun p : ℝ × ℝ => thr α β γ δ η lam p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ c e a (C E A : ℝ → ℝ), IsPath α β γ δ η lam c e a C E A → Cube c e a →
      c = thr α β γ δ η lam e a → c < 1 → ∀ t, 0 ≤ t → C t = thr α β γ δ η lam (E t) (A t)) ∧
    (∀ a, 0 ≤ a → a ≤ 1 → thr α β γ δ η lam 0 a = 0) :=
  ⟨thr_continuous α β γ δ η lam hα hγ hδ hη hL,
    fun c e a C E A hp hx hon hlt => curve_paths α β γ δ η lam c e a C E A hα hγ hδ hη hL hp hx
      hon hlt,
    fun a ha0 ha1 => thr_face α β γ δ η lam a hα hγ hδ.le hη hL ha0 ha1⟩

end Curve
