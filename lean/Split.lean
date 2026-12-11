import Return
import Curve
import LastingAny

/-!
# Below the threshold curve: where letting go ends and a lasting Eclipse begins

Below λc the let-go rest V = (0, v, 1 − v), with δv(1 − v) = βλ and v the larger root, is a
trap: its self-rate α(1 − v) − γv is below 0. This file proves, for any constants (α, γ ≥ 0,
δ, η > 0) and any force for which such a v exists (`v_exists`: every 0 < λ < λc when
α > γ, every 0 < βλ < δ/4 when α ≤ γ):

* **Letting go is a down-set and open.** If a start lets go (its path goes to V), every start
  below it in the order (less self, more outside word, less wholeness) lets go too
  (`letgo_le_at`), because the path from the bottom corner (0, 1, 0) climbs in the order straight
  to V (`bottom_goesV`) and every path is squeezed between it and the one above. And a whole
  neighbourhood of a start that lets go lets go (`letgo_open`): near V there is a state P strictly
  above V where every rate points down the order (`down_state_kept`), so the path from P falls in
  the order to V (`top_goesV`), and any path that gets below P is squeezed to V.
* **A second surface.** So for each outside word e and wholeness a there is one number
  `lg e a` in [0, 1]: a start (c, e, a) with c < 1 lets go exactly when c < lg e a
  (`letgo_iff`). It rises with the outside word and falls with wholeness (`lg_mono_e`,
  `lg_anti_a`), has no jumps (`lg_continuous`, the same strict-separation argument as
  `Curve.thr_lower`), and lies on or under the threshold curve (`lg_le_thr`).
* **Three bands** (`three_bands`): below lg the start lets go; above thr it comes home;
  between them, lg ≤ c ≤ thr, it does neither, and stays defined by what it is not.
* **The middle band is a real band where a lasting Eclipse lives**: at the app's constants and
  a weak force (3/80 < βλ < 11/250) lg ≤ 0.73 < 0.77 ≤ thr in the lasting Eclipse's box
  (`band_thick_app`), and for any constants above the line 8α² > 18αγ + 27γ² some force below λc
  has lg < thr at the lasting rest (`band_thick_any`).

Not proved here: that outside the lasting window the middle band is only the surface itself
(lg = thr). The engine finds that numerically (`dynamics.letgo_threshold`), but proving it needs
generic convergence for monotone flows (Hirsch), which Mathlib does not have.

In the engine: `dynamics.letgo_threshold`, `dynamics.home_threshold`.
-/

namespace Split

open Real Set Filter Topology Threshold Return Curve

/-- A path goes to the let-go rest (0, v, 1 − v). -/
def GoesV (v : ℝ) (C E A : ℝ → ℝ) : Prop :=
  Tendsto C atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 v) ∧ Tendsto A atTop (𝓝 (1 - v))

/-- The start lets go: every path from it goes to the let-go rest (0, v, 1 − v). -/
def LetGo (α β γ δ η lam v c e a : ℝ) : Prop :=
  ∀ C E A : ℝ → ℝ, IsPath α β γ δ η lam c e a C E A → GoesV v C E A

/-- A start lets go exactly when (any one) path from it goes to the let-go rest. -/
theorem letgo_iff_path (α β γ δ η lam v c e a : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam c e a C E A)
    (hx : Cube c e a) : LetGo α β γ δ η lam v c e a ↔ GoesV v C E A := by
  constructor
  · intro hl
    exact hl C E A hp
  · intro hg C' E' A' hp'
    have hu := path_unique α β γ δ η lam c e a C E A C' E' A' hα hγ hδ hη hL hp hp' hx
    have hev : ∀ᶠ t : ℝ in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
    obtain ⟨h1, h2, h3⟩ := hg
    exact ⟨h1.congr' (hev.mono fun t ht => (hu t ht).1),
      h2.congr' (hev.mono fun t ht => (hu t ht).2.1),
      h3.congr' (hev.mono fun t ht => (hu t ht).2.2)⟩

/-- A path goes to the let-go rest exactly when it does after being moved on in time. -/
theorem goesV_shift_iff (v : ℝ) (C E A : ℝ → ℝ) (T : ℝ) :
    GoesV v (fun t => C (t + T)) (fun t => E (t + T)) (fun t => A (t + T)) ↔ GoesV v C E A := by
  unfold GoesV
  rw [tendsto_shift_iff C T, tendsto_shift_iff E T, tendsto_shift_iff A T]

/-- No path both comes home and lets go. -/
theorem not_both (v : ℝ) (C E A : ℝ → ℝ) (hh : GoesHome C E A) : ¬ GoesV v C E A := by
  intro hv
  exact one_ne_zero (tendsto_nhds_unique hh.1 hv.1)

/-! ## Limits of monotone paths are rests -/

/-- A function that never falls from time 0 on and is bounded has a limit. -/
theorem lim_mono (f : ℝ → ℝ) (B : ℝ) (hf : MonotoneOn f (Ici 0)) (hb : ∀ t, 0 ≤ t → f t ≤ B) :
    ∃ l, Tendsto f atTop (𝓝 l) := by
  set g : ℝ → ℝ := fun t => f (max t 0) with hg
  have hgm : Monotone g := fun s t hst =>
    hf (mem_Ici.2 (le_max_right s 0)) (mem_Ici.2 (le_max_right t 0)) (max_le_max hst le_rfl)
  have hbdd : BddAbove (range g) := ⟨B, by
    rintro _ ⟨t, rfl⟩
    exact hb _ (le_max_right t 0)⟩
  refine ⟨⨆ i, g i, (tendsto_atTop_ciSup hgm hbdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [hg, max_eq_left ht]

/-- A function that never rises from time 0 on and is bounded below has a limit. -/
theorem lim_anti (f : ℝ → ℝ) (B : ℝ) (hf : AntitoneOn f (Ici 0)) (hb : ∀ t, 0 ≤ t → B ≤ f t) :
    ∃ l, Tendsto f atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := lim_mono (fun t => -f t) (-B)
    (fun s hs t ht hst => neg_le_neg (hf hs ht hst)) (fun t ht => neg_le_neg (hb t ht))
  refine ⟨-l, ?_⟩
  have := hl.neg
  simp only [neg_neg] at this
  exact this

/-- A function with a limit cannot keep a slope above some L > 0. -/
theorem deriv_pos_false (f F : ℝ → ℝ) (l L : ℝ) (hf : ∀ t, 0 ≤ t → HasDerivAt f (F t) t)
    (hl : Tendsto f atTop (𝓝 l)) (hF : Tendsto F atTop (𝓝 L)) (hL : 0 < L) : False := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    ((hF.eventually (lt_mem_nhds (show L / 2 < L by linarith))).and (eventually_ge_atTop 0))
  have hT₀0 : 0 ≤ T₀ := (hT₀ T₀ le_rfl).2
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t => f (t + T₀) - L / 2 * t) (F (t + T₀) - L / 2) t := by
    intro t ht
    have h1 := Return.shift_deriv f F T₀ hT₀0 hf t ht
    have h2 : HasDerivAt (fun t => L / 2 * t) (L / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (L / 2)
    exact h1.sub h2
  have hg : MonotoneOn (fun t => f (t + T₀) - L / 2 * t) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => F (t + T₀) - L / 2)
      (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x (le_of_lt hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := hx
      have := (hT₀ (x + T₀) (by linarith)).1
      change 0 ≤ F (x + T₀) - L / 2
      linarith
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (show l < l + 1 by linarith)))
  set X := l + 1 - f T₀ with hX
  set t := |T₁| + 2 * |X| / L + 1 with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 := hg (mem_Ici.2 le_rfl) (mem_Ici.2 ht0) ht0
  simp only [zero_add, mul_zero, sub_zero] at h1
  have hdiv : 0 ≤ 2 * |X| / L := div_nonneg (by positivity) hL.le
  have h2 := hT₁ (t + T₀) (by linarith [le_abs_self T₁, abs_nonneg X])
  have hL0 : L ≠ 0 := hL.ne'
  have e1 : L / 2 * (2 * |X| / L) = |X| := by
    rw [mul_div_assoc', div_eq_iff hL0]
    ring
  have e2 : 0 ≤ L / 2 * |T₁| := by positivity
  have h3 : |X| + L / 2 ≤ L / 2 * t := by
    rw [ht, mul_add, mul_add, e1, mul_one]
    linarith
  linarith [le_abs_self X]

/-- A function with a limit whose slope has a limit: that slope limit is 0. -/
theorem deriv_lim_zero (f F : ℝ → ℝ) (l L : ℝ) (hf : ∀ t, 0 ≤ t → HasDerivAt f (F t) t)
    (hl : Tendsto f atTop (𝓝 l)) (hF : Tendsto F atTop (𝓝 L)) : L = 0 := by
  rcases lt_trichotomy L 0 with h | h | h
  · exfalso
    exact deriv_pos_false (fun t => -f t) (fun t => -F t) (-l) (-L)
      (fun t ht => (hf t ht).neg) hl.neg hF.neg (by linarith)
  · exact h
  · exact (deriv_pos_false f F l L hf hl hF h).elim

/-- A path whose three numbers have limits ends at a resting point of the equations. -/
theorem limit_rest (α β γ δ η lam cl el al : ℝ) (C E A : ℝ → ℝ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (tC : Tendsto C atTop (𝓝 cl)) (tE : Tendsto E atTop (𝓝 el)) (tA : Tendsto A atTop (𝓝 al)) :
    exoC α γ cl el al = 0 ∧ exoE β δ lam el al = 0 ∧ exoA η cl el al = 0 := by
  refine ⟨deriv_lim_zero C _ cl _ hC tC ?_, deriv_lim_zero E _ el _ hE tE ?_,
    deriv_lim_zero A _ al _ hA tA ?_⟩
  · unfold exoC
    exact (((tendsto_const_nhds.mul tA).mul tC).mul (tendsto_const_nhds.sub tC)).sub
      ((tendsto_const_nhds.mul tE).mul tC)
  · unfold exoE
    exact (((tendsto_const_nhds.mul tendsto_const_nhds).mul tE)).add
      (((tendsto_const_nhds.mul (tendsto_const_nhds.sub tA)).mul
        (tendsto_const_nhds.sub tE)).mul tE)
  · unfold exoA
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.sub
      ((tE.sub tC).max tendsto_const_nhds)).sub tA)

/-- On the face with no self, a rest with the outside word above 1 − v is the let-go rest. -/
theorem face_rest_eq (β δ lam v el : ℝ) (hδ : 0 < δ) (hvL : δ * v * (1 - v) = β * lam)
    (hel : 0 < el) (hsum : 1 < el + v) (h : exoE β δ lam el (1 - el) = 0) : el = v := by
  unfold exoE at h
  have key : δ * el * ((el - v) * (1 - el - v)) = 0 := by linear_combination h - el * hvL
  rcases mul_eq_zero.1 key with h1 | h1
  · exact absurd h1 (mul_pos hδ hel).ne'
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · linarith

/-- The let-go rest, held still, is a path. -/
theorem v_path (α β γ δ η lam v : ℝ) (hv0 : 0 ≤ v) (hvL : δ * v * (1 - v) = β * lam) :
    IsPath α β γ δ η lam 0 v (1 - v) (fun _ => 0) (fun _ => v) (fun _ => 1 - v) := by
  have h1 : exoC α γ 0 v (1 - v) = 0 := by unfold exoC; ring
  have h2 : exoE β δ lam v (1 - v) = 0 := by unfold exoE; linear_combination v * hvL
  have h3 : exoA η 0 v (1 - v) = 0 := by
    unfold exoA
    rw [sub_zero, max_eq_left hv0]
    ring
  refine ⟨rfl, rfl, rfl, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · change HasDerivAt (fun _ => (0 : ℝ)) (exoC α γ 0 v (1 - v)) t
    rw [h1]
    exact hasDerivAt_const t 0
  · change HasDerivAt (fun _ => v) (exoE β δ lam v (1 - v)) t
    rw [h2]
    exact hasDerivAt_const t v
  · change HasDerivAt (fun _ => 1 - v) (exoA η 0 v (1 - v)) t
    rw [h3]
    exact hasDerivAt_const t (1 - v)

/-! ## The path from the bottom corner climbs to the let-go rest -/

/-- The path from (0, 1, 0), the bottom of the order, climbs in the order. -/
theorem bottom_climbs (α β γ δ η lam : ℝ) (Z₁ Z₂ Z₃ : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam 0 1 0 Z₁ Z₂ Z₃)
    (s : ℝ) (hs : 0 ≤ s) :
    ∀ t, 0 ≤ t → Z₁ t ≤ Z₁ (t + s) ∧ Z₂ (t + s) ≤ Z₂ t ∧ Z₃ t ≤ Z₃ (t + s) := by
  have hx : Cube 0 1 0 := ⟨le_rfl, zero_le_one, zero_le_one, le_rfl, le_rfl, zero_le_one⟩
  have hcube := stays_cube α β γ δ η lam 0 1 0 Z₁ Z₂ Z₃ hγ hη hL hp hx
  obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hcube s hs
  exact order_paths α β γ δ η lam 0 1 0 (Z₁ s) (Z₂ s) (Z₃ s) Z₁ Z₂ Z₃ _ _ _ hα hγ hδ hη hL hp
    (shift_path α β γ δ η lam 0 1 0 Z₁ Z₂ Z₃ hp s hs) hx ⟨c0, c1, e0, e1, a0, a1⟩ c0 e1 a0

/-- The path from (0, 1, 0) goes to the let-go rest. -/
theorem bottom_goesV (α β γ δ η lam v : ℝ) (Z₁ Z₂ Z₃ : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1)
    (hvL : δ * v * (1 - v) = β * lam) (hp : IsPath α β γ δ η lam 0 1 0 Z₁ Z₂ Z₃) :
    GoesV v Z₁ Z₂ Z₃ := by
  have hL : 0 ≤ β * lam := by
    rw [← hvL]
    exact mul_nonneg (mul_nonneg hδ.le (by linarith)) (by linarith)
  have hx : Cube 0 1 0 := ⟨le_rfl, zero_le_one, zero_le_one, le_rfl, le_rfl, zero_le_one⟩
  have hcube := stays_cube α β γ δ η lam 0 1 0 Z₁ Z₂ Z₃ hγ hη hL hp hx
  have hz1 := zero_stays α β γ δ η lam 1 0 Z₁ Z₂ Z₃ hα hγ hη hL hp hx
  have hclimb := bottom_climbs α β γ δ η lam Z₁ Z₂ Z₃ hα hγ hδ.le hη hL hp
  have hanti : AntitoneOn Z₂ (Ici 0) := by
    intro s hs t ht hst
    have h := (hclimb (t - s) (by linarith) s hs).2.1
    rwa [show s + (t - s) = t by ring] at h
  have hmono : MonotoneOn Z₃ (Ici 0) := by
    intro s hs t ht hst
    have h := (hclimb (t - s) (by linarith) s hs).2.2
    rwa [show s + (t - s) = t by ring] at h
  obtain ⟨el, tE⟩ := lim_anti Z₂ 0 hanti (fun t ht => (hcube t ht).2.2.1)
  obtain ⟨al, tA⟩ := lim_mono Z₃ 1 hmono (fun t ht => (hcube t ht).2.2.2.2.2)
  have tC : Tendsto Z₁ atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨0, fun t ht => (hz1 t ht).symm⟩)
  obtain ⟨-, rE, rA⟩ := limit_rest α β γ δ η lam 0 el al Z₁ Z₂ Z₃ hp.2.2.2.1 hp.2.2.2.2.1
    hp.2.2.2.2.2 tC tE tA
  -- the bottom path stays below the let-go rest
  have hbelow := order_paths α β γ δ η lam 0 1 0 0 v (1 - v) Z₁ Z₂ Z₃ (fun _ => 0) (fun _ => v)
    (fun _ => 1 - v) hα hγ hδ.le hη hL hp (v_path α β γ δ η lam v (by linarith) hvL) hx
    ⟨le_rfl, zero_le_one, by linarith, by linarith, by linarith, by linarith⟩ le_rfl
    hv2.le (by linarith)
  have hvel : v ≤ el := ge_of_tendsto tE (eventually_atTop.2 ⟨0, fun t ht => (hbelow t ht).2.1⟩)
  have hel1 : el ≤ 1 := le_of_tendsto tE (eventually_atTop.2 ⟨0, fun t ht => (hcube t ht).2.2.2.1⟩)
  have hal : al = 1 - el := by
    unfold exoA at rA
    rw [sub_zero, max_eq_left (by linarith)] at rA
    have := (mul_eq_zero.1 rA).resolve_left hη.ne'
    linarith
  rw [hal] at rE
  have hev := face_rest_eq β δ lam v el hδ hvL (by linarith) (by linarith) rE
  rw [hal, hev] at tA
  rw [hev] at tE
  exact ⟨tC, tE, tA⟩

/-! ## States where every rate points down the order -/

theorem down_push_C (α γ c e a C E A d : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hC0 : 0 ≤ C)
    (hC1 : C ≤ 1) (hc0 : 0 ≤ c) (ha0 : 0 ≤ a) (hd : 0 < d) (hCd : C = c + d) (hE : e - d ≤ E)
    (hA : A ≤ a + d) (dn1 : α * a * (1 - c) ≤ γ * e) :
    Return.exoC α γ C E A ≤ (α + γ) * d := by
  have h1C : 0 ≤ 1 - C := by linarith
  have hb : α * A * (1 - C) - γ * E ≤ (α + γ) * d := by
    have e1 : α * A * (1 - C) ≤ α * (a + d) * (1 - C) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hα) h1C
    have e2 : γ * (e - d) ≤ γ * E := mul_le_mul_of_nonneg_left hE hγ
    rw [hCd] at e1 h1C ⊢
    have e3 : α * (a + d) * (1 - (c + d)) ≤ α * a * (1 - c) + α * d := by
      have h := mul_nonneg hα (mul_nonneg hd.le (by linarith : (0 : ℝ) ≤ a + c + d))
      nlinarith
    nlinarith
  have hx : Return.exoC α γ C E A = C * (α * A * (1 - C) - γ * E) := by
    unfold Return.exoC
    ring
  rw [hx]
  have hpos : 0 ≤ (α + γ) * d := mul_nonneg (by linarith) hd.le
  rcases le_total 0 (α * A * (1 - C) - γ * E) with h | h
  · nlinarith [mul_nonneg h1C h]
  · nlinarith [mul_nonneg hC0 (neg_nonneg.2 h)]

theorem down_push_E (β δ lam a e E A d : ℝ) (hδ : 0 ≤ δ) (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (ha1 : a ≤ 1) (hd : 0 < d) (hEd : E = e - d) (hA : A ≤ a + d)
    (dn2 : β * lam ≤ δ * (1 - a) * (1 - e)) :
    -(δ * d) ≤ Return.exoE β δ lam E A := by
  have h1E : 0 ≤ 1 - E := by linarith
  have hb : -(δ * d) ≤ δ * (1 - A) * (1 - E) - β * lam := by
    have e1 : δ * (1 - a - d) * (1 - E) ≤ δ * (1 - A) * (1 - E) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hδ) h1E
    rw [hEd] at e1 h1E ⊢
    have e4 : δ * (1 - a - d) * (1 - (e - d))
        = δ * (1 - a) * (1 - e) + δ * (1 - a) * d - δ * d * (1 - (e - d)) := by ring
    have : 0 ≤ δ * (1 - a) * d := mul_nonneg (mul_nonneg hδ (by linarith)) hd.le
    have : δ * d * (1 - (e - d)) ≤ δ * d := by
      nlinarith [mul_nonneg (mul_nonneg hδ hd.le) (show (0 : ℝ) ≤ e - d by linarith)]
    linarith
  have hx : Return.exoE β δ lam E A = E * (δ * (1 - A) * (1 - E) - β * lam) := by
    unfold Return.exoE
    ring
  rw [hx]
  have hdd : 0 ≤ δ * d := mul_nonneg hδ hd.le
  rcases le_total 0 (δ * (1 - A) * (1 - E) - β * lam) with h | h
  · nlinarith [mul_nonneg hE0 h]
  · nlinarith [mul_nonneg h1E (neg_nonneg.2 h)]

theorem down_push_A (η c e a C E A d : ℝ) (hη : 0 ≤ η) (hd : 0 < d)
    (hC : C ≤ c + d) (hE : e - d ≤ E) (hAd : A = a + d) (dn3 : 1 - a ≤ e - c) :
    Return.exoA η C E A ≤ η * (2 * d) := by
  have hm : E - C ≤ max (E - C) 0 := le_max_left _ _
  have h1 : 1 - max (E - C) 0 - A ≤ 2 * d := by linarith
  unfold Return.exoA
  exact mul_le_mul_of_nonneg_left h1 hη

/-- A PATH BELOW A DOWN-WAY STATE STAYS BELOW IT: if at (c, e, a) the self does not rise
(αa(1 − c) ≤ γe), the outside word does not fall (βλ ≤ δ(1 − a)(1 − e)) and wholeness does not
rise (1 − a ≤ e − c), a path that is below it at time T (C ≤ c, E ≥ e, A ≤ a) stays below. -/
theorem down_state_kept (α β γ δ η lam c e a T : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hc0 : 0 ≤ c) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (dn1 : α * a * (1 - c) ≤ γ * e) (dn2 : β * lam ≤ δ * (1 - a) * (1 - e))
    (dn3 : 1 - a ≤ e - c) (hT : 0 ≤ T) (hCT : C T ≤ c) (hET : e ≤ E T) (hAT : A T ≤ a) :
    ∀ t, T ≤ t → C t ≤ c ∧ e ≤ E t ∧ A t ≤ a := by
  have hw := Return.walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hw2 := Return.walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0 hC10
    hA00 hA10
  have dC := Return.shift_deriv C (fun t => Return.exoC α γ (C t) (E t) (A t)) T hT hC
  have dE := Return.shift_deriv E (fun t => Return.exoE β δ lam (E t) (A t)) T hT hE
  have dA := Return.shift_deriv A (fun t => Return.exoA η (C t) (E t) (A t)) T hT hA
  have key := Return.barrier3_weak (fun s => c - C (s + T)) (fun s => E (s + T) - e)
    (fun s => a - A (s + T))
    (fun s => -Return.exoC α γ (C (s + T)) (E (s + T)) (A (s + T)))
    (fun s => Return.exoE β δ lam (E (s + T)) (A (s + T)))
    (fun s => -Return.exoA η (C (s + T)) (E (s + T)) (A (s + T)))
    (α + γ + δ + 2 * η) (by linarith)
    (fun s hs => (dC s hs).const_sub c) (fun s hs => (dE s hs).sub_const e)
    (fun s hs => (dA s hs).const_sub a)
    (by simp only [zero_add]; linarith) (by simp only [zero_add]; linarith)
    (by simp only [zero_add]; linarith) ?_
  · intro t ht
    have h := key (t - T) (by linarith)
    simp only [sub_add_cancel] at h
    exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
  · intro s hs d hd h1 h2 h3
    have hsT : 0 ≤ s + T := by linarith
    obtain ⟨wE0, wC0, wA1, wC1⟩ := hw (s + T) hsT
    obtain ⟨wE1, wA0⟩ := hw2 (s + T) hsT
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := down_push_C α γ c e a (C (s + T)) (E (s + T)) (A (s + T)) d hα hγ wC0 wC1 hc0
        ha0 hd (by linarith) (by linarith) (by linarith) dn1
      change -((α + γ + δ + 2 * η) * d) ≤ -Return.exoC α γ (C (s + T)) (E (s + T)) (A (s + T))
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ δ + 2 * η) hd.le]
    · have := down_push_E β δ lam a e (E (s + T)) (A (s + T)) d hδ wE0 wE1 ha1 hd
        (by linarith) (by linarith) dn2
      change -((α + γ + δ + 2 * η) * d) ≤ Return.exoE β δ lam (E (s + T)) (A (s + T))
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ α + γ + 2 * η) hd.le]
    · have := down_push_A η c e a (C (s + T)) (E (s + T)) (A (s + T)) d hη.le hd
        (by linarith) (by linarith) (by linarith) dn3
      change -((α + γ + δ + 2 * η) * d) ≤ -Return.exoA η (C (s + T)) (E (s + T)) (A (s + T))
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ α + γ + δ) hd.le]

/-- The path from a state P strictly above the let-go rest, where every rate points down the
order, falls in the order to the let-go rest. P = ((2v − 1)k/2, v − 2(1 − v)k, 1 − v + k)
for any small k > 0. -/
theorem top_goesV (α β γ δ η lam v k : ℝ) (Z₁ Z₂ Z₃ : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (hη : 0 < η) (hv2 : v < 1)
    (hvL : δ * v * (1 - v) = β * lam) (hk0 : 0 < k) (hk1 : 4 * k ≤ 2 * v - 1)
    (hk2 : k * (α + γ) < γ * v - α * (1 - v))
    (hp : IsPath α β γ δ η lam ((2 * v - 1) * k / 2) (v - 2 * (1 - v) * k) (1 - v + k)
      Z₁ Z₂ Z₃) : GoesV v Z₁ Z₂ Z₃ := by
  have hL : 0 ≤ β * lam := by
    rw [← hvL]
    exact mul_nonneg (mul_nonneg hδ.le (by linarith)) (by linarith)
  set c := (2 * v - 1) * k / 2 with hc
  set e := v - 2 * (1 - v) * k with he
  set a := 1 - v + k with ha
  have hw : 0 < 2 * v - 1 := by linarith
  have hc0 : 0 < c := by rw [hc]; nlinarith [mul_pos hw hk0]
  have hck : c ≤ k / 2 := by
    rw [hc]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - v by linarith) hk0.le]
  have hek : v - k ≤ e := by
    rw [he]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * v - 1 by linarith) hk0.le]
  have hx : Cube c e a := ⟨hc0.le, by linarith, by linarith,
    by rw [he]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - v by linarith) hk0.le],
    by rw [ha]; linarith, by rw [ha]; linarith⟩
  have hcube := stays_cube α β γ δ η lam c e a Z₁ Z₂ Z₃ hγ hη hL hp hx
  -- every rate points down the order at P
  have dn1s : α * a * (1 - c) < γ * e := by
    have h1 : α * a * (1 - c) ≤ α * a := by
      have := mul_nonneg (mul_nonneg hα (by rw [ha]; linarith : (0 : ℝ) ≤ a)) hc0.le
      nlinarith
    have h2 : γ * (v - k) ≤ γ * e := mul_le_mul_of_nonneg_left hek hγ
    rw [ha] at h1
    nlinarith
  have dn2 : β * lam ≤ δ * (1 - a) * (1 - e) := by
    rw [← hvL, ha, he]
    have : 0 ≤ δ * (1 - v) * k * (2 * v - 1 - 2 * k) :=
      mul_nonneg (mul_nonneg (mul_nonneg hδ.le (by linarith)) hk0.le) (by linarith)
    nlinarith
  have dn3 : 1 - a ≤ e - c := by
    rw [ha, he, hc]; nlinarith [mul_nonneg hk0.le (show (0 : ℝ) ≤ v - 1 / 2 by linarith)]
  have hkept := down_state_kept α β γ δ η lam c e a 0 Z₁ Z₂ Z₃ hα hγ hδ.le hη hL hp.2.2.2.1
    hp.2.2.2.2.1 hp.2.2.2.2.2 (by rw [hp.2.1]; exact hx.2.2.1) (by rw [hp.2.1]; exact hx.2.2.2.1)
    (by rw [hp.1]; exact hx.1) (by rw [hp.1]; exact hx.2.1) (by rw [hp.2.2.1]; exact hx.2.2.2.2.1)
    (by rw [hp.2.2.1]; exact hx.2.2.2.2.2) hc0.le (by rw [ha]; linarith) (by rw [ha]; linarith)
    dn1s.le dn2 dn3 le_rfl (by rw [hp.1]) (by rw [hp.2.1]) (by rw [hp.2.2.1])
  -- so the path falls in the order
  have hfall : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t →
      Z₁ (t + s) ≤ Z₁ t ∧ Z₂ t ≤ Z₂ (t + s) ∧ Z₃ (t + s) ≤ Z₃ t := by
    intro s hs
    obtain ⟨k1, k2, k3⟩ := hkept s hs
    exact order_paths α β γ δ η lam (Z₁ s) (Z₂ s) (Z₃ s) c e a _ _ _ Z₁ Z₂ Z₃ hα hγ hδ.le hη
      hL (shift_path α β γ δ η lam c e a Z₁ Z₂ Z₃ hp s hs) hp (hcube s hs) hx k1 k2 k3
  have hC : AntitoneOn Z₁ (Ici 0) := by
    intro s hs t ht hst
    have h := (hfall (t - s) (by linarith) s hs).1
    rwa [show s + (t - s) = t by ring] at h
  have hE : MonotoneOn Z₂ (Ici 0) := by
    intro s hs t ht hst
    have h := (hfall (t - s) (by linarith) s hs).2.1
    rwa [show s + (t - s) = t by ring] at h
  have hA : AntitoneOn Z₃ (Ici 0) := by
    intro s hs t ht hst
    have h := (hfall (t - s) (by linarith) s hs).2.2
    rwa [show s + (t - s) = t by ring] at h
  obtain ⟨cl, tC⟩ := lim_anti Z₁ 0 hC (fun t ht => (hcube t ht).1)
  obtain ⟨el, tE⟩ := lim_mono Z₂ 1 hE (fun t ht => (hcube t ht).2.2.2.1)
  obtain ⟨al, tA⟩ := lim_anti Z₃ 0 hA (fun t ht => (hcube t ht).2.2.2.2.1)
  obtain ⟨rC, rE, rA⟩ := limit_rest α β γ δ η lam cl el al Z₁ Z₂ Z₃ hp.2.2.2.1 hp.2.2.2.2.1
    hp.2.2.2.2.2 tC tE tA
  have ev0 : ∀ᶠ t : ℝ in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
  have hcl0 : 0 ≤ cl := ge_of_tendsto tC (ev0.mono fun t ht => (hcube t ht).1)
  have hclc : cl ≤ 1 := le_of_tendsto tC (ev0.mono fun t ht => (hcube t ht).2.1)
  have hele : e ≤ el := ge_of_tendsto tE (ev0.mono fun t ht => (hkept t ht).2.1)
  have hala : al ≤ a := le_of_tendsto tA (ev0.mono fun t ht => (hkept t ht).2.2)
  have hal0 : 0 ≤ al := ge_of_tendsto tA (ev0.mono fun t ht => (hcube t ht).2.2.2.2.1)
  -- the limit has no self: there the self would fall
  have hcl : cl = 0 := by
    unfold exoC at rC
    have hneg : α * al * (1 - cl) - γ * el < 0 := by
      have h1 : α * al * (1 - cl) ≤ α * a := by
        have := mul_le_mul_of_nonneg_left hala hα
        have := mul_nonneg (mul_nonneg hα hal0) hcl0
        nlinarith
      have h2 : γ * e ≤ γ * el := mul_le_mul_of_nonneg_left hele hγ
      have h4 : γ * (v - k) ≤ γ * e := mul_le_mul_of_nonneg_left hek hγ
      rw [ha] at h1
      nlinarith
    have : cl * (α * al * (1 - cl) - γ * el) = 0 := by linear_combination rC
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have hel0 : 0 < el := by linarith
  have hal' : al = 1 - el := by
    unfold exoA at rA
    rw [hcl, sub_zero, max_eq_left hel0.le] at rA
    have := (mul_eq_zero.1 rA).resolve_left hη.ne'
    linarith
  rw [hal'] at rE
  have hev := face_rest_eq β δ lam v el hδ hvL hel0 (by linarith) rE
  rw [hal', hev] at tA
  rw [hev] at tE
  rw [hcl] at tC
  exact ⟨tC, tE, tA⟩

/-! ## Letting go: down the order, and open -/

/-- If one path goes to the let-go rest and a second is below it in the order at some time T,
the second goes there too: it is squeezed between the first and the path from (0, 1, 0). -/
theorem letgo_le_at (α β γ δ η lam v c e a c' e' a' T : ℝ) (C E A C' E' A' : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1)
    (hvL : δ * v * (1 - v) = β * lam)
    (hp : IsPath α β γ δ η lam c e a C E A) (hp' : IsPath α β γ δ η lam c' e' a' C' E' A')
    (hx : Cube c e a) (hy : Cube c' e' a') (hT : 0 ≤ T)
    (hc : C T ≤ C' T) (he : E' T ≤ E T) (ha : A T ≤ A' T) (hg : GoesV v C' E' A') :
    GoesV v C E A := by
  have hL : 0 ≤ β * lam := by
    rw [← hvL]
    exact mul_nonneg (mul_nonneg hδ.le (by linarith)) (by linarith)
  have h01 : Cube 0 1 0 := ⟨le_rfl, zero_le_one, zero_le_one, le_rfl, le_rfl, zero_le_one⟩
  obtain ⟨Z₁, Z₂, Z₃, hz⟩ := path_of α β γ δ η lam 0 1 0 hα hγ hδ.le hη.le hL h01
  have hzV := bottom_goesV α β γ δ η lam v Z₁ Z₂ Z₃ hα hγ hδ hη hv1 hv2 hvL hz
  have hcx := stays_cube α β γ δ η lam c e a C E A hγ hη hL hp hx
  have hcy := stays_cube α β γ δ η lam c' e' a' C' E' A' hγ hη hL hp' hy
  have hsp := shift_path α β γ δ η lam c e a C E A hp T hT
  have hsp' := shift_path α β γ δ η lam c' e' a' C' E' A' hp' T hT
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hcx T hT
  have o1 := order_paths α β γ δ η lam 0 1 0 (C T) (E T) (A T) Z₁ Z₂ Z₃ _ _ _ hα hγ hδ.le hη hL
    hz hsp h01 ⟨x0, x1, x2, x3, x4, x5⟩ x0 x3 x4
  have o2 := order_paths α β γ δ η lam (C T) (E T) (A T) (C' T) (E' T) (A' T) _ _ _ _ _ _ hα hγ
    hδ.le hη hL hsp hsp' ⟨x0, x1, x2, x3, x4, x5⟩ (hcy T hT) hc he ha
  obtain ⟨g1, g2, g3⟩ := (goesV_shift_iff v C' E' A' T).2 hg
  obtain ⟨z1, z2, z3⟩ := hzV
  have ev0 : ∀ᶠ t : ℝ in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
  refine (goesV_shift_iff v C E A T).1 ⟨?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' z1 g1 (ev0.mono fun t ht => (o1 t ht).1)
      (ev0.mono fun t ht => (o2 t ht).1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' g2 z2 (ev0.mono fun t ht => (o2 t ht).2.1)
      (ev0.mono fun t ht => (o1 t ht).2.1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' z3 g3 (ev0.mono fun t ht => (o1 t ht).2.2)
      (ev0.mono fun t ht => (o2 t ht).2.2)

/-- A start below one that lets go lets go too. -/
theorem letgo_down (α β γ δ η lam v c e a c' e' a' : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (hx : Cube c e a) (hy : Cube c' e' a') (hc : c ≤ c') (he : e' ≤ e) (ha : a ≤ a')
    (hl : LetGo α β γ δ η lam v c' e' a') : LetGo α β γ δ η lam v c e a := by
  have hL : 0 ≤ β * lam := by
    rw [← hvL]
    exact mul_nonneg (mul_nonneg hδ.le (by linarith)) (by linarith)
  obtain ⟨C, E, A, hp⟩ := path_of α β γ δ η lam c e a hα hγ hδ.le hη.le hL hx
  obtain ⟨C', E', A', hp'⟩ := path_of α β γ δ η lam c' e' a' hα hγ hδ.le hη.le hL hy
  refine (letgo_iff_path α β γ δ η lam v c e a C E A hα hγ hδ.le hη hL hp hx).2 ?_
  exact letgo_le_at α β γ δ η lam v c e a c' e' a' 0 C E A C' E' A' hα hγ hδ hη hv1 hv2 hvL hp
    hp' hx hy le_rfl (by rw [hp.1, hp'.1]; exact hc) (by rw [hp.2.1, hp'.2.1]; exact he)
    (by rw [hp.2.2.1, hp'.2.2.1]; exact ha) (hl C' E' A' hp')

/-- A start that lets go has a whole neighbourhood in the cube that lets go. -/
theorem letgo_open (α β γ δ η lam v c e a : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (hμ : α * (1 - v) < γ * v) (hx : Cube c e a) (hl : LetGo α β γ δ η lam v c e a) :
    ∃ ε > 0, ∀ c' e' a', Cube c' e' a' → |c' - c| < ε → |e' - e| < ε → |a' - a| < ε →
      LetGo α β γ δ η lam v c' e' a' := by
  have hL : 0 ≤ β * lam := by
    rw [← hvL]
    exact mul_nonneg (mul_nonneg hδ.le (by linarith)) (by linarith)
  set μ := γ * v - α * (1 - v) with hμdef
  have hμ0 : 0 < μ := by linarith
  set k := min ((2 * v - 1) / 4) (μ / (2 * (α + γ + 1))) with hk
  have hk0 : 0 < k := lt_min (by linarith) (div_pos hμ0 (by linarith))
  have hk1 : 4 * k ≤ 2 * v - 1 := by
    have := min_le_left ((2 * v - 1) / 4) (μ / (2 * (α + γ + 1)))
    linarith
  have hk2 : k * (α + γ) < μ := by
    have h1 : k ≤ μ / (2 * (α + γ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith [mul_nonneg hk0.le hα, mul_nonneg hk0.le hγ]
  -- the down-way state P and its path to the let-go rest
  set cP := (2 * v - 1) * k / 2 with hcP
  set eP := v - 2 * (1 - v) * k with heP
  set aP := 1 - v + k with haP
  have hw : 0 < 2 * v - 1 := by linarith
  have hcP0 : 0 < cP := by rw [hcP]; nlinarith [mul_pos hw hk0]
  have hck : cP ≤ k / 2 := by
    rw [hcP]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - v by linarith) hk0.le]
  have hek : v - k ≤ eP := by
    rw [heP]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * v - 1 by linarith) hk0.le]
  have hP : Cube cP eP aP := ⟨hcP0.le, by linarith, by linarith,
    by rw [heP]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - v by linarith) hk0.le],
    by rw [haP]; linarith, by rw [haP]; linarith⟩
  obtain ⟨P₁, P₂, P₃, hpP⟩ := path_of α β γ δ η lam cP eP aP hα hγ hδ.le hη.le hL hP
  have hPV := top_goesV α β γ δ η lam v k P₁ P₂ P₃ hα hγ hδ hη hv2 hvL hk0 hk1 hk2 hpP
  -- the path from (c, e, a) gets well below P
  obtain ⟨C, E, A, hp⟩ := path_of α β γ δ η lam c e a hα hγ hδ.le hη.le hL hx
  obtain ⟨tC, tE, tA⟩ := hl C E A hp
  set m := min (cP / 2) (min ((v - eP) / 2) ((aP - (1 - v)) / 2)) with hm
  have hgapE : 0 < v - eP := by
    rw [heP]; nlinarith [mul_pos (show (0 : ℝ) < 1 - v by linarith) hk0]
  have hgapA : 0 < aP - (1 - v) := by rw [haP]; linarith
  have hm0 : 0 < m := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hm1 : m ≤ cP / 2 := min_le_left _ _
  have hm2 : m ≤ (v - eP) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ (aP - (1 - v)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (((tC.eventually (gt_mem_nhds (show (0 : ℝ) < m by linarith))).and
      (tE.eventually (lt_mem_nhds (show v - m < v by linarith)))).and
      ((tA.eventually (gt_mem_nhds (show 1 - v < 1 - v + m by linarith))).and
        (eventually_ge_atTop 0)))
  obtain ⟨⟨hCT, hET⟩, hAT, hT0⟩ := hT T le_rfl
  obtain ⟨ε, hε, hnear⟩ := near_at α β γ δ η lam c e a T m C E A hα hγ hδ.le hη hL hp hx hT0 hm0
  refine ⟨ε, hε, fun c' e' a' hy h1 h2 h3 => ?_⟩
  obtain ⟨C', E', A', hp'⟩ := path_of α β γ δ η lam c' e' a' hα hγ hδ.le hη.le hL hy
  obtain ⟨d1, d2, d3⟩ := hnear c' e' a' C' E' A' hy h1 h2 h3 hp'
  rw [abs_lt] at d1 d2 d3
  refine (letgo_iff_path α β γ δ η lam v c' e' a' C' E' A' hα hγ hδ.le hη hL hp' hy).2 ?_
  have hcy := stays_cube α β γ δ η lam c' e' a' C' E' A' hγ hη hL hp' hy T hT0
  have hsp := shift_path α β γ δ η lam c' e' a' C' E' A' hp' T hT0
  have hg := letgo_le_at α β γ δ η lam v (C' T) (E' T) (A' T) cP eP aP 0 _ _ _ P₁ P₂ P₃ hα hγ
    hδ hη hv1 hv2 hvL hsp hpP hcy hP le_rfl (by simp only [zero_add]; rw [hpP.1]; linarith)
    (by simp only [zero_add]; rw [hpP.2.1]; linarith)
    (by simp only [zero_add]; rw [hpP.2.2.1]; linarith) hPV
  exact (goesV_shift_iff v C' E' A' T).1 hg

/-! ## The let-go surface -/

/-- The let-go threshold: the largest self from which (c, e, a) lets go (0 if none does). -/
noncomputable def lg (α β γ δ η lam v e a : ℝ) : ℝ :=
  sSup ({c | 0 ≤ c ∧ c ≤ 1 ∧ LetGo α β γ δ η lam v c e a} ∪ {0})

theorem lg_set_bdd (α β γ δ η lam v e a : ℝ) :
    BddAbove ({c | 0 ≤ c ∧ c ≤ 1 ∧ LetGo α β γ δ η lam v c e a} ∪ {0}) :=
  ⟨1, fun x hx => by
    rcases hx with hx | hx
    · exact hx.2.1
    · rw [mem_singleton_iff.1 hx]; norm_num⟩

/-- The let-go threshold is in [0, 1]. -/
theorem lg_mem (α β γ δ η lam v e a : ℝ) :
    0 ≤ lg α β γ δ η lam v e a ∧ lg α β γ δ η lam v e a ≤ 1 := by
  constructor
  · exact le_csSup (lg_set_bdd α β γ δ η lam v e a) (Or.inr rfl)
  · refine csSup_le ⟨0, Or.inr rfl⟩ (fun x hx => ?_)
    rcases hx with hx | hx
    · exact hx.2.1
    · rw [mem_singleton_iff.1 hx]; norm_num

/-- Below the let-go threshold, a start lets go. -/
theorem letgo_of_lt (α β γ δ η lam v c e a : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (hx : Cube c e a) (hc : c < lg α β γ δ η lam v e a) : LetGo α β γ δ η lam v c e a := by
  obtain ⟨s, hs, hcs⟩ := exists_lt_of_lt_csSup ⟨0, Or.inr rfl⟩ hc
  rcases hs with ⟨hs0, hs1, hls⟩ | hs
  · obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
    exact letgo_down α β γ δ η lam v c e a s e a hα hγ hδ hη hv1 hv2 hvL
      ⟨x0, x1, x2, x3, x4, x5⟩ ⟨hs0, hs1, x2, x3, x4, x5⟩ hcs.le le_rfl le_rfl hls
  · rw [mem_singleton_iff.1 hs] at hcs
    linarith [hx.1]

/-- A start that lets go is at most the let-go threshold. -/
theorem le_lg_of_letgo (α β γ δ η lam v c e a : ℝ) (hx : Cube c e a)
    (hl : LetGo α β γ δ η lam v c e a) : c ≤ lg α β γ δ η lam v e a :=
  le_csSup (lg_set_bdd α β γ δ η lam v e a) (Or.inl ⟨hx.1, hx.2.1, hl⟩)

/-- **The let-go surface.** A start in the cube with c < 1 lets go exactly when its self is
below the let-go threshold. -/
theorem letgo_iff (α β γ δ η lam v c e a : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (hμ : α * (1 - v) < γ * v) (hx : Cube c e a) (hc1 : c < 1) :
    LetGo α β γ δ η lam v c e a ↔ c < lg α β γ δ η lam v e a := by
  constructor
  · intro hl
    obtain ⟨ε, hε, hnb⟩ := letgo_open α β γ δ η lam v c e a hα hγ hδ hη hv1 hv2 hvL hμ hx hl
    obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
    set c' := c + min ε (1 - c) / 2 with hc'
    have hm0 : 0 < min ε (1 - c) := lt_min hε (by linarith)
    have hm1 : min ε (1 - c) ≤ 1 - c := min_le_right _ _
    have hm2 : min ε (1 - c) ≤ ε := min_le_left _ _
    have hy : Cube c' e a := ⟨by linarith, by linarith, x2, x3, x4, x5⟩
    have hl' := hnb c' e a hy (by rw [abs_lt]; constructor <;> linarith) (by simp [hε])
      (by simp [hε])
    have := le_lg_of_letgo α β γ δ η lam v c' e a hy hl'
    linarith
  · exact letgo_of_lt α β γ δ η lam v c e a hα hγ hδ hη hv1 hv2 hvL hx

/-- The let-go threshold rises with the outside word. -/
theorem lg_mono_e (α β γ δ η lam v e e' a : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (he0 : 0 ≤ e) (hee : e ≤ e') (he1 : e' ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    lg α β γ δ η lam v e a ≤ lg α β γ δ η lam v e' a := by
  refine csSup_le_csSup (lg_set_bdd α β γ δ η lam v e' a) ⟨0, Or.inr rfl⟩ ?_
  intro x hx
  rcases hx with ⟨h0, h1, hl⟩ | hx
  · exact Or.inl ⟨h0, h1, letgo_down α β γ δ η lam v x e' a x e a hα hγ hδ hη hv1 hv2 hvL
      ⟨h0, h1, by linarith, he1, ha0, ha1⟩ ⟨h0, h1, he0, by linarith, ha0, ha1⟩ le_rfl hee le_rfl
      hl⟩
  · exact Or.inr hx

/-- The let-go threshold falls as wholeness rises. -/
theorem lg_anti_a (α β γ δ η lam v e a a' : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (haa : a ≤ a') (ha1 : a' ≤ 1) :
    lg α β γ δ η lam v e a' ≤ lg α β γ δ η lam v e a := by
  refine csSup_le_csSup (lg_set_bdd α β γ δ η lam v e a) ⟨0, Or.inr rfl⟩ ?_
  intro x hx
  rcases hx with ⟨h0, h1, hl⟩ | hx
  · exact Or.inl ⟨h0, h1, letgo_down α β γ δ η lam v x e a x e a' hα hγ hδ hη hv1 hv2 hvL
      ⟨h0, h1, he0, he1, ha0, by linarith⟩ ⟨h0, h1, he0, he1, by linarith, ha1⟩ le_rfl le_rfl haa
      hl⟩
  · exact Or.inr hx

/-- The let-go surface is on or under the threshold curve. -/
theorem lg_le_thr (α β γ δ η lam v e a : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    lg α β γ δ η lam v e a ≤ thr α β γ δ η lam e a := by
  have hL : 0 < β * lam := by
    rw [← hvL]
    exact mul_pos (mul_pos hδ (by linarith)) (by linarith)
  by_contra hgt
  push Not at hgt
  have ht0 := (thr_mem α β γ δ η lam e a).1
  have hl1 := (lg_mem α β γ δ η lam v e a).2
  set c := (thr α β γ δ η lam e a + lg α β γ δ η lam v e a) / 2 with hc
  have hx : Cube c e a := ⟨by linarith, by linarith, he0, he1, ha0, ha1⟩
  have hl := letgo_of_lt α β γ δ η lam v c e a hα.le hγ hδ hη hv1 hv2 hvL hx (by linarith)
  have hh := home_above α β γ δ η lam c e a hα.le hγ hδ.le hη hL.le he0 he1 ha0 ha1
    (by linarith) (by linarith)
  obtain ⟨C, E, A, hp⟩ := path_of α β γ δ η lam c e a hα.le hγ hδ.le hη.le hL.le hx
  exact not_both v C E A (hh C E A hp) (hl C E A hp)

/-- From below: near a point, the let-go threshold stays above anything below it there. -/
theorem lg_lower (α β γ δ η lam v e a s : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (hμ : α * (1 - v) < γ * v) (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hs : s < lg α β γ δ η lam v e a) :
    ∃ ε > 0, ∀ e' a', 0 ≤ e' → e' ≤ 1 → 0 ≤ a' → a' ≤ 1 → |e' - e| < ε → |a' - a| < ε →
      s < lg α β γ δ η lam v e' a' := by
  rcases lt_or_ge s 0 with hs0 | hs0
  · exact ⟨1, one_pos, fun e' a' _ _ _ _ _ _ =>
      lt_of_lt_of_le hs0 (lg_mem α β γ δ η lam v e' a').1⟩
  have hl1 := (lg_mem α β γ δ η lam v e a).2
  set c := (s + lg α β γ δ η lam v e a) / 2 with hc
  have hx : Cube c e a := ⟨by linarith, by linarith, he0, he1, ha0, ha1⟩
  have hl := letgo_of_lt α β γ δ η lam v c e a hα hγ hδ hη hv1 hv2 hvL hx (by linarith)
  obtain ⟨ε, hε, hnb⟩ := letgo_open α β γ δ η lam v c e a hα hγ hδ hη hv1 hv2 hvL hμ hx hl
  refine ⟨ε, hε, fun e' a' f0 f1 b0 b1 h1 h2 => ?_⟩
  have hy : Cube c e' a' := ⟨by linarith, by linarith, f0, f1, b0, b1⟩
  have hl' := hnb c e' a' hy (by simp [hε]) h1 h2
  have := (letgo_iff α β γ δ η lam v c e' a' hα hγ hδ hη hv1 hv2 hvL hμ hy (by linarith)).1 hl'
  linarith

/-- From above: near a point, the let-go threshold stays below anything above it there. -/
theorem lg_upper (α β γ δ η lam v e a s : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hs : lg α β γ δ η lam v e a < s) :
    ∃ ε > 0, ∀ e' a', 0 ≤ e' → e' ≤ 1 → 0 ≤ a' → a' ≤ 1 → |e' - e| < ε → |a' - a| < ε →
      lg α β γ δ η lam v e' a' < s := by
  have hL : 0 < β * lam := by
    rw [← hvL]
    exact mul_pos (mul_pos hδ (by linarith)) (by linarith)
  rcases lt_or_ge 1 s with hs1 | hs1
  · exact ⟨1, one_pos, fun e' a' _ _ _ _ _ _ =>
      lt_of_le_of_lt (lg_mem α β γ δ η lam v e' a').2 hs1⟩
  have hl0 := (lg_mem α β γ δ η lam v e a).1
  set θ := lg α β γ δ η lam v e a with hθ
  set c' := θ + (s - θ) / 3 with hc'
  set c := θ + 2 * (s - θ) / 3 with hc
  have hy : Cube c' e a := ⟨by linarith, by linarith, he0, he1, ha0, ha1⟩
  have hx : Cube c e a := ⟨by linarith, by linarith, he0, he1, ha0, ha1⟩
  obtain ⟨C', E', A', hp'⟩ := path_of α β γ δ η lam c' e a hα.le hγ hδ.le hη.le hL.le hy
  obtain ⟨C, E, A, hp⟩ := path_of α β γ δ η lam c e a hα.le hγ hδ.le hη.le hL.le hx
  have hnl : ¬ GoesV v C' E' A' := fun hg => by
    have hl := (letgo_iff_path α β γ δ η lam v c' e a C' E' A' hα.le hγ hδ.le hη hL.le hp' hy).2 hg
    have := le_lg_of_letgo α β γ δ η lam v c' e a hy hl
    linarith
  -- a start (c, e', a') that does not let go puts the threshold at most c
  have hfin : ∀ e' a', 0 ≤ e' → e' ≤ 1 → 0 ≤ a' → a' ≤ 1 →
      ¬ LetGo α β γ δ η lam v c e' a' → lg α β γ δ η lam v e' a' < s := by
    intro e' a' f0 f1 b0 b1 hn
    by_contra hge
    push Not at hge
    exact hn (letgo_of_lt α β γ δ η lam v c e' a' hα.le hγ hδ hη hv1 hv2 hvL
      ⟨by linarith, by linarith, f0, f1, b0, b1⟩ (by linarith))
  by_cases hcross : ∃ t₀, 0 ≤ t₀ ∧ C' t₀ < E' t₀
  · obtain ⟨t₀, ht₀, hct⟩ := hcross
    obtain ⟨T, hT, s1, s2, s3⟩ := strict_after α β γ δ η lam c' e a c e a t₀ C' E' A' C E A hα.le
      hγ hδ hη hL hp' hp hy hx (by linarith) le_rfl le_rfl ht₀ hct
    set m := min (C T - C' T) (min (E' T - E T) (A T - A' T)) with hm
    have hm0 : 0 < m := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hm1 : m ≤ C T - C' T := min_le_left _ _
    have hm2 : m ≤ E' T - E T := (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : m ≤ A T - A' T := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨ε, hε, hnear⟩ := near_at α β γ δ η lam c e a T m C E A hα.le hγ hδ.le hη hL.le hp
      hx hT hm0
    refine ⟨ε, hε, fun e' a' f0 f1 b0 b1 h1 h2 => ?_⟩
    have hz : Cube c e' a' := ⟨by linarith, by linarith, f0, f1, b0, b1⟩
    refine hfin e' a' f0 f1 b0 b1 (fun hl => ?_)
    obtain ⟨C'', E'', A'', hp''⟩ := path_of α β γ δ η lam c e' a' hα.le hγ hδ.le hη.le hL.le hz
    obtain ⟨d1, d2, d3⟩ := hnear c e' a' C'' E'' A'' hz (by simp [hε]) h1 h2 hp''
    rw [abs_lt] at d1 d2 d3
    exact hnl (letgo_le_at α β γ δ η lam v c' e a c e' a' T C' E' A' C'' E'' A'' hα.le hγ hδ hη
      hv1 hv2 hvL hp' hp'' hy hz hT (by linarith) (by linarith) (by linarith) (hl _ _ _ hp''))
  · push Not at hcross
    have hg := home_of_under α β γ δ η lam c' e a C' E' A' hα hγ hδ.le hη hL hp' hy
      (by linarith) hcross
    have hh' := (home_iff_path α β γ δ η lam c' e a C' E' A' hα.le hγ hδ.le hη hL.le hp' hy).2 hg
    have hh := home_up α β γ δ η lam c' e a c e a hα.le hγ hδ.le hη hL.le hy hx (by linarith)
      le_rfl le_rfl hh'
    obtain ⟨ε, hε, hnb⟩ := home_open α β γ δ η lam c e a hα hγ hδ.le hη hL hx hh
    refine ⟨ε, hε, fun e' a' f0 f1 b0 b1 h1 h2 => ?_⟩
    have hz : Cube c e' a' := ⟨by linarith, by linarith, f0, f1, b0, b1⟩
    refine hfin e' a' f0 f1 b0 b1 (fun hl => ?_)
    obtain ⟨C'', E'', A'', hp''⟩ := path_of α β γ δ η lam c e' a' hα.le hγ hδ.le hη.le hL.le hz
    exact not_both v C'' E'' A'' (hnb c e' a' hz (by simp [hε]) h1 h2 C'' E'' A'' hp'')
      (hl C'' E'' A'' hp'')

/-- **No jumps.** The let-go threshold is continuous on the whole square. -/
theorem lg_continuous (α β γ δ η lam v : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (hμ : α * (1 - v) < γ * v) :
    ContinuousOn (fun p : ℝ × ℝ => lg α β γ δ η lam v p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨⟨he0, he1⟩, ⟨ha0, ha1⟩⟩ := hp
  obtain ⟨ε₁, hε₁, h₁⟩ := lg_lower α β γ δ η lam v p.1 p.2 (lg α β γ δ η lam v p.1 p.2 - ε) hα.le
    hγ hδ hη hv1 hv2 hvL hμ he0 he1 ha0 ha1 (by linarith)
  obtain ⟨ε₂, hε₂, h₂⟩ := lg_upper α β γ δ η lam v p.1 p.2 (lg α β γ δ η lam v p.1 p.2 + ε) hα
    hγ hδ hη hv1 hv2 hvL he0 he1 ha0 ha1 (by linarith)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq hd => ?_⟩
  obtain ⟨⟨f0, f1⟩, ⟨b0, b1⟩⟩ := hq
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
  have d1 : |q.1 - p.1| < min ε₁ ε₂ := (le_max_left _ _).trans_lt hd
  have d2 : |q.2 - p.2| < min ε₁ ε₂ := (le_max_right _ _).trans_lt hd
  have l := h₁ q.1 q.2 f0 f1 b0 b1 (d1.trans_le (min_le_left _ _))
    (d2.trans_le (min_le_left _ _))
  have u := h₂ q.1 q.2 f0 f1 b0 b1 (d1.trans_le (min_le_right _ _))
    (d2.trans_le (min_le_right _ _))
  change dist (lg α β γ δ η lam v q.1 q.2) (lg α β γ δ η lam v p.1 p.2) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Three bands.** For a start in the cube with c < 1: it lets go exactly when c < lg; it
comes home exactly when c > thr; and it does neither exactly when lg ≤ c ≤ thr. -/
theorem three_bands (α β γ δ η lam v c e a : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (hμ : α * (1 - v) < γ * v) (hx : Cube c e a) (hc1 : c < 1) :
    (LetGo α β γ δ η lam v c e a ↔ c < lg α β γ δ η lam v e a) ∧
    (Home α β γ δ η lam c e a ↔ thr α β γ δ η lam e a < c) ∧
    (¬ LetGo α β γ δ η lam v c e a ∧ ¬ Home α β γ δ η lam c e a ↔
      lg α β γ δ η lam v e a ≤ c ∧ c ≤ thr α β γ δ η lam e a) := by
  have hL : 0 < β * lam := by
    rw [← hvL]
    exact mul_pos (mul_pos hδ (by linarith)) (by linarith)
  have h1 := letgo_iff α β γ δ η lam v c e a hα.le hγ hδ hη hv1 hv2 hvL hμ hx hc1
  have h2 := home_iff α β γ δ η lam c e a hα hγ hδ.le hη hL hx
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, not_lt, not_lt]

/-! ## The middle band is a real band: lasting Eclipses -/

/-- At the app's constants and a weak force (3/80 < βλ < 11/250), in the lasting Eclipse's box
the let-go surface is at most 0.73 and the threshold curve at least 0.77: a band of starts that
neither let go nor come home (Lasting.third_ending). -/
theorem band_thick_app (lam v e a : ℝ) (hlo : 3 / 80 < 27 * lam) (hhi : 27 * lam < 11 / 250)
    (he1 : 4339 / 4500 < e) (he2 : e < 4411 / 4500) (ha1 : 1319 / 1800 < a)
    (ha2 : a < 1481 / 1800) :
    lg 5 27 1 7 1 lam v e a ≤ 73 / 100 ∧ 77 / 100 ≤ thr 5 27 1 7 1 lam e a := by
  refine ⟨?_, thr_high_lasting lam e a hlo hhi he1 he2 ha1 ha2⟩
  refine csSup_le ⟨0, Or.inr rfl⟩ (fun x hx => ?_)
  rcases hx with ⟨h0, h1, hl⟩ | hx
  · by_contra hgt
    push Not at hgt
    set c := min x (75 / 100) with hc
    have hc1 : 73 / 100 < c := lt_min hgt (by norm_num)
    have hc2 : c ≤ x := min_le_left _ _
    have hc3 : c ≤ 75 / 100 := min_le_right _ _
    have hxc : Cube c e a := ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
    have hxx : Cube x e a := ⟨h0, h1, by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨C, E, A, hp⟩ := path_of 5 27 1 7 1 lam c e a (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) hxc
    obtain ⟨C', E', A', hp'⟩ := path_of 5 27 1 7 1 lam x e a (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) hxx
    -- the path from x lets go, and the one from c stays below it in the self
    have hgx := (hl C' E' A' hp').1
    have hord := order_paths 5 27 1 7 1 lam c e a x e a C E A C' E' A' (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) hp hp' hxc hxx hc2 le_rfl le_rfl
    have hcube := stays_cube 5 27 1 7 1 lam c e a C E A (by norm_num) (by norm_num)
      (by linarith) hp hxc
    have ev0 : ∀ᶠ t : ℝ in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
    have hgc : Tendsto C atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hgx (ev0.mono fun t ht => (hcube t ht).1)
      (ev0.mono fun t ht => (hord t ht).1)
    obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
    obtain ⟨-, -, hnot, -⟩ := Lasting.third_ending lam hlo hhi C E A hC hE hA
      (by rw [hC0]; exact hc1) (by rw [hC0]; linarith) (by rw [hE0]; exact he1)
      (by rw [hE0]; exact he2) (by rw [hA0]; exact ha1) (by rw [hA0]; exact ha2)
    exact hnot hgc
  · rw [mem_singleton_iff.1 hx]; norm_num

/-- For any constants above the line 8α² > 18αγ + 27γ², some force below λc has a point where
the let-go surface is strictly below the threshold curve: around the lasting Eclipse rest there
is a band of starts that neither let go nor come home (LastingAny.third_ending_any). -/
theorem band_thick_any (α β γ δ η : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hη : 0 < η) (h : 18 * α * γ + 27 * γ ^ 2 < 8 * α ^ 2) :
    ∃ lam e a : ℝ, 0 < lam ∧ β * lam * (α + γ) ^ 2 < δ * α * γ ∧ 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ a ∧
      a ≤ 1 ∧ ∀ v, lg α β γ δ η lam v e a < thr α β γ δ η lam e a := by
  obtain ⟨lam, c, e, r, hlam, hlc, hc, hce, he1, hr, hbox⟩ :=
    LastingAny.third_ending_any α β γ δ η hα hβ hγ hδ hη h
  have hL : 0 < β * lam := mul_pos hβ hlam
  refine ⟨lam, e, 1 - e + c, hlam, hlc, by linarith, he1.le, by linarith, by linarith,
    fun v => ?_⟩
  have hea : Cube c e (1 - e + c) := ⟨hc.le, by linarith, by linarith, he1.le, by linarith,
    by linarith⟩
  have ev0 : ∀ᶠ t : ℝ in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
  -- the let-go surface is at most c
  have hlg : lg α β γ δ η lam v e (1 - e + c) ≤ c := by
    refine csSup_le ⟨0, Or.inr rfl⟩ (fun x hx => ?_)
    rcases hx with ⟨h0, h1, hl⟩ | hx
    · by_contra hgt
      push Not at hgt
      have hxx : Cube x e (1 - e + c) := ⟨h0, h1, by linarith, he1.le, by linarith, by linarith⟩
      obtain ⟨C, E, A, hp⟩ := path_of α β γ δ η lam c e (1 - e + c) hα.le hγ.le hδ.le hη.le
        hL.le hea
      obtain ⟨C', E', A', hp'⟩ := path_of α β γ δ η lam x e (1 - e + c) hα.le hγ.le hδ.le hη.le
        hL.le hxx
      have hgx := (hl C' E' A' hp').1
      have hord := order_paths α β γ δ η lam c e (1 - e + c) x e (1 - e + c) C E A C' E' A'
        hα.le hγ.le hδ.le hη hL.le hp hp' hea hxx hgt.le le_rfl le_rfl
      have hcube := stays_cube α β γ δ η lam c e (1 - e + c) C E A hγ.le hη hL.le hp hea
      have hgc : Tendsto C atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hgx (ev0.mono fun t ht => (hcube t ht).1)
        (ev0.mono fun t ht => (hord t ht).1)
      obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
      obtain ⟨-, -, -, hnot, -⟩ := hbox C E A hC hE hA (by rw [hC0, sub_self, abs_zero]; exact hr)
        (by rw [hE0, sub_self, abs_zero]; exact hr) (by rw [hA0, sub_self, abs_zero]; exact hr)
      exact hnot hgc
    · rw [mem_singleton_iff.1 hx]
      exact hc.le
  -- the threshold curve is above c
  have hm0 : 0 < min r (1 - c) := lt_min hr (by linarith)
  have hm1 : min r (1 - c) ≤ r := min_le_left _ _
  have hm2 : min r (1 - c) ≤ 1 - c := min_le_right _ _
  have hthr : c + min r (1 - c) / 2 ≤ thr α β γ δ η lam e (1 - e + c) := by
    have hx1 : Cube (c + min r (1 - c) / 2) e (1 - e + c) := ⟨by linarith, by linarith,
      by linarith, he1.le, by linarith, by linarith⟩
    by_contra hlt
    push Not at hlt
    have hh := home_above α β γ δ η lam (c + min r (1 - c) / 2) e (1 - e + c) hα.le hγ.le hδ.le
      hη hL.le (by linarith) he1.le (by linarith) (by linarith) hlt (by linarith)
    obtain ⟨C, E, A, hp⟩ := path_of α β γ δ η lam (c + min r (1 - c) / 2) e (1 - e + c) hα.le
      hγ.le hδ.le hη.le hL.le hx1
    have hhome := (hh C E A hp).1
    obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
    obtain ⟨-, tC, -⟩ := hbox C E A hC hE hA
      (by rw [hC0, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
      (by rw [hE0, sub_self, abs_zero]; exact hr) (by rw [hA0, sub_self, abs_zero]; exact hr)
    have := tendsto_nhds_unique hhome tC
    linarith
  linarith

/-- Which forces: a let-go rest that traps (1/2 < v < 1, δv(1 − v) = βλ, α(1 − v) < γv)
exists for every 0 < βλ < δ/4 that is also below λc when α > γ. -/
theorem v_exists (α β γ δ lam : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hL : 0 < β * lam)
    (hq : 4 * (β * lam) < δ) (hlc : γ < α → β * lam * (α + γ) ^ 2 < δ * α * γ) :
    ∃ v, 1 / 2 < v ∧ v < 1 ∧ δ * v * (1 - v) = β * lam ∧ α * (1 - v) < γ * v := by
  have hq' : 0 < 1 - 4 * (β * lam) / δ := by
    rw [sub_pos, div_lt_one hδ]
    exact hq
  set s := Real.sqrt (1 - 4 * (β * lam) / δ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hq'
  have hs2 : s ^ 2 = 1 - 4 * (β * lam) / δ := Real.sq_sqrt hq'.le
  have hs2' : δ * s ^ 2 = δ - 4 * (β * lam) := by
    rw [hs2]
    field_simp
  have hs1 : s < 1 := by
    by_contra hge
    push Not at hge
    have h1 : 1 ≤ s ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le]
  refine ⟨(1 + s) / 2, by linarith, by linarith, by linear_combination (-1 / 4 : ℝ) * hs2', ?_⟩
  rcases le_or_gt α γ with hαγ | hαγ
  · have h1 : α * (1 - s) ≤ γ * (1 - s) := mul_le_mul_of_nonneg_right hαγ (by linarith)
    nlinarith [mul_pos hγ hs0]
  · have h1 := hlc hαγ
    have h2 : α - γ < s * (α + γ) := by
      by_contra hle
      push Not at hle
      have h3 : 0 ≤ s * (α + γ) := by positivity
      have h4 : (s * (α + γ)) ^ 2 ≤ (α - γ) ^ 2 := by nlinarith
      have h5 : δ * (s * (α + γ)) ^ 2 = (δ - 4 * (β * lam)) * (α + γ) ^ 2 := by
        rw [← hs2']
        ring
      nlinarith [mul_le_mul_of_nonneg_left h4 hδ.le]
    nlinarith

end Split
