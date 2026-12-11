import Return
import Lasting

/-!
# A lasting Eclipse lasts, for any constants

`Lasting.lean` proves, for any constants, that a resting Eclipse with R(C, E) < 0 has every
stability number with negative real part (`Lasting.eclipse_stable_of_neg`), and that such a rest
exists at some force exactly when 8α² > 18αγ + 27γ² (`Lasting.lasting_eclipse_iff`). Those are
statements about the straight-line part. The path-level third ending (`Lasting.third_ending`) was
proved only at the app's constants. This file proves it for every constant:

* `box_shrinks`: a box around a point whose faces are each pushed inward by at least s times
  their distance from it, at every size up to ε₀, is never left, and shrinks: the path stays
  inside the box of size ε₀ e^(−st).
* `push_vec`: at a resting Eclipse with R < 0 there is a positive weight v with the order-turned
  Jacobian sending it strictly below 0 in every row (the same v as `Lasting.eclipse_stable_of_neg`).
* `lasting_faces`: with that v, every face of the box (C, E, A) = rest ± εv is pushed inward
  (the equations are cooperative in the order C up, E down, A up, so on each face the push is
  weakest at one corner, and there it is ε times a row of Jv plus a term that only helps or is
  small).
* `lasting_attracts`: so EVERY lasting resting Eclipse, for any constants and any force,
  attracts a whole box of starts, which come to it at an exponential rate.
* `third_ending_any`: whenever 8α² > 18αγ + 27γ² (any δ, η, β > 0) some force below λc has a
  third ending at the level of paths: a box of starts whose paths settle at a resting Eclipse
  with C > 0 and E > C, so they never let go and never come home. Below that line no resting
  Eclipse is lasting (`Lasting.lasting_eclipse_iff`).
* `lasting_window`: and exactly which forces: above that line the forces with a lasting Eclipse
  form one open window lo < βλ < hi, with 0 ≤ lo and hi ≤ βλc. Along the branch of resting
  Eclipses, u = E − C, the self is cU(u), the force is lU(u) and R·(α(1 − u) + γ) = −P(u) for a
  cubic P (`on_branch`, `from_branch`); lU′ = −δP/den² (`lU_deriv`), so the force falls exactly
  where the rest is lasting; P(1) < 0 < P(3), so P is above 0 between any two points where it is
  (`cubic_mid`, Lagrange's formula), and the good points are one open stretch (`good_between`,
  `good_open`). The window's ends are the branch's two folds (or 0, when the outside word reaches 1
  first). At the app's constants it is 0 < λ < 7.6% of λc.
-/

namespace LastingAny

open Real Topology Filter Return

/-! ## A box whose faces push inward shrinks -/

/-- A box (c, e, a) ± ε(v₁, v₂, v₃) whose faces, at every size ε up to ε₀, are pushed inward at
least s ε vᵢ, is never left by a path that starts strictly inside the largest one, and it shrinks:
at time t the path is strictly inside the box of size ε₀ e^(−st). -/
theorem box_shrinks (α β γ δ η lam c e a v₁ v₂ v₃ ε₀ s : ℝ) (C E A : ℝ → ℝ)
    (hε₀ : 0 < ε₀) (hs : 0 ≤ s)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hface : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x y z, |x - c| ≤ ε * v₁ → |y - e| ≤ ε * v₂ →
      |z - a| ≤ ε * v₃ →
      (x = c + ε * v₁ → exoC α γ x y z < -(s * ε * v₁)) ∧
      (x = c - ε * v₁ → s * ε * v₁ < exoC α γ x y z) ∧
      (y = e + ε * v₂ → exoE β δ lam y z < -(s * ε * v₂)) ∧
      (y = e - ε * v₂ → s * ε * v₂ < exoE β δ lam y z) ∧
      (z = a + ε * v₃ → exoA η x y z < -(s * ε * v₃)) ∧
      (z = a - ε * v₃ → s * ε * v₃ < exoA η x y z))
    (h0C : |C 0 - c| < ε₀ * v₁) (h0E : |E 0 - e| < ε₀ * v₂) (h0A : |A 0 - a| < ε₀ * v₃) :
    ∀ t, 0 ≤ t → |C t - c| < ε₀ * exp (-s * t) * v₁ ∧ |E t - e| < ε₀ * exp (-s * t) * v₂ ∧
      |A t - a| < ε₀ * exp (-s * t) * v₃ := by
  set r : ℝ → ℝ := fun t => ε₀ * exp (-s * t) with hr
  have hrd : ∀ t, HasDerivAt r (-s * r t) t := by
    intro t
    have h1 : HasDerivAt (fun t => -s * t) (-s) t := by
      simpa using (hasDerivAt_id t).const_mul (-s)
    have h2 := (h1.exp).const_mul ε₀
    convert h2 using 1
    simp only [hr]
    ring
  have hrpos : ∀ t, 0 < r t := fun t => mul_pos hε₀ (exp_pos _)
  have hr0 : r 0 = ε₀ := by simp [hr]
  let fC : ℝ → ℝ := fun t => exoC α γ (C t) (E t) (A t)
  let fE : ℝ → ℝ := fun t => exoE β δ lam (E t) (A t)
  let fA : ℝ → ℝ := fun t => exoA η (C t) (E t) (A t)
  let g : Fin 6 → ℝ → ℝ := ![fun t => r t * v₁ - (C t - c), fun t => r t * v₁ + (C t - c),
    fun t => r t * v₂ - (E t - e), fun t => r t * v₂ + (E t - e),
    fun t => r t * v₃ - (A t - a), fun t => r t * v₃ + (A t - a)]
  let g' : Fin 6 → ℝ → ℝ := ![fun t => -s * r t * v₁ - fC t, fun t => -s * r t * v₁ + fC t,
    fun t => -s * r t * v₂ - fE t, fun t => -s * r t * v₂ + fE t,
    fun t => -s * r t * v₃ - fA t, fun t => -s * r t * v₃ + fA t]
  have hd : ∀ i t, 0 ≤ t → HasDerivAt (g i) (g' i t) t := by
    intro i t ht
    fin_cases i
    · exact ((hrd t).mul_const v₁).sub ((hC t ht).sub_const c)
    · exact ((hrd t).mul_const v₁).add ((hC t ht).sub_const c)
    · exact ((hrd t).mul_const v₂).sub ((hE t ht).sub_const e)
    · exact ((hrd t).mul_const v₂).add ((hE t ht).sub_const e)
    · exact ((hrd t).mul_const v₃).sub ((hA t ht).sub_const a)
    · exact ((hrd t).mul_const v₃).add ((hA t ht).sub_const a)
  have h0 : ∀ i, 0 < g i 0 := by
    intro i
    have a1 := abs_lt.1 h0C
    have a2 := abs_lt.1 h0E
    have a3 := abs_lt.1 h0A
    fin_cases i
    · change 0 < r 0 * v₁ - (C 0 - c)
      rw [hr0]
      linarith
    · change 0 < r 0 * v₁ + (C 0 - c)
      rw [hr0]
      linarith
    · change 0 < r 0 * v₂ - (E 0 - e)
      rw [hr0]
      linarith
    · change 0 < r 0 * v₂ + (E 0 - e)
      rw [hr0]
      linarith
    · change 0 < r 0 * v₃ - (A 0 - a)
      rw [hr0]
      linarith
    · change 0 < r 0 * v₃ + (A 0 - a)
      rw [hr0]
      linarith
  have hpush : ∀ t, 0 ≤ t → (∀ i, 0 ≤ g i t) → ∀ i, g i t = 0 → 0 < g' i t := by
    intro t ht hall i hi
    have b0 : 0 ≤ r t * v₁ - (C t - c) := hall 0
    have b1 : 0 ≤ r t * v₁ + (C t - c) := hall 1
    have b2 : 0 ≤ r t * v₂ - (E t - e) := hall 2
    have b3 : 0 ≤ r t * v₂ + (E t - e) := hall 3
    have b4 : 0 ≤ r t * v₃ - (A t - a) := hall 4
    have b5 : 0 ≤ r t * v₃ + (A t - a) := hall 5
    have hrt : r t ≤ ε₀ := by
      simp only [hr]
      have : exp (-s * t) ≤ 1 := by
        rw [exp_le_one_iff]
        nlinarith
      nlinarith
    have hF := hface (r t) (hrpos t) hrt (C t) (E t) (A t)
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hF
    fin_cases i
    · change r t * v₁ - (C t - c) = 0 at hi
      have := f1 (by linarith)
      change 0 < -s * r t * v₁ - exoC α γ (C t) (E t) (A t)
      linarith
    · change r t * v₁ + (C t - c) = 0 at hi
      have := f2 (by linarith)
      change 0 < -s * r t * v₁ + exoC α γ (C t) (E t) (A t)
      linarith
    · change r t * v₂ - (E t - e) = 0 at hi
      have := f3 (by linarith)
      change 0 < -s * r t * v₂ - exoE β δ lam (E t) (A t)
      linarith
    · change r t * v₂ + (E t - e) = 0 at hi
      have := f4 (by linarith)
      change 0 < -s * r t * v₂ + exoE β δ lam (E t) (A t)
      linarith
    · change r t * v₃ - (A t - a) = 0 at hi
      have := f5 (by linarith)
      change 0 < -s * r t * v₃ - exoA η (C t) (E t) (A t)
      linarith
    · change r t * v₃ + (A t - a) = 0 at hi
      have := f6 (by linarith)
      change 0 < -s * r t * v₃ + exoA η (C t) (E t) (A t)
      linarith
  intro t ht
  have hb := Lasting.barrierN g g' hd h0 hpush t ht
  have b0 : 0 < r t * v₁ - (C t - c) := hb 0
  have b1 : 0 < r t * v₁ + (C t - c) := hb 1
  have b2 : 0 < r t * v₂ - (E t - e) := hb 2
  have b3 : 0 < r t * v₂ + (E t - e) := hb 3
  have b4 : 0 < r t * v₃ - (A t - a) := hb 4
  have b5 : 0 < r t * v₃ + (A t - a) := hb 5
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩,
    abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-! ## The push at a lasting rest -/

/-- At a resting Eclipse with R(C, E) < 0 there is a positive weight v that the order-turned
Jacobian sends strictly below 0 in every row: written row by row with C and δE taken out, the
self row −α(1 − E + C)v₁ + γv₂ + α(1 − C)v₃ is below 0, the word row has (1 − E)v₃ < (E − C)v₂,
and the wholeness row has v₁ + v₂ < v₃. (The weight of `Lasting.eclipse_stable_of_neg`.) -/
theorem push_vec (α γ δ η C E : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η)
    (hC : 0 < C) (hCE : C < E) (hE1 : E < 1) (hR : Transition.detR α γ C E < 0) :
    ∃ v₁ v₂ v₃ : ℝ, 0 < v₁ ∧ 0 < v₂ ∧ 0 < v₃ ∧
      -(α * (1 - E + C)) * v₁ + γ * v₂ + α * (1 - C) * v₃ < 0 ∧
      (1 - E) * v₃ < (E - C) * v₂ ∧ v₁ + v₂ < v₃ := by
  obtain ⟨hq, hp⟩ := Lasting.detR_neg_bounds α γ C E hα hγ hC hCE hE1 hR
  set p := α * (1 - E + C) * C with hpdef
  set q := δ * (E - C) * E with hqdef
  set k := δ * E * (1 - E) with hkdef
  set gC := γ * C with hgCdef
  set aC1 := α * C * (1 - C) with haC1def
  have hE0 : 0 < E := by linarith
  have hp0 : 0 < p := by
    have : 0 < 1 - E + C := by linarith
    positivity
  have hk0 : 0 < k := by
    have : 0 < 1 - E := by linarith
    positivity
  have hgC : 0 < gC := by positivity
  have haC1 : 0 < aC1 := by
    have : 0 < 1 - C := by linarith
    positivity
  have hqk : k < q := by
    have : 0 < δ * E * (2 * E - C - 1) := by
      have : 0 < 2 * E - C - 1 := by linarith
      positivity
    have e : q - k = δ * E * (2 * E - C - 1) := by ring
    linarith
  have hpa : aC1 < p := by
    have : 0 < α * C * (2 * C - E) := by
      have : 0 < 2 * C - E := by linarith
      positivity
    have e : p - aC1 = α * C * (2 * C - E) := by ring
    linarith
  set D := η * (p * q - aC1 * q - gC * k - k * p) with hD
  have hDpos : 0 < D := by
    have e : D = -(C * E * δ * η * Transition.detR α γ C E) := by
      rw [hD]
      unfold Transition.detR
      ring
    rw [e]
    have : 0 < C * E * δ * η := by positivity
    nlinarith
  have hq0 : 0 < q := by linarith
  set v₁ := aC1 * η + aC1 * q + η * gC + η * (q - k) + gC * k with hv1
  set v₂ := η * (k + (p - aC1)) + k * p with hv2
  set v₃ := η * gC + η * p + η * q + p * q with hv3
  have r1 : -p * v₁ + gC * v₂ + aC1 * v₃ < 0 := by simp only [hv1, hv2, hv3]; nlinarith
  have r2 : -q * v₂ + k * v₃ < 0 := by simp only [hv2, hv3]; nlinarith
  have r3 : η * v₁ + η * v₂ - η * v₃ < 0 := by simp only [hv1, hv2, hv3]; nlinarith
  refine ⟨v₁, v₂, v₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < q - k := by linarith
    positivity
  · have : 0 < p - aC1 := by linarith
    positivity
  · positivity
  · have e : -p * v₁ + gC * v₂ + aC1 * v₃
        = C * (-(α * (1 - E + C)) * v₁ + γ * v₂ + α * (1 - C) * v₃) := by
      rw [hpdef, hgCdef, haC1def]; ring
    rw [e] at r1
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hC.le h]
  · have e : -q * v₂ + k * v₃ = δ * E * ((1 - E) * v₃ - (E - C) * v₂) := by
      rw [hqdef, hkdef]; ring
    rw [e] at r2
    have hδE : 0 < δ * E := by positivity
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hδE.le (sub_nonneg.2 h)]
  · nlinarith

/-! ## The faces of the box around a lasting rest -/

/-- Around a resting Eclipse (c, e, a = 1 − e + c) with a weight v as in `push_vec`, every face
of the box rest ± εv is pushed inward by at least s ε vᵢ, for every size ε up to some ε₀ > 0 and
one rate s > 0. -/
theorem lasting_faces (α β γ δ η lam c e v₁ v₂ v₃ : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ)
    (hη : 0 < η) (hc : 0 < c) (hce : c < e) (he1 : e < 1)
    (hrestC : α * (1 - (e - c)) * (1 - c) = γ * e) (hrestE : δ * (e - c) * (1 - e) = β * lam)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    (hr1 : -(α * (1 - e + c)) * v₁ + γ * v₂ + α * (1 - c) * v₃ < 0)
    (hr2 : (1 - e) * v₃ < (e - c) * v₂) (hr3 : v₁ + v₂ < v₃) :
    ∃ ε₀ s : ℝ, 0 < ε₀ ∧ 0 < s ∧ ε₀ * v₁ ≤ c / 2 ∧ ε₀ * v₁ + ε₀ * v₂ ≤ (e - c) / 2 ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x y z, |x - c| ≤ ε * v₁ → |y - e| ≤ ε * v₂ →
        |z - (1 - e + c)| ≤ ε * v₃ →
        (x = c + ε * v₁ → exoC α γ x y z < -(s * ε * v₁)) ∧
        (x = c - ε * v₁ → s * ε * v₁ < exoC α γ x y z) ∧
        (y = e + ε * v₂ → exoE β δ lam y z < -(s * ε * v₂)) ∧
        (y = e - ε * v₂ → s * ε * v₂ < exoE β δ lam y z) ∧
        (z = (1 - e + c) + ε * v₃ → exoA η x y z < -(s * ε * v₃)) ∧
        (z = (1 - e + c) - ε * v₃ → s * ε * v₃ < exoA η x y z) := by
  set b₁ := α * (1 - e + c) * v₁ - γ * v₂ - α * (1 - c) * v₃ with hb₁
  set b₂ := (e - c) * v₂ - (1 - e) * v₃ with hb₂
  set b₃ := v₃ - v₁ - v₂ with hb₃
  have hb₁0 : 0 < b₁ := by rw [hb₁]; linarith
  have hb₂0 : 0 < b₂ := by rw [hb₂]; linarith
  have hb₃0 : 0 < b₃ := by rw [hb₃]; linarith
  have hrC : α * (1 - e + c) * (1 - c) = γ * e := by rw [← hrestC]; ring
  have hrE : δ * (1 - (1 - e + c)) * (1 - e) = β * lam := by rw [← hrestE]; ring
  have h1c : 0 < 1 - c := by linarith
  have h1e : 0 < 1 - e := by linarith
  have hec : 0 < e - c := by linarith
  have he0 : 0 < e := by linarith
  have hv13 : 0 < α * v₁ * v₃ := by positivity
  have hv23 : 0 < v₂ * v₃ := by positivity
  have hv12 : 0 < v₁ + v₂ := by linarith
  set ε₀ := min (min (min (c / (2 * v₁)) ((1 - c) / (2 * v₁)))
      (min (b₁ / (2 * (α * v₁ * v₃))) (e / (2 * v₂))))
    (min (min (b₂ / (2 * (v₂ * v₃))) ((1 - e) / (2 * v₂))) ((e - c) / (2 * (v₁ + v₂))))
    with hε₀
  set s := min (min (c * b₁ / (8 * v₁)) (e * δ * b₂ / (8 * v₂))) (η * b₃ / (2 * v₃)) with hs
  have hε₀pos : 0 < ε₀ := by
    rw [hε₀]
    refine lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) (lt_min (lt_min ?_ ?_) ?_) <;>
      positivity
  have hspos : 0 < s := by
    rw [hs]
    refine lt_min (lt_min ?_ ?_) ?_ <;> positivity
  have hs1 : s * v₁ ≤ c * b₁ / 8 := by
    have h : s ≤ c * b₁ / (8 * v₁) := (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hs2 : s * v₂ ≤ e * δ * b₂ / 8 := by
    have h : s ≤ e * δ * b₂ / (8 * v₂) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hs3 : s * v₃ ≤ η * b₃ / 2 := by
    have h : s ≤ η * b₃ / (2 * v₃) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have q1 : ε₀ * v₁ ≤ c / 2 := by
    have h : ε₀ ≤ c / (2 * v₁) :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have q7 : ε₀ * v₁ + ε₀ * v₂ ≤ (e - c) / 2 := by
    have h : ε₀ ≤ (e - c) / (2 * (v₁ + v₂)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨ε₀, s, hε₀pos, hspos, q1, q7, ?_⟩
  intro ε hε hεle x y z hx hy hz
  have k1 : ε * v₁ ≤ c / 2 := by
    have h : ε ≤ c / (2 * v₁) :=
      hεle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have k2 : ε * v₁ ≤ (1 - c) / 2 := by
    have h : ε ≤ (1 - c) / (2 * v₁) :=
      hεle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have k3 : ε * (α * v₁ * v₃) ≤ b₁ / 2 := by
    have h : ε ≤ b₁ / (2 * (α * v₁ * v₃)) :=
      hεle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have k4 : ε * v₂ ≤ e / 2 := by
    have h : ε ≤ e / (2 * v₂) :=
      hεle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have k5 : ε * (v₂ * v₃) ≤ b₂ / 2 := by
    have h : ε ≤ b₂ / (2 * (v₂ * v₃)) :=
      hεle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have k6 : ε * v₂ ≤ (1 - e) / 2 := by
    have h : ε ≤ (1 - e) / (2 * v₂) :=
      hεle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have k7 : ε * (v₁ + v₂) ≤ (e - c) / 2 := by
    have h : ε ≤ (e - c) / (2 * (v₁ + v₂)) :=
      hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith [mul_add ε v₁ v₂]
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have hεv₁ : 0 < ε * v₁ := by positivity
  have hεv₂ : 0 < ε * v₂ := by positivity
  have hεv₃ : 0 < ε * v₃ := by positivity
  have hCdef : exoC α γ x y z = x * (α * z * (1 - x) - γ * y) := by unfold exoC; ring
  have hEdef : exoE β δ lam y z = y * (-(β * lam) + δ * (1 - z) * (1 - y)) := by
    unfold exoE; ring
  have hsε1 : s * ε * v₁ < ε * (c * b₁) / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hs1 hε.le
    have h2 : 0 < ε * (c * b₁) := by positivity
    have e1 : s * ε * v₁ = ε * (s * v₁) := by ring
    have e2 : ε * (c * b₁ / 8) = ε * (c * b₁) / 8 := by ring
    linarith
  have hsε2 : s * ε * v₂ < ε * (e * δ * b₂) / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hs2 hε.le
    have h2 : 0 < ε * (e * δ * b₂) := by positivity
    have e1 : s * ε * v₂ = ε * (s * v₂) := by ring
    have e2 : ε * (e * δ * b₂ / 8) = ε * (e * δ * b₂) / 8 := by ring
    linarith
  have hsε3 : s * ε * v₃ < ε * (η * b₃) := by
    have h1 := mul_le_mul_of_nonneg_left hs3 hε.le
    have h2 : 0 < ε * (η * b₃) := by positivity
    have e1 : s * ε * v₃ = ε * (s * v₃) := by ring
    have e2 : ε * (η * b₃ / 2) = ε * (η * b₃) / 2 := by ring
    linarith
  have hεεC : 0 ≤ ε * (ε * (α * v₁ * v₃)) := by positivity
  have hεεE : 0 ≤ δ * (ε * (ε * (v₂ * v₃))) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the upper C face
    intro hxe
    have h1x : 0 ≤ 1 - x := by linarith
    have hz' : α * z * (1 - x) ≤ α * ((1 - e + c) + ε * v₃) * (1 - x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hα.le) h1x
    have hy' : γ * (e - ε * v₂) ≤ γ * y := mul_le_mul_of_nonneg_left (by linarith) hγ.le
    have hexp : α * ((1 - e + c) + ε * v₃) * (1 - x) - γ * (e - ε * v₂)
        = -(ε * b₁) - ε * (ε * (α * v₁ * v₃)) := by
      rw [hxe, hb₁]; linear_combination hrC
    have hin : α * z * (1 - x) - γ * y ≤ -(ε * b₁) := by linarith
    have hI : α * z * (1 - x) - γ * y ≤ 0 := by
      have : 0 ≤ ε * b₁ := by positivity
      linarith
    have h2 := mul_le_mul_of_nonpos_right (show c ≤ x by linarith) hI
    have h3 := mul_le_mul_of_nonneg_left hin hc.le
    have e3 : c * -(ε * b₁) = -(ε * (c * b₁)) := by ring
    rw [hCdef]
    have : 0 < ε * (c * b₁) := by positivity
    linarith
  · -- the lower C face
    intro hxe
    have h1x : 0 ≤ 1 - x := by linarith
    have hz' : α * ((1 - e + c) - ε * v₃) * (1 - x) ≤ α * z * (1 - x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hα.le) h1x
    have hy' : γ * y ≤ γ * (e + ε * v₂) := mul_le_mul_of_nonneg_left (by linarith) hγ.le
    have hexp : α * ((1 - e + c) - ε * v₃) * (1 - x) - γ * (e + ε * v₂)
        = ε * b₁ - ε * (ε * (α * v₁ * v₃)) := by
      rw [hxe, hb₁]; linear_combination hrC
    have hk3 : ε * (ε * (α * v₁ * v₃)) ≤ ε * (b₁ / 2) := mul_le_mul_of_nonneg_left k3 hε.le
    have e4 : ε * (b₁ / 2) = ε * b₁ / 2 := by ring
    have hin : ε * b₁ / 2 ≤ α * z * (1 - x) - γ * y := by linarith
    have hpos : 0 ≤ ε * b₁ / 2 := by positivity
    have h2 := mul_le_mul (show c / 2 ≤ x by linarith) hin hpos (by linarith)
    have e3 : c / 2 * (ε * b₁ / 2) = ε * (c * b₁) / 4 := by ring
    rw [hCdef]
    linarith
  · -- the upper E face (outside word high)
    intro hye
    have h1y : 0 ≤ 1 - y := by linarith
    have hz' : δ * (1 - z) * (1 - y) ≤ δ * (1 - (1 - e + c) + ε * v₃) * (1 - y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hδ.le) h1y
    have hexp : -(β * lam) + δ * (1 - (1 - e + c) + ε * v₃) * (1 - y)
        = -(δ * ε * b₂) - δ * (ε * (ε * (v₂ * v₃))) := by
      rw [hye, hb₂]; linear_combination hrE
    have hin : -(β * lam) + δ * (1 - z) * (1 - y) ≤ -(δ * ε * b₂) := by linarith
    have hI : -(β * lam) + δ * (1 - z) * (1 - y) ≤ 0 := by
      have : 0 ≤ δ * ε * b₂ := by positivity
      linarith
    have h2 := mul_le_mul_of_nonpos_right (show e ≤ y by linarith) hI
    have h3 := mul_le_mul_of_nonneg_left hin he0.le
    have e3 : e * -(δ * ε * b₂) = -(ε * (e * δ * b₂)) := by ring
    rw [hEdef]
    have : 0 < ε * (e * δ * b₂) := by positivity
    linarith
  · -- the lower E face
    intro hye
    have h1y : 0 ≤ 1 - y := by linarith
    have hz' : δ * (1 - (1 - e + c) - ε * v₃) * (1 - y) ≤ δ * (1 - z) * (1 - y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hδ.le) h1y
    have hexp : -(β * lam) + δ * (1 - (1 - e + c) - ε * v₃) * (1 - y)
        = δ * ε * b₂ - δ * (ε * (ε * (v₂ * v₃))) := by
      rw [hye, hb₂]; linear_combination hrE
    have hk5 : δ * (ε * (ε * (v₂ * v₃))) ≤ δ * (ε * (b₂ / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k5 hε.le) hδ.le
    have e4 : δ * (ε * (b₂ / 2)) = δ * ε * b₂ / 2 := by ring
    have hin : δ * ε * b₂ / 2 ≤ -(β * lam) + δ * (1 - z) * (1 - y) := by linarith
    have hpos : 0 ≤ δ * ε * b₂ / 2 := by positivity
    have h2 := mul_le_mul (show e / 2 ≤ y by linarith) hin hpos (by linarith)
    have e3 : e / 2 * (δ * ε * b₂ / 2) = ε * (e * δ * b₂) / 4 := by ring
    rw [hEdef]
    linarith
  · -- the upper A face
    intro hze
    have hm : y - x ≤ max (y - x) 0 := le_max_left _ _
    unfold exoA
    have h1 : 1 - max (y - x) 0 - z ≤ -(ε * b₃) := by
      rw [hze, hb₃]
      linarith [mul_add ε v₁ v₂, mul_sub ε v₃ v₁, mul_sub ε (v₃ - v₁) v₂]
    have h2 := mul_le_mul_of_nonneg_left h1 hη.le
    have e3 : η * -(ε * b₃) = -(ε * (η * b₃)) := by ring
    linarith
  · -- the lower A face
    intro hze
    have hyx : 0 ≤ y - x := by linarith [mul_add ε v₁ v₂]
    have hm : max (y - x) 0 = y - x := max_eq_left hyx
    unfold exoA
    rw [hm]
    have h1 : ε * b₃ ≤ 1 - (y - x) - z := by
      rw [hze, hb₃]
      linarith [mul_add ε v₁ v₂, mul_sub ε v₃ v₁, mul_sub ε (v₃ - v₁) v₂]
    have h2 := mul_le_mul_of_nonneg_left h1 hη.le
    have e3 : η * (ε * b₃) = ε * (η * b₃) := by ring
    linarith

/-! ## Every lasting rest attracts a box of starts -/

/-- A bound K e^(−st) with s > 0 makes a function tend to its centre. -/
theorem tendsto_of_exp_bound (f : ℝ → ℝ) (L K s : ℝ) (hs : 0 < s)
    (h : ∀ t, 0 ≤ t → |f t - L| ≤ K * exp (-s * t)) : Tendsto f atTop (𝓝 L) := by
  have h1 : Tendsto (fun t : ℝ => -s * t) atTop atBot := by
    have := (tendsto_id.const_mul_atTop hs).comp (tendsto_id (α := ℝ))
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hs) |>.congr
      (fun t => by simp [neg_mul])
  have h2 : Tendsto (fun t : ℝ => K * exp (-s * t)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp h1).const_mul K
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h2
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_eq_abs]
  exact h t ht

/-- EVERY LASTING REST LASTS, for any constants and any force: a resting Eclipse
(0 < c < e < 1, A = 1 − e + c) with R(c, e) < 0 has a box of starts around it, of half-width
r > 0, whose paths all stay within K e^(−st) of it, keep their self above c/2 and their outside
word above their self by (e − c)/2, and settle at it. -/
theorem lasting_attracts (α β γ δ η lam c e : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ)
    (hη : 0 < η) (hc : 0 < c) (hce : c < e) (he1 : e < 1)
    (hrestC : α * (1 - (e - c)) * (1 - c) = γ * e) (hrestE : δ * (e - c) * (1 - e) = β * lam)
    (hR : Transition.detR α γ c e < 0) :
    ∃ r s K : ℝ, 0 < r ∧ 0 < s ∧ 0 < K ∧ ∀ C E A : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t) →
      |C 0 - c| < r → |E 0 - e| < r → |A 0 - (1 - e + c)| < r →
      (∀ t, 0 ≤ t → |C t - c| ≤ K * exp (-s * t) ∧ |E t - e| ≤ K * exp (-s * t) ∧
        |A t - (1 - e + c)| ≤ K * exp (-s * t) ∧ c / 2 < C t ∧ C t + (e - c) / 2 < E t) ∧
      Tendsto C atTop (𝓝 c) ∧ Tendsto E atTop (𝓝 e) ∧ Tendsto A atTop (𝓝 (1 - e + c)) := by
  obtain ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, hr1, hr2, hr3⟩ :=
    push_vec α γ δ η c e hα hγ hδ hη hc hce he1 hR
  obtain ⟨ε₀, s, hε₀, hs, q1, q7, hface⟩ :=
    lasting_faces α β γ δ η lam c e v₁ v₂ v₃ hα hγ hδ hη hc hce he1 hrestC hrestE hv₁ hv₂ hv₃
      hr1 hr2 hr3
  set m := min v₁ (min v₂ v₃) with hm
  set M := max v₁ (max v₂ v₃) with hM
  have hm0 : 0 < m := lt_min hv₁ (lt_min hv₂ hv₃)
  have hm1 : m ≤ v₁ := min_le_left _ _
  have hm2 : m ≤ v₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ v₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hM1 : v₁ ≤ M := le_max_left _ _
  have hM2 : v₂ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : v₃ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ε₀ * m, s, ε₀ * M, mul_pos hε₀ hm0, hs, mul_pos hε₀ (hv₁.trans_le hM1), ?_⟩
  intro C E A hC hE hA h0C h0E h0A
  have hb := box_shrinks α β γ δ η lam c e (1 - e + c) v₁ v₂ v₃ ε₀ s C E A hε₀ hs.le
    hC hE hA hface (h0C.trans_le (mul_le_mul_of_nonneg_left hm1 hε₀.le))
    (h0E.trans_le (mul_le_mul_of_nonneg_left hm2 hε₀.le))
    (h0A.trans_le (mul_le_mul_of_nonneg_left hm3 hε₀.le))
  have key : ∀ t, 0 ≤ t → |C t - c| ≤ ε₀ * M * exp (-s * t) ∧ |E t - e| ≤ ε₀ * M * exp (-s * t) ∧
      |A t - (1 - e + c)| ≤ ε₀ * M * exp (-s * t) ∧ c / 2 < C t ∧ C t + (e - c) / 2 < E t := by
    intro t ht
    obtain ⟨b1, b2, b3⟩ := hb t ht
    have hx : 0 < exp (-s * t) := exp_pos _
    have hx1 : exp (-s * t) ≤ 1 := by
      rw [exp_le_one_iff]
      nlinarith
    have w : ∀ v, v ≤ M → ε₀ * exp (-s * t) * v ≤ ε₀ * M * exp (-s * t) := by
      intro v hv
      have : 0 ≤ ε₀ * exp (-s * t) := by positivity
      nlinarith
    obtain ⟨c1, c2⟩ := abs_lt.1 b1
    obtain ⟨e1, e2⟩ := abs_lt.1 b2
    have hC1 : ε₀ * exp (-s * t) * v₁ ≤ ε₀ * v₁ := by
      have : 0 ≤ ε₀ * v₁ := by positivity
      nlinarith
    have hE1 : ε₀ * exp (-s * t) * v₂ ≤ ε₀ * v₂ := by
      have : 0 ≤ ε₀ * v₂ := by positivity
      nlinarith
    refine ⟨b1.le.trans (w v₁ hM1), b2.le.trans (w v₂ hM2), b3.le.trans (w v₃ hM3), ?_, ?_⟩
    · linarith
    · linarith
  refine ⟨key, ?_, ?_, ?_⟩
  · exact tendsto_of_exp_bound C c (ε₀ * M) s hs fun t ht => (key t ht).1
  · exact tendsto_of_exp_bound E e (ε₀ * M) s hs fun t ht => (key t ht).2.1
  · exact tendsto_of_exp_bound A (1 - e + c) (ε₀ * M) s hs fun t ht => (key t ht).2.2.1

/-- A lasting resting Eclipse (rest equations and every stability number with negative real
part) has the two rest equations in the paper's form and R(c, e) < 0. -/
theorem lasting_rest_R (α β γ δ η lam c e : ℝ) (hδ : 0 < δ) (hη : 0 < η) (hc : 0 < c)
    (hce : c < e) (e1 : exoC α γ c e (1 - e + c) = 0) (e2 : exoE β δ lam e (1 - e + c) = 0)
    (hst : ∀ z : ℂ, (Transition.toC (Transition.jacW α β γ δ η lam c e (1 - e + c))
      - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 → z.re < 0) :
    α * (1 - (e - c)) * (1 - c) = γ * e ∧ δ * (e - c) * (1 - e) = β * lam ∧
      Transition.detR α γ c e < 0 := by
  have hrestC : α * (1 - (e - c)) * (1 - c) = γ * e := by
    unfold exoC at e1
    have h0 : c * (α * (1 - (e - c)) * (1 - c) - γ * e) = 0 := by linear_combination e1
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · linarith
  have hrestE : δ * (e - c) * (1 - e) = β * lam := by
    unfold exoE at e2
    have h0 : e * (δ * (e - c) * (1 - e) - β * lam) = 0 := by linear_combination e2
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · linarith
  refine ⟨hrestC, hrestE, ?_⟩
  rcases lt_trichotomy (Transition.detR α γ c e) 0 with hR | hR | hR
  · exact hR
  · exfalso
    have h0 : (Transition.jacW α β γ δ η lam c e (1 - e + c)
        - (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
      rw [zero_smul, sub_zero, Transition.eclipse_det α β γ δ η lam c e hrestC hrestE, hR,
        mul_zero]
    have := hst _ (Lasting.toC_root _ 0 h0)
    simp at this
  · exfalso
    obtain ⟨x, hx, hx0⟩ :=
      Lasting.eclipse_saddle_pos α β γ δ η lam c e hδ hη hc hce hrestC hrestE hR
    have := hst _ (Lasting.toC_root _ x hx0)
    simp at this
    linarith

/-- A THIRD ENDING FOR ANY CONSTANTS, path by path: whenever 8α² > 18αγ + 27γ² (whatever δ, η
and β), some force below λc has a resting Eclipse (0 < c < e < 1) with a box of starts around it
whose paths keep their self above c/2 and their outside word above their self for all time, and
settle at the Eclipse: they never let go and never come home. (Below that line no resting
Eclipse is lasting, `Lasting.lasting_eclipse_iff`.) -/
theorem third_ending_any (α β γ δ η : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hη : 0 < η) (h : 18 * α * γ + 27 * γ ^ 2 < 8 * α ^ 2) :
    ∃ lam c e r : ℝ, 0 < lam ∧ β * lam * (α + γ) ^ 2 < δ * α * γ ∧ 0 < c ∧ c < e ∧ e < 1 ∧
      0 < r ∧ ∀ C E A : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t) →
      |C 0 - c| < r → |E 0 - e| < r → |A 0 - (1 - e + c)| < r →
      (∀ t, 0 ≤ t → c / 2 < C t ∧ C t < E t) ∧
      Tendsto C atTop (𝓝 c) ∧ Tendsto E atTop (𝓝 e) ∧
      ¬ Tendsto C atTop (𝓝 0) ∧ ¬ Tendsto E atTop (𝓝 0) := by
  obtain ⟨lam, c, e, hlam, hlc, hc, hce, he1, e1, e2, -, hst⟩ :=
    Lasting.lasting_eclipse_exists α β γ δ η hα hβ hγ hδ hη h
  obtain ⟨hrestC, hrestE, hR⟩ := lasting_rest_R α β γ δ η lam c e hδ hη hc hce e1 e2 hst
  obtain ⟨r, s, K, hr, hs, hK, hatt⟩ :=
    lasting_attracts α β γ δ η lam c e hα hγ hδ hη hc hce he1 hrestC hrestE hR
  refine ⟨lam, c, e, r, hlam, hlc, hc, hce, he1, hr, ?_⟩
  intro C E A hC hE hA h0C h0E h0A
  obtain ⟨hkey, tC, tE, -⟩ := hatt C E A hC hE hA h0C h0E h0A
  refine ⟨fun t ht => ⟨(hkey t ht).2.2.2.1, by linarith [(hkey t ht).2.2.2.2]⟩, tC, tE, ?_, ?_⟩
  · intro h0
    exact absurd (tendsto_nhds_unique tC h0) hc.ne'
  · intro h0
    have := tendsto_nhds_unique tE h0
    linarith

/-! ## Exactly which forces give a lasting Eclipse -/

/-- Along the branch of resting Eclipses, u = E − C: the denominator α(1 − u) + γ. -/
noncomputable def den (α γ u : ℝ) : ℝ := α * (1 - u) + γ

/-- The self at the resting Eclipse with E − C = u. -/
noncomputable def cU (α γ u : ℝ) : ℝ := (α * (1 - u) - γ * u) / den α γ u

/-- The force βλ that makes the Eclipse with E − C = u rest. -/
noncomputable def lU (α γ δ u : ℝ) : ℝ := δ * u * (γ - α * u * (1 - u)) / den α γ u

/-- The cubic that decides: the rest at u is lasting exactly when P(u) > 0. -/
noncomputable def pU (α γ u : ℝ) : ℝ :=
  2 * α ^ 2 * u ^ 3 - (4 * α ^ 2 + 3 * α * γ) * u ^ 2 + (2 * α ^ 2 + 2 * α * γ) * u - α * γ - γ ^ 2

/-- The starts that make a lasting rest: 0 < u, a self above 0, an outside word below 1, P > 0. -/
def goodU (α γ u : ℝ) : Prop :=
  0 < u ∧ γ * u < α * (1 - u) ∧ α * u * (1 - u) < γ ∧ 0 < pU α γ u

/-- Every resting Eclipse is on the branch: with u = e − c the self is cU(u), the force is lU(u),
and R(c, e) times the denominator is −P(u). -/
theorem on_branch (α γ δ c e : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hc : 0 < c) (he1 : e < 1)
    (hrestC : α * (1 - (e - c)) * (1 - c) = γ * e) :
    0 < den α γ (e - c) ∧ c = cU α γ (e - c) ∧ δ * (e - c) * (1 - e) = lU α γ δ (e - c) ∧
      Transition.detR α γ c e * den α γ (e - c) = -pU α γ (e - c) := by
  have hd : 0 < den α γ (e - c) := by
    unfold den
    have : 0 < 1 - (e - c) := by linarith
    positivity
  have hcU : c = cU α γ (e - c) := by
    unfold cU
    rw [eq_div_iff hd.ne']
    unfold den
    linear_combination -hrestC
  refine ⟨hd, hcU, ?_, ?_⟩
  · unfold lU
    rw [eq_div_iff hd.ne']
    unfold den
    linear_combination (δ * (e - c)) * hrestC
  · unfold Transition.detR pU den
    linear_combination (α + γ) * hrestC

/-- Back from the branch: a good u gives a lasting resting Eclipse c = cU(u), e = u + c with
force lU(u). -/
theorem from_branch (α γ δ u : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hu : goodU α γ u) :
    0 < cU α γ u ∧ cU α γ u < u + cU α γ u ∧ u + cU α γ u < 1 ∧
      α * (1 - (u + cU α γ u - cU α γ u)) * (1 - cU α γ u) = γ * (u + cU α γ u) ∧
      δ * (u + cU α γ u - cU α γ u) * (1 - (u + cU α γ u)) = lU α γ δ u ∧
      Transition.detR α γ (cU α γ u) (u + cU α γ u) < 0 := by
  obtain ⟨hu0, hu1, hu2, hP⟩ := hu
  have h1u : 0 < 1 - u := by
    by_contra h
    push Not at h
    nlinarith
  have hd : 0 < den α γ u := by unfold den; positivity
  set c := cU α γ u with hcdef
  have hcd : c * den α γ u = α * (1 - u) - γ * u := by
    rw [hcdef]; unfold cU; field_simp
  have hc : 0 < c := by
    rw [hcdef]; unfold cU; exact div_pos (by linarith) hd
  have he1 : u + c < 1 := by
    have : c * den α γ u < (1 - u) * den α γ u := by
      rw [hcd]; unfold den; nlinarith
    nlinarith
  have hsub : u + c - c = u := by ring
  have hrestC : α * (1 - (u + c - c)) * (1 - c) = γ * (u + c) := by
    rw [hsub]
    unfold den at hcd
    linear_combination -hcd
  obtain ⟨-, -, hL, hR⟩ := on_branch α γ δ c (u + c) hα hγ hc he1 hrestC
  rw [hsub] at hL hR
  refine ⟨hc, by linarith, he1, hrestC, by rw [hsub]; exact hL, ?_⟩
  by_contra h
  push Not at h
  have : 0 ≤ Transition.detR α γ c (u + c) * den α γ u := mul_nonneg h hd.le
  linarith

/-- A cubic with P(1) < 0 and P(3) > 0 that is above 0 at u and z (u < z < 1) is above 0 between
them (Lagrange's formula through u, z, 1, 3: every term is above 0). -/
theorem cubic_mid (α γ u w z : ℝ) (hαγ : γ < α) (hγ : 0 < γ) (huw : u < w) (hwz : w < z)
    (hz1 : z < 1) (hPu : 0 < pU α γ u) (hPz : 0 < pU α γ z) : 0 < pU α γ w := by
  have hα : 0 < α := hγ.trans hαγ
  have h1 : pU α γ 1 < 0 := by unfold pU; nlinarith
  have h3 : 0 < pU α γ 3 := by unfold pU; nlinarith
  have d1 : 0 < z - u := by linarith
  have d2 : 0 < 1 - u := by linarith
  have d3 : 0 < 3 - u := by linarith
  have d4 : 0 < 1 - z := by linarith
  have d5 : 0 < 3 - z := by linarith
  have key : pU α γ w
      = pU α γ u * ((z - w) * (1 - w) * (3 - w) / ((z - u) * (1 - u) * (3 - u)))
        + pU α γ z * ((w - u) * (1 - w) * (3 - w) / ((z - u) * (1 - z) * (3 - z)))
        + (-pU α γ 1) * ((w - u) * (z - w) * (3 - w) / (2 * (1 - u) * (1 - z)))
        + pU α γ 3 * ((w - u) * (z - w) * (1 - w) / (2 * (3 - u) * (3 - z))) := by
    unfold pU
    field_simp
    ring
  have e1 : 0 < z - w := by linarith
  have e2 : 0 < 1 - w := by linarith
  have e3 : 0 < 3 - w := by linarith
  have e4 : 0 < w - u := by linarith
  have n1 : 0 < -pU α γ 1 := by linarith
  rw [key]
  have t1 : 0 < pU α γ u * ((z - w) * (1 - w) * (3 - w) / ((z - u) * (1 - u) * (3 - u))) := by
    positivity
  have t2 : 0 < pU α γ z * ((w - u) * (1 - w) * (3 - w) / ((z - u) * (1 - z) * (3 - z))) := by
    positivity
  have t3 : 0 < (-pU α γ 1) * ((w - u) * (z - w) * (3 - w) / (2 * (1 - u) * (1 - z))) := by
    positivity
  have t4 : 0 < pU α γ 3 * ((w - u) * (z - w) * (1 - w) / (2 * (3 - u) * (3 - z))) := by
    positivity
  linarith

/-- The force along the branch falls exactly where the rest is lasting: lU′ = −δ P / den². -/
theorem lU_deriv (α γ δ u : ℝ) (hd : den α γ u ≠ 0) :
    HasDerivAt (lU α γ δ) (-δ * pU α γ u / den α γ u ^ 2) u := by
  have hf : HasDerivAt (fun x : ℝ => δ * x * (γ - α * x * (1 - x)))
      (δ * γ - 2 * δ * α * u + 3 * δ * α * u ^ 2) u := by
    have h1 := (((hasDerivAt_pow 1 u).const_mul (δ * γ)).sub
      ((hasDerivAt_pow 2 u).const_mul (δ * α))).add ((hasDerivAt_pow 3 u).const_mul (δ * α))
    convert h1 using 1
    · funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    · push_cast
      ring
  have hg : HasDerivAt (fun x : ℝ => α * (1 - x) + γ) (-α) u := by
    have h1 := (((hasDerivAt_id' u).const_sub 1).const_mul α).add_const γ
    convert h1 using 1
    ring
  have hq := hf.fun_div hg hd
  have e : lU α γ δ = fun x => δ * x * (γ - α * x * (1 - x)) / (α * (1 - x) + γ) := by
    funext x
    rfl
  rw [e]
  convert hq using 1
  unfold den at hd
  unfold pU den
  field_simp
  ring

/-- On a stretch where every point is good the force falls strictly. -/
theorem lU_anti (α γ δ a b : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hab : a < b)
    (hgood : ∀ x, a ≤ x → x ≤ b → goodU α γ x) : lU α γ δ b < lU α γ δ a := by
  have hd : ∀ x, a ≤ x → x ≤ b → 0 < den α γ x := by
    intro x h1 h2
    obtain ⟨hx0, hx1, -, -⟩ := hgood x h1 h2
    have : 0 < 1 - x := by
      by_contra h
      push Not at h
      nlinarith
    unfold den
    positivity
  have hanti : StrictAntiOn (lU α γ δ) (Set.Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    · intro x hx
      exact (lU_deriv α γ δ x (hd x hx.1 hx.2).ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(lU_deriv α γ δ x (hd x hx.1.le hx.2.le).ne').deriv]
      have hP := (hgood x hx.1.le hx.2.le).2.2.2
      have hdx := hd x hx.1.le hx.2.le
      have : 0 < δ * pU α γ x / den α γ x ^ 2 := by positivity
      rw [neg_mul, neg_div]
      linarith
  exact hanti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-- The good points form one stretch: between two good points every point is good. -/
theorem good_between (α γ δ u w z : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hαγ : γ < α)
    (hu : goodU α γ u) (hz : goodU α γ z) (huw : u < w) (hwz : w < z) : goodU α γ w := by
  obtain ⟨hu0, -, -, hPu⟩ := hu
  obtain ⟨hz0, hz1, hz2, hPz⟩ := hz
  have hz1' : z < 1 := by
    by_contra h
    push Not at h
    nlinarith
  have hw0 : 0 < w := by linarith
  have hw1 : γ * w < α * (1 - w) := by nlinarith
  have hP : ∀ x, w ≤ x → x ≤ z → 0 < pU α γ x := by
    intro x h1 h2
    rcases h2.lt_or_eq with h | h
    · exact cubic_mid α γ u x z hαγ hγ (by linarith) h hz1' hPu hPz
    · rw [h]; exact hPz
  refine ⟨hw0, hw1, ?_, hP w le_rfl hwz.le⟩
  -- the force falls from w to z and is above 0 at z, so it is above 0 at w
  by_contra hneg
  push Not at hneg
  -- on [w, z] the force is continuous, lU w ≤ 0 < lU z; take the last zero
  have hdx : ∀ x, w ≤ x → x ≤ z → 0 < den α γ x := by
    intro x h1 h2
    unfold den
    have : 0 < 1 - x := by linarith
    positivity
  have hLw : lU α γ δ w ≤ 0 := by
    unfold lU
    apply div_nonpos_of_nonpos_of_nonneg _ (hdx w le_rfl hwz.le).le
    have : 0 ≤ δ * w := by positivity
    nlinarith
  have hLz : 0 < lU α γ δ z := by
    unfold lU
    apply div_pos _ (hdx z hwz.le le_rfl)
    have : 0 < δ * z := by positivity
    nlinarith
  have hcont : ContinuousOn (lU α γ δ) (Set.Icc w z) := fun x hx =>
    (lU_deriv α γ δ x (hdx x hx.1 hx.2).ne').continuousAt.continuousWithinAt
  -- the force is strictly falling on [w, z] (its slope is −δP/den² with P > 0)
  have hanti : StrictAntiOn (lU α γ δ) (Set.Icc w z) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc w z) hcont
    intro x hx
    rw [interior_Icc] at hx
    rw [(lU_deriv α γ δ x (hdx x hx.1.le hx.2.le).ne').deriv]
    have hPx := hP x hx.1.le hx.2.le
    have hdxx := hdx x hx.1.le hx.2.le
    have : 0 < δ * pU α γ x / den α γ x ^ 2 := by positivity
    rw [neg_mul, neg_div]
    linarith
  have := hanti ⟨le_rfl, hwz.le⟩ ⟨hwz.le, le_rfl⟩ hwz
  linarith

/-- The good points form an open set: each has a whole interval of good points around it. -/
theorem good_open (α γ u : ℝ) (hu : goodU α γ u) :
    ∃ ε > 0, ∀ x, |x - u| < ε → goodU α γ x := by
  have ho : IsOpen {x : ℝ | goodU α γ x} := by
    have c1 : Continuous fun x : ℝ => pU α γ x := by unfold pU; fun_prop
    have h1 : IsOpen {x : ℝ | 0 < x} := isOpen_lt continuous_const continuous_id
    have h2 : IsOpen {x : ℝ | γ * x < α * (1 - x)} := isOpen_lt (by fun_prop) (by fun_prop)
    have h3 : IsOpen {x : ℝ | α * x * (1 - x) < γ} := isOpen_lt (by fun_prop) continuous_const
    have h4 : IsOpen {x : ℝ | 0 < pU α γ x} := isOpen_lt continuous_const c1
    have e : {x : ℝ | goodU α γ x} = {x : ℝ | 0 < x} ∩ ({x : ℝ | γ * x < α * (1 - x)} ∩
        ({x : ℝ | α * x * (1 - x) < γ} ∩ {x : ℝ | 0 < pU α γ x})) := by
      ext x
      rfl
    rw [e]
    exact h1.inter (h2.inter (h3.inter h4))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho u hu
  exact ⟨ε, hε, fun x hx => hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hx)⟩

/-- A set of reals that is not empty, bounded, has no least and no greatest point and fills
every gap between two of its points is the open interval between its bounds. -/
theorem eq_ioo (S : Set ℝ) (hne : S.Nonempty) (hb : BddBelow S) (ha : BddAbove S)
    (hmin : ∀ x ∈ S, ∃ y ∈ S, y < x) (hmax : ∀ x ∈ S, ∃ y ∈ S, x < y)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, ∀ x, a < x → x < b → x ∈ S) :
    ∀ x, x ∈ S ↔ sInf S < x ∧ x < sSup S := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := hmin x hx
    obtain ⟨z, hz, hxz⟩ := hmax x hx
    exact ⟨(csInf_le hb hy).trans_lt hyx, hxz.trans_le (le_csSup ha hz)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, haS, hax⟩ := exists_lt_of_csInf_lt hne h1
    obtain ⟨b, hbS, hxb⟩ := exists_lt_of_lt_csSup hne h2
    exact hconv a haS b hbS x hax hxb

/-- A lasting resting Eclipse at the force λ: rest, with every stability number having negative
real part. -/
def lastingAt (α β γ δ η lam : ℝ) : Prop :=
  ∃ c e : ℝ, 0 < c ∧ c < e ∧ e < 1 ∧ exoC α γ c e (1 - e + c) = 0 ∧
    exoE β δ lam e (1 - e + c) = 0 ∧
    ∀ z : ℂ, (Transition.toC (Transition.jacW α β γ δ η lam c e (1 - e + c))
      - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 → z.re < 0

/-- A lasting rest at λ is the same as a good point of the branch whose force is βλ. -/
theorem lastingAt_iff (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η) :
    lastingAt α β γ δ η lam ↔ ∃ u, goodU α γ u ∧ lU α γ δ u = β * lam := by
  constructor
  · rintro ⟨c, e, hc, hce, he1, e1, e2, hst⟩
    obtain ⟨hrestC, hrestE, hR⟩ := lasting_rest_R α β γ δ η lam c e hδ hη hc hce e1 e2 hst
    obtain ⟨hd, hcU, hL, hRP⟩ := on_branch α γ δ c e hα hγ hc he1 hrestC
    refine ⟨e - c, ⟨by linarith, ?_, ?_, ?_⟩, by rw [← hL, hrestE]⟩
    · have : c * den α γ (e - c) = α * (1 - (e - c)) - γ * (e - c) := by
        have h := hcU
        unfold cU at h
        rwa [eq_div_iff hd.ne'] at h
      have : 0 < c * den α γ (e - c) := mul_pos hc hd
      linarith
    · have hpos : 0 < lU α γ δ (e - c) := by
        rw [← hL]
        have : 0 < e - c := by linarith
        have : 0 < 1 - e := by linarith
        positivity
      unfold lU at hpos
      have hnum := (div_pos_iff_of_pos_right hd).1 hpos
      have : 0 < δ * (e - c) := mul_pos hδ (by linarith)
      by_contra h
      push Not at h
      nlinarith
    · have : Transition.detR α γ c e * den α γ (e - c) < 0 := mul_neg_of_neg_of_pos hR hd
      linarith
  · rintro ⟨u, hu, hLu⟩
    obtain ⟨hc, hce, he1, hrestC, hL, hR⟩ := from_branch α γ δ u hα hγ hu
    set c := cU α γ u
    have hrestE : δ * (u + c - c) * (1 - (u + c)) = β * lam := by rw [hL, hLu]
    obtain ⟨e1, e2, -⟩ := Lasting.eclipse_rest_eqs α β γ δ η lam c (u + c) hce hrestC hrestE
    exact ⟨c, u + c, hc, hce, he1, e1, e2, fun z hz =>
      Lasting.eclipse_stable_of_neg α β γ δ η lam c (u + c) hα hγ hδ hη hc hce he1 hrestC hrestE
        hR z hz⟩

/-- Every point between two good points is good, endpoints included. -/
theorem good_Icc (α γ δ a b : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hαγ : γ < α)
    (ha : goodU α γ a) (hb : goodU α γ b) : ∀ x, a ≤ x → x ≤ b → goodU α γ x := by
  intro x h1 h2
  rcases h1.lt_or_eq with h1 | h1
  · rcases h2.lt_or_eq with h2 | h2
    · exact good_between α γ δ a x b hα hγ hδ hαγ ha hb h1 h2
    · rw [h2]; exact hb
  · rw [← h1]; exact ha

/-- EXACTLY WHICH FORCES GIVE A LASTING ECLIPSE, for any constants above the line
8α² > 18αγ + 27γ²: one open window of forces lo < βλ < hi, with 0 ≤ lo and hi ≤ βλc. A lasting
resting Eclipse exists at the force λ exactly when βλ is in the window. (Its ends are the two
folds of the branch, where the lasting rest meets a saddle and both vanish.) -/
theorem lasting_window (α β γ δ η : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hη : 0 < η) (h : 18 * α * γ + 27 * γ ^ 2 < 8 * α ^ 2) :
    ∃ lo hi : ℝ, 0 ≤ lo ∧ lo < hi ∧ hi ≤ δ * α * γ / (α + γ) ^ 2 ∧
      ∀ lam, lastingAt α β γ δ η lam ↔ lo < β * lam ∧ β * lam < hi := by
  have hαγ : γ < α := by nlinarith
  set S : Set ℝ := {L | ∃ u, goodU α γ u ∧ lU α γ δ u = L} with hSdef
  have hS : ∀ lam, lastingAt α β γ δ η lam ↔ β * lam ∈ S := fun lam =>
    lastingAt_iff α β γ δ η lam hα hγ hδ hη
  have hden : ∀ x, goodU α γ x → 0 < den α γ x := by
    rintro x ⟨hx0, hx1, -, -⟩
    have : 0 < 1 - x := by
      by_contra h
      push Not at h
      nlinarith
    unfold den
    positivity
  have hpos : ∀ L ∈ S, 0 < L := by
    rintro L ⟨u, hu, rfl⟩
    have hd := hden u hu
    obtain ⟨hu0, -, hu2, -⟩ := hu
    unfold lU
    have : 0 < δ * u * (γ - α * u * (1 - u)) := by
      have : 0 < γ - α * u * (1 - u) := by linarith
      positivity
    positivity
  have hbelow : ∀ L ∈ S, L < δ * α * γ / (α + γ) ^ 2 := by
    intro L hL
    have hL' : β * (L / β) ∈ S := by rwa [mul_div_cancel₀ L hβ.ne']
    obtain ⟨c, e, hc, hce, he1, e1, e2, hst⟩ := (hS (L / β)).2 hL'
    obtain ⟨hrestC, hrestE, -⟩ := lasting_rest_R α β γ δ η (L / β) c e hδ hη hc hce e1 e2 hst
    have hb := Transition.eclipse_strictly_below α β γ δ (L / β) c e hα hγ hδ hc hce.le he1.le
      hrestC hrestE
    rw [mul_div_cancel₀ L hβ.ne'] at hb
    rw [lt_div_iff₀ (by positivity)]
    exact hb
  have hne : S.Nonempty := by
    obtain ⟨lam, c, e, -, -, hc, hce, he1, e1, e2, -, hst⟩ :=
      Lasting.lasting_eclipse_exists α β γ δ η hα hβ hγ hδ hη h
    exact ⟨β * lam, (hS lam).1 ⟨c, e, hc, hce, he1, e1, e2, hst⟩⟩
  have hcont : ∀ a b, goodU α γ a → goodU α γ b → ContinuousOn (lU α γ δ) (Set.Icc a b) := by
    intro a b ha hb x hx
    exact (lU_deriv α γ δ x (hden x (good_Icc α γ δ a b hα hγ hδ hαγ ha hb x hx.1 hx.2)).ne'
      ).continuousAt.continuousWithinAt
  have hanti : ∀ a b, goodU α γ a → goodU α γ b → a < b → lU α γ δ b < lU α γ δ a :=
    fun a b ha hb hab => lU_anti α γ δ a b hα hγ hδ hab (good_Icc α γ δ a b hα hγ hδ hαγ ha hb)
  have hmin : ∀ x ∈ S, ∃ y ∈ S, y < x := by
    rintro x ⟨u, hu, rfl⟩
    obtain ⟨ε, hε, hball⟩ := good_open α γ u hu
    have hz : goodU α γ (u + ε / 2) :=
      hball _ (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    exact ⟨_, ⟨u + ε / 2, hz, rfl⟩, hanti u _ hu hz (by linarith)⟩
  have hmax : ∀ x ∈ S, ∃ y ∈ S, x < y := by
    rintro x ⟨u, hu, rfl⟩
    obtain ⟨ε, hε, hball⟩ := good_open α γ u hu
    have hw : goodU α γ (u - ε / 2) := hball _ (by
      rw [show u - ε / 2 - u = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
    exact ⟨_, ⟨u - ε / 2, hw, rfl⟩, hanti _ u hw hu (by linarith)⟩
  have hconv : ∀ a ∈ S, ∀ b ∈ S, ∀ x, a < x → x < b → x ∈ S := by
    rintro _ ⟨ua, hua, rfl⟩ _ ⟨ub, hub, rfl⟩ x hax hxb
    have hlt : ub < ua := by
      by_contra hc
      push Not at hc
      rcases hc.lt_or_eq with hc | hc
      · have := hanti ua ub hua hub hc
        linarith
      · rw [hc] at hax
        linarith
    obtain ⟨w, hw, hwx⟩ := intermediate_value_Ioo' hlt.le (hcont ub ua hub hua) ⟨hax, hxb⟩
    exact ⟨w, good_between α γ δ ub w ua hα hγ hδ hαγ hub hua hw.1 hw.2, hwx⟩
  have hbb : BddBelow S := ⟨0, fun L hL => (hpos L hL).le⟩
  have hba : BddAbove S := ⟨δ * α * γ / (α + γ) ^ 2, fun L hL => (hbelow L hL).le⟩
  have hio := eq_ioo S hne hbb hba hmin hmax hconv
  obtain ⟨x, hx⟩ := hne
  have hx' := (hio x).1 hx
  refine ⟨sInf S, sSup S, le_csInf ⟨x, hx⟩ (fun L hL => (hpos L hL).le), hx'.1.trans hx'.2,
    csSup_le ⟨x, hx⟩ (fun L hL => (hbelow L hL).le), fun lam => ?_⟩
  rw [hS lam]
  exact hio (β * lam)

end LastingAny
