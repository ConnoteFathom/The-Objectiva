import Transition
import Return
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# A lasting Eclipse: a third ending at a weak force

Transition.lean proves that near λc the only resting Eclipse is a saddle, so below λc a
self ends either home (Asis) or let go. Far below λc that changes. At the app's constants
(α, β, γ, δ, η) = (5, 27, 1, 7, 1), whose λc has βλc = 35/36, this file proves:

* at βλ = 7/162 (about 4.4% of λc) the state (C, E, A) = (3/4, 35/36, 7/9) is a resting
  Eclipse (`rest_point`), below λc (`rest_below_lc`), and every one of its stability
  numbers has negative real part (`rest_stable`), by the Routh–Hurwitz test for three
  numbers (`routh_hurwitz3`, proved here from `Transition.quad_stable`);
* for every force with 3/80 < βλ < 11/250 (about 3.9% to 4.5% of λc), the box
  73/100 < C < 77/100, 4339/4500 < E < 4411/4500, 1319/1800 < A < 1481/1800 around it is
  never left by a path that starts inside it (`box_kept`). On every such path the self
  stays above 0.73 and the outside word above 0.96 for all time (`third_ending`): the
  path never lets go (C → 0) and never comes home (E → 0). A third ending, a lasting
  Eclipse, exists, and it attracts a whole box of starts, not only its own point.

The box stays closed because the equations are cooperative in the order (C up, E down,
A up): on each face the push is weakest at one corner, and there it points inward.
`barrierN` is the barrier argument of Settle.lean for any number of margins.

Hysteresis (any constants with α, γ > 0): take a force below λc and one above it. There is
a start with a self that is lost when the force stays low, but comes home if the force is
raised above λc for a while and then brought back down (`hysteresis`). Same start, same
final force, different ending. Close enough to Asis, every path comes home at any force
(`near_asis_home`).

Exactly at λc (α > γ): let go's self-rate μ is exactly 0, so one stability number is 0
and the other two have negative real part; no resting Eclipse with a self and no state of
no return exist (`at_lc`). So the straight-line part cannot decide let go at λc, and none
of the things that keep a self lost below λc are there.

Not proved here: for which constants a lasting Eclipse exists in general (the engine,
`equilibria` in dynamics.py, finds this one at the defaults from about 7% of λc down, born
together with a second saddle); and whether every start with a self comes home at exactly
λc. The engine finds that they all do (let go escapes slowly, like C' ≈ kC²), but the proof
would need a curved (centre-manifold) approximation near let go, which is not in Mathlib.
-/

namespace Lasting

open Real Topology Filter Matrix

/-! ## Any number of margins -/

/-- Margins that start above 0 and are pushed strictly back up whenever one of them
reaches 0 (with the rest at least 0) stay above 0 for all later times. -/
theorem barrierN {n : ℕ} (g g' : Fin n → ℝ → ℝ)
    (hd : ∀ i t, 0 ≤ t → HasDerivAt (g i) (g' i t) t) (h0 : ∀ i, 0 < g i 0)
    (hpush : ∀ t, 0 ≤ t → (∀ i, 0 ≤ g i t) → ∀ i, g i t = 0 → 0 < g' i t)
    (t1 : ℝ) (ht1 : 0 ≤ t1) : ∀ i, 0 < g i t1 := by
  have hc : ∀ i, ContinuousOn (g i) (Set.Ici 0) :=
    fun i t ht => (hd i t ht).continuousAt.continuousWithinAt
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj⟩ := hcon
  set S : Set ℝ := ⋃ i, Set.Icc 0 t1 ∩ (g i) ⁻¹' Set.Iic 0 with hS
  have hSc : IsClosed S := isClosed_iUnion_of_finite fun i =>
    ((hc i).mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨t1, Set.mem_iUnion.2 ⟨j, ⟨ht1, le_rfl⟩, hj⟩⟩
  have hSb : BddBelow S := ⟨0, fun t ht => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    exact hi.1.1⟩
  have hτS : sInf S ∈ S := hSc.csInf_mem hSne hSb
  set τ := sInf S
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hτS
  have hτ0 : 0 ≤ τ := hk.1.1
  have hbefore : ∀ s, 0 ≤ s → s < τ → ∀ i, 0 < g i s := by
    intro s hs hsτ i
    by_contra h
    push Not at h
    have hmem : s ∈ S := Set.mem_iUnion.2 ⟨i, ⟨hs, hsτ.le.trans hk.1.2⟩, h⟩
    exact absurd (csInf_le hSb hmem) (not_le.2 hsτ)
  have hat : ∀ i, 0 ≤ g i τ := fun i =>
    Return.first_touch_nonneg (g i) (hc i) (h0 i) τ hτ0 (fun s hs hst => hbefore s hs hst i)
  have hτpos : 0 < τ := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : g k 0 ≤ 0 := by
        have := hk.2
        rw [← h] at this
        exact this
      exact absurd hz (not_le.2 (h0 k))
  have hz : g k τ = 0 := le_antisymm hk.2 (hat k)
  exact Return.touch_contra (g k) _ τ (hd k τ hτ0) (hpush τ hτ0 hat k hz) hz hτpos
    (fun s hs hst => hbefore s hs hst k)

/-! ## Routh–Hurwitz for three -/

/-- z³ + a₁z² + a₂z + a₃ = 0 with a₁ > 0, a₃ > 0 and a₁a₂ > a₃: z has negative real part. -/
theorem routh_hurwitz3 (a₁ a₂ a₃ : ℝ) (h₁ : 0 < a₁) (h₃ : 0 < a₃) (h₁₂ : a₃ < a₁ * a₂)
    (z : ℂ) (hz : z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) = 0) : z.re < 0 := by
  -- a real root r < 0, from Transition.cubic_pos_root applied to x = −r
  obtain ⟨x, hx, hxr⟩ := Transition.cubic_pos_root a₁ (-a₂) a₃ h₃
  set r : ℝ := -x with hr
  have hr0 : r < 0 := by linarith
  have hroot : r ^ 3 + a₁ * r ^ 2 + a₂ * r + a₃ = 0 := by
    rw [hr]
    linear_combination hxr
  set p : ℝ := a₁ + r with hp
  set q : ℝ := a₂ + r * p with hq
  have hq0 : 0 < q := by
    have : -r * q = a₃ := by
      rw [hq, hp]
      linear_combination -hroot
    nlinarith
  have hkey : a₁ * a₂ - a₃ = p * (q - r * a₁) := by
    rw [hq, hp]
    linear_combination -hroot
  have hp0 : 0 < p := by
    have h2 : 0 < q - r * a₁ := by nlinarith
    by_contra hc
    push Not at hc
    have : p * (q - r * a₁) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc h2.le
    linarith
  have hfac : z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ)
      = (z - (r : ℂ)) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := by
    have hc : (r : ℂ) ^ 3 + (a₁ : ℂ) * r ^ 2 + (a₂ : ℂ) * r + (a₃ : ℂ) = 0 := by
      exact_mod_cast hroot
    rw [hq, hp]
    push_cast
    linear_combination hc
  rw [hfac] at hz
  rcases mul_eq_zero.mp hz with h | h
  · have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith
  · exact Transition.quad_stable p q z hp0 hq0 h

/-- Every complex 3 × 3 matrix: det(M − z·1) = −(z³ − (trace) z² + m₂ z − det M). -/
theorem charpoly3C (M : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ) :
    (M - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det
      = -(z ^ 3 - (M 0 0 + M 1 1 + M 2 2) * z ^ 2
        + (M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0
            + M 1 1 * M 2 2 - M 1 2 * M 2 1) * z - M.det) := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.sub_apply, Matrix.smul_apply]
  ring

/-! ## The lasting Eclipse at the app's constants -/

/-- The force of the rest point: βλ = 7/162 with β = 27. -/
noncomputable def lam0 : ℝ := 7 / 4374

/-- (3/4, 35/36, 7/9) is a resting point at βλ = 7/162, with E > C: an Eclipse. -/
theorem rest_point :
    Return.exoC 5 1 (3 / 4) (35 / 36) (7 / 9) = 0 ∧
    Return.exoE 27 7 lam0 (35 / 36) (7 / 9) = 0 ∧
    Return.exoA 1 (3 / 4) (35 / 36) (7 / 9) = 0 ∧ (3 / 4 : ℝ) < 35 / 36 := by
  have hm : max ((35 / 36 : ℝ) - 3 / 4) 0 = 35 / 36 - 3 / 4 := max_eq_left (by norm_num)
  refine ⟨by norm_num [Return.exoC], by norm_num [Return.exoE, lam0], ?_, by norm_num⟩
  unfold Return.exoA
  rw [hm]
  norm_num

/-- That force is below λc (βλc = δαγ/(α + γ)² = 35/36), at about 4.4% of it. -/
theorem rest_below_lc : 27 * lam0 * (5 + 1) ^ 2 < 7 * 5 * 1 ∧ 27 * lam0 < 5 / 100 * (35 / 36) := by
  constructor <;> norm_num [lam0]

/-- Every stability number of the rest point has negative real part (its Jacobian is
`Transition.jacW`, the partial derivatives there, since E > C). -/
theorem rest_stable (z : ℂ)
    (hz : (Transition.toC (Transition.jacW 5 27 1 7 1 lam0 (3 / 4) (35 / 36) (7 / 9))
      - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0) : z.re < 0 := by
  rw [charpoly3C] at hz
  have hz' : z ^ 3 + ((1759 / 324 : ℝ) : ℂ) * z ^ 2 + ((14995 / 1944 : ℝ) : ℂ) * z
      + ((17885 / 7776 : ℝ) : ℂ) = 0 := by
    rw [Matrix.det_fin_three] at hz
    simp [Transition.toC, Transition.jacW, lam0] at hz
    push_cast
    linear_combination -hz
  exact routh_hurwitz3 _ _ _ (by norm_num) (by norm_num) (by norm_num) z hz'

/-- For every force with 3/80 < βλ < 11/250, a path that starts strictly inside the box
73/100 < C < 77/100, 4339/4500 < E < 4411/4500, 1319/1800 < A < 1481/1800 stays strictly
inside it for all later times. -/
theorem box_kept (lam : ℝ) (hlo : 3 / 80 < 27 * lam) (hhi : 27 * lam < 11 / 250)
    (C E A : ℝ → ℝ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC 5 1 (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE 27 7 lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA 1 (C t) (E t) (A t)) t)
    (hC1 : 73 / 100 < C 0) (hC2 : C 0 < 77 / 100) (hE1 : 4339 / 4500 < E 0)
    (hE2 : E 0 < 4411 / 4500) (hA1 : 1319 / 1800 < A 0) (hA2 : A 0 < 1481 / 1800) :
    ∀ t, 0 ≤ t → 73 / 100 < C t ∧ C t < 77 / 100 ∧ 4339 / 4500 < E t ∧ E t < 4411 / 4500 ∧
      1319 / 1800 < A t ∧ A t < 1481 / 1800 := by
  -- the six margins
  let g : Fin 6 → ℝ → ℝ := ![fun t => C t - 73 / 100, fun t => 77 / 100 - C t,
    fun t => E t - 4339 / 4500, fun t => 4411 / 4500 - E t,
    fun t => A t - 1319 / 1800, fun t => 1481 / 1800 - A t]
  let fC : ℝ → ℝ := fun t => Return.exoC 5 1 (C t) (E t) (A t)
  let fE : ℝ → ℝ := fun t => Return.exoE 27 7 lam (E t) (A t)
  let fA : ℝ → ℝ := fun t => Return.exoA 1 (C t) (E t) (A t)
  let g' : Fin 6 → ℝ → ℝ := ![fC, fun t => -fC t, fE, fun t => -fE t, fA, fun t => -fA t]
  have hd : ∀ i t, 0 ≤ t → HasDerivAt (g i) (g' i t) t := by
    intro i t ht
    fin_cases i
    · exact (hC t ht).sub_const (73 / 100)
    · exact (hC t ht).const_sub (77 / 100)
    · exact (hE t ht).sub_const (4339 / 4500)
    · exact (hE t ht).const_sub (4411 / 4500)
    · exact (hA t ht).sub_const (1319 / 1800)
    · exact (hA t ht).const_sub (1481 / 1800)
  have h0 : ∀ i, 0 < g i 0 := by
    intro i
    fin_cases i
    · change 0 < C 0 - 73 / 100
      linarith
    · change 0 < 77 / 100 - C 0
      linarith
    · change 0 < E 0 - 4339 / 4500
      linarith
    · change 0 < 4411 / 4500 - E 0
      linarith
    · change 0 < A 0 - 1319 / 1800
      linarith
    · change 0 < 1481 / 1800 - A 0
      linarith
  have hpush : ∀ t, 0 ≤ t → (∀ i, 0 ≤ g i t) → ∀ i, g i t = 0 → 0 < g' i t := by
    intro t _ hall i hi
    have b0 : 0 ≤ C t - 73 / 100 := hall 0
    have b1 : 0 ≤ 77 / 100 - C t := hall 1
    have b2 : 0 ≤ E t - 4339 / 4500 := hall 2
    have b3 : 0 ≤ 4411 / 4500 - E t := hall 3
    have b4 : 0 ≤ A t - 1319 / 1800 := hall 4
    have b5 : 0 ≤ 1481 / 1800 - A t := hall 5
    have hm : max (E t - C t) 0 = E t - C t := max_eq_left (by linarith)
    fin_cases i
    · -- C = 73/100: C' = C (5A(1 − C) − E) > 0
      change C t - 73 / 100 = 0 at hi
      change 0 < Return.exoC 5 1 (C t) (E t) (A t)
      have hc : C t = 73 / 100 := by linarith
      unfold Return.exoC
      rw [hc]
      nlinarith
    · change 77 / 100 - C t = 0 at hi
      change 0 < -Return.exoC 5 1 (C t) (E t) (A t)
      have hc : C t = 77 / 100 := by linarith
      unfold Return.exoC
      rw [hc]
      nlinarith
    · change E t - 4339 / 4500 = 0 at hi
      change 0 < Return.exoE 27 7 lam (E t) (A t)
      have he : E t = 4339 / 4500 := by linarith
      unfold Return.exoE
      rw [he]
      nlinarith
    · change 4411 / 4500 - E t = 0 at hi
      change 0 < -Return.exoE 27 7 lam (E t) (A t)
      have he : E t = 4411 / 4500 := by linarith
      unfold Return.exoE
      rw [he]
      nlinarith
    · change A t - 1319 / 1800 = 0 at hi
      change 0 < Return.exoA 1 (C t) (E t) (A t)
      unfold Return.exoA
      rw [hm]
      linarith
    · change 1481 / 1800 - A t = 0 at hi
      change 0 < -Return.exoA 1 (C t) (E t) (A t)
      unfold Return.exoA
      rw [hm]
      linarith
  intro t ht
  have hb := barrierN g g' hd h0 hpush t ht
  have b0 : 0 < C t - 73 / 100 := hb 0
  have b1 : 0 < 77 / 100 - C t := hb 1
  have b2 : 0 < E t - 4339 / 4500 := hb 2
  have b3 : 0 < 4411 / 4500 - E t := hb 3
  have b4 : 0 < A t - 1319 / 1800 := hb 4
  have b5 : 0 < 1481 / 1800 - A t := hb 5
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- A third ending. For every force with 3/80 < βλ < 11/250 (below λc), a path that starts
in the box keeps its self above 0.73 and its outside word above 0.96 for all time: it
never lets go and never comes home. -/
theorem third_ending (lam : ℝ) (hlo : 3 / 80 < 27 * lam) (hhi : 27 * lam < 11 / 250)
    (C E A : ℝ → ℝ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC 5 1 (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE 27 7 lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA 1 (C t) (E t) (A t)) t)
    (hC1 : 73 / 100 < C 0) (hC2 : C 0 < 77 / 100) (hE1 : 4339 / 4500 < E 0)
    (hE2 : E 0 < 4411 / 4500) (hA1 : 1319 / 1800 < A 0) (hA2 : A 0 < 1481 / 1800) :
    27 * lam * (5 + 1) ^ 2 < 7 * 5 * 1 ∧
    (∀ t, 0 ≤ t → 73 / 100 < C t ∧ 96 / 100 < E t) ∧
    ¬ Tendsto C atTop (𝓝 0) ∧ ¬ Tendsto E atTop (𝓝 0) := by
  have hb := box_kept lam hlo hhi C E A hC hE hA hC1 hC2 hE1 hE2 hA1 hA2
  have hlow : ∀ t, 0 ≤ t → 73 / 100 < C t ∧ 96 / 100 < E t := fun t ht => by
    obtain ⟨h1, -, h3, -⟩ := hb t ht
    exact ⟨h1, by linarith⟩
  refine ⟨by linarith, hlow, ?_, ?_⟩
  · intro hlim
    have hev := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 73 / 100))
    obtain ⟨T, hT⟩ := eventually_atTop.1 hev
    have := hT (max T 0) (le_max_left _ _)
    have := (hlow (max T 0) (le_max_right _ _)).1
    linarith
  · intro hlim
    have hev := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 96 / 100))
    obtain ⟨T, hT⟩ := eventually_atTop.1 hev
    have := hT (max T 0) (le_max_left _ _)
    have := (hlow (max T 0) (le_max_right _ _)).2
    linarith

/-! ## Hysteresis: the ending depends on the force's history -/

/-- Close enough to Asis, every path comes home, at any force βλ > 0: within e of Asis in
each of C, E and A, where e ≤ 1/4, δe ≤ βλ and 2(γ + 1)e ≤ α. -/
theorem near_asis_home (α β γ δ η lam e : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (he4 : e ≤ 1 / 4) (heL : δ * e ≤ β * lam) (heα : 2 * (γ + 1) * e ≤ α)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hC10 : C 0 ≤ 1) (hA10 : A 0 ≤ 1)
    (hCe : 1 - C 0 < e) (hEe : E 0 < e) (hAe : 1 - A 0 < e) :
    ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
        ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t) := by
  have he0 : 0 < e := by linarith
  have hγe : γ * e < α / 2 := by nlinarith
  have hA0 : 3 / 4 ≤ A 0 := by linarith
  have h2 : 0 < α * A 0 * (1 - E 0) - γ * E 0 := by
    have k1 : α * (9 / 16) ≤ α * A 0 * (1 - E 0) := by
      have : 9 / 16 ≤ A 0 * (1 - E 0) := by nlinarith
      nlinarith
    have k2 : γ * E 0 ≤ γ * e := mul_le_mul_of_nonneg_left hEe.le hγ
    linarith
  have h3 : 0 ≤ β * lam - δ * (1 - A 0) * (1 - E 0) := by
    have : (1 - A 0) * (1 - E 0) ≤ e := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hδ]
  exact Return.r2_closed_reaches_asis α β γ δ η lam C E A hα hγ hδ hη hL hC hE hA hE0
    (by linarith) (by linarith) hC10 (by linarith) hA10 (by linarith) h2 h3

/-- Hysteresis (any constants with α, γ > 0). Take a force βλ_lo below λc and a force
βλ_hi above it. There is a start with a self such that held at the low force its self is
lost, at a fixed exponential rate; but raise the force to the high one for a while (until a
time T that depends only on that path) and then bring it back down to the low force, and
the path comes home to Asis. Same start, same final force, different ending: the ending
remembers the force's history. -/
theorem hysteresis (α β γ δ η lo hi : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hLlo : 0 < β * lo)
    (hlow : (γ < α → β * lo * (α + γ) ^ 2 < δ * α * γ) ∧ (α ≤ γ → 4 * (β * lo) < δ))
    (hLhi : 0 < β * hi) (hno : δ * α * γ < β * hi * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * hi)) :
    ∃ C0 E0 A0 r : ℝ, 0 < C0 ∧ C0 ≤ 1 ∧ 0 ≤ E0 ∧ E0 ≤ 1 ∧ 0 ≤ A0 ∧ A0 ≤ 1 ∧ 0 < r ∧
      -- held at the low force: lost
      (∀ C E A : ℝ → ℝ, C 0 = C0 → E 0 = E0 → A 0 = A0 →
        (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lo (E t) (A t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t) →
        ∀ t, 0 ≤ t → C t ≤ C0 * exp (-r * t)) ∧
      -- raised to the high force, then brought back: home
      (∀ X Y Z : ℝ → ℝ, X 0 = C0 → Y 0 = E0 → Z 0 = A0 →
        (∀ t, 0 ≤ t → HasDerivAt X (Return.exoC α γ (X t) (Y t) (Z t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt Y (Return.exoE β δ hi (Y t) (Z t)) t) →
        (∀ t, 0 ≤ t → HasDerivAt Z (Return.exoA η (X t) (Y t) (Z t)) t) →
        ∃ T, 0 ≤ T ∧ ∀ C E A : ℝ → ℝ, C 0 = X T → E 0 = Y T → A 0 = Z T →
          (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t) →
          (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lo (E t) (A t)) t) →
          (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t) →
          ∃ s K T' : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T' ∧ ∀ t, 0 ≤ t →
            (1 - C (t + T')) + K * E (t + T') + (1 - A (t + T'))
              ≤ ((1 - C T') + K * E T' + (1 - A T')) * exp (-s * t)) := by
  obtain ⟨C0, E0, A0, r, h1, h2, h3, h4, h5, h6, h7, -, h8⟩ :=
    Transition.lost_start_below α β γ δ η lo hα hγ.le hδ hη hLlo hlow
  refine ⟨C0, E0, A0, r, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro X Y Z hX0 hY0 hZ0 hX hY hZ
  -- the size e of "close to Asis" for the low force, and m ≤ e for the high one
  set e : ℝ := min (1 / 4) (min (β * lo / (δ + 1)) (α / (2 * (γ + 1)))) with he
  have hd1 : 0 < δ + 1 := by linarith
  have hg1 : 0 < 2 * (γ + 1) := by linarith
  have he0 : 0 < e := lt_min (by norm_num) (lt_min (div_pos hLlo hd1) (div_pos hα hg1))
  have he4 : e ≤ 1 / 4 := min_le_left _ _
  have heL : δ * e ≤ β * lo := by
    have h : e ≤ β * lo / (δ + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hd1] at h
    nlinarith
  have heα : 2 * (γ + 1) * e ≤ α := by
    have h : e ≤ α / (2 * (γ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hg1] at h
    linarith
  set m : ℝ := min e (β * hi / (δ + 1)) with hm
  have hm0 : 0 < m := lt_min he0 (div_pos hLhi hd1)
  have hme : m ≤ e := min_le_left _ _
  have hmL : δ * m < β * hi := by
    have h : m ≤ β * hi / (δ + 1) := min_le_right _ _
    rw [le_div_iff₀ hd1] at h
    nlinarith
  -- the high-force path comes home (Theorem 3 above λc)
  obtain ⟨s, K, T0, hs, hK, hT0, hW⟩ := Return.global_between α β γ δ η hi X Y Z hα hγ.le hδ hη
    hLhi hno hq hX hY hZ (by rw [hY0]; exact h3) (by rw [hY0]; exact h4) (by rw [hX0]; exact h1)
    (by rw [hX0]; exact h2) (by rw [hZ0]; exact h5) (by rw [hZ0]; exact h6)
  have hw := Return.walls α β γ δ η hi X Y Z hγ.le hη hX hY hZ (by rw [hY0]; exact h3)
    (by rw [hX0]; exact h1.le) (by rw [hX0]; exact h2) (by rw [hZ0]; exact h6)
  have hW0 : 0 ≤ (1 - X T0) + K * Y T0 + (1 - Z T0) := by
    obtain ⟨e0, -, a1, c1⟩ := hw T0 hT0
    have := mul_nonneg hK e0
    linarith
  obtain ⟨T1, hT1, hb1⟩ := Return.eventually_below _ s m hW0 hs hm0
  -- from T0 + T1 on, 1 − C and 1 − A stay below m
  have hnear : ∀ t, T0 + T1 ≤ t → 1 - X t < m ∧ 1 - Z t < m := by
    intro t ht
    have h := hW (t - T0) (by linarith)
    have hb := hb1 (t - T0) (by linarith)
    have ht' : t - T0 + T0 = t := by ring
    rw [ht'] at h
    obtain ⟨e0, -, a1, c1⟩ := hw t (by linarith)
    have := mul_nonneg hK e0
    constructor <;> linarith
  -- and E decays at rate βλ_hi − δm
  set U := T0 + T1 with hU
  have hU0 : 0 ≤ U := by linarith
  have hEd : ∀ t, 0 ≤ t → Y (t + U) ≤ Y (0 + U) * exp (-(β * hi - δ * m) * t) := by
    intro t ht
    refine Return.decay (fun x => Y (x + U)) (fun x => Return.exoE β δ hi (Y (x + U)) (Z (x + U)))
      (β * hi - δ * m) (Return.shift_deriv Y _ U hU0 hY) ?_ t ht
    intro x hx
    obtain ⟨e0, -, a1, -⟩ := hw (x + U) (by linarith)
    have hA := (hnear (x + U) (by linarith)).2
    have := Return.settle_E_rate β δ hi m (Y (x + U)) (Z (x + U)) hδ e0 (by linarith) a1
    linarith
  have hYU : 0 ≤ Y (0 + U) := (hw (0 + U) (by linarith)).1
  obtain ⟨T2, hT2, hb2⟩ := Return.eventually_below (Y (0 + U)) (β * hi - δ * m) e hYU
    (by linarith) he0
  refine ⟨T2 + U, by linarith, ?_⟩
  intro C E A hC0 hE0 hA0 hC hE hA
  have hn := hnear (T2 + U) (by linarith)
  have hyE := (hEd T2 hT2).trans_lt (hb2 T2 le_rfl)
  obtain ⟨e0, -, a1, c1⟩ := hw (T2 + U) (by linarith)
  exact near_asis_home α β γ δ η lo e C E A hα hγ.le hδ hη hLlo he4 heL heα hC hE hA
    (by rw [hE0]; exact e0) (by rw [hC0]; exact c1) (by rw [hA0]; exact a1)
    (by rw [hC0]; linarith) (by rw [hE0]; exact hyE) (by rw [hA0]; linarith)

/-! ## Exactly at λc -/

/-- At λc itself (α > γ): let go's upper level is E = α/(α + γ), and there its self's
rate μ is exactly 0, so one stability number is 0 while the other two have negative real
part; no resting Eclipse with a self exists; and no state of no return exists. The
straight-line part cannot decide let go here (0 is neither stable nor unstable), and
nothing at λc can trap a self the way the region of no return does below it. -/
theorem at_lc (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α) (hδ : 0 < δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hlc : β * lam * (α + γ) ^ 2 = δ * α * γ) :
    -- let go's upper level and its zero rate
    δ * (α / (α + γ)) * (1 - α / (α + γ)) = β * lam ∧ 1 / 2 < α / (α + γ) ∧
    α * (1 - α / (α + γ)) - γ * (α / (α + γ)) = 0 ∧
    (Transition.jacW α β γ δ η lam 0 (α / (α + γ)) (1 - α / (α + γ))).det = 0 ∧
    (∀ z : ℂ, z ^ 2 + ((δ : ℂ) * (α / (α + γ) : ℝ) ^ 2 + η) * z
        + (η : ℂ) * δ * (α / (α + γ) : ℝ) * (2 * (α / (α + γ) : ℝ) - 1) = 0 → z.re < 0) ∧
    -- no resting Eclipse with a self
    (∀ C E : ℝ, 0 < C → C ≤ E → E ≤ 1 → α * (1 - (E - C)) * (1 - C) = γ * E →
      δ * (E - C) * (1 - E) ≠ β * lam) ∧
    -- no state of no return
    (∀ C E A : ℝ, 0 < C → E ≤ 1 → α * max A (1 - E + C) < γ * E →
      ¬ β * lam ≤ δ * (1 - max A (1 - E + C)) * (1 - E)) := by
  have hs : 0 < α + γ := by linarith
  set E := α / (α + γ) with hE
  have hEs : (α + γ) * E = α := by rw [hE]; field_simp
  have hlev : δ * E * (1 - E) = β * lam := by
    have h1 : (α + γ) ^ 2 * (δ * E * (1 - E)) = δ * α * γ := by
      have : (α + γ) * (1 - E) = γ := by linarith
      calc (α + γ) ^ 2 * (δ * E * (1 - E)) = δ * ((α + γ) * E) * ((α + γ) * (1 - E)) := by ring
        _ = δ * α * γ := by rw [hEs, this]
    have h2 : (α + γ) ^ 2 * (β * lam) = δ * α * γ := by linarith
    have hs2 : (α + γ) ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hs2 (h1.trans h2.symm)
  have hhalf : 1 / 2 < E := by nlinarith
  have hmu : α * (1 - E) - γ * E = 0 := by linarith
  refine ⟨hlev, hhalf, hmu, ?_, ?_, ?_, ?_⟩
  · have h := Transition.letgo_charpoly_real α β γ δ η lam E hlev 0
    rw [hmu] at h
    simpa using h
  · intro z hz
    have hT : 0 < δ * E ^ 2 + η := by positivity
    have hD : 0 < η * δ * E * (2 * E - 1) := by
      have : 0 < 2 * E - 1 := by linarith
      have : 0 < E := by linarith
      positivity
    exact Transition.quad_stable _ _ z hT hD (by push_cast; linear_combination hz)
  · intro C E' hC hCE hE1 hrC hrE
    have := Transition.eclipse_strictly_below α β γ δ lam C E' hα hγ hδ hC hCE hE1 hrC hrE
    linarith
  · intro C E' A hC hE1 hV1 hV2
    have := (Return.v_needs_low_force α β γ δ lam C E' A hα hγ.le hδ.le hL hC hE1 hV1 hV2).1 hαγ
    linarith

/-! ## Lasting Eclipses for any constants -/

/-- One row of the weighted Gershgorin bound: (z − m)x = b y + c y' with b, c ≥ 0,
‖x‖ = t·vₐ, ‖y‖ ≤ t·v_b, ‖y'‖ ≤ t·v_c, x ≠ 0 and m vₐ + b v_b + c v_c < 0 give Re z < 0. -/
theorem row_bound (m b c va vb vc t : ℝ) (x y y' z : ℂ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hva : 0 < va) (hx : ‖x‖ = t * va) (hy : ‖y‖ ≤ t * vb) (hy' : ‖y'‖ ≤ t * vc) (hx0 : x ≠ 0)
    (hrow : m * va + b * vb + c * vc < 0) (h : (z - m) * x = b * y + c * y') : z.re < 0 := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have ht : 0 < t := by
    by_contra hc'
    push Not at hc'
    nlinarith
  have h1 : ‖z - m‖ * ‖x‖ ≤ b * (t * vb) + c * (t * vc) := by
    rw [← norm_mul, h]
    calc ‖(b : ℂ) * y + c * y'‖ ≤ ‖(b : ℂ) * y‖ + ‖(c : ℂ) * y'‖ := norm_add_le _ _
      _ = b * ‖y‖ + c * ‖y'‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb,
            Real.norm_of_nonneg hc]
      _ ≤ b * (t * vb) + c * (t * vc) :=
          add_le_add (mul_le_mul_of_nonneg_left hy hb) (mul_le_mul_of_nonneg_left hy' hc)
  have h2 : ‖z - m‖ * ‖x‖ < -m * ‖x‖ := by
    have hm := mul_lt_mul_of_pos_left hrow ht
    rw [hx] at h1 ⊢
    nlinarith
  have h3 : ‖z - m‖ < -m := lt_of_mul_lt_mul_right h2 hxp.le
  have h4 : (z - m).re ≤ ‖z - m‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.ofReal_re] at h4
  linarith

/-- Weighted Gershgorin: a real 3 × 3 matrix whose entries off the diagonal are ≥ 0, with a
positive weight v that it sends strictly below 0 in every row, has every stability number
with negative real part. -/
theorem weighted_gershgorin (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : ∀ i j, i ≠ j → 0 ≤ M i j)
    (v : Fin 3 → ℝ) (hv : ∀ i, 0 < v i)
    (hMv : ∀ i, M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 < 0) (z : ℂ)
    (hz : (Transition.toC M - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0) : z.re < 0 := by
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖w j‖ / v j)
    Finset.univ_nonempty
  set t := ‖w i‖ / v i with htdef
  have hle : ∀ j, ‖w j‖ ≤ t * v j := fun j => by
    have := hi j (Finset.mem_univ j)
    rwa [div_le_iff₀ (hv j)] at this
  have hti : ‖w i‖ = t * v i := by rw [htdef, div_mul_cancel₀ _ (hv i).ne']
  have hwi : w i ≠ 0 := by
    intro h0
    apply hw0
    funext j
    have h1 : t = 0 := by rw [htdef, h0, norm_zero, zero_div]
    have := hle j
    rw [h1, zero_mul] at this
    exact norm_le_zero_iff.mp this
  have row : ∀ k, (↑(M k 0) - (if k = 0 then z else 0)) * w 0
      + (↑(M k 1) - (if k = 1 then z else 0)) * w 1
      + (↑(M k 2) - (if k = 2 then z else 0)) * w 2 = 0 := by
    intro k
    have := congrFun hw k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply,
      Transition.toC, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Pi.zero_apply] at this
    fin_cases k <;> simpa [mul_comm] using this
  fin_cases i
  · have r := row 0
    simp only [↓reduceIte, sub_zero, Fin.reduceEq, Fin.isValue] at r
    exact row_bound (M 0 0) (M 0 1) (M 0 2) (v 0) (v 1) (v 2) t (w 0) (w 1) (w 2) z
      (hM 0 1 (by decide)) (hM 0 2 (by decide)) (hv 0) hti (hle 1) (hle 2) hwi (hMv 0)
      (by linear_combination -r)
  · have r := row 1
    simp only [↓reduceIte, sub_zero, Fin.reduceEq, Fin.isValue] at r
    exact row_bound (M 1 1) (M 1 0) (M 1 2) (v 1) (v 0) (v 2) t (w 1) (w 0) (w 2) z
      (hM 1 0 (by decide)) (hM 1 2 (by decide)) (hv 1) hti (hle 0) (hle 2) hwi
      (by have := hMv 1; linarith) (by linear_combination -r)
  · have r := row 2
    simp only [↓reduceIte, sub_zero, Fin.reduceEq, Fin.isValue] at r
    exact row_bound (M 2 2) (M 2 0) (M 2 1) (v 2) (v 0) (v 1) t (w 2) (w 0) (w 1) z
      (hM 2 0 (by decide)) (hM 2 1 (by decide)) (hv 2) hti (hle 0) (hle 1) hwi
      (by have := hMv 2; linarith) (by linear_combination -r)

/-- The number that decides a resting Eclipse: det J = C E δ η R(C, E) (Transition.detR). -/
theorem detR_neg_bounds (α γ C E : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hC : 0 < C) (hCE : C < E)
    (hE1 : E < 1) (hR : Transition.detR α γ C E < 0) : 1 + C < 2 * E ∧ E < 2 * C := by
  unfold Transition.detR at hR
  have hQ : 2 * (E - C) ^ 2 + C - 2 * E + 1 < 0 := by
    have : 0 < γ * (1 - E) := mul_pos hγ (by linarith)
    have key : 2 * C ^ 2 * α - 4 * C * E * α + C * α + 2 * E ^ 2 * α - 2 * E * α - E * γ + α + γ
        = α * (2 * (E - C) ^ 2 + C - 2 * E + 1) + γ * (1 - E) := by ring
    rw [key] at hR
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hα.le h]
  constructor
  · nlinarith [sq_nonneg (E - C)]
  · -- with u = E − C: C > 2u² − 2u + 1, and u < 1/2 or E > 1
    nlinarith [sq_nonneg (E - C), mul_pos hC hC]

/-- The Jacobian at an Eclipse with its signs turned to the order (C up, E down, A up). -/
noncomputable def kOrd (α γ δ η C E : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(α * (1 - E + C) * C), γ * C, α * C * (1 - C);
     0, -(δ * (E - C) * E), δ * E * (1 - E);
     η, η, -η]

/-- Stability test for any constants: a resting Eclipse (0 < C < E < 1, A = 1 − E + C) with
R(C, E) < 0 has every stability number with negative real part. (With R > 0 it is a saddle:
det J > 0, `Transition.pos_det_unstable`.) -/
theorem eclipse_stable_of_neg (α β γ δ η lam C E : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ)
    (hη : 0 < η) (hC : 0 < C) (hCE : C < E) (hE1 : E < 1)
    (hrestC : α * (1 - (E - C)) * (1 - C) = γ * E)
    (hrestE : δ * (E - C) * (1 - E) = β * lam)
    (hR : Transition.detR α γ C E < 0) (z : ℂ)
    (hz : (Transition.toC (Transition.jacW α β γ δ η lam C E (1 - E + C))
      - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0) : z.re < 0 := by
  obtain ⟨hq, hp⟩ := detR_neg_bounds α γ C E hα hγ hC hCE hE1 hR
  -- the same numbers as the order-turned matrix
  have hsame : (Transition.toC (kOrd α γ δ η C E) - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det
      = (Transition.toC (Transition.jacW α β γ δ η lam C E (1 - E + C))
        - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det := by
    have hJ : Transition.jacW α β γ δ η lam C E (1 - E + C)
        = !![-(α * (1 - E + C) * C), -(γ * C), α * C * (1 - C);
             0, -(δ * (E - C) * E), -(δ * (1 - E) * E);
             η, -η, -η] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Transition.jacW]
      · linear_combination hrestC
      · linear_combination hrestE
    rw [hJ, Matrix.det_fin_three, Matrix.det_fin_three]
    simp [Transition.toC, kOrd]
    ring
  rw [← hsame] at hz
  set p := α * (1 - E + C) * C
  set q := δ * (E - C) * E
  set k := δ * E * (1 - E)
  set gC := γ * C
  set aC1 := α * C * (1 - C)
  have hp0 : 0 < p := by
    have : 0 < 1 - E + C := by linarith
    positivity
  have hk0 : 0 < k := by
    have : 0 < E := by linarith
    have : 0 < 1 - E := by linarith
    positivity
  have hgC : 0 < gC := by positivity
  have haC1 : 0 < aC1 := by
    have : 0 < 1 - C := by linarith
    positivity
  have hqk : k < q := by
    have : 0 < δ * E * (2 * E - C - 1) := by
      have : 0 < E := by linarith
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
    have : 0 < C * E * δ * η := by
      have : 0 < E := by linarith
      positivity
    nlinarith
  set v : Fin 3 → ℝ := ![aC1 * η + aC1 * q + η * gC + η * (q - k) + gC * k,
    η * (k + (p - aC1)) + k * p, η * gC + η * p + η * q + p * q] with hvdef
  have hq0 : 0 < q := by linarith
  refine weighted_gershgorin (kOrd α γ δ η C E) ?_ v ?_ ?_ z hz
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (change (0 : ℝ) ≤ 0; exact le_rfl)
      | (change 0 ≤ γ * C; exact hgC.le)
      | (change 0 ≤ α * C * (1 - C); exact haC1.le)
      | (change 0 ≤ δ * E * (1 - E); exact hk0.le)
      | (change 0 ≤ η; exact hη.le)
  · intro i
    fin_cases i
    · change 0 < aC1 * η + aC1 * q + η * gC + η * (q - k) + gC * k
      have : 0 < q - k := by linarith
      positivity
    · change 0 < η * (k + (p - aC1)) + k * p
      have : 0 < p - aC1 := by linarith
      positivity
    · change 0 < η * gC + η * p + η * q + p * q
      positivity
  · intro i
    fin_cases i
    · change -(α * (1 - E + C) * C) * v 0 + γ * C * v 1 + α * C * (1 - C) * v 2 < 0
      simp only [hvdef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      nlinarith
    · change 0 * v 0 + -(δ * (E - C) * E) * v 1 + δ * E * (1 - E) * v 2 < 0
      simp only [hvdef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      nlinarith
    · change η * v 0 + η * v 1 + -η * v 2 < 0
      simp only [hvdef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      nlinarith

/-- With R(C, E) > 0 a resting Eclipse is a saddle: some stability number is a positive real. -/
theorem eclipse_saddle_pos (α β γ δ η lam C E : ℝ) (hδ : 0 < δ) (hη : 0 < η) (hC : 0 < C)
    (hCE : C < E) (hrestC : α * (1 - (E - C)) * (1 - C) = γ * E)
    (hrestE : δ * (E - C) * (1 - E) = β * lam) (hR : 0 < Transition.detR α γ C E) :
    ∃ x : ℝ, 0 < x ∧ (Transition.jacW α β γ δ η lam C E (1 - E + C)
      - x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
  apply Transition.pos_det_unstable
  rw [Transition.eclipse_det α β γ δ η lam C E hrestC hrestE]
  have : 0 < E := by linarith
  positivity

/-- A real root of det(M − x·1) is also a root over ℂ. -/
theorem toC_root (M : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ)
    (h : (M - x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0) :
    (Transition.toC M - (x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 := by
  rw [Matrix.det_fin_three] at h ⊢
  simp only [Transition.toC, Matrix.map_apply, Complex.coe_smul, Fin.isValue, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one, ne_eq, Fin.reduceEq,
    not_false_eq_true, Matrix.one_apply_ne, smul_zero, sub_zero, smul_eq_mul, mul_zero] at h ⊢
  exact_mod_cast h

/-- The polynomial F(u, C) behind R: with u = E − C, E · R = α · F at rest. -/
noncomputable def fR (u C : ℝ) : ℝ :=
  (2 * u ^ 2 - 2 * u + 1 - C) * (u + C) + (1 - u) * (1 - C) * (1 - u - C)

theorem detR_fR (α γ C E : ℝ) (hrestC : α * (1 - (E - C)) * (1 - C) = γ * E) :
    E * Transition.detR α γ C E = α * fR (E - C) C := by
  unfold Transition.detR fR
  linear_combination (E - 1) * hrestC

/-- F < 0 inside the triangle forces 8X² − 18XY − 27Y² > 0 (X = u + C, Y = (1 − u)(1 − C)). -/
theorem fR_neg_bound (u C : ℝ) (hC : 0 < C) (hu : 0 < u) (h1 : u + C < 1) (hF : fR u C < 0) :
    0 < 8 * (u + C) ^ 2 - 18 * (u + C) * ((1 - u) * (1 - C)) - 27 * ((1 - u) * (1 - C)) ^ 2 := by
  unfold fR at hF
  have hQ : 2 * u ^ 2 - 2 * u + 1 - C < 0 := by
    by_contra h
    push Not at h
    have : 0 < (1 - u) * (1 - C) * (1 - u - C) := by
      have : 0 < 1 - u := by linarith
      have : 0 < 1 - C := by linarith
      have : 0 < 1 - u - C := by linarith
      positivity
    nlinarith [mul_nonneg h (by linarith : (0 : ℝ) ≤ u + C)]
  nlinarith [mul_pos hC hu, sq_nonneg (u - 1 / 3), sq_nonneg (C - 3 / 5),
    mul_pos (sub_pos.2 h1) hu, mul_pos (sub_pos.2 h1) hC]

/-- NONE BELOW THE LINE: a lasting (R < 0) resting Eclipse needs 8α² > 18αγ + 27γ², that is
α/γ above (9 + 3√33)/8 ≈ 3.279, whatever δ, η, β and λ. -/
theorem lasting_eclipse_needs (α γ C E : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hC : 0 < C)
    (hCE : C < E) (hE1 : E < 1) (hrestC : α * (1 - (E - C)) * (1 - C) = γ * E)
    (hR : Transition.detR α γ C E < 0) :
    18 * α * γ + 27 * γ ^ 2 < 8 * α ^ 2 := by
  have hF : fR (E - C) C < 0 := by
    have h := detR_fR α γ C E hrestC
    have hE : 0 < E := by linarith
    have : E * Transition.detR α γ C E < 0 := mul_neg_of_pos_of_neg hE hR
    rw [h] at this
    by_contra h'
    push Not at h'
    nlinarith
  have hG := fR_neg_bound (E - C) C hC (by linarith) (by linarith) hF
  have hY : 0 < (1 - (E - C)) * (1 - C) := by
    have : 0 < 1 - (E - C) := by linarith
    have : 0 < 1 - C := by linarith
    positivity
  set Y := (1 - (E - C)) * (1 - C) with hYdef
  have hX : α * Y = γ * E := by rw [hYdef, ← hrestC]; ring
  have hXE : E - C + C = E := by ring
  rw [hXE] at hG
  -- multiply 8E² − 18EY − 27Y² > 0 by γ² and use γE = αY
  have key : γ ^ 2 * (8 * E ^ 2 - 18 * E * Y - 27 * Y ^ 2)
      = Y ^ 2 * (8 * α ^ 2 - 18 * α * γ - 27 * γ ^ 2) := by
    linear_combination (8 * (γ * E + α * Y) - 18 * γ * Y) * (-hX)
  have h1 : 0 < Y ^ 2 * (8 * α ^ 2 - 18 * α * γ - 27 * γ ^ 2) := by
    rw [← key]
    positivity
  have h2 : 0 < 8 * α ^ 2 - 18 * α * γ - 27 * γ ^ 2 := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg Y]
  linarith

/-- The rest of an Eclipse: the three equations hold at A = 1 − E + C. -/
theorem eclipse_rest_eqs (α β γ δ η lam C E : ℝ) (hCE : C < E)
    (hrestC : α * (1 - (E - C)) * (1 - C) = γ * E)
    (hrestE : δ * (E - C) * (1 - E) = β * lam) :
    Return.exoC α γ C E (1 - E + C) = 0 ∧ Return.exoE β δ lam E (1 - E + C) = 0 ∧
      Return.exoA η C E (1 - E + C) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have : Return.exoC α γ C E (1 - E + C) = C * (α * (1 - (E - C)) * (1 - C) - γ * E) := by
      unfold Return.exoC
      ring
    rw [this, hrestC, sub_self, mul_zero]
  · have : Return.exoE β δ lam E (1 - E + C) = E * (δ * (E - C) * (1 - E) - β * lam) := by
      unfold Return.exoE
      ring
    rw [this, hrestE, sub_self, mul_zero]
  · have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
    unfold Return.exoA
    rw [hm]
    ring

/-- ONE ABOVE THE LINE: whenever 8α² > 18αγ + 27γ² (any δ, η, β > 0) there is a force below λc
with a resting Eclipse whose stability numbers all have negative real part: a lasting Eclipse.
For α ≤ 4γ it sits at E − C = 1/3; for α ≥ 4γ at E − C = γ/α. -/
theorem lasting_eclipse_exists (α β γ δ η : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hη : 0 < η) (h : 18 * α * γ + 27 * γ ^ 2 < 8 * α ^ 2) :
    ∃ lam C E, 0 < lam ∧ β * lam * (α + γ) ^ 2 < δ * α * γ ∧ 0 < C ∧ C < E ∧ E < 1 ∧
      Return.exoC α γ C E (1 - E + C) = 0 ∧ Return.exoE β δ lam E (1 - E + C) = 0 ∧
      Return.exoA η C E (1 - E + C) = 0 ∧
      ∀ z : ℂ, (Transition.toC (Transition.jacW α β γ δ η lam C E (1 - E + C))
        - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 → z.re < 0 := by
  have h2a : γ < 2 * α := by nlinarith
  -- pick C and E, then everything follows from the two rest equations and R < 0
  obtain ⟨C, E, hC, hCE, hE1, hrestC, hR⟩ : ∃ C E, 0 < C ∧ C < E ∧ E < 1 ∧
      α * (1 - (E - C)) * (1 - C) = γ * E ∧ Transition.detR α γ C E < 0 := by
    rcases le_total α (4 * γ) with h4 | h4
    · have hd : 0 < 2 * α + 3 * γ := by linarith
      refine ⟨(2 * α - γ) / (2 * α + 3 * γ), (2 * α - γ) / (2 * α + 3 * γ) + 1 / 3,
        div_pos (by linarith) hd, by linarith, ?_, ?_, ?_⟩
      · rw [div_add' _ _ _ hd.ne', div_lt_one hd]
        linarith
      · field_simp
        ring
      · have e : Transition.detR α γ ((2 * α - γ) / (2 * α + 3 * γ))
            ((2 * α - γ) / (2 * α + 3 * γ) + 1 / 3)
            = -(8 * α ^ 2 - 18 * α * γ - 27 * γ ^ 2) / (9 * (2 * α + 3 * γ)) := by
          unfold Transition.detR
          field_simp
          ring
        rw [e]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    · have ha2 : 0 < α ^ 2 := by positivity
      have hn : 0 < α ^ 2 - 3 * α * γ - γ ^ 2 := by nlinarith
      refine ⟨(α ^ 2 - α * γ - γ ^ 2) / α ^ 2, (α ^ 2 - γ ^ 2) / α ^ 2,
        div_pos (by nlinarith) ha2, ?_, ?_, ?_, ?_⟩
      · rw [div_lt_div_iff_of_pos_right ha2]
        nlinarith
      · rw [div_lt_one ha2]
        nlinarith
      · field_simp
        ring
      · have e : Transition.detR α γ ((α ^ 2 - α * γ - γ ^ 2) / α ^ 2) ((α ^ 2 - γ ^ 2) / α ^ 2)
            = -(γ * (α ^ 2 - 3 * α * γ - γ ^ 2)) / α ^ 2 := by
          unfold Transition.detR
          field_simp
          ring
        rw [e]
        exact div_neg_of_neg_of_pos (by linarith [mul_pos hγ hn]) ha2
  -- the force that makes E rest
  set lam := δ * (E - C) * (1 - E) / β with hlam
  have hrestE : δ * (E - C) * (1 - E) = β * lam := by
    rw [hlam]
    field_simp
  have hlam0 : 0 < lam := by
    have : 0 < E - C := by linarith
    have : 0 < 1 - E := by linarith
    positivity
  obtain ⟨e1, e2, e3⟩ := eclipse_rest_eqs α β γ δ η lam C E hCE hrestC hrestE
  refine ⟨lam, C, E, hlam0,
    Transition.eclipse_strictly_below α β γ δ lam C E hα hγ hδ hC hCE.le hE1.le hrestC hrestE,
    hC, hCE, hE1, e1, e2, e3, fun z hz => ?_⟩
  exact eclipse_stable_of_neg α β γ δ η lam C E hα hγ hδ hη hC hCE hE1 hrestC hrestE hR z hz

/-- THE LINE FOR ANY CONSTANTS: some force gives a lasting resting Eclipse (every stability
number with negative real part) exactly when 8α² > 18αγ + 27γ², i.e. α/γ > (9 + 3√33)/8. -/
theorem lasting_eclipse_iff (α β γ δ η : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hη : 0 < η) :
    (∃ lam C E, 0 < C ∧ C < E ∧ E < 1 ∧
      Return.exoC α γ C E (1 - E + C) = 0 ∧ Return.exoE β δ lam E (1 - E + C) = 0 ∧
      ∀ z : ℂ, (Transition.toC (Transition.jacW α β γ δ η lam C E (1 - E + C))
        - z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 → z.re < 0)
      ↔ 18 * α * γ + 27 * γ ^ 2 < 8 * α ^ 2 := by
  constructor
  · rintro ⟨lam, C, E, hC, hCE, hE1, hc, he, hst⟩
    have hrestC : α * (1 - (E - C)) * (1 - C) = γ * E := by
      unfold Return.exoC at hc
      have h0 : C * (α * (1 - (E - C)) * (1 - C) - γ * E) = 0 := by linear_combination hc
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · linarith
    have hrestE : δ * (E - C) * (1 - E) = β * lam := by
      unfold Return.exoE at he
      have h0 : E * (δ * (E - C) * (1 - E) - β * lam) = 0 := by linear_combination he
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · linarith
    apply lasting_eclipse_needs α γ C E hα hγ hC hCE hE1 hrestC
    rcases lt_trichotomy (Transition.detR α γ C E) 0 with hR | hR | hR
    · exact hR
    · exfalso
      have h0 : (Transition.jacW α β γ δ η lam C E (1 - E + C)
          - (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
        rw [zero_smul, sub_zero, Transition.eclipse_det α β γ δ η lam C E hrestC hrestE, hR,
          mul_zero]
      have := hst _ (toC_root _ 0 h0)
      simp at this
    · exfalso
      obtain ⟨x, hx, hx0⟩ := eclipse_saddle_pos α β γ δ η lam C E hδ hη hC hCE hrestC hrestE hR
      have := hst _ (toC_root _ x hx0)
      simp at this
      linarith
  · intro h
    obtain ⟨lam, C, E, -, -, hC, hCE, hE1, e1, e2, -, hst⟩ :=
      lasting_eclipse_exists α β γ δ η hα hβ hγ hδ hη h
    exact ⟨lam, C, E, hC, hCE, hE1, e1, e2, hst⟩

end Lasting
