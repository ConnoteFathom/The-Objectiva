import Return

/-!
# No loops (limit cycles)

Hilbert's 16th problem asks how many closed loops (limit cycles) a system of equations
like the Exonegalysis can have. That problem is about every polynomial system in the
plane and is still open; this file is only about our own three equations.

A loop is a path that comes back to where it was: C, E and A repeat with some period
P > 0, for every time. Three results:

* `loop_unordered`: two points of a loop that are in the order the equations keep
  (C up, E down, A up, as in `Return.order_kept`) are the same point. This is the
  heart of Hirsch's theorem on monotone systems: Kamke's order carries the earlier point
  below the later one for good, and over a whole period the gap must average to 0, so it
  is 0.
* `letgo_face_no_loop`: on the let-go face (C = 0) there are no loops at any force. Every
  loop there is a resting point.
* `no_loop_above`: under a constant force above λc there are no loops with C > 0 at the
  start either: the only one is Asis standing still.

At exactly λc there are no loops either (`Lasting.no_loop_at_lc`, from `Lasting.home_at_lc`).
What is not proved: for a force below λc, a loop with C > 0 inside the cube. The engine
finds none (see `tests/test_lean.py`, `Cycles`). What is proved narrows where one could
be: no two of its points are in order (`loop_unordered`), it never enters the closed
region R2 (`loop_avoids_r2`), and it never enters a state of no return
(`loop_avoids_no_return`).
-/

namespace Cycles

open Real Topology Filter Return

/-- A function that follows a rate from time 0 on and repeats with period P > 0 is
continuous at every time. -/
private theorem periodic_continuous (f f' : ℝ → ℝ) (P : ℝ) (hP : 0 < P)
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

/-- If a continuous function with period P is at least as large at every time after b as
at the same time after a, it is as large at b as at a: the gap averages to 0 over a
period, so it is 0. -/
private theorem shift_eq (f : ℝ → ℝ) (P a b : ℝ) (hP : 0 < P) (hp : Function.Periodic f P)
    (hc : Continuous f) (hle : ∀ τ, 0 ≤ τ → f (τ + a) ≤ f (τ + b)) : f a = f b := by
  have key : ∀ d : ℝ, ∫ τ in (0 : ℝ)..P, f (τ + d) = ∫ x in (0 : ℝ)..P, f x := by
    intro d
    have h1 := hp.intervalIntegral_add_eq d 0
    rw [intervalIntegral.integral_comp_add_right]
    simp only [zero_add] at h1 ⊢
    rw [add_comm P d]
    exact h1
  have hcb : ∀ d : ℝ, Continuous (fun τ => f (τ + d)) := by
    intro d
    have hadd : Continuous (fun τ : ℝ => τ + d) := by fun_prop
    exact hc.comp hadd
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun τ => f (τ + b) - f (τ + a) := ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]
    exact (hcb b).sub (hcb a)
  have hint : ∫ τ in (0 : ℝ)..P, g τ = 0 := by
    rw [hg]
    change ∫ τ in (0 : ℝ)..P, (f (τ + b) - f (τ + a)) = 0
    rw [intervalIntegral.integral_sub ((hcb b).intervalIntegrable 0 P)
      ((hcb a).intervalIntegrable 0 P), key b, key a, sub_self]
  have hgnn : ∀ u, 0 ≤ u → 0 ≤ g u := by
    intro u hu
    rw [hg]
    change 0 ≤ f (u + b) - f (u + a)
    linarith [hle u hu]
  by_contra hne
  have h0le : f a ≤ f b := by simpa using hle 0 le_rfl
  have h0 : 0 < g 0 := by
    rw [hg]
    change 0 < f (0 + b) - f (0 + a)
    simp only [zero_add]
    exact sub_pos.2 (lt_of_le_of_ne h0le hne)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 ((hgc.tendsto 0).eventually (lt_mem_nhds h0))
  have hr : 0 < min (ε / 2) P := lt_min (by linarith) hP
  have hpos : 0 < ∫ τ in (0 : ℝ)..min (ε / 2) P, g τ := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hgc.intervalIntegrable _ _) ?_ hr
    intro x hx
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
    linarith [hx.2, min_le_left (ε / 2) P]
  have hnn : 0 ≤ ∫ τ in (min (ε / 2) P)..P, g τ :=
    intervalIntegral.integral_nonneg (min_le_right _ _)
      (fun u hu => hgnn u (by linarith [hu.1, hr]))
  have hsum : (∫ τ in (0 : ℝ)..min (ε / 2) P, g τ) + (∫ τ in (min (ε / 2) P)..P, g τ)
      = ∫ τ in (0 : ℝ)..P, g τ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable (μ := MeasureTheory.volume) 0 (min (ε / 2) P))
      (hgc.intervalIntegrable (μ := MeasureTheory.volume) (min (ε / 2) P) P)
  linarith

/-- Hirsch's key step for our equations: two points of a loop that are in the order
(C up, E down, A up) are the same point. -/
theorem loop_unordered (α β γ δ η lam P a b : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hoC : C a ≤ C b) (hoE : E b ≤ E a) (hoA : A a ≤ A b) :
    C a = C b ∧ E a = E b ∧ A a = A b := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
  have hk := order_kept α β γ δ η lam
    (fun t => C (t + a)) (fun t => E (t + a)) (fun t => A (t + a))
    (fun t => C (t + b)) (fun t => E (t + b)) (fun t => A (t + b))
    hα hγ hδ hη hβlam
    (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) a ha hC)
    (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) a ha hE)
    (shift_deriv A (fun t => exoA η (C t) (E t) (A t)) a ha hA)
    (shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) b hb hC)
    (shift_deriv E (fun t => exoE β δ lam (E t) (A t)) b hb hE)
    (shift_deriv A (fun t => exoA η (C t) (E t) (A t)) b hb hA)
    (by simpa using (hw a ha).1) (by simpa using (hw2 a ha).1)
    (by simpa using (hw a ha).2.1) (by simpa using (hw a ha).2.2.2)
    (by simpa using (hw2 a ha).2) (by simpa using (hw a ha).2.2.1)
    (by simpa using (hw b hb).1) (by simpa using (hw2 b hb).1)
    (by simpa using (hw b hb).2.1) (by simpa using (hw b hb).2.2.2)
    (by simpa using (hw2 b hb).2) (by simpa using (hw b hb).2.2.1)
    (by simpa using hoC) (by simpa using hoE) (by simpa using hoA)
  have hCc := periodic_continuous C _ P hP hpC hC
  have hEc := periodic_continuous E _ P hP hpE hE
  have hAc := periodic_continuous A _ P hP hpA hA
  exact ⟨shift_eq C P a b hP hpC hCc (fun τ hτ => (hk τ hτ).1),
    (shift_eq E P b a hP hpE hEc (fun τ hτ => (hk τ hτ).2.1)).symm,
    shift_eq A P a b hP hpA hAc (fun τ hτ => (hk τ hτ).2.2)⟩

/-- On the let-go face (C = 0) there is no loop at any force: a loop there is a resting
point. At the time E is highest, A is highest too (else the two points would be in order,
which `loop_unordered` rules out), so both rates are 0 there: a resting point, which the
path never leaves (Kamke's order with the path standing still, both ways). -/
theorem letgo_face_no_loop (α β γ δ η lam P : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) (hface : ∀ t, C t = 0) :
    ∀ t, 0 ≤ t → E t = E 0 ∧ A t = A 0 := by
  have hC0 : 0 ≤ C 0 := le_of_eq (hface 0).symm
  have hC10 : C 0 ≤ 1 := (hface 0).le.trans zero_le_one
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
  have hEc := periodic_continuous E _ P hP hpE hE
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by linarith : P ≤ P + P)) hEc.continuousOn
  have ht0pos : 0 < t0 := by linarith [ht0.1]
  -- E is highest at t0, over all times
  have hEle : ∀ t, E t ≤ E t0 := by
    intro t
    obtain ⟨y, hy, hyt⟩ := hpE.exists_mem_Ico hP t P
    rw [hyt]
    exact isMaxOn_iff.1 hmax y (Set.Ico_subset_Icc_self hy)
  -- and so is A: otherwise the point at t0 would be below the point at t
  have hAle : ∀ t, 0 ≤ t → A t ≤ A t0 := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have h := loop_unordered α β γ δ η lam P t0 t C E A hα hγ hδ hη hβlam hC hE hA
      hE0 hE10 hC0 hC10 hA00 hA10 hP hpC hpE hpA ht0pos.le ht
      (le_of_eq (by rw [hface t0, hface t])) (hEle t) hlt.le
    linarith [h.2.2]
  have hlocE : IsLocalMax E t0 := Filter.Eventually.of_forall hEle
  have hlocA : IsLocalMax A t0 :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht0pos) (fun y hy => hAle y (Set.mem_Ioi.1 hy).le)
  have hE0' : exoE β δ lam (E t0) (A t0) = 0 := hlocE.hasDerivAt_eq_zero (hE t0 ht0pos.le)
  have hA0' : exoA η (C t0) (E t0) (A t0) = 0 := hlocA.hasDerivAt_eq_zero (hA t0 ht0pos.le)
  rw [hface t0] at hA0'
  have hC0' : exoC α γ 0 (E t0) (A t0) = 0 := by simp [exoC]
  -- the path standing still at its point at t0
  have hsC : ∀ t, 0 ≤ t → HasDerivAt (fun _ : ℝ => (0 : ℝ)) (exoC α γ 0 (E t0) (A t0)) t :=
    fun t _ => (hasDerivAt_const t (0 : ℝ)).congr_deriv hC0'.symm
  have hsE : ∀ t, 0 ≤ t → HasDerivAt (fun _ : ℝ => E t0) (exoE β δ lam (E t0) (A t0)) t :=
    fun t _ => (hasDerivAt_const t (E t0)).congr_deriv hE0'.symm
  have hsA : ∀ t, 0 ≤ t → HasDerivAt (fun _ : ℝ => A t0) (exoA η 0 (E t0) (A t0)) t :=
    fun t _ => (hasDerivAt_const t (A t0)).congr_deriv hA0'.symm
  have hdC := shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) t0 ht0pos.le hC
  have hdE := shift_deriv E (fun t => exoE β δ lam (E t) (A t)) t0 ht0pos.le hE
  have hdA := shift_deriv A (fun t => exoA η (C t) (E t) (A t)) t0 ht0pos.le hA
  have hE0t := (hw t0 ht0pos.le).1
  have hE1t := (hw2 t0 ht0pos.le).1
  have hA0t := (hw2 t0 ht0pos.le).2
  have hA1t := (hw t0 ht0pos.le).2.2.1
  have hk1 := order_kept α β γ δ η lam
    (fun t => C (t + t0)) (fun t => E (t + t0)) (fun t => A (t + t0))
    (fun _ => 0) (fun _ => E t0) (fun _ => A t0)
    hα hγ hδ hη hβlam hdC hdE hdA hsC hsE hsA
    (by simpa using hE0t) (by simpa using hE1t) (by simp [hface]) (by simp [hface])
    (by simpa using hA0t) (by simpa using hA1t)
    hE0t hE1t le_rfl zero_le_one hA0t hA1t
    (by simp [hface]) (by simp) (by simp)
  have hk2 := order_kept α β γ δ η lam
    (fun _ => 0) (fun _ => E t0) (fun _ => A t0)
    (fun t => C (t + t0)) (fun t => E (t + t0)) (fun t => A (t + t0))
    hα hγ hδ hη hβlam hsC hsE hsA hdC hdE hdA
    hE0t hE1t le_rfl zero_le_one hA0t hA1t
    (by simpa using hE0t) (by simpa using hE1t) (by simp [hface]) (by simp [hface])
    (by simpa using hA0t) (by simpa using hA1t)
    (by simp [hface]) (by simp) (by simp)
  have hper2E : ∀ t, E (t + (P + P)) = E t := fun t => by rw [← add_assoc, hpE (t + P), hpE t]
  have hper2A : ∀ t, A (t + (P + P)) = A t := fun t => by rw [← add_assoc, hpA (t + P), hpA t]
  have hconst : ∀ t, 0 ≤ t → E t = E t0 ∧ A t = A t0 := by
    intro t ht
    have hτ : 0 ≤ t + (P + P) - t0 := by linarith [ht0.2]
    have hs : t + (P + P) - t0 + t0 = t + (P + P) := by ring
    have e1 : E t0 ≤ E (t + (P + P) - t0 + t0) := (hk1 _ hτ).2.1
    have a2 : A t0 ≤ A (t + (P + P) - t0 + t0) := (hk2 _ hτ).2.2
    rw [hs, hper2E] at e1
    rw [hs, hper2A] at a2
    exact ⟨le_antisymm (hEle t) e1, le_antisymm (hAle t ht) a2⟩
  intro t ht
  obtain ⟨h1, h2⟩ := hconst t ht
  obtain ⟨h3, h4⟩ := hconst 0 le_rfl
  exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩

/-- A loop that also shrinks toward Asis at an exponential rate (from some time T on) is
Asis standing still: after one period it is back where it was, yet it has shrunk. -/
theorem loop_still_of_bound (α β γ δ η lam P : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P)
    (hb : ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
        ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t)) :
    ∀ t, 0 ≤ t → C t = 1 ∧ E t = 0 ∧ A t = 1 := by
  have hwl := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10
  have hWnn : ∀ t, 0 ≤ t → 0 ≤ 1 - C t ∧ 0 ≤ E t ∧ 0 ≤ 1 - A t := fun t ht =>
    ⟨by linarith [(hwl t ht).2.2.2], (hwl t ht).1, by linarith [(hwl t ht).2.2.1]⟩
  obtain ⟨s, K, T, hs, hK, hT, hdec⟩ := hb
  -- the combined distance at time T is 0: after one period it is back, yet it shrank
  have hWT : (1 - C T) + K * E T + (1 - A T) = 0 := by
    have h := hdec P hP.le
    rw [show P + T = T + P by ring, hpC T, hpE T, hpA T] at h
    obtain ⟨h1, h2, h3⟩ := hWnn T hT
    have hKE := mul_nonneg hK h2
    have hexp : exp (-s * P) < 1 := by
      have hneg : -s * P < 0 := by rw [neg_mul, neg_lt_zero]; exact mul_pos hs hP
      have := Real.exp_lt_exp.2 hneg
      rwa [Real.exp_zero] at this
    generalize hw : (1 - C T) + K * E T + (1 - A T) = w at h ⊢
    have hw0 : 0 ≤ w := by rw [← hw]; linarith
    exact le_antisymm (by nlinarith [exp_pos (-s * P)]) hw0
  -- so C = 1 and A = 1 at every time
  have hzero : ∀ t, 0 ≤ t → C t = 1 ∧ A t = 1 := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (T / P)
    have hnP : T ≤ n * P := by
      have := (div_lt_iff₀ hP).1 hn
      linarith
    have h := hdec (t + n * P - T) (by linarith)
    rw [show t + n * P - T + T = t + n * P by ring, hpC.nat_mul n t, hpE.nat_mul n t,
      hpA.nat_mul n t, hWT, zero_mul] at h
    obtain ⟨h1, h2, h3⟩ := hWnn t ht
    have hKE := mul_nonneg hK h2
    exact ⟨by linarith, by linarith⟩
  -- then any two points are in order one way or the other, so E never changes
  have hEconst : ∀ t, 0 ≤ t → E t = E 0 := by
    intro t ht
    obtain ⟨hCt, hAt⟩ := hzero t ht
    obtain ⟨hC0', hA0'⟩ := hzero 0 le_rfl
    rcases le_total (E t) (E 0) with h | h
    · exact (loop_unordered α β γ δ η lam P 0 t C E A hα hγ hδ hη hL.le hC hE hA hE0 hE10
        hC0 hC10 hA00 hA10 hP hpC hpE hpA le_rfl ht (le_of_eq (by rw [hC0', hCt])) h
        (le_of_eq (by rw [hA0', hAt]))).2.1.symm
    · exact (loop_unordered α β γ δ η lam P t 0 C E A hα hγ hδ hη hL.le hC hE hA hE0 hE10
        hC0 hC10 hA00 hA10 hP hpC hpE hpA ht le_rfl (le_of_eq (by rw [hC0', hCt])) h
        (le_of_eq (by rw [hA0', hAt]))).2.1
  -- a constant E has rate 0, and with A = 1 its rate is −βλE, so E = 0
  have hev : E =ᶠ[𝓝 (1 : ℝ)] fun _ => E 0 :=
    Filter.eventually_of_mem (Ioi_mem_nhds one_pos) (fun y hy => hEconst y (Set.mem_Ioi.1 hy).le)
  have hd0 : HasDerivAt E 0 1 := (hasDerivAt_const (1 : ℝ) (E 0)).congr_of_eventuallyEq hev
  have hu := (hE 1 zero_le_one).unique hd0
  have hA1 := (hzero 1 zero_le_one).2
  rw [hA1] at hu
  simp only [exoE, sub_self, mul_zero, zero_mul, add_zero] at hu
  have hE1 : E 1 = 0 := by
    rcases mul_eq_zero.1 (show β * lam * E 1 = 0 by linear_combination -1 * hu) with h | h
    · exact absurd h hL.ne'
    · exact h
  intro t ht
  refine ⟨(hzero t ht).1, ?_, (hzero t ht).2⟩
  rw [hEconst t ht, ← hEconst 1 zero_le_one, hE1]


/-- Under a constant force above λc (the conditions of `Return.global_between`), a loop
that starts with C > 0 is Asis standing still: there are no other loops. -/
theorem no_loop_above (α β γ δ η lam P : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hno : δ * α * γ < β * lam * (α + γ) ^ 2) (hq : α ≤ γ → δ < 4 * (β * lam))
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) :
    ∀ t, 0 ≤ t → C t = 1 ∧ E t = 0 ∧ A t = 1 :=
  loop_still_of_bound α β γ δ η lam P C E A hα.le hγ hδ hη hL hC hE hA hE0 hE10 hC0.le hC10
    hA00 hA10 hP hpC hpE hpA
    (global_between α β γ δ η lam C E A hα hγ hδ hη hL hno hq hC hE hA hE0 hE10 hC0 hC10
      hA00 hA10)

/-- Loops below λc stay out of R2: if at some time a loop has C > E, αA(1 − E) > γE and
βλ ≥ δ(1 − A)(1 − E) (the closed region R2 of `Return.r2_closed_reaches_asis`), it is
Asis standing still. -/
theorem loop_avoids_r2 (α β γ δ η lam P t₀ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) (ht₀ : 0 ≤ t₀)
    (h1 : 0 < C t₀ - E t₀) (h2 : 0 < α * A t₀ * (1 - E t₀) - γ * E t₀)
    (h3 : 0 ≤ β * lam - δ * (1 - A t₀) * (1 - E t₀)) :
    ∀ t, C t = 1 ∧ E t = 0 ∧ A t = 1 := by
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0 hC10 hA10 t₀ ht₀
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hL.le hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
    t₀ ht₀
  have sC := shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) t₀ ht₀ hC
  have sE := shift_deriv E (fun t => exoE β δ lam (E t) (A t)) t₀ ht₀ hE
  have sA := shift_deriv A (fun t => exoA η (C t) (E t) (A t)) t₀ ht₀ hA
  have hb := r2_closed_reaches_asis α β γ δ η lam (fun x => C (x + t₀)) (fun x => E (x + t₀))
    (fun x => A (x + t₀)) hα hγ hδ hη hL sC sE sA (by simpa using hw.1) (by simpa using hw2.1)
    (by simpa using hw.2.1) (by simpa using hw.2.2.2) (by simpa using hw2.2)
    (by simpa using hw.2.2.1) (by simpa using h1) (by simpa using h2) (by simpa using h3)
  have hs := loop_still_of_bound α β γ δ η lam P (fun x => C (x + t₀)) (fun x => E (x + t₀))
    (fun x => A (x + t₀)) hα.le hγ hδ hη hL sC sE sA (by simpa using hw.1)
    (by simpa using hw2.1) (by simpa using hw.2.1) (by simpa using hw.2.2.2)
    (by simpa using hw2.2) (by simpa using hw.2.2.1) hP (hpC.add_const t₀) (hpE.add_const t₀)
    (hpA.add_const t₀) hb
  have key : ∀ t, t₀ ≤ t → C t = 1 ∧ E t = 0 ∧ A t = 1 := by
    intro t ht
    have := hs (t - t₀) (by linarith)
    simpa only [sub_add_cancel] using this
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt ((t₀ - t) / P)
  have hn' : t₀ ≤ t + n * P := by
    have := (div_lt_iff₀ hP).1 hn
    linarith
  rw [← hpC.nat_mul n t, ← hpE.nat_mul n t, ← hpA.nat_mul n t]
  exact key _ hn'

/-- Loops never enter a state of no return: a loop with C > 0 is never in a box
C ≤ c, E ≥ e, A ≤ a₀ where the self is pushed down (αa₀ < γe, with 1 − e + c ≤ a₀ ≤ 1 and
βλ ≤ δ(1 − a₀)(1 − e), as in `Return.no_return_decay`), at any force. -/
theorem loop_avoids_no_return (α β γ δ η lam P t₀ c e a₀ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (ht₀ : 0 ≤ t₀)
    (ha₁ : a₀ ≤ 1) (ha₀ : 1 - e + c ≤ a₀) (hV1 : α * a₀ < γ * e)
    (hV2 : β * lam ≤ δ * (1 - a₀) * (1 - e)) :
    ¬ (C t₀ ≤ c ∧ e ≤ E t₀ ∧ A t₀ ≤ a₀) := by
  rintro ⟨hc, he, ha⟩
  have hw := walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0.le hC10 hA10 t₀ ht₀
  have hw2 := walls2 α β γ δ η lam C E A hγ hη hβlam hC hE hA hE0 hE10 hC0.le hC10 hA00 hA10
    t₀ ht₀
  have hpos := c_pos α β γ δ η lam C E A hα hγ hη hβlam hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
    t₀ ht₀
  have sC := shift_deriv C (fun t => exoC α γ (C t) (E t) (A t)) t₀ ht₀ hC
  have sE := shift_deriv E (fun t => exoE β δ lam (E t) (A t)) t₀ ht₀ hE
  have sA := shift_deriv A (fun t => exoA η (C t) (E t) (A t)) t₀ ht₀ hA
  have hd := no_return_decay α β γ δ η lam c e a₀ (fun x => C (x + t₀)) (fun x => E (x + t₀))
    (fun x => A (x + t₀)) hα hγ hδ hη hβlam sC sE sA (by simpa using hw.1)
    (by simpa using hw2.1) (by simpa using hw.2.1) (by simpa using hw.2.2.2)
    (by simpa using hw2.2) (by simpa using hw.2.2.1) ha₁ ha₀ hV1.le hV2 (by simpa using hc)
    (by simpa using he) (by simpa using ha) P hP.le
  simp only [zero_add] at hd
  rw [add_comm P t₀, hpC t₀] at hd
  have hr : 0 < γ * e - α * a₀ := by linarith
  have hexp : exp (-(γ * e - α * a₀) * P) < 1 := by
    have hneg : -(γ * e - α * a₀) * P < 0 := by nlinarith
    have := Real.exp_lt_exp.2 hneg
    rwa [Real.exp_zero] at this
  nlinarith

end Cycles
