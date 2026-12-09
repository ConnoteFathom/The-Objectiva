import Return
import Cycles
import PathExists
import Heading

/-!
# A loop spends almost no time on the kink E = C

A third piece of the long build toward "no loops below λc".

The wholeness equation has a kink: its rate is η(1 − max(E − C, 0) − A), which bends where the
outside word E meets the self C. Near the plane E = C the area-shrinking argument loses
control (two nearby paths can sit on different sides of the bend), so it needs the loop to
spend almost no time near that plane. This file proves it, at the app's constants
(α 5, β 1, γ 1, δ 7, η 1) and any force 0 ≤ λ < 1 (λc = 35/36): for every ε > 0 there is an
r > 0 such that, over one period, the loop spends less than ε time with |E − C| ≤ r
(`kink_time_small`).

How: the times in a period at which the loop is on the plane form a countable set
(`kink_countable`). Write φ = E − C along the loop. Its rate φ' = g(p) has no kink (the C and E
equations have none), so φ' has a rate too, φ'' = ġ(p). A time on the plane that is not isolated
among such times has φ' = 0; one that is not isolated among *those* also has φ'' = 0. There the
state is C = E = x with x a root of a nonzero quadratic in x (`on_curve`), so there are at most
two such states, and a loop that is not a resting point never moves (`Heading.heading_mixed`),
so it passes each state at isolated times. In the real line the isolated points of any set are
countable, so the whole set is countable, has length 0, and the times with |E − C| ≤ r shrink
to it as r → 0.
-/

namespace Kink

open Return Real Filter Topology Set MeasureTheory

/-- The rate of E − C, as a function of the state (app constants). -/
noncomputable def gK (lam C E A : ℝ) : ℝ := exoE 1 7 lam E A - exoC 5 1 C E A

/-- The rate of `gK` along the flow: its three partial rates times the equations. -/
noncomputable def gdK (lam C E A : ℝ) : ℝ :=
  (-5 * A * (1 - 2 * C) + E) * exoC 5 1 C E A +
    (-lam + 7 * (1 - A) * (1 - 2 * E) + C) * exoE 1 7 lam E A +
    (-7 * (1 - E) * E - 5 * C * (1 - C)) * exoA 1 C E A

/-- The quadratic whose roots are the self-levels where the loop could touch the plane with
both rates of E − C zero. -/
noncomputable def qK (lam x : ℝ) : ℝ :=
  (42 * lam - 114) * x ^ 2 + (5 * lam ^ 2 - 28 * lam + 167) * x - (12 * lam + 60)

/-- A rate seen only along a set: if f is constant along S near t, and S comes arbitrarily close
to t, then f'(t) = 0. -/
private theorem deriv_zero_of_eventually {f : ℝ → ℝ} {f' t : ℝ} {S : Set ℝ} (hf : HasDerivAt f f' t)
    (hne : (𝓝[S \ {t}] t).NeBot) (hev : ∀ᶠ y in 𝓝[S \ {t}] t, f y = f t) : f' = 0 := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.1 (hf.hasDerivWithinAt (s := S))
  have h0 : Tendsto (slope f t) (𝓝[S \ {t}] t) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun y hy => by simp [slope_def_field, hy])
  exact tendsto_nhds_unique ht h0

/-- **On the plane, with both rates of E − C zero.** If C = E = x with 0 < x ≠ 1 and both
g = 0 and ġ = 0, then x is a root of the quadratic `qK`, and A is fixed by x:
12 A (x − 1) = λ + 6x − 7. -/
theorem on_curve (lam x A : ℝ) (hx0 : 0 < x) (hx1 : x ≠ 1) (hg : gK lam x x A = 0)
    (hgd : gdK lam x x A = 0) : qK lam x = 0 ∧ 12 * A * (x - 1) = lam + 6 * x - 7 := by
  have hm : max (x - x) 0 = 0 := by simp
  simp only [gK, gdK, exoC, exoE, exoA, hm] at hg hgd
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hR : -12 * x ^ 3 * (x - 1) * qK lam x = 0 := by
    unfold qK
    linear_combination (12 * x * (x - 1)) ^ 2 * hgd -
      (12 * x ^ 2 * (x - 1) * (48 * A * x ^ 2 - 72 * A * x + 24 * A - 17 * lam * x + 12 * lam
        - 180 * x ^ 2 + 245 * x - 72)) * hg
  have hc : -12 * x ^ 3 * (x - 1) ≠ 0 := by
    have : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0.ne'
    have := mul_ne_zero (mul_ne_zero (by norm_num : (-12 : ℝ) ≠ 0) this) hx1'
    exact this
  refine ⟨(mul_eq_zero.1 hR).resolve_left hc, ?_⟩
  have h2 : x * (12 * A * (x - 1) - (lam + 6 * x - 7)) = 0 := by linear_combination hg
  have := (mul_eq_zero.1 h2).resolve_left hx0.ne'
  linarith

/-- For a force below 114/42 the quadratic `qK` has finitely many roots. -/
theorem qK_roots_finite (lam : ℝ) (hl : lam < 1) : {x : ℝ | qK lam x = 0}.Finite := by
  set Q : Polynomial ℝ := Polynomial.C (42 * lam - 114) * Polynomial.X ^ 2 +
    Polynomial.C (5 * lam ^ 2 - 28 * lam + 167) * Polynomial.X - Polynomial.C (12 * lam + 60)
    with hQ
  have hQ0 : Q ≠ 0 := by
    intro h
    have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) h
    simp only [hQ, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero]
      at h2
    norm_num at h2
    linarith
  refine (Polynomial.finite_setOfPred_isRoot hQ0).subset fun x hx => ?_
  simp only [mem_ofPred_eq] at hx ⊢
  simp only [Polynomial.IsRoot, hQ, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← hx]
  unfold qK
  ring

/-- E − C has rate `gK` along a path. -/
theorem phi_deriv (lam : ℝ) (C E A : ℝ → ℝ) (t : ℝ)
    (hC : HasDerivAt C (exoC 5 1 (C t) (E t) (A t)) t)
    (hE : HasDerivAt E (exoE 1 7 lam (E t) (A t)) t) :
    HasDerivAt (fun s => E s - C s) (gK lam (C t) (E t) (A t)) t := hE.sub hC

/-- `gK` has rate `gdK` along a path. -/
theorem g_deriv (lam : ℝ) (C E A : ℝ → ℝ) (t : ℝ)
    (hC : HasDerivAt C (exoC 5 1 (C t) (E t) (A t)) t)
    (hE : HasDerivAt E (exoE 1 7 lam (E t) (A t)) t)
    (hA : HasDerivAt A (exoA 1 (C t) (E t) (A t)) t) :
    HasDerivAt (fun s => gK lam (C s) (E s) (A s)) (gdK lam (C t) (E t) (A t)) t := by
  have hfun : (fun s => gK lam (C s) (E s) (A s)) = fun s =>
      -lam * E s + 7 * ((1 - A s) * (1 - E s) * E s) - 5 * (A s * C s * (1 - C s)) +
        E s * C s := by
    funext s
    unfold gK exoC exoE
    ring
  rw [hfun]
  have h : HasDerivAt (fun s => -lam * E s + 7 * ((1 - A s) * (1 - E s) * E s) -
      5 * (A s * C s * (1 - C s)) + E s * C s) _ t :=
    (((hE.const_mul (-lam)).add ((((hA.const_sub 1).mul (hE.const_sub 1)).mul
      hE).const_mul 7)).sub (((hA.mul hC).mul (hC.const_sub 1)).const_mul 5)).add (hE.mul hC)
  convert h using 1
  simp only [Pi.mul_apply]
  unfold gdK
  ring

/-- **The times on the kink are countable.** At the app's constants and a force 0 ≤ λ < 1, the
times in one period at which a loop with a self (C > 0) that is not a resting point is on the
plane E = C form a countable set. -/
theorem kink_countable (lam P : ℝ) (C E A : ℝ → ℝ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC 5 1 (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE 1 7 lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA 1 (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) (hCpos : ∀ t, 0 < C t)
    (hmove : ∃ t s, C t ≠ C s ∨ E t ≠ E s ∨ A t ≠ A s) :
    {t ∈ Icc 0 P | E t = C t}.Countable := by
  have hβ : (0 : ℝ) ≤ 1 * lam := by linarith
  have hw := walls 5 1 1 7 1 lam C E A (by norm_num) (by norm_num) hC hE hA hE0 hC0 hC10 hA10
  set S0 := {t ∈ Icc 0 P | E t = C t} with hS0
  set Z1 := {t ∈ S0 | (𝓝[S0 \ {t}] t).NeBot} with hZ1
  set Z2 := {t ∈ Z1 | (𝓝[Z1 \ {t}] t).NeBot} with hZ2
  have ht0 : ∀ t ∈ S0, 0 ≤ t := fun t ht => ht.1.1
  -- On Z1 the rate of E − C is 0.
  have hZ1g : ∀ t ∈ Z1, gK lam (C t) (E t) (A t) = 0 := by
    intro t ht
    have h0 := ht0 t ht.1
    refine deriv_zero_of_eventually (phi_deriv lam C E A t (hC t h0) (hE t h0)) ht.2 ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hy.1.2, ht.1.2, sub_self, sub_self]
  -- On Z2 its rate is 0 too.
  have hZ2g : ∀ t ∈ Z2, gdK lam (C t) (E t) (A t) = 0 := by
    intro t ht
    have h0 := ht0 t ht.1.1
    refine deriv_zero_of_eventually (g_deriv lam C E A t (hC t h0) (hE t h0) (hA t h0)) ht.2 ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hZ1g y hy.1, hZ1g t ht.1]
  -- So on Z2 the state is on the curve.
  have hcurve : ∀ t ∈ Z2, qK lam (C t) = 0 ∧ 12 * A t * (C t - 1) = lam + 6 * C t - 7 := by
    intro t ht
    have hEC : E t = C t := ht.1.1.2
    have hg := hZ1g t ht.1
    have hgd := hZ2g t ht
    rw [hEC] at hg hgd
    have hx1 : C t ≠ 1 := by
      intro h1
      rw [h1] at hg
      simp only [gK, exoC, exoE] at hg
      linarith
    exact on_curve lam (C t) (A t) (hCpos t) hx1 hg hgd
  -- No point of Z2 is a limit of other points of Z2: there the loop would stand still.
  have hZ3 : ∀ t ∈ Z2, ¬ (𝓝[Z2 \ {t}] t).NeBot := by
    intro t ht hne
    have h0 := ht0 t ht.1.1
    have hRf := qK_roots_finite lam hl1
    have hCc : Continuous C := Cycles.periodic_continuous C _ P hP hpC hC
    -- near t, C only takes the value C t among the roots
    have hopen : (({x : ℝ | qK lam x = 0} \ {C t})ᶜ) ∈ 𝓝 (C t) :=
      ((hRf.sdiff).isClosed.isOpen_compl).mem_nhds (fun h => h.2 rfl)
    have hevC : ∀ᶠ y in 𝓝[Z2 \ {t}] t, C y = C t := by
      have h1 : ∀ᶠ y in 𝓝[Z2 \ {t}] t, C y ∈ ({x : ℝ | qK lam x = 0} \ {C t})ᶜ :=
        nhdsWithin_le_nhds (hCc.continuousAt.preimage_mem_nhds hopen)
      filter_upwards [h1, self_mem_nhdsWithin] with y hy1 hy2
      by_contra hne'
      exact hy1 ⟨(hcurve y hy2.1).1, hne'⟩
    have hevE : ∀ᶠ y in 𝓝[Z2 \ {t}] t, E y = E t := by
      filter_upwards [hevC, self_mem_nhdsWithin] with y hy1 hy2
      rw [hy2.1.1.1.2, ht.1.1.2, hy1]
    have hevA : ∀ᶠ y in 𝓝[Z2 \ {t}] t, A y = A t := by
      filter_upwards [hevC, self_mem_nhdsWithin] with y hy1 hy2
      have c1 := (hcurve y hy2.1).2
      have c2 := (hcurve t ht).2
      rw [hy1] at c1
      have hx1 : C t - 1 ≠ 0 := by
        intro h
        have : C t = 1 := by linarith
        have hg := hZ1g t ht.1
        rw [ht.1.1.2, this] at hg
        simp only [gK, exoC, exoE] at hg
        linarith
      have : 12 * (C t - 1) * (A y - A t) = 0 := by linear_combination c1 - c2
      have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) hx1)
      linarith
    have dC := deriv_zero_of_eventually (hC t h0) hne hevC
    have dE := deriv_zero_of_eventually (hE t h0) hne hevE
    have dA := deriv_zero_of_eventually (hA t h0) hne hevA
    obtain ⟨n1, _⟩ := Heading.heading_mixed 5 1 1 7 1 lam P t C E A (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hβ hC hE hA hE0 hE10 hC0 hC10 hA00 hA10 hP hpC
      hpE hpA h0 (by
        obtain ⟨a, b, hab⟩ := hmove
        by_contra hc
        push Not at hc
        rcases hab with h | h | h
        · exact h ((hc a).1.trans (hc b).1.symm)
        · exact h ((hc a).2.1.trans (hc b).2.1.symm)
        · exact h ((hc a).2.2.trans (hc b).2.2.symm))
    exact n1 ⟨dC.ge, dE.le, dA.ge⟩
  -- Put together: every point of S0 is isolated in S0, in Z1 or in Z2.
  have c0 := countable_ofPred_isolated_within (s := S0)
  have c1 := countable_ofPred_isolated_within (s := Z1)
  have c2 := countable_ofPred_isolated_within (s := Z2)
  refine ((c0.union c1).union c2).mono fun t ht => ?_
  by_cases h1 : (𝓝[S0 \ {t}] t).NeBot
  · by_cases h2 : (𝓝[Z1 \ {t}] t).NeBot
    · exact Or.inr ⟨⟨⟨ht, h1⟩, h2⟩, not_neBot.1 (hZ3 t ⟨⟨ht, h1⟩, h2⟩)⟩
    · exact Or.inl (Or.inr ⟨⟨ht, h1⟩, not_neBot.1 h2⟩)
  · exact Or.inl (Or.inl ⟨ht, not_neBot.1 h1⟩)

/-- **A loop spends almost no time near the kink.** At the app's constants and a force
0 ≤ λ < 1, for a loop with a self that is not a resting point: for every ε > 0 there is r > 0
such that within one period the times with |E − C| ≤ r have total length less than ε. -/
theorem kink_time_small (lam P : ℝ) (C E A : ℝ → ℝ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC 5 1 (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE 1 7 lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA 1 (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) (hCpos : ∀ t, 0 < C t)
    (hmove : ∃ t s, C t ≠ C s ∨ E t ≠ E s ∨ A t ≠ A s) (ε : ℝ) (hε : 0 < ε) :
    ∃ r, 0 < r ∧ volume {t ∈ Icc 0 P | |E t - C t| ≤ r} < ENNReal.ofReal ε := by
  have hcount := kink_countable lam P C E A hl0 hl1 hC hE hA hE0 hE10 hC0 hC10 hA00 hA10 hP
    hpC hpE hpA hCpos hmove
  have hCc : Continuous C := Cycles.periodic_continuous C _ P hP hpC hC
  have hEc : Continuous E := Cycles.periodic_continuous E _ P hP hpE hE
  set s : ℕ → Set ℝ := fun n => {t ∈ Icc 0 P | |E t - C t| ≤ 1 / ((n : ℝ) + 1)} with hs
  have hclosed : ∀ n, IsClosed (s n) := fun n =>
    isClosed_Icc.inter (isClosed_le (by fun_prop : Continuous fun t => |E t - C t|)
      continuous_const)
  have hanti : Antitone s := by
    intro m n hmn t ht
    refine ⟨ht.1, le_trans ht.2 ?_⟩
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hinter : (⋂ n, s n) = {t ∈ Icc 0 P | E t = C t} := by
    ext t
    simp only [hs, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨(h 0).1, ?_⟩
      by_contra hne
      have hpos : 0 < |E t - C t| := abs_pos.2 (sub_ne_zero.2 hne)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      linarith [(h n).2]
    · intro h n
      refine ⟨h.1, ?_⟩
      rw [h.2, sub_self, abs_zero]
      positivity
  have hfin : ∃ n, volume (s n) ≠ ⊤ := ⟨0, ne_top_of_le_ne_top (by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono (fun t ht => ht.1))⟩
  have ht := tendsto_measure_iInter_atTop (μ := volume)
    (fun n => (hclosed n).measurableSet.nullMeasurableSet) hanti hfin
  rw [hinter, hcount.measure_zero] at ht
  have hev := ht (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε))
  obtain ⟨n, hn⟩ := (eventually_atTop.1 hev)
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn n le_rfl⟩

end Kink
