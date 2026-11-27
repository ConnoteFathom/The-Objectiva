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

Trusted step, not proved here: that a path starting in the region stays in it.
The edge facts above are the reason it does (the flow points inward at every edge),
and the engine's checks confirm it on simulated paths.
-/

namespace Settle

open Real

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
theorem decay (W W' : ℝ → ℝ) (s : ℝ) (hW : ∀ t, HasDerivAt W (W' t) t)
    (hdec : ∀ t, 0 ≤ t → W' t ≤ -s * W t) (t : ℝ) (ht : 0 ≤ t) :
    W t ≤ W 0 * exp (-s * t) := by
  have hg : ∀ x, HasDerivAt (fun x => W x * exp (s * x))
      (W' x * exp (s * x) + W x * (exp (s * x) * s)) x := by
    intro x
    have h1 : HasDerivAt (fun x => s * x) s x := by
      simpa using (hasDerivAt_id x).const_mul s
    exact (hW x).mul h1.exp
  have hanti : AntitoneOn (fun x => W x * exp (s * x)) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => W' x * exp (s * x) + W x * (exp (s * x) * s)) (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ => (hg x).continuousAt.continuousWithinAt
    · intro x _
      exact (hg x).hasDerivWithinAt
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
    (hC : ∀ t, HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hR : ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ e ∧ c ≤ C t ∧ C t ≤ 1 ∧ 1 - m ≤ A t ∧ A t ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (1 - C t) + K * E t + (1 - A t)
      ≤ ((1 - C 0) + K * E 0 + (1 - A 0)) * exp (-s * t) := by
  have hW : ∀ x, HasDerivAt (fun x => (1 - C x) + K * E x + (1 - A x))
      ((0 - exoC α γ (C x) (E x) (A x)) + K * exoE β δ lam (E x) (A x)
        + (0 - exoA η (C x) (E x) (A x))) x := by
    intro x
    exact (((hasDerivAt_const x (1 : ℝ)).sub (hC x)).add ((hE x).const_mul K)).add
      ((hasDerivAt_const x (1 : ℝ)).sub (hA x))
  apply decay (fun x => (1 - C x) + K * E x + (1 - A x)) _ s hW _ t ht
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR x hx
  have := settle_lyapunov α β γ δ η lam c e m s K (C x) (E x) (A x)
    hα hγ hδ hc hm1 hec hK0 hK hs1 hs2 hs3 h1 h2 h3 h4 h5 h6
  try simp only
  linarith

end Settle
