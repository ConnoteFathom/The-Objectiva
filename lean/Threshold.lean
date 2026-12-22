import Return
import PathExists
import Lasting

/-!
# The threshold curve: exactly which starts come home

For a force below λc the one-self system has more than one ending (Transition.bistable):
some starts come home to Asis (1, 0, 1), others lose the self or rest in a lasting Eclipse.
This file proves where the line between them runs, for any constants with α > 0, γ ≥ 0,
δ ≥ 0, η > 0 and any force βλ > 0.

A start comes home (`Home`) when every path from it goes to Asis: C → 1, E → 0, A → 1.

* Homecoming only gets easier up the order of states (more self, less outside word, more
  wholeness): a start above one that comes home comes home too (`home_up`, from Kamke,
  `Return.order_kept`).
* A start that comes home has a whole neighbourhood that comes home (`home_open`): its path
  gets close to Asis, where Return's region R2 takes over (`late_home`), and paths from
  nearby starts stay nearby for that long (`paths_close`, Grönwall). A start with no self
  never comes home (`zero_stays`, `not_home_zero`).
* So for each outside word e and wholeness a there is one number, the threshold
  `thr e a` in [0, 1], and a start (c, e, a) in the cube comes home exactly when
  c > thr e a (`home_iff`). The threshold rises with the outside word (`thr_mono_e`) and
  falls with wholeness (`thr_anti_a`). The surface C = thr(E, A) is the threshold curve.
* It is 0 everywhere (every start with a self comes home) above λc (`thr_zero_above`) and,
  for α > γ, at exactly λc (`thr_zero_at_lc`); below λc it is above 0 somewhere
  (`thr_pos_below`). So for α > γ the surface is flat at 0 exactly when λ ≥ λc
  (`threshold_curve`).
* Where it lies: at most e wherever R2's two other conditions hold (`thr_le_of_r2`), and at
  least c wherever (c, e, a) is in a region of no return (`le_thr_of_no_return`). At the
  app's constants and a weak force (3/80 < βλ < 11/250, about λc/25) the surface rises to at
  least 0.77 where the outside word is near 0.97 and wholeness near 0.78, the lasting
  Eclipse's box (`thr_high_lasting`).

Not proved here: a formula for the surface (it is the stable surface of the saddle Eclipse
rest, and has none), that it is continuous, and which of the starts below it let go and
which rest in a lasting Eclipse.

In the engine: `simulate` and `classify` in dynamics.py.
-/

namespace Threshold

open Real Set Filter Topology
open scoped NNReal

/-- A path from the start (c, e, a): it starts there and follows the equations from time 0. -/
def IsPath (α β γ δ η lam c e a : ℝ) (C E A : ℝ → ℝ) : Prop :=
  C 0 = c ∧ E 0 = e ∧ A 0 = a ∧
    (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)

/-- The start comes home: every path from it goes to Asis (1, 0, 1). -/
def Home (α β γ δ η lam c e a : ℝ) : Prop :=
  ∀ C E A : ℝ → ℝ, IsPath α β γ δ η lam c e a C E A →
    Tendsto C atTop (𝓝 1) ∧ Tendsto E atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 1)

/-- The start is in the cube. -/
def Cube (c e a : ℝ) : Prop := 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ a ∧ a ≤ 1

/-- Every start in the cube has a path (PathExists). -/
theorem path_of (α β γ δ η lam c e a : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hL : 0 ≤ β * lam) (hx : Cube c e a) :
    ∃ C E A : ℝ → ℝ, IsPath α β γ δ η lam c e a C E A := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  obtain ⟨C, E, A, hC0, hE0, hA0, hC, hE, hA, -⟩ :=
    PathExists.path_exists α β γ δ η lam c e a hα hγ hδ hη hL h1 h2 h3 h4 h5 h6
  exact ⟨C, E, A, hC0, hE0, hA0, hC, hE, hA⟩

/-- A path from the cube stays in it. -/
theorem stays_cube (α β γ δ η lam c e a : ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam c e a C E A) (hx : Cube c e a) :
    ∀ t, 0 ≤ t → Cube (C t) (E t) (A t) := by
  obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  subst hC0 hE0 hA0
  have hw := Return.walls α β γ δ η lam C E A hγ hη hC hE hA h3 h1 h2 h6
  have hw2 := Return.walls2 α β γ δ η lam C E A hγ hη hL hC hE hA h3 h4 h1 h2 h5 h6
  intro t ht
  obtain ⟨w1, w2, w3, w4⟩ := hw t ht
  obtain ⟨v1, v2⟩ := hw2 t ht
  exact ⟨w2, w4, w1, v1, v2, w3⟩

/-- A path with no self keeps none: C stays 0. -/
theorem zero_stays (α β γ δ η lam e a : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam 0 e a C E A)
    (hx : Cube 0 e a) : ∀ t, 0 ≤ t → C t = 0 := by
  have hcube := stays_cube α β γ δ η lam 0 e a C E A hγ hη hL hp hx
  obtain ⟨hC0, -, -, hC, -, -⟩ := hp
  intro t ht
  have hdec := Return.decay C (fun t => Return.exoC α γ (C t) (E t) (A t)) (-α) hC
    (fun s hs => by
      obtain ⟨c0, c1, e0, -, a0, a1⟩ := hcube s hs
      change α * A s * C s * (1 - C s) - γ * E s * C s ≤ -(-α) * C s
      have h1 : A s * (1 - C s) ≤ 1 := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg hγ e0) c0, mul_le_mul_of_nonneg_left h1
        (mul_nonneg hα c0)]) t ht
  rw [hC0, zero_mul] at hdec
  exact le_antisymm hdec (hcube t ht).1

/-- A start with no self never comes home. -/
theorem not_home_zero (α β γ δ η lam e a : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 ≤ β * lam) (hx : Cube 0 e a) : ¬ Home α β γ δ η lam 0 e a := by
  intro hh
  obtain ⟨C, E, A, hp⟩ := path_of α β γ δ η lam 0 e a hα hγ hδ hη.le hL hx
  have h1 := (hh C E A hp).1
  have hz := zero_stays α β γ δ η lam e a C E A hα hγ hη hL hp hx
  have h0 : Tendsto C atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨0, fun t ht => (hz t ht).symm⟩)
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

/-- A start above one that comes home comes home too (Kamke). -/
theorem home_up (α β γ δ η lam c e a c' e' a' : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 ≤ β * lam) (hx : Cube c e a) (hy : Cube c' e' a')
    (hc : c ≤ c') (he : e' ≤ e) (ha : a ≤ a') (hh : Home α β γ δ η lam c e a) :
    Home α β γ δ η lam c' e' a' := by
  intro C' E' A' hp'
  obtain ⟨C, E, A, hp⟩ := path_of α β γ δ η lam c e a hα hγ hδ hη.le hL hx
  obtain ⟨hC, hE, hA⟩ := hh C E A hp
  have hcube := stays_cube α β γ δ η lam c' e' a' C' E' A' hγ hη hL hp' hy
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hp'
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy
  have ho := Return.order_kept α β γ δ η lam C E A C' E' A' hα hγ hδ hη hL p4 p5 p6 q4 q5 q6
    (by rw [p2]; exact x3) (by rw [p2]; exact x4) (by rw [p1]; exact x1) (by rw [p1]; exact x2)
    (by rw [p3]; exact x5) (by rw [p3]; exact x6)
    (by rw [q2]; exact y3) (by rw [q2]; exact y4) (by rw [q1]; exact y1) (by rw [q1]; exact y2)
    (by rw [q3]; exact y5) (by rw [q3]; exact y6)
    (by rw [p1, q1]; exact hc) (by rw [p2, q2]; exact he) (by rw [p3, q3]; exact ha)
  have hev : ∀ᶠ t : ℝ in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hC tendsto_const_nhds
      (hev.mono fun t ht => (ho t ht).1) (hev.mono fun t ht => (hcube t ht).2.1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
      (hev.mono fun t ht => (hcube t ht).2.2.1) (hev.mono fun t ht => (ho t ht).2.1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds
      (hev.mono fun t ht => (ho t ht).2.2) (hev.mono fun t ht => (hcube t ht).2.2.2.2.2)

/-- A function that is within B e^(−s t) of L from time T on tends to L. -/
theorem tendsto_of_exp (f : ℝ → ℝ) (L B s T : ℝ) (hB : 0 ≤ B) (hs : 0 < s)
    (h : ∀ t, 0 ≤ t → |f (t + T) - L| ≤ B * exp (-s * t)) : Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁, h₁⟩ := Return.eventually_below B s ε hB hs hε
  refine ⟨T₁ + T, fun t ht => ?_⟩
  have := h (t - T) (by linarith)
  rw [sub_add_cancel] at this
  rw [Real.dist_eq]
  exact lt_of_le_of_lt this (h₁ _ (by linarith))

/-- A path in the cube whose W = (1 − C) + K E + (1 − A) shrinks at rate s from time T on
goes to Asis. -/
theorem home_of_W (α β γ δ η lam c e a s K T : ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hp : IsPath α β γ δ η lam c e a C E A) (hx : Cube c e a)
    (hs : 0 < s) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hW : ∀ t, 0 ≤ t → (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
        ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t)) :
    Tendsto C atTop (𝓝 1) ∧ Tendsto E atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 1) := by
  have hcube := stays_cube α β γ δ η lam c e a C E A hγ hη hL.le hp hx
  set W0 := (1 - C T) + K * E T + (1 - A T) with hW0
  have hW0n : 0 ≤ W0 := by
    obtain ⟨c0, c1, e0, -, a0, a1⟩ := hcube T hT
    have := mul_nonneg hK e0
    linarith
  have hCt : Tendsto C atTop (𝓝 1) := by
    refine tendsto_of_exp C 1 W0 s T hW0n hs (fun t ht => ?_)
    obtain ⟨c0, c1, e0, -, a0, a1⟩ := hcube (t + T) (by linarith)
    have := mul_nonneg hK e0
    have := hW t ht
    rw [abs_le]
    constructor <;> linarith
  have hAt : Tendsto A atTop (𝓝 1) := by
    refine tendsto_of_exp A 1 W0 s T hW0n hs (fun t ht => ?_)
    obtain ⟨c0, c1, e0, -, a0, a1⟩ := hcube (t + T) (by linarith)
    have := mul_nonneg hK e0
    have := hW t ht
    rw [abs_le]
    constructor <;> linarith
  refine ⟨hCt, ?_, hAt⟩
  -- once 1 − A is small, E shrinks at rate βλ/2
  set m := β * lam / (2 * (δ + 1)) with hm
  have hm0 : 0 < m := div_pos hL (by linarith)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1
    ((hAt.eventually (lt_mem_nhds (show 1 - m < 1 by linarith))).and (eventually_ge_atTop 0))
  have hT₂0 : 0 ≤ T₂ := (hT₂ T₂ le_rfl).2
  obtain ⟨-, -, -, -, hE, -⟩ := hp
  have hdec := Return.decay (fun t => E (t + T₂)) (fun t => Return.exoE β δ lam (E (t + T₂))
    (A (t + T₂))) (β * lam / 2) (Return.shift_deriv E _ T₂ hT₂0 hE) (fun t ht => by
      obtain ⟨-, -, e0, e1, -, a1⟩ := hcube (t + T₂) (by linarith)
      have hA := (hT₂ (t + T₂) (by linarith)).1
      change -β * lam * E (t + T₂) + δ * (1 - A (t + T₂)) * (1 - E (t + T₂)) * E (t + T₂)
        ≤ -(β * lam / 2) * E (t + T₂)
      have hδm : δ * m ≤ β * lam / 2 := by
        rw [hm, mul_div_assoc']
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      have h1 : (1 - A (t + T₂)) * (1 - E (t + T₂)) ≤ m := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hδ, mul_nonneg (sub_nonneg.2
        (le_trans (mul_le_mul_of_nonneg_left h1 hδ) hδm)) e0])
  refine tendsto_of_exp E 0 (E (0 + T₂)) (β * lam / 2) T₂
    (hcube (0 + T₂) (by linarith)).2.2.1 (by linarith) (fun t ht => ?_)
  have := hdec t ht
  have h0 := (hcube (t + T₂) (by linarith)).2.2.1
  rw [sub_zero, abs_of_nonneg h0]
  exact this

/-- A path that reaches the open part of R2 (C > E, αA(1 − E) > γE, βλ ≥ δ(1 − A)(1 − E))
at some time T goes to Asis. -/
theorem late_home (α β γ δ η lam c e a T : ℝ) (C E A : ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam) (hp : IsPath α β γ δ η lam c e a C E A)
    (hx : Cube c e a) (hT : 0 ≤ T) (h1 : 0 < C T - E T)
    (h2 : 0 < α * A T * (1 - E T) - γ * E T) (h3 : 0 ≤ β * lam - δ * (1 - A T) * (1 - E T)) :
    Tendsto C atTop (𝓝 1) ∧ Tendsto E atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 1) := by
  have hcube := stays_cube α β γ δ η lam c e a C E A hγ hη hL.le hp hx
  obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
  obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hcube T hT
  have hsC := Return.shift_deriv C _ T hT hC
  have hsE := Return.shift_deriv E _ T hT hE
  have hsA := Return.shift_deriv A _ T hT hA
  obtain ⟨s, K, T₂, hs, hK, hT₂, hW⟩ := Return.r2_closed_reaches_asis α β γ δ η lam
    (fun t => C (t + T)) (fun t => E (t + T)) (fun t => A (t + T)) hα hγ hδ hη hL hsC hsE hsA
    (by simpa using e0) (by simpa using e1) (by simpa using c0) (by simpa using c1)
    (by simpa using a0) (by simpa using a1) (by simpa using h1) (by simpa using h2)
    (by simpa using h3)
  have hp' : IsPath α β γ δ η lam (C T) (E T) (A T) (fun t => C (t + T)) (fun t => E (t + T))
      (fun t => A (t + T)) := ⟨by simp, by simp, by simp, hsC, hsE, hsA⟩
  obtain ⟨k1, k2, k3⟩ := home_of_W α β γ δ η lam (C T) (E T) (A T) s K T₂ _ _ _ hγ hδ hη hL hp'
    ⟨c0, c1, e0, e1, a0, a1⟩ hs hK hT₂ hW
  have hsh : Tendsto (fun t : ℝ => t - T) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine ⟨?_, ?_, ?_⟩
  · exact (k1.comp hsh).congr fun t => by simp only [Function.comp_apply, sub_add_cancel]
  · exact (k2.comp hsh).congr fun t => by simp only [Function.comp_apply, sub_add_cancel]
  · exact (k3.comp hsh).congr fun t => by simp only [Function.comp_apply, sub_add_cancel]

/-- Paths from two starts in the cube stay as close as their starts, times e^(L t)
(Grönwall, with PathExists' Lipschitz bound). -/
theorem paths_close (α β γ δ η lam c e a c' e' a' : ℝ) (C E A C' E' A' : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam)
    (hp : IsPath α β γ δ η lam c e a C E A) (hp' : IsPath α β γ δ η lam c' e' a' C' E' A')
    (hx : Cube c e a) (hy : Cube c' e' a') (t : ℝ) (ht : 0 ≤ t) :
    dist ((C t, E t, A t) : ℝ × ℝ × ℝ) (C' t, E' t, A' t)
      ≤ dist ((c, e, a) : ℝ × ℝ × ℝ) (c', e', a')
        * exp ((3 * α + 2 * γ + β * lam + 3 * δ + 3 * η) * (t - 0)) := by
  set L := 3 * α + 2 * γ + β * lam + 3 * δ + 3 * η with hLdef
  have hL0 : 0 ≤ L := by rw [hLdef]; linarith
  have hlip : ∀ _s : ℝ, LipschitzWith ⟨L, hL0⟩ (PathExists.flowF α β γ δ η lam) :=
    fun _ => LipschitzWith.of_dist_le_mul fun p q =>
      PathExists.flowF_dist_le α β γ δ η lam hα hγ hδ hη.le hL p q
  have hcube := stays_cube α β γ δ η lam c e a C E A hγ hη hL hp hx
  have hcube' := stays_cube α β γ δ η lam c' e' a' C' E' A' hγ hη hL hp' hy
  have hder : ∀ (C E A : ℝ → ℝ) (c e a : ℝ), IsPath α β γ δ η lam c e a C E A →
      (∀ s, 0 ≤ s → Cube (C s) (E s) (A s)) → ∀ s, 0 ≤ s →
      HasDerivAt (fun u => (C u, E u, A u)) (PathExists.flowF α β γ δ η lam (C s, E s, A s)) s := by
    intro C E A c e a hp hc s hs
    obtain ⟨-, -, -, hC, hE, hA⟩ := hp
    obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hc s hs
    have hf : PathExists.flowF α β γ δ η lam (C s, E s, A s)
        = (Return.exoC α γ (C s) (E s) (A s), Return.exoE β δ lam (E s) (A s),
          Return.exoA η (C s) (E s) (A s)) := by
      simp only [PathExists.flowF]
      rw [PathExists.cl_of_mem _ c0 c1, PathExists.cl_of_mem _ e0 e1,
        PathExists.cl_of_mem _ a0 a1]
      rfl
    rw [hf]
    exact (hC s hs).prodMk ((hE s hs).prodMk (hA s hs))
  have hd := hder C E A c e a hp hcube
  have hd' := hder C' E' A' c' e' a' hp' hcube'
  have key := dist_le_of_trajectories_ODE (v := fun _ p => PathExists.flowF α β γ δ η lam p)
    (f := fun u => (C u, E u, A u)) (g := fun u => (C' u, E' u, A' u)) (a := 0) (b := t)
    (δ := dist ((c, e, a) : ℝ × ℝ × ℝ) (c', e', a')) hlip
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt)
    (fun s hs => (hd' s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd' s hs.1).hasDerivWithinAt)
    (by obtain ⟨h1, h2, h3, -⟩ := hp; obtain ⟨g1, g2, g3, -⟩ := hp'
        simp only [h1, h2, h3, g1, g2, g3, le_refl]) t ⟨ht, le_rfl⟩
  exact key

/-- A start that comes home has a whole neighbourhood in the cube that comes home. -/
theorem home_open (α β γ δ η lam c e a : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hx : Cube c e a) (hh : Home α β γ δ η lam c e a) :
    ∃ ε > 0, ∀ c' e' a', Cube c' e' a' → |c' - c| < ε → |e' - e| < ε → |a' - a| < ε →
      Home α β γ δ η lam c' e' a' := by
  obtain ⟨C, E, A, hp⟩ := path_of α β γ δ η lam c e a hα.le hγ hδ hη.le hL.le hx
  obtain ⟨hC, hE, hA⟩ := hh C E A hp
  -- a size u so that the u-box around Asis is inside R2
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
  -- the path from (c, e, a) gets within u/2 of Asis
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (((hC.eventually (lt_mem_nhds (show 1 - u / 2 < 1 by linarith))).and
      (hE.eventually (gt_mem_nhds (show (0 : ℝ) < u / 2 by linarith)))).and
      ((hA.eventually (lt_mem_nhds (show 1 - u / 2 < 1 by linarith))).and
        (eventually_ge_atTop 0)))
  obtain ⟨⟨hCT, hET⟩, hAT, hT0⟩ := hT T le_rfl
  set L := 3 * α + 2 * γ + β * lam + 3 * δ + 3 * η with hLdef
  refine ⟨u / 2 * exp (-(L * T)), by positivity, fun c' e' a' hy h1 h2 h3 => ?_⟩
  intro C' E' A' hp'
  have hcube' := stays_cube α β γ δ η lam c' e' a' C' E' A' hγ hη hL.le hp' hy
  have hclose := paths_close α β γ δ η lam c e a c' e' a' C E A C' E' A' hα.le hγ hδ hη hL.le hp hp'
    hx hy T hT0
  have hd0 : dist ((c, e, a) : ℝ × ℝ × ℝ) (c', e', a') < u / 2 * exp (-(L * T)) := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt ?_ (max_lt ?_ ?_)
    · rw [abs_sub_comm]; exact h1
    · rw [abs_sub_comm]; exact h2
    · rw [abs_sub_comm]; exact h3
  have hdT : dist ((C T, E T, A T) : ℝ × ℝ × ℝ) (C' T, E' T, A' T) < u / 2 := by
    have hpos : 0 < exp (L * (T - 0)) := exp_pos _
    calc _ ≤ _ := hclose
      _ < u / 2 * exp (-(L * T)) * exp (L * (T - 0)) := by
          rw [← hLdef]; exact mul_lt_mul_of_pos_right hd0 hpos
      _ = u / 2 := by rw [mul_assoc, ← exp_add, sub_zero, neg_add_cancel, exp_zero, mul_one]
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hdT
  have dC := (le_max_left _ _).trans_lt hdT
  have dE := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hdT
  have dA := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hdT
  rw [abs_lt] at dC dE dA
  obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hcube' T hT0
  have hE' : E' T < u := by linarith
  have hA' : 1 - u < A' T := by linarith
  have hC' : 1 - u < C' T := by linarith
  refine late_home α β γ δ η lam c' e' a' T C' E' A' hα hγ hδ hη hL hp' hy hT0 (by linarith) ?_ ?_
  · have hAE : (1 - u) * (1 - u) ≤ A' T * (1 - E' T) := by
      apply mul_le_mul hA'.le (by linarith) (by linarith) a0
    have h916 : 9 / 16 ≤ (1 - u) * (1 - u) := by nlinarith
    have hγE : γ * E' T ≤ γ * u := mul_le_mul_of_nonneg_left hE'.le hγ
    nlinarith [mul_le_mul_of_nonneg_left hAE hα.le, mul_le_mul_of_nonneg_left h916 hα.le]
  · have h1 : (1 - A' T) * (1 - E' T) ≤ u := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ]

/-- The threshold: the smallest self from which (c, e, a) comes home (1 if none does). -/
noncomputable def thr (α β γ δ η lam e a : ℝ) : ℝ :=
  sInf ({c | 0 ≤ c ∧ c ≤ 1 ∧ Home α β γ δ η lam c e a} ∪ {1})

theorem thr_set_bdd (α β γ δ η lam e a : ℝ) :
    BddBelow ({c | 0 ≤ c ∧ c ≤ 1 ∧ Home α β γ δ η lam c e a} ∪ {1}) :=
  ⟨0, fun x hx => by
    rcases hx with hx | hx
    · exact hx.1
    · rw [mem_singleton_iff.1 hx]; norm_num⟩

/-- The threshold is in [0, 1]. -/
theorem thr_mem (α β γ δ η lam e a : ℝ) :
    0 ≤ thr α β γ δ η lam e a ∧ thr α β γ δ η lam e a ≤ 1 := by
  constructor
  · refine le_csInf ⟨1, Or.inr rfl⟩ (fun x hx => ?_)
    rcases hx with hx | hx
    · exact hx.1
    · rw [mem_singleton_iff.1 hx]; norm_num
  · exact csInf_le (thr_set_bdd α β γ δ η lam e a) (Or.inr rfl)

/-- Above the threshold, a start comes home. -/
theorem home_above (α β γ δ η lam c e a : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 ≤ β * lam) (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hc : thr α β γ δ η lam e a < c) (hc1 : c ≤ 1) : Home α β γ δ η lam c e a := by
  obtain ⟨s, hs, hsc⟩ := exists_lt_of_csInf_lt ⟨1, Or.inr rfl⟩ hc
  rcases hs with ⟨hs0, hs1, hhs⟩ | hs
  · exact home_up α β γ δ η lam s e a c e a hα hγ hδ hη hL ⟨hs0, hs1, he0, he1, ha0, ha1⟩
      ⟨by linarith, hc1, he0, he1, ha0, ha1⟩ hsc.le le_rfl le_rfl hhs
  · rw [mem_singleton_iff.1 hs] at hsc
    linarith

/-- Below the threshold, a start does not come home. -/
theorem not_home_below (α β γ δ η lam c e a : ℝ) (hc0 : 0 ≤ c)
    (hc : c < thr α β γ δ η lam e a) : ¬ Home α β γ δ η lam c e a := by
  intro hh
  have hc1 : c ≤ 1 := by linarith [(thr_mem α β γ δ η lam e a).2]
  have := csInf_le (thr_set_bdd α β γ δ η lam e a) (Or.inl ⟨hc0, hc1, hh⟩)
  unfold thr at hc
  linarith

/-- The threshold rises with the outside word. -/
theorem thr_mono_e (α β γ δ η lam e e' a : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 ≤ β * lam) (he0 : 0 ≤ e) (hee : e ≤ e') (he1 : e' ≤ 1) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : thr α β γ δ η lam e a ≤ thr α β γ δ η lam e' a := by
  refine csInf_le_csInf (thr_set_bdd α β γ δ η lam e a) ⟨1, Or.inr rfl⟩ ?_
  intro x hx
  rcases hx with ⟨h0, h1, hh⟩ | hx
  · exact Or.inl ⟨h0, h1, home_up α β γ δ η lam x e' a x e a hα hγ hδ hη hL
      ⟨h0, h1, by linarith, he1, ha0, ha1⟩ ⟨h0, h1, he0, by linarith, ha0, ha1⟩ le_rfl hee le_rfl
      hh⟩
  · exact Or.inr hx

/-- The threshold falls as wholeness rises. -/
theorem thr_anti_a (α β γ δ η lam e a a' : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 ≤ β * lam) (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (haa : a ≤ a')
    (ha1 : a' ≤ 1) : thr α β γ δ η lam e a' ≤ thr α β γ δ η lam e a := by
  refine csInf_le_csInf (thr_set_bdd α β γ δ η lam e a') ⟨1, Or.inr rfl⟩ ?_
  intro x hx
  rcases hx with ⟨h0, h1, hh⟩ | hx
  · exact Or.inl ⟨h0, h1, home_up α β γ δ η lam x e a x e a' hα hγ hδ hη hL
      ⟨h0, h1, he0, he1, ha0, by linarith⟩ ⟨h0, h1, he0, he1, by linarith, ha1⟩ le_rfl le_rfl haa
      hh⟩
  · exact Or.inr hx

/-- **The threshold curve.** A start in the cube comes home exactly when its self is above
the threshold. -/
theorem home_iff (α β γ δ η lam c e a : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hx : Cube c e a) :
    Home α β γ δ η lam c e a ↔ thr α β γ δ η lam e a < c := by
  obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hx
  constructor
  · intro hh
    have hcpos : 0 < c := by
      rcases c0.lt_or_eq with h | h
      · exact h
      · subst h
        exact absurd hh (not_home_zero α β γ δ η lam e a hα.le hγ hδ hη hL.le
          ⟨le_rfl, zero_le_one, e0, e1, a0, a1⟩)
    obtain ⟨ε, hε, hnb⟩ := home_open α β γ δ η lam c e a hα hγ hδ hη hL
      ⟨c0, c1, e0, e1, a0, a1⟩ hh
    set c' := c - min ε c / 2 with hc'
    have hm0 : 0 < min ε c := lt_min hε hcpos
    have hm1 : min ε c ≤ c := min_le_right _ _
    have hm2 : min ε c ≤ ε := min_le_left _ _
    have hh' := hnb c' e a ⟨by linarith, by linarith, e0, e1, a0, a1⟩
      (by rw [abs_lt]; constructor <;> linarith) (by simp [hε]) (by simp [hε])
    by_contra hle
    push Not at hle
    exact not_home_below α β γ δ η lam c' e a (by linarith) (by linarith) hh'
  · intro hc
    exact home_above α β γ δ η lam c e a hα.le hγ hδ hη hL.le e0 e1 a0 a1 hc c1

/-- If every start with a self comes home, the threshold is 0 everywhere. -/
theorem thr_zero_of_all (α β γ δ η lam e a : ℝ)
    (hall : ∀ c, 0 < c → c ≤ 1 → Home α β γ δ η lam c e a) : thr α β γ δ η lam e a = 0 := by
  obtain ⟨h0, h1⟩ := thr_mem α β γ δ η lam e a
  refine le_antisymm ?_ h0
  by_contra hpos
  push Not at hpos
  have hh := hall (thr α β γ δ η lam e a / 2) (by linarith) (by linarith)
  exact not_home_below α β γ δ η lam _ e a (by linarith) (by linarith) hh

/-- Above λc (and past δ/4 when α ≤ γ) the threshold is 0: every start with a self comes
home (Return.global_between). -/
theorem thr_zero_above (α β γ δ η lam e a : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam)) (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    thr α β γ δ η lam e a = 0 := by
  refine thr_zero_of_all α β γ δ η lam e a (fun c hc hc1 C E A hp => ?_)
  obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
  obtain ⟨s, K, T, hs, hK, hT, hW⟩ := Return.global_between α β γ δ η lam C E A hα hγ hδ hη hL
    hno hq hC hE hA (by rw [hE0]; exact he0) (by rw [hE0]; exact he1) (by rw [hC0]; exact hc)
    (by rw [hC0]; exact hc1) (by rw [hA0]; exact ha0) (by rw [hA0]; exact ha1)
  exact home_of_W α β γ δ η lam c e a s K T C E A hγ hδ hη hL ⟨hC0, hE0, hA0, hC, hE, hA⟩
    ⟨hc.le, hc1, he0, he1, ha0, ha1⟩ hs hK hT hW

/-- At exactly λc (α > γ) the threshold is 0 too (Lasting.home_at_lc). -/
theorem thr_zero_at_lc (α β γ δ η lam e a : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α)
    (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam) (hlc : β * lam * (α + γ) ^ 2 = δ * α * γ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    thr α β γ δ η lam e a = 0 := by
  refine thr_zero_of_all α β γ δ η lam e a (fun c hc hc1 C E A hp => ?_)
  obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
  obtain ⟨s, K, T, hs, hK, hT, hW⟩ := Lasting.home_at_lc α β γ δ η lam C E A hα hγ hαγ hδ hη hL
    hlc hC hE hA (by rw [hE0]; exact he0) (by rw [hE0]; exact he1) (by rw [hC0]; exact hc)
    (by rw [hC0]; exact hc1) (by rw [hA0]; exact ha0) (by rw [hA0]; exact ha1)
  exact home_of_W α β γ δ η lam c e a s K T C E A hγ.le hδ.le hη hL ⟨hC0, hE0, hA0, hC, hE, hA⟩
    ⟨hc.le, hc1, he0, he1, ha0, ha1⟩ hs hK hT hW

/-- A start with a path whose self falls below 1/2 for good does not come home. -/
theorem not_home_of_low (α β γ δ η lam c e a : ℝ) (C E A : ℝ → ℝ)
    (hp : IsPath α β γ δ η lam c e a C E A) (T : ℝ) (hlow : ∀ t, T ≤ t → C t < 1 / 2) :
    ¬ Home α β γ δ η lam c e a := by
  intro hh
  have h1 := (hh C E A hp).1
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (h1.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by
    norm_num)))
  have := hT₁ (max T T₁) (le_max_right _ _)
  have := hlow (max T T₁) (le_max_left _ _)
  linarith

/-- Below λc (α > γ) the threshold is above 0 somewhere (Transition.lost_start_below). -/
theorem thr_pos_below (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hαγ : γ < α)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam) (hlow : β * lam * (α + γ) ^ 2 < δ * α * γ) :
    ∃ e a, 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ a ∧ a ≤ 1 ∧ 0 < thr α β γ δ η lam e a := by
  obtain ⟨C0, E0, A0, r, hC0, hC1, hE0, hE1, hA0, hA1, hr, ⟨C, E, A, h0, h1, h2, hC, hE, hA⟩,
    hdec⟩ := Transition.lost_start_below α β γ δ η lam hα hγ hδ hη hL
      ⟨fun _ => hlow, fun h => absurd h (not_le.2 hαγ)⟩
  refine ⟨E0, A0, hE0, hE1, hA0, hA1, ?_⟩
  by_contra hle
  push Not at hle
  have hh := home_above α β γ δ η lam C0 E0 A0 hα.le hγ hδ hη hL.le hE0 hE1 hA0 hA1
    (by linarith) hC1
  obtain ⟨T, hT0, hT⟩ := Return.eventually_below C0 r (1 / 2) hC0.le hr (by norm_num)
  refine not_home_of_low α β γ δ η lam C0 E0 A0 C E A ⟨h0, h1, h2, hC, hE, hA⟩ T
    (fun t ht => ?_) hh
  exact lt_of_le_of_lt (hdec C E A h0 h1 h2 hC hE hA t (by linarith)) (hT t ht)

/-- **The threshold curve, whole.** For α > γ and any force: the threshold is in [0, 1],
rises with the outside word, falls with wholeness, a start comes home exactly when its self
is above it, and it is 0 everywhere exactly when λ ≥ λc. -/
theorem threshold_curve (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α)
    (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam) :
    (∀ e a, 0 ≤ thr α β γ δ η lam e a ∧ thr α β γ δ η lam e a ≤ 1) ∧
    (∀ e e' a, 0 ≤ e → e ≤ e' → e' ≤ 1 → 0 ≤ a → a ≤ 1 →
      thr α β γ δ η lam e a ≤ thr α β γ δ η lam e' a) ∧
    (∀ e a a', 0 ≤ e → e ≤ 1 → 0 ≤ a → a ≤ a' → a' ≤ 1 →
      thr α β γ δ η lam e a' ≤ thr α β γ δ η lam e a) ∧
    (∀ c e a, Cube c e a → (Home α β γ δ η lam c e a ↔ thr α β γ δ η lam e a < c)) ∧
    ((∀ e a, 0 ≤ e → e ≤ 1 → 0 ≤ a → a ≤ 1 → thr α β γ δ η lam e a = 0) ↔
      δ * α * γ ≤ β * lam * (α + γ) ^ 2) := by
  refine ⟨thr_mem α β γ δ η lam,
    fun e e' a h1 h2 h3 h4 h5 => thr_mono_e α β γ δ η lam e e' a hα.le hγ.le hδ.le hη hL.le h1 h2
      h3 h4 h5,
    fun e a a' h1 h2 h3 h4 h5 => thr_anti_a α β γ δ η lam e a a' hα.le hγ.le hδ.le hη hL.le h1 h2
      h3 h4 h5,
    fun c e a hx => home_iff α β γ δ η lam c e a hα hγ.le hδ.le hη hL hx, ?_⟩
  constructor
  · intro hall
    by_contra hlt
    push Not at hlt
    obtain ⟨e, a, h1, h2, h3, h4, hpos⟩ := thr_pos_below α β γ δ η lam hα hγ.le hαγ hδ.le hη hL hlt
    rw [hall e a h1 h2 h3 h4] at hpos
    exact lt_irrefl 0 hpos
  · intro hge e a h1 h2 h3 h4
    rcases hge.lt_or_eq with hgt | heq
    · exact thr_zero_above α β γ δ η lam e a hα hγ.le hδ.le hη hL hgt
        (fun h => absurd h (not_le.2 hαγ)) h1 h2 h3 h4
    · exact thr_zero_at_lc α β γ δ η lam e a hα hγ hαγ hδ hη hL heq.symm h1 h2 h3 h4

/-- Where the curve lies, from above: wherever αa(1 − e) > γe and βλ ≥ δ(1 − a)(1 − e),
every start with C > e comes home (R2), so the threshold is at most e. -/
theorem thr_le_of_r2 (α β γ δ η lam e a : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam) (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h2 : γ * e < α * a * (1 - e)) (h3 : δ * (1 - a) * (1 - e) ≤ β * lam) :
    thr α β γ δ η lam e a ≤ e := by
  by_contra hgt
  push Not at hgt
  have ht1 := (thr_mem α β γ δ η lam e a).2
  set c := (e + thr α β γ δ η lam e a) / 2 with hc
  have hh : Home α β γ δ η lam c e a := by
    intro C E A hp
    obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
    exact late_home α β γ δ η lam c e a 0 C E A hα hγ hδ hη hL ⟨hC0, hE0, hA0, hC, hE, hA⟩
      ⟨by linarith, by linarith, he0, he1, ha0, ha1⟩ le_rfl
      (by rw [hC0, hE0]; linarith) (by rw [hA0, hE0]; linarith) (by rw [hA0, hE0]; linarith)
  exact not_home_below α β γ δ η lam c e a (by linarith) (by linarith) hh

/-- Where the curve lies, from below: if (c, e, a) is in a region of no return
(a ≤ a₀ ≤ 1, 1 − e + c ≤ a₀, αa₀ < γe, βλ ≤ δ(1 − a₀)(1 − e)), its self decays, so the
threshold is at least c. -/
theorem le_thr_of_no_return (α β γ δ η lam c e a a₀ : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam) (hx : Cube c e a)
    (ha : a ≤ a₀) (ha₁ : a₀ ≤ 1) (ha₀ : 1 - e + c ≤ a₀) (hV1 : α * a₀ < γ * e)
    (hV2 : β * lam ≤ δ * (1 - a₀) * (1 - e)) :
    c ≤ thr α β γ δ η lam e a := by
  obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hx
  by_contra hlt
  push Not at hlt
  have hh := home_above α β γ δ η lam c e a hα.le hγ hδ hη hL.le e0 e1 a0 a1 hlt c1
  obtain ⟨C, E, A, hp⟩ := path_of α β γ δ η lam c e a hα.le hγ hδ hη.le hL.le
    ⟨c0, c1, e0, e1, a0, a1⟩
  obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
  have hdec := Return.no_return_decay α β γ δ η lam c e a₀ C E A hα.le hγ hδ hη hL.le hC hE hA
    (by rw [hE0]; exact e0) (by rw [hE0]; exact e1) (by rw [hC0]; exact c0)
    (by rw [hC0]; exact c1) (by rw [hA0]; exact a0) (by rw [hA0]; exact a1) ha₁ ha₀ hV1.le hV2
    (by rw [hC0]) (by rw [hE0]) (by rw [hA0]; exact ha)
  obtain ⟨T, -, hT⟩ := Return.eventually_below c (γ * e - α * a₀) (1 / 2) c0 (by linarith)
    (by norm_num)
  refine not_home_of_low α β γ δ η lam c e a C E A ⟨hC0, hE0, hA0, hC, hE, hA⟩ (max T 0)
    (fun t ht => ?_) hh
  have h := hdec t ((le_max_right _ _).trans ht)
  rw [hC0, neg_mul] at h
  have := hT t ((le_max_left _ _).trans ht)
  rw [neg_mul] at this
  linarith

/-- At the app's constants (α = 5, β = 27, γ = 1, δ = 7, η = 1) and a weak force
(3/80 < 27λ < 11/250), the threshold is at least 0.77 in the lasting Eclipse's box: there
the self stays held but the outside word stays above 0.96 for good (Lasting.third_ending). -/
theorem thr_high_lasting (lam e a : ℝ) (hlo : 3 / 80 < 27 * lam) (hhi : 27 * lam < 11 / 250)
    (he1 : 4339 / 4500 < e) (he2 : e < 4411 / 4500) (ha1 : 1319 / 1800 < a)
    (ha2 : a < 1481 / 1800) : 77 / 100 ≤ thr 5 27 1 7 1 lam e a := by
  by_contra hlt
  push Not at hlt
  set c := (max (thr 5 27 1 7 1 lam e a) (73 / 100) + 77 / 100) / 2 with hc
  have hm1 := le_max_left (thr 5 27 1 7 1 lam e a) (73 / 100)
  have hm2 := le_max_right (thr 5 27 1 7 1 lam e a) (73 / 100)
  have hm3 : max (thr 5 27 1 7 1 lam e a) (73 / 100) < 77 / 100 := max_lt hlt (by norm_num)
  have hh := home_above 5 27 1 7 1 lam c e a (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨C, E, A, hp⟩ := path_of 5 27 1 7 1 lam c e a (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  have hhome := hh C E A hp
  obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
  obtain ⟨-, hstay, -, hnot⟩ := Lasting.third_ending lam hlo hhi C E A hC hE hA
    (by rw [hC0]; linarith) (by rw [hC0]; linarith) (by rw [hE0]; exact he1)
    (by rw [hE0]; exact he2) (by rw [hA0]; exact ha1) (by rw [hA0]; exact ha2)
  exact hnot hhome.2.1

/-- At the equal-coupling critical force the Vanature characteristic polynomial
has a double zero, with remaining root -(δ/4+η). This is not a nonlinear
stability classification. -/
theorem equal_critical_charpoly (a β δ η lam : ℝ) (hcrit : β * lam = δ / 4) (z : ℂ) :
    (Transition.toC (Transition.jacW a β a δ η lam 0 (1/2) (1/2)) -
      z • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det =
      -z ^ 2 * (z + (δ : ℂ) / 4 + η) := by
  have hr : δ * (1/2 : ℝ) * (1 - 1/2) = β * lam := by linarith
  have h := Transition.letgo_charpoly a β a δ η lam (1/2) hr z
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num] at h
  rw [h]
  push_cast <;> ring

/-- At (8,1,8,4,1), force 1, the translated moving region persists.
The E and A wall inequalities are independent of the C-equation parameters. -/
theorem equal_critical_region (s : ℝ) (hs : 0 ≤ s) (C E A : ℝ → ℝ)
    (hp : IsPath 8 1 8 4 1 1 (Return.critical_q s ^ 2) (1/2 + Return.critical_q s)
      (1/2 - Return.critical_q s) C E A) :
    ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ Return.critical_q (t+s) ^ 2 ∧
      1/2 + Return.critical_q (t+s) ≤ E t ∧ A t ≤ 1/2 - Return.critical_q (t+s) := by
  obtain ⟨hsq, hsq1, _, _⟩ := Return.critical_q_bounds s hs
  have hsq2 : Return.critical_q s ^ 2 ≤ Return.critical_q s := by
    nlinarith [mul_nonneg hsq.le (show 0 ≤ 1 - Return.critical_q s by linarith)]
  have hbox := stays_cube 8 1 8 4 1 1 _ _ _ C E A (by norm_num) (by norm_num)
    (by norm_num) hp ⟨sq_nonneg _, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
  have hpos := Return.c_pos_cube 8 8 C E A (by norm_num) (by norm_num) hC hbox
    (by rw [hC0]; exact pow_pos hsq 2)
  let q : ℝ → ℝ := fun t => Return.critical_q (t+s)
  have hq : ∀ t, 0 ≤ t → HasDerivAt q (-4 * q t ^ 2) t :=
    Return.shift_deriv Return.critical_q (fun t => -4 * Return.critical_q t ^ 2) s hs
      (fun t ht => (Return.critical_q_bounds t ht).2.2.2)
  have hq2 (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun x => q x ^ 2) (-8 * q t ^ 3) t := by
    convert (hq t ht).pow 2 using 1 <;> norm_num <;> ring
  have hd1 (t : ℝ) (ht : 0 ≤ t) := (hq2 t ht).sub (hC t ht)
  have hd2 (t : ℝ) (ht : 0 ≤ t) := (hE t ht).sub ((hq t ht).const_add (1/2 : ℝ))
  have hd3 (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun x => 1/2 - q x - A x) (4 * q t ^ 2 - Return.exoA 1 (C t) (E t) (A t)) t := by
    have h : HasDerivAt (fun x => 1/2 - q x) (4 * q t ^ 2) t := by
      convert (hasDerivAt_const t (1/2 : ℝ)).sub (hq t ht) using 1 <;> ring
    exact h.sub (hA t ht)
  intro t ht
  have hb := Return.barrier3_closed_strict
    (fun x => q x ^ 2 - C x) (fun x => E x - (1/2 + q x)) (fun x => 1/2 - q x - A x)
    (fun x => -8 * q x ^ 3 - Return.exoC 8 8 (C x) (E x) (A x))
    (fun x => Return.exoE 1 4 1 (E x) (A x) - (-4 * q x ^ 2))
    (fun x => 4 * q x ^ 2 - Return.exoA 1 (C x) (E x) (A x))
    hd1 hd2 hd3
    (by simp [q, hC0]) (by simp [q, hE0]) (by simp [q, hA0])
    (by
      intro x hx h1 h2 h3
      have hqx : 0 < q x := (Return.critical_q_bounds (x+s) (by linarith)).1
      have hqx1 : q x ≤ 1/10 := (Return.critical_q_bounds (x+s) (by linarith)).2.1
      obtain ⟨hc, _, he, he1, ha, _⟩ := hbox x hx
      obtain ⟨_, p2, p3⟩ := Return.critical_wall_push (q x) (C x) (E x) (A x)
        hqx hqx1 hc he he1 ha (by linarith) (by linarith) (by linarith)
      refine ⟨?_, fun hz => sub_pos.2 (p2 (by linarith)), fun hz => sub_pos.2 (p3 (by linarith))⟩
      intro hz
      have hAC : A x * (1 - C x) ≤ A x := by nlinarith [mul_nonneg ha hc]
      have hrate : 8 * A x * (1 - C x) - 8 * E x ≤ -16 * q x := by linarith
      have hmul := mul_le_mul_of_nonneg_right hrate hc
      have hwall : C x = q x ^ 2 := by linarith
      rw [hwall] at hmul
      unfold Return.exoC
      rw [hwall]
      nlinarith [pow_pos hqx 3])
    t ht
  exact ⟨hpos t ht, sub_nonneg.1 hb.1, sub_nonneg.1 hb.2.1, sub_nonneg.1 hb.2.2⟩

/-- The non-return family has C → 0 despite positive C at every finite time. -/
theorem equal_critical_nonreturn (s : ℝ) (hs : 0 ≤ s) (C E A : ℝ → ℝ)
    (hp : IsPath 8 1 8 4 1 1 (Return.critical_q s ^ 2) (1/2 + Return.critical_q s)
      (1/2 - Return.critical_q s) C E A) : Tendsto C atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨1 / ε, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (div_nonneg (by norm_num) hε.le).trans ht
  obtain ⟨hc, hbound, _, _⟩ := equal_critical_region s hs C E A hp t ht0
  obtain ⟨hq, hq1, _, _⟩ := Return.critical_q_bounds (t+s) (by linarith)
  have hsq : Return.critical_q (t+s) ^ 2 ≤ Return.critical_q (t+s) := by
    nlinarith [mul_nonneg hq.le (show 0 ≤ 1 - Return.critical_q (t+s) by linarith)]
  have hsmall : Return.critical_q (t+s) < ε := by
    rw [Return.critical_q, ← one_div]
    apply (div_lt_iff₀ (by linarith : 0 < 10 + 4 * (t+s))).2
    have hte : 1 ≤ t * ε := (div_le_iff₀ hε).1 ht
    nlinarith [mul_nonneg hs hε.le]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.le]
  exact lt_of_le_of_lt (hbound.trans hsq) hsmall

/-- An exponential E envelope. The hypotheses are checked below for the
family on the other side of the same critical equilibrium. -/
theorem equal_decay_envelope (C E A : ℝ → ℝ) (e m r : ℝ)
    (he : 0 < e) (he1 : e ≤ 1/2) (hem : e < m) (hr : 0 < r)
    (hforce : r < 1 - 4*m*(1-e)) (hroom : r*m < m-e)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE 1 4 1 (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA 1 (C t) (E t) (A t)) t)
    (hbox : ∀ t, 0 ≤ t → Cube (C t) (E t) (A t))
    (hE0 : E 0 ≤ e) (hA0 : 1-m ≤ A 0) :
    ∀ t, 0 ≤ t → E t ≤ e * exp (-r*t) ∧ 1-m*exp (-r*t) ≤ A t := by
  let x : ℝ → ℝ := fun t => exp (-r*t)
  have hx (t : ℝ) : HasDerivAt x (x t * (-r)) t := by
    simpa [x] using (((hasDerivAt_id' t).const_mul (-r)).exp)
  have hd1 (t : ℝ) (ht : 0 ≤ t) := ((hx t).const_mul e).sub (hE t ht)
  have hd2 (t : ℝ) (ht : 0 ≤ t) :=
    (hA t ht).sub ((hasDerivAt_const t (1 : ℝ)).sub ((hx t).const_mul m))
  intro t ht
  have hb := Return.barrier3_closed_strict
    (fun u => e*x u-E u) (fun u => A u-(1-m*x u)) (fun _ => 1)
    (fun u => e*(x u*(-r))-Return.exoE 1 4 1 (E u) (A u))
    (fun u => Return.exoA 1 (C u) (E u) (A u)-(0-m*(x u*(-r)))) (fun _ => 0)
    hd1 hd2 (fun u _ => hasDerivAt_const u (1 : ℝ))
    (by simp [x]; linarith) (by simp [x]; linarith) (by norm_num)
    (by
      intro u hu h1 h2 _
      have xp : 0 < x u := exp_pos _
      have x1 : x u ≤ 1 := by
        change exp (-r*u) ≤ 1
        exact exp_le_one_iff.mpr (by nlinarith [mul_nonneg hr.le hu])
      obtain ⟨hc, _, hEu, hEu1, _, _⟩ := hbox u hu
      have hm : 0 < m := he.trans hem
      refine ⟨?_, ?_, by norm_num⟩
      · intro hz
        have hw : E u = e*x u := by linarith
        have hAx : 1 - A u ≤ m*x u := by linarith
        have hprod := mul_le_mul_of_nonneg_right hAx (mul_nonneg (sub_nonneg.2 hEu1) hEu)
        have hk : x u * (1-e*x u) ≤ 1-e := by
          have hh : 0 ≤ 1-e*(1+x u) := by nlinarith [mul_nonneg he.le (sub_nonneg.2 x1)]
          nlinarith [mul_nonneg (sub_nonneg.2 x1) hh]
        have hk' := mul_le_mul_of_nonneg_left hk hm.le
        have hrate : -1 + 4*m*x u*(1-E u) < -r := by rw [hw]; nlinarith
        have hstrict := mul_lt_mul_of_pos_right hrate (show 0 < E u by rw [hw]; exact mul_pos he xp)
        have hupper : Return.exoE 1 4 1 (E u) (A u) ≤
            (-1 + 4*m*x u*(1-E u))*E u := by
          unfold Return.exoE
          nlinarith
        have hstrict' := lt_of_le_of_lt hupper hstrict
        rw [hw] at hstrict' ⊢
        nlinarith only [hstrict']
      · intro hz
        have hw : A u = 1-m*x u := by linarith
        have hmax : max (E u-C u) 0 ≤ E u := max_le (by linarith) hEu
        have hh := mul_lt_mul_of_pos_right hroom xp
        unfold Return.exoA
        rw [hw]
        nlinarith)
    t ht
  exact ⟨sub_nonneg.1 hb.1, sub_nonneg.1 hb.2.1⟩

/-- At the same force and parameters, the reflected family comes home. -/
theorem equal_critical_return (s : ℝ) (hs : 0 ≤ s) (C E A : ℝ → ℝ)
    (hp : IsPath 8 1 8 4 1 1 (Return.critical_q s ^ 2) (1/2 - Return.critical_q s)
      (1/2 + Return.critical_q s) C E A) :
    Tendsto C atTop (𝓝 1) ∧ Tendsto E atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 1) := by
  let q := Return.critical_q s
  have hq : 0 < q := (Return.critical_q_bounds s hs).1
  have hq1 : q ≤ 1/10 := (Return.critical_q_bounds s hs).2.1
  have hq2 : q^2 ≤ q := by nlinarith [mul_nonneg hq.le (show 0 ≤ 1-q by linarith)]
  have hinit : Cube (q^2) (1/2-q) (1/2+q) :=
    ⟨sq_nonneg _, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hbox := stays_cube 8 1 8 4 1 1 _ _ _ C E A (by norm_num) (by norm_num)
    (by norm_num) hp hinit
  obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
  let e : ℝ := 1/2-q
  let m : ℝ := e+q^2/2
  let r : ℝ := q^2/4
  have he : 0 < e := by dsimp [e]; linarith
  have he1 : e ≤ 1/2 := by dsimp [e]; linarith
  have hem : e < m := by dsimp [m]; linarith [pow_pos hq 2]
  have hr : 0 < r := by dsimp [r]; positivity
  have hforce : r < 1-4*m*(1-e) := by
    dsimp [r, m, e]
    nlinarith [pow_pos hq 2, mul_nonneg (sq_nonneg q) (show 0 ≤ 1/10-q by linarith)]
  have hroom : r*m < m-e := by
    have hm : m ≤ 1 := by dsimp [m, e]; linarith
    have hh := mul_le_mul_of_nonneg_left hm hr.le
    dsimp [r, m] at hh ⊢
    linarith [pow_pos hq 2]
  have henv := equal_decay_envelope C E A e m r he he1 hem hr hforce hroom hE hA hbox
    (by rw [hE0] <;> exact le_rfl) (by rw [hA0]; change 1-m ≤ 1/2+q; dsimp [m, e]; nlinarith [sq_nonneg q])
  have hlim := tendsto_of_exp E 0 e r 0 he.le hr (by
    intro t ht
    rw [add_zero, sub_zero, abs_of_nonneg (hbox t ht).2.2.1]
    exact (henv t ht).1)
  exact Return.resolve_external_decay_cube 8 8 1 C E A (by norm_num) (by norm_num)
    (by norm_num) hC hA hbox (by rw [hC0]; exact pow_pos hq 2) hlim

/-- Both families are realized by forward paths; s is arbitrary and their
initial states tend to the same critical rest as s grows. -/
theorem equal_critical_paired_paths (s : ℝ) (hs : 0 ≤ s) :
    (∃ C E A : ℝ → ℝ, IsPath 8 1 8 4 1 1 (Return.critical_q s ^ 2)
      (1/2 - Return.critical_q s) (1/2 + Return.critical_q s) C E A ∧
      Tendsto C atTop (𝓝 1) ∧ Tendsto E atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 1)) ∧
    (∃ C E A : ℝ → ℝ, IsPath 8 1 8 4 1 1 (Return.critical_q s ^ 2)
      (1/2 + Return.critical_q s) (1/2 - Return.critical_q s) C E A ∧
      Tendsto C atTop (𝓝 0)) := by
  obtain ⟨hq, hq1, _, _⟩ := Return.critical_q_bounds s hs
  have hq2 : Return.critical_q s ^ 2 ≤ Return.critical_q s := by
    nlinarith [mul_nonneg hq.le (show 0 ≤ 1-Return.critical_q s by linarith)]
  have hbox (e a : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
      Cube (Return.critical_q s ^ 2) e a := ⟨sq_nonneg _, by linarith, he, he1, ha, ha1⟩
  obtain ⟨C, E, A, hp⟩ := path_of 8 1 8 4 1 1 (Return.critical_q s ^ 2) (1/2 - Return.critical_q s)
    (1/2 + Return.critical_q s) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (hbox _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  obtain ⟨D, F, B, hpath⟩ := path_of 8 1 8 4 1 1 (Return.critical_q s ^ 2) (1/2 + Return.critical_q s)
    (1/2 - Return.critical_q s) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (hbox _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  exact ⟨⟨C, E, A, hp, equal_critical_return s hs C E A hp⟩,
    ⟨D, F, B, hpath, equal_critical_nonreturn s hs D F B hpath⟩⟩


/-- Complex zero eigenspace at the equal critical rest: exactly the line
spanned by (0,1,-1). With the characteristic factor this is a defective double zero. -/
theorem equal_critical_kernel (a β δ η lam : ℝ) (hcrit : β * lam = δ / 4)
    (hδ : 0 < δ) (hη : 0 < η) (v : Fin 3 → ℂ) :
    (Transition.toC (Transition.jacW a β a δ η lam 0 (1/2) (1/2))).mulVec v = 0
      ↔ ∃ k : ℂ, v = ![0, k, -k] := by
  have hr : Transition.jacW a β a δ η lam 0 (1/2) (1/2) =
      !![0, 0, 0; 0, -δ/4, -δ/4; η, -η, -η] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Transition.jacW, hcrit] <;> ring
  have hj : Transition.toC (Transition.jacW a β a δ η lam 0 (1/2) (1/2)) =
      !![0, 0, 0; 0, -(δ : ℂ)/4, -(δ : ℂ)/4; (η : ℂ), -(η : ℂ), -(η : ℂ)] := by
    rw [hr]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Transition.toC] <;> push_cast <;> ring
  rw [hj]
  constructor
  · intro hv
    have hrow1 := congrFun hv (1 : Fin 3)
    have hrow2 := congrFun hv (2 : Fin 3)
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hrow1 hrow2
    have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
    have hrow : (-(δ : ℂ)/4) * (v 1 + v 2) = 0 := by
      linear_combination hrow1
    have hsum : v 1 + v 2 = 0 :=
      (mul_eq_zero.mp hrow).resolve_left (div_ne_zero (neg_ne_zero.mpr hδc) (by norm_num))
    have hc : (η : ℂ) * v 0 = 0 := by
      linear_combination hrow2 + (η : ℂ) * hsum
    have hv0 := (mul_eq_zero.mp hc).resolve_left hηc
    have hv2 : v 2 = -v 1 := by linear_combination hsum
    refine ⟨v 1, ?_⟩
    funext i
    fin_cases i <;> simp [hv0, hv2]
  · rintro ⟨k, rfl⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Astra:S4.4-01. A weighted C is nonincreasing on the non-return family.
The resulting quartic estimate is an upper bound, not an asymptotic equivalent. -/
theorem equal_critical_quartic (s : ℝ) (hs : 0 ≤ s) (C E A : ℝ → ℝ)
    (hp : IsPath 8 1 8 4 1 1 (Return.critical_q s ^ 2) (1/2 + Return.critical_q s)
      (1/2 - Return.critical_q s) C E A) :
    ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ (10+4*s)^2 / (10+4*(t+s))^4 := by
  have hreg := equal_critical_region s hs C E A hp
  obtain ⟨hq, hq1, hqprod, _⟩ := Return.critical_q_bounds s hs
  have hsq : Return.critical_q s ^ 2 ≤ Return.critical_q s := by
    nlinarith [mul_nonneg hq.le (show 0 ≤ 1-Return.critical_q s by linarith)]
  have hbox := stays_cube 8 1 8 4 1 1 _ _ _ C E A (by norm_num) (by norm_num)
    (by norm_num) hp ⟨sq_nonneg _, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hC0, _, _, hC, _, _⟩ := hp
  let d : ℝ → ℝ := fun t => 10+4*(t+s)
  let W : ℝ → ℝ := fun t => C t * d t ^ 4
  let W' : ℝ → ℝ := fun t => Return.exoC 8 8 (C t) (E t) (A t) * d t ^ 4 +
    C t * (4 * d t ^ 3 * 4)
  have hW : ∀ t, 0 ≤ t → HasDerivAt W (W' t) t := by
    intro t ht
    have hd : HasDerivAt d 4 t := by
      simpa [d] using (((hasDerivAt_id t).add_const s).const_mul (4 : ℝ)).const_add 10
    have hd4 : HasDerivAt (fun u => d u ^ 4) (4 * d t ^ 3 * 4) t := by
      convert hd.pow 4 using 1 <;> norm_num <;> ring
    exact (hC t ht).mul hd4
  have hdec : ∀ t, 0 ≤ t → W' t ≤ -(0 : ℝ) * W t := by
    intro t ht
    obtain ⟨hc, _, he, ha⟩ := hreg t ht
    have ha0 := (hbox t ht).2.2.2.2.1
    let q := Return.critical_q (t+s)
    have hprod : d t * q = 1 := (Return.critical_q_bounds (t+s) (by linarith)).2.2.1
    have hAC : A t * (1 - C t) ≤ A t := by nlinarith [mul_nonneg ha0 hc.le]
    have hrate : 8 * A t * (1 - C t) - 8 * E t ≤ -16*q := by
      change 1/2+q ≤ E t at he
      change A t ≤ 1/2-q at ha
      linarith
    have hm := mul_le_mul_of_nonneg_right hrate hc.le
    have hr : Return.exoC 8 8 (C t) (E t) (A t) ≤ -16*q*C t := by
      unfold Return.exoC
      nlinarith only [hm]
    have hmul := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ d t ^ 4)
    have hz : (-16*q*C t) * d t ^ 4 + C t * (4 * d t ^ 3 * 4) = 0 := by
      calc
        _ = 16*C t*d t^3*(1-d t*q) := by ring
        _ = 0 := by rw [hprod]; ring
    change Return.exoC 8 8 (C t) (E t) (A t) * d t ^ 4 + C t * (4*d t^3*4) ≤ -(0 : ℝ)*W t
    nlinarith only [hmul, hz]
  intro t ht
  have hb := Return.decay W W' 0 hW hdec t ht
  simp only [neg_zero, zero_mul, exp_zero, mul_one] at hb
  have hstart : W 0 = (10+4*s)^2 := by
    change C 0 * (10+4*(0+s))^4 = (10+4*s)^2
    rw [hC0, zero_add]
    calc
      _ = (10+4*s)^2 * ((10+4*s)*Return.critical_q s)^2 := by ring
      _ = _ := by rw [hqprod] <;> ring
  rw [hstart] at hb
  have hdpos : 0 < 10+4*(t+s) := by linarith
  refine ⟨(hreg t ht).1, (le_div_iff₀ (pow_pos hdpos 4)).2 ?_⟩
  exact hb

/-- The decreasing quantity from Astra:S4.4-02, augmented by the square of
the coherence deficit, has a closed scalar dissipation inequality. -/
theorem equal_critical_dissipation (c e a : ℝ) (hc : 0 ≤ c) (hce : c ≤ e)
    (he : 1/2 ≤ e) (ha : a ≤ 1/2) (ha0 : 0 ≤ a) :
    let x := e-1/2
    let y := 1/2-a
    let V := x+y+y^2
    0 ≤ V ∧ x ≤ V ∧ y ≤ V ∧
      Return.exoE 1 4 1 e a - Return.exoA 1 c e a +
        2*y*(-Return.exoA 1 c e a) ≤ -V^2/8 := by
  let x : ℝ := e-1/2
  let y : ℝ := 1/2-a
  let V : ℝ := x+y+y^2
  change 0 ≤ V ∧ x ≤ V ∧ y ≤ V ∧
    Return.exoE 1 4 1 e a - Return.exoA 1 c e a + 2*y*(-Return.exoA 1 c e a) ≤ -V^2/8
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hy1 : y ≤ 1 := by dsimp [y]; linarith
  have hV : 0 ≤ V := by dsimp [V]; nlinarith only [hx, hy, sq_nonneg y]
  have hxV : x ≤ V := by dsimp [V]; nlinarith [sq_nonneg y]
  have hyV : y ≤ V := by dsimp [V]; nlinarith [sq_nonneg y]
  refine ⟨hV, hxV, hyV, ?_⟩
  have hH : Return.exoE 1 4 1 e a - Return.exoA 1 c e a = -c-4*(1-a)*x^2 := by
    unfold Return.exoE Return.exoA x
    rw [max_eq_left (sub_nonneg.2 hce)]
    ring
  have hY : -Return.exoA 1 c e a = x-y-c := by
    unfold Return.exoA x y
    rw [max_eq_left (sub_nonneg.2 hce)]
    ring
  have hB : 2*x^2 ≤ 4*(1-a)*x^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
  have hD : -c-4*(1-a)*x^2+2*y*(x-y-c) ≤ -(x^2+y^2) := by
    nlinarith only [hc, hB, sq_nonneg (x-y), mul_nonneg hy hc]
  have hy2 : y^2 ≤ y := by nlinarith only [mul_nonneg hy (sub_nonneg.2 hy1)]
  have hVle : V ≤ 2*(x+y) := by dsimp [V]; linarith
  have hvprod := mul_le_mul hVle hVle hV (by linarith : 0 ≤ 2*(x+y))
  have hV2 : V^2 ≤ 8*(x^2+y^2) := by nlinarith only [hvprod, sq_nonneg (x-y)]
  rw [hH, hY]
  nlinarith only [hD, hV2]

/-- Positive damping of the square suffices for convergence on the half-line.
Reuse the exponential comparison with an arbitrary positive offset. -/
theorem equal_critical_square_decay (V V' : ℝ → ℝ)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V' t) t)
    (hpos : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hdec : ∀ t, 0 ≤ t → V' t ≤ -(V t)^2/8) :
    Tendsto V atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let k := ε/8
  have hk : 0 < k := by dsimp [k]; positivity
  have hz : ∀ t, 0 ≤ t → HasDerivAt (fun u => V u-ε/2) (V' t-0) t :=
    fun t ht => (hV t ht).sub (hasDerivAt_const t (ε/2))
  have hzd : ∀ t, 0 ≤ t → V' t-0 ≤ -k*(V t-ε/2) := by
    intro t ht
    dsimp [k]
    nlinarith only [hdec t ht, sq_nonneg (V t-ε/2), sq_nonneg ε]
  let B := max (V 0-ε/2) 0
  obtain ⟨T, hT, htail⟩ := Return.eventually_below B k (ε/2) (le_max_right _ _) hk (by linarith)
  refine ⟨T, fun t ht => ?_⟩
  have ht0 := hT.trans ht
  have hbound := Return.decay (fun u => V u-ε/2) (fun u => V' u-0) k hz hzd t ht0
  have hB := mul_le_mul_of_nonneg_right (le_max_left (V 0-ε/2) 0) (exp_pos (-k*t)).le
  change (V 0-ε/2)*exp (-k*t) ≤ B*exp (-k*t) at hB
  have htail' := htail t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos t ht0)]
  linarith only [hbound, hB, htail']

/-- Astra:S4.4-02. The non-return paths have the full vector limit Vanature,
not only disappearance of C. All hypotheses are at the fixed example. -/
theorem equal_critical_vanature (s : ℝ) (hs : 0 ≤ s) (C E A : ℝ → ℝ)
    (hp : IsPath 8 1 8 4 1 1 (Return.critical_q s ^ 2) (1/2 + Return.critical_q s)
      (1/2 - Return.critical_q s) C E A) :
    Tendsto C atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 (1/2)) ∧ Tendsto A atTop (𝓝 (1/2)) := by
  have hCdec := equal_critical_nonreturn s hs C E A hp
  have hreg := equal_critical_region s hs C E A hp
  obtain ⟨hq, hq1, _, _⟩ := Return.critical_q_bounds s hs
  have hsq : Return.critical_q s ^ 2 ≤ Return.critical_q s := by
    nlinarith [mul_nonneg hq.le (show 0 ≤ 1-Return.critical_q s by linarith)]
  have hbox := stays_cube 8 1 8 4 1 1 _ _ _ C E A (by norm_num) (by norm_num)
    (by norm_num) hp ⟨sq_nonneg _, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨_, _, _, _, hE, hA⟩ := hp
  let y : ℝ → ℝ := fun t => 1/2-A t
  let V : ℝ → ℝ := fun t => E t-1/2+y t+y t^2
  let V' : ℝ → ℝ := fun t => Return.exoE 1 4 1 (E t) (A t) -
    Return.exoA 1 (C t) (E t) (A t) + 2*y t*(-Return.exoA 1 (C t) (E t) (A t))
  have hV : ∀ t, 0 ≤ t → HasDerivAt V (V' t) t := by
    intro t ht
    have hy : HasDerivAt y (-Return.exoA 1 (C t) (E t) (A t)) t := by
      simpa only [y, zero_sub] using (hasDerivAt_const t (1/2 : ℝ)).sub (hA t ht)
    have hx := (hE t ht).sub (hasDerivAt_const t (1/2 : ℝ))
    have hy2 : HasDerivAt (fun u => y u^2) (2*y t*(-Return.exoA 1 (C t) (E t) (A t))) t := by
      convert hy.pow 2 using 1 <;> norm_num <;> ring
    convert (hx.add hy).add hy2 using 1 <;> dsimp [V, V'] <;> ring
  have hD (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ V t ∧ E t-1/2 ≤ V t ∧ y t ≤ V t ∧ V' t ≤ -(V t)^2/8 := by
    obtain ⟨hc, hcu, he, ha⟩ := hreg t ht
    obtain ⟨qt, qt1, _, _⟩ := Return.critical_q_bounds (t+s) (by linarith)
    have hq2 : Return.critical_q (t+s)^2 ≤ Return.critical_q (t+s) := by
      nlinarith [mul_nonneg qt.le (show 0 ≤ 1-Return.critical_q (t+s) by linarith)]
    exact equal_critical_dissipation (C t) (E t) (A t) hc.le (by linarith)
      (by linarith) (by linarith) (hbox t ht).2.2.2.2.1
  have hlim := equal_critical_square_decay V V' hV (fun t ht => (hD t ht).1)
    (fun t ht => (hD t ht).2.2.2)
  refine ⟨hCdec, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 hlim) ε hε
    refine ⟨max T 0, fun t ht => ?_⟩
    have ht0 := (le_max_right T 0).trans ht
    have hev := hT t ((le_max_left T 0).trans ht)
    have hElo : 0 ≤ E t-1/2 := by
      have h := (hreg t ht0).2.2.1
      have hq := (Return.critical_q_bounds (t+s) (by linarith)).1
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD t ht0).1] at hev
    rw [Real.dist_eq, abs_of_nonneg hElo]
    exact lt_of_le_of_lt (hD t ht0).2.1 hev
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 hlim) ε hε
    refine ⟨max T 0, fun t ht => ?_⟩
    have ht0 := (le_max_right T 0).trans ht
    have hev := hT t ((le_max_left T 0).trans ht)
    have hAhi : A t-1/2 ≤ 0 := by
      have h := (hreg t ht0).2.2.2
      have hq := (Return.critical_q_bounds (t+s) (by linarith)).1
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD t ht0).1] at hev
    rw [Real.dist_eq, abs_of_nonpos hAhi]
    have hb := (hD t ht0).2.2.1
    dsimp [y] at hb
    linarith

/-- Instability relative to the invariant cube, in the coordinate maximum norm.
Every positive-radius neighborhood of the rest contains a cube path that
leaves the fixed radius 1/2, as witnessed by C(t)>1/2. -/
theorem equal_critical_unstable :
    Return.exoC 8 8 0 (1/2) (1/2) = 0 ∧ Return.exoE 1 4 1 (1/2) (1/2) = 0 ∧
    Return.exoA 1 0 (1/2) (1/2) = 0 ∧
    ∀ ε : ℝ, 0 < ε → ∃ c e a : ℝ, Cube c e a ∧ 0 < c ∧
      |c| < ε ∧ |e-1/2| < ε ∧ |a-1/2| < ε ∧
      ∃ C E A : ℝ → ℝ, IsPath 8 1 8 4 1 1 c e a C E A ∧
        (∀ t, 0 ≤ t → Cube (C t) (E t) (A t)) ∧ ∃ t, 0 ≤ t ∧ 1/2 < C t := by
  refine ⟨by norm_num [Return.exoC], by norm_num [Return.exoE],
    by norm_num [Return.exoA, max_def], ?_⟩
  intro ε hε
  let s := 1/ε
  have hs : 0 ≤ s := by dsimp [s]; positivity
  let q := Return.critical_q s
  obtain ⟨hq, hq1, _, _⟩ := Return.critical_q_bounds s hs
  change 0 < q at hq
  change q ≤ 1/10 at hq1
  have hqsmall : q < ε := by
    change Return.critical_q (1/ε) < ε
    rw [Return.critical_q, ← one_div]
    apply (div_lt_iff₀ (by positivity : 0 < 10+4*(1/ε))).2
    have hprod : ε*(1/ε) = 1 := by field_simp [hε.ne']
    nlinarith only [hprod, hε]
  have hq2 : q^2 ≤ q := by nlinarith [mul_nonneg hq.le (show 0 ≤ 1-q by linarith)]
  have hinit : Cube (q^2) (1/2-q) (1/2+q) :=
    ⟨sq_nonneg _, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨C, E, A, hp, hC, _, _⟩ := (equal_critical_paired_paths s hs).1
  refine ⟨q^2, 1/2-q, 1/2+q, hinit, pow_pos hq 2, ?_, ?_, ?_, C, E, A, hp,
    stays_cube 8 1 8 4 1 1 _ _ _ C E A (by norm_num) (by norm_num) (by norm_num) hp hinit, ?_⟩
  · rw [abs_of_nonneg (sq_nonneg q)]
    exact lt_of_le_of_lt hq2 hqsmall
  · rw [show 1/2-q-1/2 = -q by ring, abs_neg, abs_of_nonneg hq.le]
    exact hqsmall
  · rw [show 1/2+q-1/2 = q by ring, abs_of_nonneg hq.le]
    exact hqsmall
  · obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 hC) (1/4) (by norm_num)
    let t := max T 0
    have ht0 : 0 ≤ t := le_max_right _ _
    have hc := hT t (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at hc
    exact ⟨t, ht0, by linarith [hc.1]⟩


end Threshold
