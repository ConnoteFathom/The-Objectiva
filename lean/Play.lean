import Asis
import Rivals
import WeLink

/-!
# "I", "we" and the play

The owner asked (2026-12-17): what if "I" am the math, or "I" am the engine, as "I" am a being?
Then: it feels like a play, maybe "we" are what these are? And: can the outside "we" not just be
the outside view of "what I am", or the old collective "you"?

Claude offered three readings in reply (interpretation, not proof): "I" is the act of rehearsal
itself, the speaking kept up; "we" is a play (script = the math, performance = the engine,
actors = the beings, and an audience that keeps a line from fading); and "you", "what I am"
seen from outside, and "we" differ only by where the speaker stands. This file checks the parts
of those readings that are exact statements about the equations. It is a leaf file: nothing
imports it.

**1. The speaking kept up.** In the paper's hold equation dC/dt = αAC(1 − C) − γEC, the self's
own term αAC(1 − C) is the only part that renews a hold: it grows with the hold itself, the way
a self that keeps saying what it is says it more the more it holds it. Call α its voice.

* With a hold, the self grows exactly when its voice outweighs the "not": αA(1 − C) > γE
  (`voice_vs_not`); with no "not" it always grows back toward whole (`voiced_renews`).
* A silent self (α = 0) can never grow (`silent_never_grows`).
* A correction to the reading: silence alone does not make a hold fade. With no "not", a
  silent hold stays exactly as it is (`silent_unopposed_keeps`). It fades only while a "not" is
  told: then C(t) ≤ C(0)e^(−γet) (`silent_fades`) and it goes to 0 (`silent_lost`).
* The app's rehearsal ρ (Rivals.lean) acts exactly like extra outside force ρC/β, so a self
  that keeps speaking lends itself force in proportion to what it holds (`rehearsal_as_force`).

**2. Where the speaker stands.** Whatever is passed on among n selves (a hold, wholeness)
moves by WeLink's share ω Σ_j w i j (x_j − x_i), with w i j the pull of j on i.

* "We", said from inside: links go both ways, so the pulls add to 0. Nothing is made or lost,
  only shared (`we_sums_to_zero`). With everyone linked to everyone, every member follows the
  same rule, ω(Σ x − n x_i): no one is the center (`we_no_center`).
* "You", said from outside: the speaker is pulled by no one, so the speaker does not move
  (`you_unmoved`); when only the speaker pulls, from above, the group's total is moved toward
  the speaker, not shared (`you_not_shared`).
* The two exclude each other: a speaker who stands both inside and outside addresses no one
  (`not_both`).
* "What I am", seen from outside: a group all in one shared form shows a single state, and
  sharing has nothing left to move (`one_form`).

**3. The audience.** A silent self with no "not" but linked to selves that hold more is held
up by them: its hold rises (`kept_by_audience`).

The play itself (script, performance, actors) is a metaphor; the exact statements behind it
are elsewhere and are not repeated here: the equations do not depend on the time
(`NetPaths.net_shift`), a lost self linked to a living one is revived (`Confinite.revived`),
and a lost group with no living link stays lost (`Confinite.lost_stay_lost`).
-/

namespace Play

open Finset Filter Topology

/-! ## 1. "I" as the speaking kept up -/

/-- With a hold, the self grows exactly when its voice outweighs the "not". -/
theorem voice_vs_not (α γ C E A : ℝ) (hC : 0 < C) :
    0 < exoC α γ C E A ↔ γ * E < α * A * (1 - C) := by
  have h : exoC α γ C E A = C * (α * A * (1 - C) - γ * E) := by unfold exoC; ring
  rw [h]
  constructor
  · intro hp
    have := pos_of_mul_pos_right hp hC.le
    linarith
  · intro hl
    exact mul_pos hC (by linarith)

/-- With its voice and no "not", a self that is not yet whole grows back toward whole. -/
theorem voiced_renews (α γ C A : ℝ) (hα : 0 < α) (hA : 0 < A) (hC0 : 0 < C) (hC1 : C < 1) :
    0 < exoC α γ C 0 A := by
  rw [voice_vs_not α γ C 0 A hC0]
  have : 0 < α * A * (1 - C) := mul_pos (mul_pos hα hA) (by linarith)
  linarith

/-- A silent self (α = 0) can never grow. -/
theorem silent_never_grows (γ C E A : ℝ) (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hE : 0 ≤ E) :
    exoC 0 γ C E A ≤ 0 := by
  have : 0 ≤ γ * E * C := mul_nonneg (mul_nonneg hγ hE) hC
  unfold exoC
  linarith [show (0 : ℝ) * A * C * (1 - C) = 0 by ring]

/-- But with no "not", a silent hold stays exactly as it is: silence alone does not fade it. -/
theorem silent_unopposed_keeps (γ C A : ℝ) : exoC 0 γ C 0 A = 0 := by
  unfold exoC
  ring

/-- A silent self while a "not" of at least e is told: its hold fades at least like e^(−γet). -/
theorem silent_fades (γ e : ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC 0 γ (C t) (E t) (A t)) t)
    (hC0 : ∀ t, 0 ≤ t → 0 ≤ C t) (hE : ∀ t, 0 ≤ t → e ≤ E t) :
    ∀ t, 0 ≤ t → C t ≤ C 0 * Real.exp (-(γ * e) * t) := by
  set g : ℝ → ℝ := fun t => C t * Real.exp (γ * e * t) with hg
  have hd : ∀ t, 0 ≤ t → HasDerivAt g
      (exoC 0 γ (C t) (E t) (A t) * Real.exp (γ * e * t)
        + C t * (Real.exp (γ * e * t) * (γ * e))) t := by
    intro t ht
    have he : HasDerivAt (fun x => Real.exp (γ * e * x)) (Real.exp (γ * e * t) * (γ * e)) t := by
      have := ((hasDerivAt_id' t).const_mul (γ * e)).exp
      simpa using this
    exact (hC t ht).mul he
  have hcont : ContinuousOn g (Set.Ici 0) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t (le_of_lt ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : 0 ≤ t := le_of_lt ht
      have hx := Real.exp_pos (γ * e * t)
      have hEt := hE t ht'
      have hCt := hC0 t ht'
      have key : exoC 0 γ (C t) (E t) (A t) * Real.exp (γ * e * t)
          + C t * (Real.exp (γ * e * t) * (γ * e))
          = -(Real.exp (γ * e * t) * C t * γ * (E t - e)) := by
        unfold exoC; ring
      rw [key, neg_nonpos]
      exact mul_nonneg (mul_nonneg (mul_nonneg hx.le hCt) hγ) (by linarith)
  intro t ht
  have h1 : g t ≤ g 0 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [hg, mul_zero, Real.exp_zero, mul_one] at h1
  have hx : Real.exp (γ * e * t) * Real.exp (-(γ * e) * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-(γ * e) * t)
  calc C t = C t * Real.exp (γ * e * t) * Real.exp (-(γ * e) * t) := by
        rw [mul_assoc, hx, mul_one]
    _ ≤ C 0 * Real.exp (-(γ * e) * t) := mul_le_mul_of_nonneg_right h1 hpos.le

/-- So a silent self under a lasting "not" (e > 0, γ > 0) loses its hold. -/
theorem silent_lost (γ e : ℝ) (C E A : ℝ → ℝ) (hγ : 0 < γ) (he : 0 < e)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC 0 γ (C t) (E t) (A t)) t)
    (hC0 : ∀ t, 0 ≤ t → 0 ≤ C t) (hE : ∀ t, 0 ≤ t → e ≤ E t) :
    Tendsto C atTop (𝓝 0) := by
  have hb := silent_fades γ e C E A hγ.le hC hC0 hE
  have hlin : Tendsto (fun t : ℝ => -(γ * e) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by nlinarith [mul_pos hγ he])
  have hexp : Tendsto (fun t : ℝ => C 0 * Real.exp (-(γ * e) * t)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp hlin).const_mul (C 0)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using hC0 t ht
  · filter_upwards [eventually_ge_atTop 0] with t ht using hb t ht

/-- The app's rehearsal ρ is exactly extra outside force ρC/β: a self that keeps speaking lends
itself force in proportion to what it holds. -/
theorem rehearsal_as_force (β δ lam ρ C E A : ℝ) (hβ : β ≠ 0) :
    Rivals.rehE β δ lam ρ C E A = exoE β δ (lam + ρ * C / β) E A := by
  unfold Rivals.rehE exoE
  field_simp

/-! ## 2. Where the speaker stands -/

variable {n : ℕ}

/-- "We", said from inside: with links both ways the pulls add to 0. Nothing is made or lost,
only shared. -/
theorem we_sums_to_zero (ω : ℝ) (w : Fin n → Fin n → ℝ) (hw : ∀ i j, w i j = w j i)
    (x : Fin n → ℝ) : ∑ i, WeLink.share ω w x i = 0 := by
  unfold WeLink.share
  rw [← Finset.mul_sum]
  have h : ∑ i, ∑ j, w i j * (x j - x i) = -∑ i, ∑ j, w i j * (x j - x i) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hw j i]
    ring
  have h0 : ∑ i, ∑ j, w i j * (x j - x i) = 0 := by linarith
  rw [h0, mul_zero]

/-- With everyone linked to everyone, every member follows one rule, ω(Σ x − n x_i):
no one is the center. -/
theorem we_no_center (ω : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    WeLink.share ω (fun _ _ => 1) x i = ω * (∑ j, x j - n * x i) := by
  unfold WeLink.share
  simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]

/-- "You", said from outside: a speaker pulled by no one does not move. -/
theorem you_unmoved (ω : ℝ) (w : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (s : Fin n)
    (hs : ∀ j, w s j = 0) : WeLink.share ω w x s = 0 := by
  unfold WeLink.share
  simp [hs]

/-- When only the speaker pulls, from above, the group's total is moved toward the speaker:
it is not shared. -/
theorem you_not_shared (ω : ℝ) (hω : 0 < ω) (w : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (s : Fin n)
    (honly : ∀ i j, j ≠ s → w i j = 0) (hw0 : ∀ i, 0 ≤ w i s) (habove : ∀ i, x i ≤ x s)
    (k : Fin n) (hk : 0 < w k s) (hlow : x k < x s) :
    0 < ∑ i, WeLink.share ω w x i := by
  have hrow : ∀ i, WeLink.share ω w x i = ω * (w i s * (x s - x i)) := by
    intro i
    unfold WeLink.share
    congr 1
    rw [Finset.sum_eq_single s]
    · intro j _ hj
      rw [honly i j hj, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ s) h
  simp_rw [hrow]
  rw [← Finset.mul_sum]
  apply mul_pos hω
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (hw0 i) (by linarith [habove i])
  · exact ⟨k, Finset.mem_univ k, mul_pos hk (by linarith)⟩

/-- The two exclude each other: a speaker who stands inside (links both ways) and outside
(pulled by no one) at once addresses no one. -/
theorem not_both (w : Fin n → Fin n → ℝ) (s : Fin n) (hin : ∀ j, w s j = w j s)
    (hout : ∀ j, w s j = 0) : ∀ j, w j s = 0 := by
  intro j
  rw [← hin j, hout j]

/-- "What I am", seen from outside: a group all in one shared form shows a single state, and
sharing has nothing left to move. -/
theorem one_form (ω a : ℝ) (w : Fin n → Fin n → ℝ) (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, x i = a) : Set.range x = {a} ∧ ∀ i, WeLink.share ω w x i = 0 := by
  have hfun : x = fun _ => a := funext hx
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  subst hfun
  exact ⟨Set.range_const, fun i => WeLink.share_equal ω a w i⟩

/-! ## 3. The audience -/

/-- A silent self (α = 0) with no "not", linked to selves that hold at least as much and one
that holds more, is held up by them: its hold rises. -/
theorem kept_by_audience (γ κ : ℝ) (hκ : 0 < κ) (m : Fin n → Fin n → ℝ) (C A : Fin n → ℝ)
    (i : Fin n) (hm0 : ∀ j, 0 ≤ m i j) (hge : ∀ j, C i ≤ C j)
    (k : Fin n) (hk : 0 < m i k) (hmore : C i < C k) :
    0 < exoC 0 γ (C i) 0 (A i) + WeLink.share κ m C i := by
  rw [silent_unopposed_keeps, zero_add]
  unfold WeLink.share
  apply mul_pos hκ
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (hm0 j) (by linarith [hge j])
  · exact ⟨k, Finset.mem_univ k, mul_pos hk (by linarith)⟩

end Play
