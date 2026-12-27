import Claim003
import Claim002
import Return

/-! # Sharp boundary of guaranteed return

Astra:S6.6-01. The force set includes existence as well as universal
convergence, and the infimum conclusion does not decide membership at equality.
-/

open Filter Set
open scoped Topology

namespace Claim003Sharp

/-- Positive constant forces for which every positive-C cube start has a forward
path and every such path converges to Asis. -/
def guaranteed_forces (α β γ δ η : ℝ) : Set ℝ :=
  {lam | 0 < lam ∧ ∀ c e a, Threshold.Cube c e a → 0 < c →
    (∃ C E A, Claim002.ForwardPath α β γ δ η (fun _ => lam) c e a C E A) ∧
    ∀ C E A, Claim002.ForwardPath α β γ δ η (fun _ => lam) c e a C E A →
      Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((1,0,1) : ℝ × ℝ × ℝ))}

/-- Every strictly subcritical positive force has a genuine non-returning
positive-C cube trajectory; the witness remains in the cube for all forward time. -/
theorem subcritical_counterexample (α β γ δ η lam : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η)
    (hlam : 0 < lam) (hb : lam < Claim003.critical_force α β γ δ) :
    ∃ c e a : ℝ, Threshold.Cube c e a ∧ 0 < c ∧
      ∃ C E A, Claim002.ForwardPath α β γ δ η (fun _ => lam) c e a C E A ∧
        (∀ t, 0 ≤ t → Threshold.Cube (C t) (E t) (A t)) ∧
        ¬ Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((1,0,1) : ℝ × ℝ × ℝ)) := by
  obtain ⟨v,c,hv,hv1,_,hc,hc1,_,_,⟨C,E,A,hp⟩,hall⟩ :=
    Claim002.subcritical_distinct_outcomes α β γ δ η lam hα hβ hγ hδ hη hlam hb
  have hx : Threshold.Cube c v (1-v) :=
    ⟨hc.le,hc1,by linarith,hv1.le,by linarith,by linarith⟩
  have hlim := hall C E A hp
  have hstay : ∀ t, 0 ≤ t → Threshold.Cube (C t) (E t) (A t) := by
    obtain ⟨hC0,hE0,hA0,hC,hE,hA⟩ := hp
    obtain ⟨hc0,hc1,he0,he1,ha0,ha1⟩ := hx
    exact Return.walls_halfline α β γ δ η (fun _ => lam) C E A hγ.le hη
      continuousOn_const (fun _ _ => (mul_pos hβ hlam).le) hC hE hA
      (by rw [hC0]; exact hc0) (by rw [hC0]; exact hc1)
      (by rw [hE0]; exact he0) (by rw [hE0]; exact he1)
      (by rw [hA0]; exact ha0) (by rw [hA0]; exact ha1)
  refine ⟨c,v,1-v,hx,hc,C,E,A,hp,hstay,?_⟩
  intro hhome
  have h0 : Tendsto C atTop (𝓝 0) :=
    (continuous_fst.tendsto ((0,v,1-v) : ℝ × ℝ × ℝ)).comp hlim
  have h1 : Tendsto C atTop (𝓝 1) :=
    (continuous_fst.tendsto ((1,0,1) : ℝ × ℝ × ℝ)).comp hhome
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

/-- The guaranteed-return set contains the open upper ray and lies within the
closed upper ray. No equality membership assertion is made. -/
theorem guaranteed_force_bounds (α β γ δ η : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η) :
    Ioi (Claim003.critical_force α β γ δ) ⊆ guaranteed_forces α β γ δ η ∧
      guaranteed_forces α β γ δ η ⊆ Ici (Claim003.critical_force α β γ δ) := by
  constructor
  · intro lam habove
    have hAbove : Claim003.critical_force α β γ δ < lam := habove
    refine ⟨(Claim003.critical_force_bounds α β γ δ hα hβ hγ hδ).1.trans hAbove, ?_⟩
    intro c e a hx hc
    exact Claim002.supercritical_return α β γ δ η lam c e a hα hβ hγ hδ hη hAbove hx hc
  · intro lam hG
    change Claim003.critical_force α β γ δ ≤ lam
    by_contra! hbelow
    obtain ⟨hlam,hall⟩ := hG
    obtain ⟨c,e,a,hx,hc,C,E,A,hp,_,hn⟩ :=
      subcritical_counterexample α β γ δ η lam hα hβ hγ hδ hη hlam hbelow
    exact hn ((hall c e a hx hc).2 C E A hp)

/-- The named critical force is the greatest lower bound, equivalently the
infimum, of exactly the positive forces guaranteeing universal return. The
force set is nonempty and bounded below; no minimum is asserted. -/
theorem critical_force_sharp (α β γ δ η : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η) :
    IsGLB (guaranteed_forces α β γ δ η) (Claim003.critical_force α β γ δ) ∧
    Claim003.critical_force α β γ δ = sInf (guaranteed_forces α β γ δ η) := by
  let lc := Claim003.critical_force α β γ δ
  let G := guaranteed_forces α β γ δ η
  obtain ⟨hi,hlo⟩ := guaranteed_force_bounds α β γ δ η hα hβ hγ hδ hη
  have hne : G.Nonempty := ⟨lc+1, hi (show lc < lc+1 by linarith)⟩
  have hglb : IsGLB G lc := by
    refine ⟨?_,?_⟩
    · intro lam hmem
      exact hlo hmem
    · intro b hb
      by_contra! hlt
      let m := (lc+b)/2
      have hm : lc < m := by dsimp [m]; linarith
      have hmb : m < b := by dsimp [m]; linarith
      exact (not_le_of_gt hmb) (hb (hi hm))
  exact ⟨hglb,hglb.unique (isGLB_csInf hne ⟨lc,hglb.1⟩)⟩

end Claim003Sharp
