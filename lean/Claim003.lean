import Bridge
import Claim002

/-! # CLAIM-003: the strict critical-force threshold

The threshold is named in this leaf module, leaving accepted claim declarations
unchanged. Equality is examined separately; it is not part of the strict claim.
-/

open Filter Set Real
open scoped Topology
namespace Claim003

-- Name the numeral instance witness so the exact environment inventory has
-- no anonymous theorem exception.
private theorem four_at_least_two : (3+1 : ℕ).AtLeastTwo := inferInstance

/-- Critical constant force in the two coupling regimes. -/
noncomputable def critical_force (α β γ δ : ℝ) : ℝ :=
  letI : (3+1 : ℕ).AtLeastTwo := four_at_least_two
  if γ < α then (δ / β) * α * γ / (α + γ)^2 else δ / (4 * β)

/-- The critical force is positive and at most the face-root collision force. -/
theorem critical_force_bounds (α β γ δ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    0 < critical_force α β γ δ ∧ critical_force α β γ δ ≤ δ/(4*β) := by
  change 0 < (if γ < α then (δ/β)*α*γ/(α+γ)^2 else δ/(4*β)) ∧
    (if γ < α then (δ/β)*α*γ/(α+γ)^2 else δ/(4*β)) ≤ δ/(4*β)
  split_ifs with h
  · exact ⟨by positivity, Bridge.lambda_c_le_quarter α β γ δ hα hβ hγ hδ⟩
  · exact ⟨by positivity, le_rfl⟩

private theorem scaled_high (α β γ δ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hαγ : γ < α) :
    β * critical_force α β γ δ * (α+γ)^2 = δ*α*γ := by
  change β * (if γ < α then (δ/β)*α*γ/(α+γ)^2 else δ/(4*β)) * (α+γ)^2 = _
  rw [ite_eq_left hαγ]
  have hc := div_mul_cancel₀ ((δ/β)*α*γ) (show (α+γ)^2 ≠ 0 by positivity)
  have hcancel := div_mul_cancel₀ δ hβ.ne'
  calc
    β*((δ/β)*α*γ/(α+γ)^2)*(α+γ)^2 = β*(((δ/β)*α*γ/(α+γ)^2)*(α+γ)^2) := by ring
    _ = β*((δ/β)*α*γ) := by rw [hc]
    _ = δ*α*γ := by nlinarith only [congrArg (fun z : ℝ => z*α*γ) hcancel]

private theorem scaled_low (α β γ δ : ℝ)
    (hβ : 0 < β) (h : α ≤ γ) :
    β * critical_force α β γ δ = δ/4 := by
  change β*(if γ < α then (δ/β)*α*γ/(α+γ)^2 else δ/(4*β)) = _
  rw [ite_eq_right (not_lt_of_ge h)]
  have hc := div_mul_cancel₀ δ (show 4*β ≠ 0 by positivity)
  linarith only [hc]

private theorem largest_root (δ L v : ℝ) (hδ : 0 < δ)
    (hv : 1/2 ≤ v) (hr : δ*v*(1-v)=L) :
    ∀ u : ℝ, δ*u*(1-u)=L → u ≤ v := by
  intro u hu
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0 < u+v-1 by linarith)
  have hz : δ*((u-v)*(u+v-1))=0 := by nlinarith only [hr, hu]
  exact (ne_of_gt (mul_pos hδ hp)) hz

/-- At equality the largest root is the transverse-zero root or the collision root. -/
theorem critical_root (α β γ δ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ v : ℝ, 1/2 ≤ v ∧ v < 1 ∧ δ*v*(1-v)=β*critical_force α β γ δ ∧
      (∀ u : ℝ, δ*u*(1-u)=β*critical_force α β γ δ → u ≤ v) ∧
      (γ < α → v=α/(α+γ) ∧ α*(1-v)=γ*v) ∧
      (α ≤ γ → v=1/2) := by
  by_cases h : γ < α
  · let v := α/(α+γ)
    have hs : 0 < α+γ := by positivity
    have hv : 1/2 ≤ v := (le_div_iff₀ hs).2 (by linarith)
    have hv1 : v < 1 := (div_lt_iff₀ hs).2 (by linarith)
    have hq : v*(α+γ)=α := div_mul_cancel₀ α hs.ne'
    have hq' : (1-v)*(α+γ)=γ := by nlinarith only [hq]
    have hh : δ*v*(1-v)*(α+γ)^2 = δ*α*γ := by
      calc
        _ = δ*(v*(α+γ))*((1-v)*(α+γ)) := by ring
        _ = _ := by rw [hq,hq']
    have hr : δ*v*(1-v)=β*critical_force α β γ δ :=
      mul_right_cancel₀ (sq_pos_of_pos hs).ne' (hh.trans (scaled_high α β γ δ hα hβ hγ h).symm)
    exact ⟨v,hv,hv1,hr,largest_root δ _ v hδ hv hr,
      fun _ => ⟨rfl, by nlinarith only [hq]⟩,
      fun hn => (not_lt_of_ge hn h).elim⟩
  · have hle : α ≤ γ := le_of_not_gt h
    have hr : δ*(1/2)*(1-1/2)=β*critical_force α β γ δ := by
      rw [scaled_low α β γ δ hβ hle]
      ring
    exact ⟨1/2,le_rfl,by norm_num,hr,largest_root δ _ (1/2) hδ le_rfl hr,
      fun hh => (h hh).elim,fun _ => rfl⟩

/-- A distinct upper face root has negative transverse coefficient exactly
at positive forces strictly below the named threshold. -/
theorem upper_root_iff_subcritical (α β γ δ lam : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hlam : 0 < lam) :
    lam < critical_force α β γ δ ↔
      ∃ v : ℝ, 1/2 < v ∧ v < 1 ∧ δ*v*(1-v)=β*lam ∧
        α*(1-v)<γ*v ∧ ∀ u : ℝ, δ*u*(1-u)=β*lam → u≤v := by
  constructor
  · exact Claim002.upper_root α β γ δ lam hα hβ hγ hδ hlam
  · rintro ⟨v,hv,hv1,hr,hμ,_⟩
    obtain ⟨q,hq,hq1,hqr,_,hhigh,hlow⟩ := critical_root α β γ δ hα hβ hγ hδ
    have hqv : q < v := by
      by_cases h : γ < α
      · rw [(hhigh h).1]
        exact (div_lt_iff₀ (show 0 < α+γ by positivity)).2 (by nlinarith only [hμ])
      · rw [hlow (le_of_not_gt h)]
        exact hv
    have hp := mul_pos (sub_pos.mpr hqv) (show 0 < v+q-1 by linarith)
    have hm := mul_pos hδ hp
    have hLt : β*lam < β*critical_force α β γ δ := by nlinarith only [hm,hr,hqr]
    by_contra! hn
    exact (not_le_of_gt hLt) (mul_le_mul_of_nonneg_left hn hβ.le)

/-- Combined strict claim: the exact threshold, return above it, and local exponential stability below it. -/
theorem claim003_critical_force (α β γ δ η : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η) :
    (0 < critical_force α β γ δ ∧ critical_force α β γ δ ≤ δ/(4*β)) ∧
    (∀ lam : ℝ, 0 < lam → (lam < critical_force α β γ δ ↔
      ∃ v : ℝ, 1/2 < v ∧ v < 1 ∧ δ*v*(1-v)=β*lam ∧
        α*(1-v)<γ*v ∧ ∀ u : ℝ, δ*u*(1-u)=β*lam → u≤v)) ∧
    (∀ lam : ℝ, 0<lam →
      Return.exoC α γ 1 0 1 = 0 ∧ Return.exoE β δ lam 0 1 = 0 ∧ Return.exoA η 1 0 1 = 0 ∧
    ∃ r M s : ℝ, 0 < r ∧ 0 < M ∧ 0 < s ∧
      ∀ c e a, Threshold.Cube c e a → |c - 1| + |e| + |a - 1| < r →
        (∃ C E A, Claim002.ForwardPath α β γ δ η (fun _ => lam) c e a C E A) ∧
        ∀ C E A, Claim002.ForwardPath α β γ δ η (fun _ => lam) c e a C E A →
          ∀ t, 0 ≤ t →
            |C t - 1| + |E t| + |A t - 1| ≤
              M * (|c - 1| + |e| + |a - 1|) * exp (-s * t)) ∧
    (∀ lam c e a : ℝ, critical_force α β γ δ < lam → Threshold.Cube c e a → 0<c →
      (∃ C E A, Claim002.ForwardPath α β γ δ η (fun _ => lam) c e a C E A) ∧
    ∀ C E A, Claim002.ForwardPath α β γ δ η (fun _ => lam) c e a C E A →
      Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((1,0,1) : ℝ × ℝ × ℝ))) ∧
    (∀ lam : ℝ, 0<lam → lam < critical_force α β γ δ →
      ∃ v : ℝ, 1/2 < v ∧ v < 1 ∧ δ*v*(1-v)=β*lam ∧
      (∀ u : ℝ, δ*u*(1-u)=β*lam → u≤v) ∧
      Return.exoC α γ 0 v (1-v)=0 ∧ Return.exoE β δ lam v (1-v)=0 ∧
      Return.exoA η 0 v (1-v)=0 ∧
      ∃ r M s : ℝ, 0 < r ∧ 0 < M ∧ 0 < s ∧
        ∀ c e a, Threshold.Cube c e a → |c|+|e-v|+|a-(1-v)| < r →
          (∃ C E A, Claim002.ForwardPath α β γ δ η (fun _ => lam) c e a C E A) ∧
          ∀ C E A, Claim002.ForwardPath α β γ δ η (fun _ => lam) c e a C E A →
            ∀ t, 0 ≤ t →
              |C t|+|E t-v|+|A t-(1-v)| ≤
                M*(|c|+|e-v|+|a-(1-v)|)*exp (-s*t)) := by
  exact ⟨critical_force_bounds α β γ δ hα hβ hγ hδ,
    fun lam hp => upper_root_iff_subcritical α β γ δ lam hα hβ hγ hδ hp,
    fun lam hp => Claim002.asis_local_exp α β γ δ η lam hα hβ hγ hδ hη hp,
    fun lam c e a hb hx hc => Claim002.supercritical_return α β γ δ η lam c e a hα hβ hγ hδ hη hb hx hc,
    fun lam hp hb => Claim002.vanature_local_exp α β γ δ η lam hα hβ hγ hδ hη hp hb⟩

/-- Separate equality result: when restoration dominates erosion, every positive-C
full-derivative forward path returns even at the named critical force. -/
theorem critical_return_high (α β γ δ η c e a : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η)
    (hαγ : γ < α) (hx : Threshold.Cube c e a) (hc : 0 < c) :
    (∃ C E A, Threshold.IsPath α β γ δ η (critical_force α β γ δ) c e a C E A) ∧
    ∀ C E A, Threshold.IsPath α β γ δ η (critical_force α β γ δ) c e a C E A →
      Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((1,0,1) : ℝ × ℝ × ℝ)) := by
  let lam := critical_force α β γ δ
  have hL : 0 < β*lam := mul_pos hβ (critical_force_bounds α β γ δ hα hβ hγ hδ).1
  refine ⟨Threshold.path_of α β γ δ η lam c e a hα.le hγ.le hδ.le hη.le hL.le hx, ?_⟩
  intro C E A hp
  obtain ⟨hc0,hc1,he0,he1,ha0,ha1⟩ := hx
  obtain ⟨hC0,hE0,hA0,hC,hE,hA⟩ := hp
  obtain ⟨s,K,T,hs,hK,hT,hW⟩ :=
    Lasting.home_at_lc α β γ δ η lam C E A hα hγ hαγ hδ hη hL
      (scaled_high α β γ δ hα hβ hγ hαγ) hC hE hA
      (by rw [hE0]; exact he0) (by rw [hE0]; exact he1)
      (by rw [hC0]; exact hc) (by rw [hC0]; exact hc1)
      (by rw [hA0]; exact ha0) (by rw [hA0]; exact ha1)
  obtain ⟨hCt,hEt,hAt⟩ := Threshold.home_of_W α β γ δ η lam c e a s K T C E A
    hγ.le hδ.le hη hL ⟨hC0,hE0,hA0,hC,hE,hA⟩ ⟨hc0,hc1,he0,he1,ha0,ha1⟩ hs hK hT hW
  exact hCt.prodMk_nhds (hEt.prodMk_nhds hAt)

/-- Separate equality example: the verified CLAIM-006 non-return start is
at the named critical force in the lower-restoration regime. -/
theorem critical_lower_example :
    critical_force 1 1 3 4 = 1 ∧
    (∃ C E A, Threshold.IsPath 1 1 3 4 1 (critical_force 1 1 3 4) (1/100) (3/5) (2/5) C E A) ∧
    ∀ C E A, Threshold.IsPath 1 1 3 4 1 (critical_force 1 1 3 4) (1/100) (3/5) (2/5) C E A →
      (∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ Real.exp (-t)/(100+40*t)) ∧
      Tendsto C atTop (𝓝 0) ∧
      ¬ Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((1,0,1) : ℝ × ℝ × ℝ)) := by
  have hl : critical_force 1 1 3 4 = 1 := by
    change (if (3:ℝ)<1 then (4/1)*1*3/(1+3)^2 else 4/(4*1)) = 1
    norm_num
  rw [hl]
  exact ⟨rfl, Threshold.critical_boundary_claim006.2.2⟩

/-- Separate equal-coupling equality example: the previously verified reflected
families converge to different limits under identical critical parameters. -/
theorem critical_equal_pair :
    critical_force 8 1 8 4 = 1 ∧
    ∀ s : ℝ, 0 ≤ s →
      (∃ C E A, Threshold.IsPath 8 1 8 4 1 (critical_force 8 1 8 4)
        (Return.critical_q s ^ 2) (1/2-Return.critical_q s) (1/2+Return.critical_q s) C E A ∧
        Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((1,0,1) : ℝ × ℝ × ℝ))) ∧
      (∃ C E A, Threshold.IsPath 8 1 8 4 1 (critical_force 8 1 8 4)
        (Return.critical_q s ^ 2) (1/2+Return.critical_q s) (1/2-Return.critical_q s) C E A ∧
        Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((0,1/2,1/2) : ℝ × ℝ × ℝ))) := by
  have hl : critical_force 8 1 8 4 = 1 := by
    change (if (8:ℝ)<8 then (4/1)*8*8/(8+8)^2 else 4/(4*1)) = 1
    norm_num
  rw [hl]
  refine ⟨rfl, ?_⟩
  intro s hs
  obtain ⟨⟨C,E,A,hp,hC,hE,hA⟩,⟨D,F,B,hq,_⟩⟩ := Threshold.equal_critical_paired_paths s hs
  obtain ⟨hD,hF,hB⟩ := Threshold.equal_critical_vanature s hs D F B hq
  exact ⟨⟨C,E,A,hp,hC.prodMk_nhds (hE.prodMk_nhds hA)⟩,
    ⟨D,F,B,hq,hD.prodMk_nhds (hF.prodMk_nhds hB)⟩⟩

end Claim003
