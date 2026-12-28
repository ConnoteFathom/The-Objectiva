import Claim003Sharp
import Claim003
import Claim002
import Threshold
import Return

/-! # Endpoint membership in the guaranteed-return set

Astra:S6.6a-01. The already fixed half-line class is used throughout.
The two open-ray examples are specific parameter points, not a general
classification for α≤γ. Accepted source declarations remain unchanged.
-/

namespace Claim003Endpoint
open Real Set Filter Topology

-- This private gluing proof is the accepted Claim002 argument, specialized
-- to the constant force where needed, without editing that accepted module.
/-- A left-linear representative of a half-line derivative. The extension
does not solve the governing field at negative times. -/
private theorem extend_deriv (f d : ℝ → ℝ)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (d t) (Ici 0) t) :
    ∃ g : ℝ → ℝ, (∀ t, 0 ≤ t → g t = f t) ∧
      ∀ t, 0 ≤ t → HasDerivAt g (d t) t := by
  let g (u : ℝ) := if u < 0 then f 0 + d 0 * u else f u
  have heq (t : ℝ) (ht : 0 ≤ t) : g t = f t := by
    simp only [g, ite_eq_right (not_lt.mpr ht)]
  refine ⟨g, heq, ?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht with h | hp
  · subst t
    have hlin : HasDerivAt (fun u : ℝ => f 0 + d 0 * u) (d 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (d 0)).const_add (f 0)
    have hl : HasDerivWithinAt g (d 0) (Iic 0) 0 := by
      apply hlin.hasDerivWithinAt.congr
      · intro x hx
        by_cases h : x < 0
        · simp only [g, ite_eq_left h]
        · have hx0 : x = 0 := le_antisymm hx (le_of_not_gt h)
          subst x
          simp [g]
      · simp [g]
    have hr : HasDerivWithinAt g (d 0) (Ici 0) 0 := by
      apply (hd 0 le_rfl).congr
      · intro x hx
        exact heq x (show 0 ≤ x from hx)
      · exact heq 0 le_rfl
    have hh := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hh
  · have hfull := (hd t ht).hasDerivAt (Ici_mem_nhds hp)
    apply hfull.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hp] with u hu
    exact heq u (le_of_lt (show 0 < u from hu))

/-- Convert any forward solution to an ordinary-derivative representative
agreeing at every forward time. -/
private theorem full_representative (α β γ δ η lam : ℝ) (c e a : ℝ)
    (C E A : ℝ → ℝ) (hp : Claim002.ForwardPath α β γ δ η (fun _ => lam) c e a C E A) :
    ∃ Cf Ef Af : ℝ → ℝ,
      (∀ t, 0 ≤ t → Cf t = C t ∧ Ef t = E t ∧ Af t = A t) ∧
      Threshold.IsPath α β γ δ η lam c e a Cf Ef Af := by
  obtain ⟨hc, he, ha, hC, hE, hA⟩ := hp
  obtain ⟨Cf, hce, hcd⟩ := extend_deriv C (fun t => Return.exoC α γ (C t) (E t) (A t)) hC
  obtain ⟨Ef, hee, hed⟩ := extend_deriv E (fun t => Return.exoE β δ lam (E t) (A t)) hE
  obtain ⟨Af, hae, had⟩ := extend_deriv A (fun t => Return.exoA η (C t) (E t) (A t)) hA
  refine ⟨Cf, Ef, Af, fun t ht => ⟨hce t ht, hee t ht, hae t ht⟩,
    (hce 0 le_rfl).trans hc, (hee 0 le_rfl).trans he, (hae 0 le_rfl).trans ha, ?_, ?_, ?_⟩
  · intro t ht
    rw [hce t ht, hee t ht, hae t ht]
    exact hcd t ht
  · intro t ht
    rw [hee t ht, hae t ht]
    exact hed t ht
  · intro t ht
    rw [hce t ht, hee t ht, hae t ht]
    exact had t ht

/-- Any full-derivative representative is a half-line solution. -/
private theorem isPath_forward (α β γ δ η lam c e a : ℝ) (C E A : ℝ → ℝ)
    (hp : Threshold.IsPath α β γ δ η lam c e a C E A) :
    Claim002.ForwardPath α β γ δ η (fun _ => lam) c e a C E A := by
  obtain ⟨hC0,hE0,hA0,hC,hE,hA⟩ := hp
  exact ⟨hC0,hE0,hA0,fun t ht => (hC t ht).hasDerivWithinAt,
    fun t ht => (hE t ht).hasDerivWithinAt,fun t ht => (hA t ht).hasDerivWithinAt⟩

/-- Restoration-dominant positive parameters give a closed guaranteed-return ray.
In particular the threshold is a member and is the least sufficient force. -/
theorem high_closed (α β γ δ η : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η)
    (hαγ : γ < α) :
    Claim003Sharp.guaranteed_forces α β γ δ η = Ici (Claim003.critical_force α β γ δ) ∧
      IsLeast (Claim003Sharp.guaranteed_forces α β γ δ η)
        (Claim003.critical_force α β γ δ) := by
  let lc := Claim003.critical_force α β γ δ
  let G := Claim003Sharp.guaranteed_forces α β γ δ η
  obtain ⟨hi,hlo⟩ := Claim003Sharp.guaranteed_force_bounds α β γ δ η hα hβ hγ hδ hη
  have hmember : lc ∈ G := by
    refine ⟨(Claim003.critical_force_bounds α β γ δ hα hβ hγ hδ).1,?_⟩
    intro c e a hx hc
    obtain ⟨⟨C,E,A,hp⟩,hall⟩ :=
      Claim003.critical_return_high α β γ δ η c e a hα hβ hγ hδ hη hαγ hx hc
    refine ⟨⟨C,E,A,isPath_forward α β γ δ η lc c e a C E A hp⟩,?_⟩
    intro C E A hp
    obtain ⟨Cf,Ef,Af,heq,hfull⟩ := full_representative α β γ δ η lc c e a C E A hp
    have hlim := hall Cf Ef Af hfull
    have hagree : (fun t => (Cf t,Ef t,Af t)) =ᶠ[atTop] (fun t => (C t,E t,A t)) := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      obtain ⟨hC,hE,hA⟩ := heq t ht
      rw [hC,hE,hA]
    exact hlim.congr' hagree
  have heq : G = Ici lc := by
    apply Set.Subset.antisymm hlo
    intro lam hge
    have hle : lc ≤ lam := hge
    rcases eq_or_lt_of_le hle with h | h
    · rwa [←h]
    · exact hi h
  exact ⟨heq,⟨hmember,hlo⟩⟩

/-- If the endpoint is excluded, the two accepted ray inclusions identify
the positive guaranteed-return set exactly with the open ray. -/
private theorem open_of_endpoint_excluded (α β γ δ η : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η)
    (hn : Claim003.critical_force α β γ δ ∉ Claim003Sharp.guaranteed_forces α β γ δ η) :
    Claim003Sharp.guaranteed_forces α β γ δ η = Ioi (Claim003.critical_force α β γ δ) := by
  obtain ⟨hi,hlo⟩ := Claim003Sharp.guaranteed_force_bounds α β γ δ η hα hβ hγ hδ hη
  apply Set.Subset.antisymm ?_ hi
  intro lam hmem
  have hle : Claim003.critical_force α β γ δ ≤ lam := hlo hmem
  change Claim003.critical_force α β γ δ < lam
  by_contra! h
  have heq : lam = Claim003.critical_force α β γ δ := le_antisymm h hle
  exact hn (heq ▸ hmem)

/-- The lower-restoration CLAIM-006 parameter point has an open force ray.
The critical force 1 is excluded by its explicit non-returning path. -/
theorem low_open :
    Claim003Sharp.guaranteed_forces 1 1 3 4 1 = Ioi (1:ℝ) := by
  obtain ⟨hl,⟨C,E,A,hp⟩,hall⟩ := Claim003.critical_lower_example
  have hn : Claim003.critical_force 1 1 3 4 ∉ Claim003Sharp.guaranteed_forces 1 1 3 4 1 := by
    intro hG
    obtain ⟨_,hg⟩ := hG
    have hx : Threshold.Cube (1/100) (3/5) (2/5) := by
      exact ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
    have hf := isPath_forward 1 1 3 4 1 (Claim003.critical_force 1 1 3 4)
      (1/100) (3/5) (2/5) C E A hp
    exact (hall C E A hp).2.2 ((hg (1/100) (3/5) (2/5) hx (by norm_num)).2 C E A hf)
  simpa only [hl] using
    open_of_endpoint_excluded 1 1 3 4 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hn

/-- The fixed equal-coupling critical pair likewise excludes equality:
choose its Vanature-bound start at s=0. -/
theorem equal_open :
    Claim003Sharp.guaranteed_forces 8 1 8 4 1 = Ioi (1:ℝ) := by
  obtain ⟨hl,hpair⟩ := Claim003.critical_equal_pair
  obtain ⟨_,⟨C,E,A,hp,hlim⟩⟩ := hpair 0 le_rfl
  obtain ⟨hq,hq1,_,_⟩ := Return.critical_q_bounds 0 le_rfl
  let q := Return.critical_q 0
  have hq0 : 0 < q := hq
  have hqle : q ≤ 1/10 := hq1
  have hq2 : q^2 ≤ q := by
    nlinarith [mul_nonneg hq0.le (show 0 ≤ 1-q by linarith)]
  have hx : Threshold.Cube (q^2) (1/2+q) (1/2-q) :=
    ⟨sq_nonneg _,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  have hn : Claim003.critical_force 8 1 8 4 ∉ Claim003Sharp.guaranteed_forces 8 1 8 4 1 := by
    intro hG
    obtain ⟨_,hg⟩ := hG
    have hf := isPath_forward 8 1 8 4 1 (Claim003.critical_force 8 1 8 4)
      (q^2) (1/2+q) (1/2-q) C E A hp
    have hhome := (hg (q^2) (1/2+q) (1/2-q) hx (sq_pos_of_pos hq0)).2 C E A hf
    have h0 : Tendsto C atTop (𝓝 0) :=
      (continuous_fst.tendsto ((0,1/2,1/2) : ℝ × ℝ × ℝ)).comp hlim
    have h1 : Tendsto C atTop (𝓝 1) :=
      (continuous_fst.tendsto ((1,0,1) : ℝ × ℝ × ℝ)).comp hhome
    exact zero_ne_one (tendsto_nhds_unique h0 h1)
  simpa only [hl] using
    open_of_endpoint_excluded 8 1 8 4 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hn

end Claim003Endpoint
