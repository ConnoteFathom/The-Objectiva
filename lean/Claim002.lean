import Threshold
import Settle

/-! # Theorem 3: Asis stability and strict return

The first three assertions of CLAIM-002, without assuming a later cube
bound or a two-sided derivative at the initial endpoint. Upper-Vanature
nonlinear stability is a separate remaining obligation. -/

namespace Claim002
open Real Set Filter Topology

-- Name the existing proposition-valued instance so the new root has no
-- unclassified compiler-generated proof.
private theorem real_continuous_smul : ContinuousSMul ℝ ℝ := inferInstance

/-- A forward solution, with the right derivative at zero. -/
def ForwardPath (α β γ δ η : ℝ) (lam : ℝ → ℝ) (c e a : ℝ)
    (C E A : ℝ → ℝ) : Prop :=
  letI : ContinuousSMul ℝ ℝ := real_continuous_smul
  C 0 = c ∧ E 0 = e ∧ A 0 = a ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt C (Return.exoC α γ (C t) (E t) (A t)) (Ici 0) t) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt E (Return.exoE β δ (lam t) (E t) (A t)) (Ici 0) t) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt A (Return.exoA η (C t) (E t) (A t)) (Ici 0) t)

/-- Nonvacuity for every admissible forward start and force. -/
theorem forward_exists (α β γ δ η : ℝ) (lam : ℝ → ℝ) (c e a : ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hlc : ContinuousOn lam (Ici 0)) (hL : ∀ t, 0 ≤ t → 0 ≤ β * lam t)
    (hx : Threshold.Cube c e a) :
    ∃ C E A, ForwardPath α β γ δ η lam c e a C E A := by
  obtain ⟨hc, hc1, he, he1, ha, ha1⟩ := hx
  obtain ⟨C, E, A, hC0, hE0, hA0, hC, hE, hA, _⟩ :=
    PathExists.path_exists_moving α β γ δ η lam c e a hα hγ hδ hη hlc hL hc hc1 he he1 ha ha1
  exact ⟨C, E, A, hC0, hE0, hA0, fun t ht => (hC t ht).hasDerivWithinAt,
    fun t ht => (hE t ht).hasDerivWithinAt, fun t ht => (hA t ht).hasDerivWithinAt⟩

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
private theorem full_representative (α β γ δ η : ℝ) (lam : ℝ → ℝ) (c e a : ℝ)
    (C E A : ℝ → ℝ) (hp : ForwardPath α β γ δ η lam c e a C E A) :
    ∃ Cf Ef Af : ℝ → ℝ,
      (∀ t, 0 ≤ t → Cf t = C t ∧ Ef t = E t ∧ Af t = A t) ∧
      Cf 0 = c ∧ Ef 0 = e ∧ Af 0 = a ∧
      (∀ t, 0 ≤ t → HasDerivAt Cf (Return.exoC α γ (Cf t) (Ef t) (Af t)) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt Ef (Return.exoE β δ (lam t) (Ef t) (Af t)) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt Af (Return.exoA η (Cf t) (Ef t) (Af t)) t) := by
  obtain ⟨hc, he, ha, hC, hE, hA⟩ := hp
  obtain ⟨Cf, hce, hcd⟩ := extend_deriv C (fun t => Return.exoC α γ (C t) (E t) (A t)) hC
  obtain ⟨Ef, hee, hed⟩ := extend_deriv E (fun t => Return.exoE β δ (lam t) (E t) (A t)) hE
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

/-- The first assertion of Theorem 3: rest and relative local exponential
stability in the L1 coordinate distance, with constants independent of
the nearby initial state and of the chosen forward solution. -/
theorem asis_local_exp (α β γ δ η lam : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η) (hlam : 0 < lam) :
    Return.exoC α γ 1 0 1 = 0 ∧ Return.exoE β δ lam 0 1 = 0 ∧ Return.exoA η 1 0 1 = 0 ∧
    ∃ r M s : ℝ, 0 < r ∧ 0 < M ∧ 0 < s ∧
      ∀ c e a, Threshold.Cube c e a → |c - 1| + |e| + |a - 1| < r →
        (∃ C E A, ForwardPath α β γ δ η (fun _ => lam) c e a C E A) ∧
        ∀ C E A, ForwardPath α β γ δ η (fun _ => lam) c e a C E A →
          ∀ t, 0 ≤ t →
            |C t - 1| + |E t| + |A t - 1| ≤
              M * (|c - 1| + |e| + |a - 1|) * exp (-s * t) := by
  have hL := mul_pos hβ hlam
  let m := min (1/2 : ℝ) (β * lam / (2 * δ))
  let u := min (1/4 : ℝ) (α / (8 * γ))
  have hm : 0 < m := lt_min (by norm_num) (div_pos hL (by positivity))
  have hmhalf : m ≤ 1/2 := min_le_left _ _
  have hu : 0 < u := lt_min (by norm_num) (div_pos hα (by positivity))
  have huquarter : u ≤ 1/4 := min_le_left _ _
  have hforce : δ * m < β * lam := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (1/2 : ℝ) (β * lam / (2 * δ))) hδ.le
    have heq : δ * (β * lam / (2 * δ)) = β * lam / 2 := by field_simp
    rw [heq] at h
    linarith
  have hroom : γ * u < α * (1 - m) * (1 - (1/2 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (1/4 : ℝ) (α / (8 * γ))) hγ.le
    have heq : γ * (α / (8 * γ)) = α / 8 := by field_simp
    rw [heq] at h
    have hh := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-m by linarith) hα.le
    nlinarith
  let g := β * lam - δ * m
  have hg : 0 < g := sub_pos.mpr hforce
  let K := 2 * γ / g
  have hK : 0 < K := div_pos (by positivity) hg
  have hKg : K * (β * lam - δ * m) = 2*γ := div_mul_cancel₀ _ hg.ne'
  let lo := min (1 : ℝ) K
  let hi := max (1 : ℝ) K
  have hlo : 0 < lo := lt_min zero_lt_one hK
  have hlo1 : lo ≤ 1 := min_le_left _ _
  have hloK : lo ≤ K := min_le_right _ _
  have hhi1 : 1 ≤ hi := le_max_left _ _
  have hhiK : K ≤ hi := le_max_right _ _
  have hhi : 0 < hi := zero_lt_one.trans_le hhi1
  let s := min (α * (1 - m) * (1/2)) (min (g/2) η)
  have hmroom : 0 < 1-m := by linarith
  have hs : 0 < s := lt_min (by positivity : 0 < α * (1-m) * (1/2 : ℝ))
    (lt_min (by positivity) hη)
  let r := min (1/2 : ℝ) (min u m)
  have hr : 0 < r := lt_min (by norm_num) (lt_min hu hm)
  have hrC : r ≤ 1/2 := min_le_left _ _
  have hrE : r ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hrA : r ≤ m := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨?_, ?_, ?_, r, hi/lo, s, hr, div_pos hhi hlo, hs, ?_⟩
  · change α * 1 * 1 * (1 - 1) - γ * 0 * 1 = 0
    ring
  · change -β * lam * 0 + δ * (1 - 1) * (1 - 0) * 0 = 0
    ring
  · change η * (1 - max (0 - 1) 0 - 1) = 0
    norm_num
  intro c e a hx hdist
  obtain ⟨hc, hc1, he, he1, ha, ha1⟩ := hx
  have hdist' : (1-c)+e+(1-a) < r := by
    rwa [abs_of_nonpos (sub_nonpos.mpr hc1), abs_of_nonneg he,
      abs_of_nonpos (sub_nonpos.mpr ha1), neg_sub, neg_sub] at hdist
  refine ⟨forward_exists α β γ δ η (fun _ => lam) c e a hα.le hγ.le hδ.le hη.le
    continuousOn_const (fun _ _ => hL.le) ⟨hc,hc1,he,he1,ha,ha1⟩, ?_⟩
  intro C E A hp t ht
  obtain ⟨Cf, Ef, Af, heq, hC0, hE0, hA0, hC, hE, hA⟩ :=
    full_representative α β γ δ η (fun _ => lam) c e a C E A hp
  have hbox := Threshold.stays_cube α β γ δ η lam c e a Cf Ef Af hγ.le hη hL.le
    ⟨hC0,hE0,hA0,hC,hE,hA⟩ ⟨hc,hc1,he,he1,ha,ha1⟩
  have hs1 : s ≤ α * (1-m) * (1/2) := min_le_left _ _
  have hs2 : 2*s ≤ g := by
    have h : s ≤ g/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hs3 : s ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  have hW := Settle.settles_back_full α β γ δ η lam (1/2) u m s K Cf Ef Af
    hα.le hγ.le hδ.le hη (by norm_num) (by norm_num) hu (by linarith) hm (by linarith)
    hforce hroom hK.le hKg hs1 hs2 hs3 hC hE hA
    (by rw [hE0]; exact he) (by rw [hE0]; linarith)
    (by rw [hC0]; linarith) (by rw [hC0]; exact hc1)
    (by rw [hA0]; linarith) (by rw [hA0]; exact ha1) t ht
  rw [hC0,hE0,hA0] at hW
  obtain ⟨_, hct, het, _, _, hat⟩ := hbox t ht
  have hlow : lo * ((1-Cf t)+Ef t+(1-Af t)) ≤ (1-Cf t)+K*Ef t+(1-Af t) := by
    nlinarith [mul_le_mul_of_nonneg_right hlo1 (sub_nonneg.mpr hct),
      mul_le_mul_of_nonneg_right hloK het, mul_le_mul_of_nonneg_right hlo1 (sub_nonneg.mpr hat)]
  have hhigh : (1-c)+K*e+(1-a) ≤ hi*((1-c)+e+(1-a)) := by
    nlinarith [mul_le_mul_of_nonneg_right hhi1 (sub_nonneg.mpr hc1),
      mul_le_mul_of_nonneg_right hhiK he, mul_le_mul_of_nonneg_right hhi1 (sub_nonneg.mpr ha1)]
  have hbound : (1-Cf t)+Ef t+(1-Af t) ≤ hi/lo*((1-c)+e+(1-a))*exp (-s*t) := by
    calc
      _ ≤ ((1-Cf t)+K*Ef t+(1-Af t))/lo := (le_div_iff₀ hlo).2 (by simpa only [mul_comm] using hlow)
      _ ≤ (((1-c)+K*e+(1-a))*exp (-s*t))/lo := div_le_div_of_nonneg_right hW hlo.le
      _ ≤ (hi*((1-c)+e+(1-a))*exp (-s*t))/lo :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhigh (exp_pos _).le) hlo.le
      _ = _ := by ring
  obtain ⟨hce, hee, hae⟩ := heq t ht
  rw [hce, hee, hae] at hbound
  rw [hce] at hct
  rw [hee] at het
  rw [hae] at hat
  simpa only [abs_of_nonpos (sub_nonpos.mpr hct), abs_of_nonneg het,
    abs_of_nonpos (sub_nonpos.mpr hat), abs_of_nonpos (sub_nonpos.mpr hc1),
    abs_of_nonneg he, abs_of_nonpos (sub_nonpos.mpr ha1), neg_sub] using hbound

/-- The exact two-branch force formula implies the strict inequalities used
by Return.global_between. -/
theorem above_critical_inequalities (α β γ δ lam : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (habove : (if γ < α then (δ/β)*α*γ/(α+γ)^2 else δ/(4*β)) < lam) :
    0 < β*lam ∧ δ*α*γ < β*lam*(α+γ)^2 ∧ (α ≤ γ → δ < 4*(β*lam)) := by
  have hsum : 0 < α+γ := by positivity
  by_cases h : γ < α
  · rw [ite_eq_left h] at habove
    have hp : 0 < (δ/β)*α*γ/(α+γ)^2 := by positivity
    have hh := (div_lt_iff₀ (sq_pos_of_pos hsum)).mp habove
    have ht := mul_lt_mul_of_pos_left hh hβ
    have heq : β * ((δ/β)*α*γ) = δ*α*γ := by field_simp
    rw [heq] at ht
    exact ⟨mul_pos hβ (hp.trans habove), by nlinarith, fun h' => False.elim (not_lt_of_ge h' h)⟩
  · rw [ite_eq_right h] at habove
    have hh := (div_lt_iff₀ (show 0 < 4*β by positivity)).mp habove
    have hq : δ < 4*(β*lam) := by nlinarith
    have hL : 0 < β*lam := by linarith
    have hx : δ*α*γ ≤ (δ/4)*(α+γ)^2 := by
      nlinarith [mul_nonneg hδ.le (sq_nonneg (α-γ))]
    have hy := mul_lt_mul_of_pos_right (show δ/4 < β*lam by linarith) (sq_pos_of_pos hsum)
    exact ⟨hL, hx.trans_lt hy, fun _ => hq⟩

/-- The second assertion of Theorem 3: every positive-C start returns at
constant force strictly above the exact two-branch critical value. -/
theorem supercritical_return (α β γ δ η lam c e a : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η)
    (habove : (if γ < α then (δ/β)*α*γ/(α+γ)^2 else δ/(4*β)) < lam)
    (hx : Threshold.Cube c e a) (hc : 0 < c) :
    (∃ C E A, ForwardPath α β γ δ η (fun _ => lam) c e a C E A) ∧
    ∀ C E A, ForwardPath α β γ δ η (fun _ => lam) c e a C E A →
      Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((1,0,1) : ℝ × ℝ × ℝ)) := by
  obtain ⟨hL, hno, hq⟩ := above_critical_inequalities α β γ δ lam hα hβ hγ hδ habove
  obtain ⟨hc0, hc1, he, he1, ha, ha1⟩ := hx
  refine ⟨forward_exists α β γ δ η (fun _ => lam) c e a hα.le hγ.le hδ.le hη.le
    continuousOn_const (fun _ _ => hL.le) ⟨hc0,hc1,he,he1,ha,ha1⟩, ?_⟩
  intro C E A hp
  obtain ⟨Cf, Ef, Af, heq, hC0, hE0, hA0, hC, hE, hA⟩ :=
    full_representative α β γ δ η (fun _ => lam) c e a C E A hp
  obtain ⟨s, K, T, hs, hK, hT, hW⟩ :=
    Return.global_between α β γ δ η lam Cf Ef Af hα hγ.le hδ.le hη hL hno hq hC hE hA
      (by rw [hE0]; exact he) (by rw [hE0]; exact he1) (by rw [hC0]; exact hc)
      (by rw [hC0]; exact hc1) (by rw [hA0]; exact ha) (by rw [hA0]; exact ha1)
  obtain ⟨hCl, hEl, hAl⟩ := Threshold.home_of_W α β γ δ η lam c e a s K T Cf Ef Af
    hγ.le hδ.le hη hL ⟨hC0,hE0,hA0,hC,hE,hA⟩ ⟨hc0,hc1,he,he1,ha,ha1⟩ hs hK hT hW
  have h : (fun t => (Cf t,Ef t,Af t)) =ᶠ[atTop] (fun t => (C t,E t,A t)) :=
    eventually_atTop.2 ⟨0, fun t ht => by
      obtain ⟨h1,h2,h3⟩ := heq t ht
      change (Cf t, Ef t, Af t) = (C t, E t, A t)
      rw [h1,h2,h3]⟩
  exact (hCl.prodMk_nhds (hEl.prodMk_nhds hAl)).congr' h

/-- The third assertion of Theorem 3: continuous forward force bounded below
by a constant strictly past the quarter threshold. -/
theorem moving_force_return (α β γ δ η lam0 c e a : ℝ) (lam : ℝ → ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η)
    (hq : δ/4 < β*lam0) (hlc : ContinuousOn lam (Ici 0))
    (hlower : ∀ t, 0 ≤ t → lam0 ≤ lam t) (hx : Threshold.Cube c e a) (hc : 0 < c) :
    (∃ C E A, ForwardPath α β γ δ η lam c e a C E A) ∧
    ∀ C E A, ForwardPath α β γ δ η lam c e a C E A →
      Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((1,0,1) : ℝ × ℝ × ℝ)) := by
  have hL0 : 0 < β*lam0 := by linarith
  have hL : ∀ t, 0 ≤ t → β*lam0 ≤ β*lam t :=
    fun t ht => mul_le_mul_of_nonneg_left (hlower t ht) hβ.le
  have hLpos : ∀ t, 0 ≤ t → 0 ≤ β*lam t := fun t ht => hL0.le.trans (hL t ht)
  obtain ⟨hc0, hc1, he, he1, ha, ha1⟩ := hx
  refine ⟨forward_exists α β γ δ η lam c e a hα.le hγ.le hδ.le hη.le hlc hLpos
    ⟨hc0,hc1,he,he1,ha,ha1⟩, ?_⟩
  intro C E A hp
  obtain ⟨Cf, Ef, Af, heq, hC0, hE0, hA0, hC, hE, hA⟩ :=
    full_representative α β γ δ η lam c e a C E A hp
  let l : ℝ → ℝ := fun t => lam (max t 0)
  have hl : Continuous l :=
    hlc.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  have hlower' : ∀ t, β*lam0 ≤ β*l t := fun t => hL (max t 0) (le_max_right t 0)
  have hE' : ∀ t, 0 ≤ t → HasDerivAt Ef (Return.exoE β δ (l t) (Ef t) (Af t)) t := by
    intro t ht
    simpa only [l, max_eq_left ht] using hE t ht
  have hc0' : 0 < Cf 0 := by rw [hC0]; exact hc
  have hc1' : Cf 0 ≤ 1 := by rw [hC0]; exact hc1
  have he0' : 0 ≤ Ef 0 := by rw [hE0]; exact he
  have he1' : Ef 0 ≤ 1 := by rw [hE0]; exact he1
  have ha0' : 0 ≤ Af 0 := by rw [hA0]; exact ha
  have ha1' : Af 0 ≤ 1 := by rw [hA0]; exact ha1
  have hforce : ∀ t, 0 ≤ t → 0 ≤ β*l t := fun t _ => hL0.le.trans (hlower' t)
  obtain ⟨s, ρ, M, K, T, hs, hρ, hT, hb⟩ :=
    Return.global_quarter_t α β γ δ η lam0 l Cf Ef Af hα hγ.le hδ.le hη hq hl hlower'
      hC hE' hA he0' he1' hc0' hc1' ha0' ha1'
  have hbox := Return.walls_t α β γ δ η l Cf Ef Af hγ.le hη hl
    (fun t => hL0.le.trans (hlower' t)) hC hE' hA he0' he1' hc0'.le hc1' ha0' ha1'
  have hM : 0 ≤ M := by
    have h := (hb 0 le_rfl).2.1
    rw [mul_zero, exp_zero, mul_one] at h
    exact he0'.trans h
  have hEl : Tendsto Ef atTop (𝓝 0) := by
    refine Threshold.tendsto_of_exp Ef 0 M ρ 0 hM hρ ?_
    intro t ht
    rw [add_zero, sub_zero, abs_of_nonneg (hbox t ht).1]
    exact (hb t ht).2.1
  obtain ⟨_, hresolve, _⟩ := Return.external_decay α β γ δ η l Cf Ef Af hα hγ.le hη
    hl.continuousOn hforce hC hE' hA hc0' hc1' he0' he1' ha0' ha1'
  obtain ⟨hCl, _, hAl⟩ := hresolve hEl
  have hv : (fun t => (Cf t,Ef t,Af t)) =ᶠ[atTop] (fun t => (C t,E t,A t)) :=
    eventually_atTop.2 ⟨0, fun t ht => by
      obtain ⟨h1,h2,h3⟩ := heq t ht
      change (Cf t, Ef t, Af t) = (C t, E t, A t)
      rw [h1,h2,h3]⟩
  exact (hCl.prodMk_nhds (hEl.prodMk_nhds hAl)).congr' hv

end Claim002
