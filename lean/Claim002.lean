import Threshold
import Settle

/-! # Theorem 3: Asis and upper Vanature stability, strict return

The four recorded assertions of CLAIM-002, without assuming a later cube
bound or a two-sided derivative at the initial endpoint. -/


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

/-- The strict subcritical force gives the larger root, strictly negative
transverse coefficient, and a strictly positive separation from the fold. -/
theorem upper_root (α β γ δ lam : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hlam : 0 < lam)
    (hbelow : lam < (if γ < α then (δ/β)*α*γ/(α+γ)^2 else δ/(4*β))) :
    ∃ v : ℝ, (1/2 : ℝ) < v ∧ v < 1 ∧ δ*v*(1-v) = β*lam ∧
      α*(1-v) < γ*v ∧ ∀ u : ℝ, δ*u*(1-u) = β*lam → u ≤ v := by
  have hsum : 0 < α+γ := by positivity
  have hL := mul_pos hβ hlam
  have hstrict : γ < α → β*lam*(α+γ)^2 < δ*α*γ := by
    intro h
    rw [ite_eq_left h] at hbelow
    have hh := (lt_div_iff₀ (sq_pos_of_pos hsum)).mp hbelow
    have ht := mul_lt_mul_of_pos_left hh hβ
    have heq : β*((δ/β)*α*γ) = δ*α*γ := by
      have hcancel : (δ/β)*β = δ := div_mul_cancel₀ δ hβ.ne'
      nlinarith only [congrArg (fun z : ℝ => z*α*γ) hcancel]
    rw [heq] at ht
    nlinarith only [ht]
  have hquarter : 4*(β*lam) < δ := by
    by_cases h : γ < α
    · have hx : δ*α*γ ≤ (δ/4)*(α+γ)^2 := by
        nlinarith [mul_nonneg hδ.le (sq_nonneg (α-γ))]
      have hy := (hstrict h).trans_le hx
      have hz : β*lam < δ/4 := by
        by_contra! hn
        exact (not_le_of_gt hy) (mul_le_mul_of_nonneg_right hn (sq_nonneg (α+γ)))
      linarith
    · rw [ite_eq_right h] at hbelow
      have hh := (lt_div_iff₀ (show 0 < 4*β by positivity)).mp hbelow
      nlinarith only [hh]
  let D := 1-4*(β*lam)/δ
  have hD : 0 < D := by
    dsimp [D]
    have := (div_lt_iff₀ hδ).mpr (show 4*(β*lam) < 1*δ by linarith)
    linarith
  have hD1 : D < 1 := by
    dsimp [D]
    have := div_pos (show 0 < 4*(β*lam) by positivity) hδ
    linarith
  have hs := Real.sq_sqrt hD.le
  have hs0 := Real.sqrt_pos.2 hD
  have hs1 : sqrt D < 1 := by
    by_contra! h
    nlinarith [sq_nonneg (sqrt D-1)]
  let v := (1+sqrt D)/2
  have hv : (1/2 : ℝ) < v := by dsimp [v]; linarith
  have hv1 : v < 1 := by dsimp [v]; linarith
  have hrest : δ*v*(1-v) = β*lam := by
    have hh : δ*(sqrt D)^2 = δ-4*(β*lam) := by
      rw [hs]
      dsimp [D]
      have hcancel : (4*(β*lam)/δ)*δ = 4*(β*lam) := div_mul_cancel₀ (4*(β*lam)) hδ.ne'
      nlinarith only [hcancel]
    dsimp [v]
    nlinarith only [hh]
  refine ⟨v,hv,hv1,hrest,?_,?_⟩
  · by_cases h : γ < α
    · let u := α/(α+γ)
      have hu : (1/2 : ℝ) < u := by
        dsimp [u]
        apply (lt_div_iff₀ hsum).2
        linarith
      have hu1 : u < 1 := by
        dsimp [u]
        apply (div_lt_iff₀ hsum).2
        linarith
      have hprod : δ*u*(1-u)*(α+γ)^2 = δ*α*γ := by
        have hu' : u*(α+γ)=α := div_mul_cancel₀ α hsum.ne'
        have hu'' : (1-u)*(α+γ)=γ := by nlinarith only [hu']
        calc
          δ*u*(1-u)*(α+γ)^2 = δ*(u*(α+γ))*((1-u)*(α+γ)) := by ring
          _ = δ*α*γ := by rw [hu',hu'']
      by_contra! hn
      have hvu : v ≤ u := by
        dsimp [u]
        apply (le_div_iff₀ hsum).2
        linarith only [hn]
      have hle : u*(1-u) ≤ v*(1-v) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hvu) (show 0 ≤ u+v-1 by linarith)]
      have ht := mul_le_mul_of_nonneg_left hle hδ.le
      have ht' : δ*u*(1-u) ≤ β*lam := by
        rw [← hrest]
        nlinarith only [ht]
      have hf := mul_le_mul_of_nonneg_right ht' (sq_nonneg (α+γ))
      rw [hprod] at hf
      exact (not_le_of_gt (hstrict h)) hf
    · have hαγ := le_of_not_gt h
      have hh := mul_le_mul_of_nonneg_right hαγ (show 0 ≤ 1-v by linarith)
      exact hh.trans_lt (mul_lt_mul_of_pos_left (show 1-v < v by linarith) hγ)
  · intro u hu
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < u+v-1 by linarith)
    have hz : δ*((u-v)*(u+v-1)) = 0 := by nlinarith only [hrest,hu]
    exact (ne_of_gt (mul_pos hδ hh)) hz

/-- Strict inward derivatives on an explicit shrinking, weighted box about
the upper Vanature equilibrium. Squared margins avoid differentiating abs. -/
private theorem upper_wall_push (α β γ δ η lam v b d q s C E A : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η)
    (hv : 1/2 < v) (hv1 : v < 1) (hrest : δ*v*(1-v) = β*lam)
    (hb : 1 < b) (hbv : (1-v)*b = 1/2) (hd : 0 < d) (hd1 : d ≤ 1)
    (hbd : 0 < b-1-d) (hq : 0 < q)
    (hqv : 4*q ≤ v) (hqb : b*q ≤ (v-1/2)/2)
    (hqm : (α*b+γ)*q ≤ (γ*v-α*(1-v))/2)
    (hs : 0 < s) (hsm : s ≤ (γ*v-α*(1-v))/4)
    (hse : s ≤ δ*v*(v-1/2)/8) (hsa : 2*b*s ≤ η*(b-1-d))
    (hcube : Threshold.Cube C E A)
    (h1 : 0 ≤ d*q-C) (h2 : 0 ≤ q^2-(E-v)^2)
    (h3 : 0 ≤ (b*q)^2-(A-(1-v))^2) :
    (d*q-C = 0 → 0 < d*(-s*q)-Return.exoC α γ C E A) ∧
    (q^2-(E-v)^2 = 0 → 0 < 2*q*(-s*q)-2*(E-v)*Return.exoE β δ lam E A) ∧
    ((b*q)^2-(A-(1-v))^2 = 0 →
      0 < 2*(b*q)*(b*(-s*q))-2*(A-(1-v))*Return.exoA η C E A) := by
  obtain ⟨hc,hc1,he,he1,ha,ha1⟩ := hcube
  have hb0 : 0 < b := by linarith
  have hbq : 0 < b*q := mul_pos hb0 hq
  have hx : |E-v| ≤ q := by
    rw [← abs_of_nonneg hq.le]
    exact sq_le_sq.mp (by linarith only [h2])
  have hy : |A-(1-v)| ≤ b*q := by
    rw [← abs_of_nonneg hbq.le]
    exact sq_le_sq.mp (by linarith only [h3])
  obtain ⟨hxl,hxu⟩ := abs_le.mp hx
  obtain ⟨hyl,hyu⟩ := abs_le.mp hy
  have hcq : C ≤ q := by
    have := mul_le_mul_of_nonneg_right hd1 hq.le
    linarith
  have hCE : C < E := by linarith
  have hEhalf : v/2 ≤ E := by linarith
  have hcoef : α*A*(1-C)-γ*E ≤ -(γ*v-α*(1-v))/2 := by
    have ha' : A*(1-C) ≤ A := by nlinarith only [mul_nonneg ha hc]
    have hα' := mul_le_mul_of_nonneg_left ha' hα.le
    have hα'' := mul_le_mul_of_nonneg_left (show A ≤ 1-v+b*q by linarith) hα.le
    have hγ' := mul_le_mul_of_nonneg_left (show v-q ≤ E by linarith) hγ.le
    nlinarith only [hα',hα'',hγ',hqm]
  have hC' : Return.exoC α γ C E A ≤ -(γ*v-α*(1-v))/2*C := by
    change α*A*C*(1-C)-γ*E*C ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right hcoef hc]
  have hEeq : Return.exoE β δ lam E A =
      -δ*E*((1-A)*(E-v)+(1-v)*(A-(1-v))) := by
    change -β*lam*E+δ*(1-A)*(1-E)*E = _
    nlinarith only [congrArg (fun z : ℝ => z*E) hrest]
  have hAeq : Return.exoA η C E A = η*(C-(E-v)-(A-(1-v))) := by
    change η*(1-max (E-C) 0-A) = _
    rw [max_eq_left (sub_nonneg.mpr hCE.le)]
    ring
  have hlow : (v-1/2)/2*q ≤ ((1-A)-(1-v)*b)*q := by
    have h := mul_le_mul_of_nonneg_right (show (v-1/2)/2 ≤ (1-A)-(1-v)*b by linarith) hq.le
    exact h
  have hrateE : s < δ*E*((v-1/2)/2) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEhalf hδ.le)
      (show 0 ≤ (v-1/2)/2 by linarith)
    have hp : 0 < δ*v*(v-1/2) := by positivity
    nlinarith only [h,hse,hp]
  refine ⟨?_,?_,?_⟩
  · intro hz
    have hCpos : 0 < C := by linarith only [hz,mul_pos hd hq]
    have hp : s < (γ*v-α*(1-v))/2 := by linarith
    have ht := mul_lt_mul_of_pos_right hp hCpos
    have heq : d*(-s*q) = -s*C := by nlinarith only [congrArg (fun x : ℝ => s*x) hz]
    rw [heq]
    linarith only [ht,hC']
  · intro hz
    have hcases : E-v=q ∨ E-v= -q := by
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [hz])
    have hfac : 0 < δ*E := mul_pos hδ (by linarith)
    have hprod := mul_lt_mul_of_pos_right hrateE hq
    rcases hcases with hx' | hx'
    · have hy' := mul_le_mul_of_nonneg_left hyl (show 0 ≤ 1-v by linarith)
      have hh : (v-1/2)/2*q ≤ (1-A)*(E-v)+(1-v)*(A-(1-v)) := by
        rw [hx']
        nlinarith only [hlow,hy']
      have hh' := mul_le_mul_of_nonneg_left hh hfac.le
      have hh'' : Return.exoE β δ lam E A < -s*q := by
        rw [hEeq]
        nlinarith only [hh',hprod]
      rw [hx']
      nlinarith only [mul_lt_mul_of_pos_left hh'' (show 0 < 2*q by positivity)]
    · have hy' := mul_le_mul_of_nonneg_left hyu (show 0 ≤ 1-v by linarith)
      have hh : (1-A)*(E-v)+(1-v)*(A-(1-v)) ≤ -((v-1/2)/2*q) := by
        rw [hx']
        nlinarith only [hlow,hy']
      have hh' := mul_le_mul_of_nonneg_left hh hfac.le
      have hh'' : s*q < Return.exoE β δ lam E A := by
        rw [hEeq]
        nlinarith only [hh',hprod]
      rw [hx']
      nlinarith only [mul_lt_mul_of_pos_left hh'' (show 0 < 2*q by positivity)]
  · intro hz
    have hcases : A-(1-v)=b*q ∨ A-(1-v)= -(b*q) := by
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [hz])
    have hrate : b*s < η*(b-1-d) := by linarith only [hsa,mul_pos hb0 hs]
    have hprod := mul_lt_mul_of_pos_right hrate hq
    rcases hcases with hy' | hy'
    · have hh : C-(E-v)-(A-(1-v)) ≤ -(b-1-d)*q := by
        rw [hy']
        nlinarith only [h1,hxl]
      have hh' := mul_le_mul_of_nonneg_left hh hη.le
      have hh'' : Return.exoA η C E A < b*(-s*q) := by
        rw [hAeq]
        nlinarith only [hh',hprod]
      rw [hy']
      nlinarith only [mul_lt_mul_of_pos_left hh'' (show 0 < 2*(b*q) by positivity)]
    · have hh : (b-1-d)*q ≤ C-(E-v)-(A-(1-v)) := by
        rw [hy']
        nlinarith only [hc,hxu,mul_nonneg hd.le hq.le]
      have hh' := mul_le_mul_of_nonneg_left hh hη.le
      have hh'' : b*s*q < Return.exoA η C E A := by
        rw [hAeq]
        nlinarith only [hh',hprod]
      rw [hy']
      nlinarith only [mul_lt_mul_of_pos_left hh'' (show 0 < 2*(b*q) by positivity)]

/-- The shrinking box bound holds on every full representative, including
starts exactly on a box wall. -/
private theorem upper_envelope (α β γ δ η lam v b d R s c e a : ℝ)
    (C E A : ℝ → ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η)
    (hlam : 0 < lam) (hv : 1/2 < v) (hv1 : v < 1) (hrest : δ*v*(1-v) = β*lam)
    (hb : 1 < b) (hbv : (1-v)*b = 1/2) (hd : 0 < d) (hd1 : d ≤ 1)
    (hbd : 0 < b-1-d) (hR : 0 < R)
    (hRv : 4*R ≤ v) (hRb : b*R ≤ (v-1/2)/2)
    (hRm : (α*b+γ)*R ≤ (γ*v-α*(1-v))/2)
    (hs : 0 < s) (hsm : s ≤ (γ*v-α*(1-v))/4)
    (hse : s ≤ δ*v*(v-1/2)/8) (hsa : 2*b*s ≤ η*(b-1-d))
    (hx : Threshold.Cube c e a) (hp : Threshold.IsPath α β γ δ η lam c e a C E A)
    (hcR : c ≤ d*R) (heR : |e-v| ≤ R) (haR : |a-(1-v)| ≤ b*R) :
    ∀ t, 0 ≤ t → |C t|+|E t-v|+|A t-(1-v)| ≤ (d+1+b)*R*exp (-s*t) := by
  have hcube := Threshold.stays_cube α β γ δ η lam c e a C E A hγ.le hη
    (mul_pos hβ hlam).le hp hx
  obtain ⟨hC0,hE0,hA0,hC,hE,hA⟩ := hp
  let q (t : ℝ) := R*exp (-s*t)
  have hb0 : 0 < b := by linarith
  have hq (t : ℝ) : 0 < q t := mul_pos hR (exp_pos _)
  have hqR (t : ℝ) (ht : 0 ≤ t) : q t ≤ R := by
    have hh := exp_le_one_iff.mpr (show -s*t ≤ 0 by nlinarith [mul_nonneg hs.le ht])
    exact (mul_le_mul_of_nonneg_left hh hR.le).trans_eq (mul_one _)
  have hq' (t : ℝ) : HasDerivAt q (-s*q t) t := by
    convert (((hasDerivAt_id' t).const_mul (-s)).exp.const_mul R) using 1 <;> ring
  let g1 (t : ℝ) := d*q t-C t
  let g2 (t : ℝ) := (q t)^2-(E t-v)^2
  let g3 (t : ℝ) := (b*q t)^2-(A t-(1-v))^2
  let g1' (t : ℝ) := d*(-s*q t)-Return.exoC α γ (C t) (E t) (A t)
  let g2' (t : ℝ) := 2*q t*(-s*q t)-2*(E t-v)*Return.exoE β δ lam (E t) (A t)
  let g3' (t : ℝ) := 2*(b*q t)*(b*(-s*q t))-2*(A t-(1-v))*Return.exoA η (C t) (E t) (A t)
  have hd1' (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g1 (g1' t) t :=
    ((hq' t).const_mul d).sub (hC t ht)
  have hd2' (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g2 (g2' t) t := by
    convert ((hq' t).pow 2).sub (((hE t ht).sub_const v).pow 2) using 1
    dsimp [g2']
    ring
  have hd3' (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g3 (g3' t) t := by
    convert (((hq' t).const_mul b).pow 2).sub (((hA t ht).sub_const (1-v)).pow 2) using 1
    dsimp [g3']
    ring
  have hq0 : q 0 = R := by simp [q]
  have hg01 : 0 ≤ g1 0 := by dsimp [g1]; rw [hq0,hC0]; linarith
  have hg02 : 0 ≤ g2 0 := by
    dsimp [g2]
    rw [hq0,hE0]
    have hh := sq_le_sq.mpr (heR.trans_eq (abs_of_nonneg hR.le).symm)
    linarith
  have hg03 : 0 ≤ g3 0 := by
    dsimp [g3]
    rw [hq0,hA0]
    have hh := sq_le_sq.mpr (haR.trans_eq (abs_of_nonneg (mul_nonneg hb0.le hR.le)).symm)
    linarith
  have hpush (t : ℝ) (ht : 0 ≤ t) (h1 : 0 ≤ g1 t) (h2 : 0 ≤ g2 t) (h3 : 0 ≤ g3 t) :
      (g1 t=0 → 0 < g1' t) ∧ (g2 t=0 → 0 < g2' t) ∧ (g3 t=0 → 0 < g3' t) := by
    exact upper_wall_push α β γ δ η lam v b d (q t) s (C t) (E t) (A t)
      hα hγ hδ hη hv hv1 hrest hb hbv hd hd1 hbd (hq t)
      ((mul_le_mul_of_nonneg_left (hqR t ht) (by norm_num)).trans hRv)
      ((mul_le_mul_of_nonneg_left (hqR t ht) hb0.le).trans hRb)
      ((mul_le_mul_of_nonneg_left (hqR t ht) (by positivity)).trans hRm)
      hs hsm hse hsa (hcube t ht) h1 h2 h3
  intro t ht
  obtain ⟨h1,h2,h3⟩ := Return.barrier3_closed_strict g1 g2 g3 g1' g2' g3'
    hd1' hd2' hd3' hg01 hg02 hg03 hpush t ht
  have hc' := (hcube t ht).1
  have he' : |E t-v| ≤ q t := by
    rw [← abs_of_nonneg (hq t).le]
    exact sq_le_sq.mp (by dsimp [g2] at h2; linarith)
  have ha' : |A t-(1-v)| ≤ b*q t := by
    rw [← abs_of_nonneg (mul_nonneg hb0.le (hq t).le)]
    exact sq_le_sq.mp (by dsimp [g3] at h3; linarith)
  rw [abs_of_nonneg hc']
  change 0 ≤ d*q t-C t at h1
  have heq : (d+1+b)*R*exp (-s*t) = d*q t+q t+b*q t := by dsimp [q]; ring
  rw [heq]
  linarith

/-- The fourth assertion of Theorem 3: the larger Vanature root is a rest,
and is relatively locally exponentially stable for every strictly
subcritical positive constant force in either coupling regime. -/
theorem vanature_local_exp (α β γ δ η lam : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η) (hlam : 0 < lam)
    (hbelow : lam < (if γ < α then (δ/β)*α*γ/(α+γ)^2 else δ/(4*β))) :
    ∃ v : ℝ, 1/2 < v ∧ v < 1 ∧ δ*v*(1-v)=β*lam ∧
      (∀ u : ℝ, δ*u*(1-u)=β*lam → u≤v) ∧
      Return.exoC α γ 0 v (1-v)=0 ∧ Return.exoE β δ lam v (1-v)=0 ∧
      Return.exoA η 0 v (1-v)=0 ∧
      ∃ r M s : ℝ, 0 < r ∧ 0 < M ∧ 0 < s ∧
        ∀ c e a, Threshold.Cube c e a → |c|+|e-v|+|a-(1-v)| < r →
          (∃ C E A, ForwardPath α β γ δ η (fun _ => lam) c e a C E A) ∧
          ∀ C E A, ForwardPath α β γ δ η (fun _ => lam) c e a C E A →
            ∀ t, 0 ≤ t →
              |C t|+|E t-v|+|A t-(1-v)| ≤
                M*(|c|+|e-v|+|a-(1-v)|)*exp (-s*t) := by
  obtain ⟨v,hv,hv1,hrest,hmu,hupper⟩ := upper_root α β γ δ lam hα hβ hγ hδ hlam hbelow
  have hv0 : 0 < v := by linarith
  have hCrest : Return.exoC α γ 0 v (1-v)=0 := by change α*(1-v)*0*(1-0)-γ*v*0=0; ring
  have hErest : Return.exoE β δ lam v (1-v)=0 := by
    change -β*lam*v+δ*(1-(1-v))*(1-v)*v=0
    nlinarith only [congrArg (fun z : ℝ => z*v) hrest]
  have hArest : Return.exoA η 0 v (1-v)=0 := by
    change η*(1-max (v-0) 0-(1-v))=0
    rw [sub_zero, max_eq_left hv0.le]
    ring
  let b := 1/(2*(1-v))
  have hb : 1 < b := by
    dsimp [b]
    apply (lt_div_iff₀ (show 0 < 2*(1-v) by linarith)).2
    linarith
  have hb0 : 0 < b := by linarith
  have hbv : (1-v)*b=1/2 := by
    have hh : b*(2*(1-v))=1 := div_mul_cancel₀ 1 (show 2*(1-v)≠0 by positivity)
    nlinarith only [hh]
  let d := min 1 ((b-1)/2)
  have hd : 0 < d := lt_min (by norm_num) (by linarith)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d ≤ (b-1)/2 := min_le_right _ _
  have hbd : 0 < b-1-d := by linarith
  let μ := γ*v-α*(1-v)
  have hμ : 0 < μ := sub_pos.mpr hmu
  let Rmax := min (v/4) (min ((v-1/2)/(2*b)) (μ/(2*(α*b+γ))))
  have hRmax : 0 < Rmax := by
    apply lt_min (by positivity)
    exact lt_min (div_pos (by linarith) (by positivity)) (by positivity)
  have hRv : 4*Rmax ≤ v := by
    have hh : Rmax ≤ v/4 := min_le_left _ _
    linarith
  have hRb : b*Rmax ≤ (v-1/2)/2 := by
    have hh : Rmax ≤ (v-1/2)/(2*b) := (min_le_right _ _).trans (min_le_left _ _)
    have hh' := (le_div_iff₀ (show 0 < 2*b by positivity)).mp hh
    nlinarith only [hh']
  have hRm : (α*b+γ)*Rmax ≤ μ/2 := by
    have hh : Rmax ≤ μ/(2*(α*b+γ)) := (min_le_right _ _).trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (show 0 < 2*(α*b+γ) by positivity)).mp hh
    nlinarith only [hh']
  let s := min (μ/4) (min (δ*v*(v-1/2)/8) (η*(b-1-d)/(2*b)))
  have hs : 0 < s := by
    have hh : 0 < v-1/2 := by linarith
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hsm : s ≤ μ/4 := min_le_left _ _
  have hse : s ≤ δ*v*(v-1/2)/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hsa : 2*b*s ≤ η*(b-1-d) := by
    have hh : s ≤ η*(b-1-d)/(2*b) := (min_le_right _ _).trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (show 0 < 2*b by positivity)).mp hh
    nlinarith only [hh']
  let M := (d+1+b)/d
  have hM : 0 < M := by positivity
  refine ⟨v,hv,hv1,hrest,hupper,hCrest,hErest,hArest,d*Rmax,M,s,
    mul_pos hd hRmax,hM,hs,?_⟩
  intro c e a hx hnear
  have hL := mul_pos hβ hlam
  refine ⟨forward_exists α β γ δ η (fun _ => lam) c e a hα.le hγ.le hδ.le hη.le
    continuousOn_const (fun _ _ => hL.le) hx, ?_⟩
  intro C E A hp t ht
  obtain ⟨Cf,Ef,Af,heq,hC0,hE0,hA0,hC,hE,hA⟩ :=
    full_representative α β γ δ η (fun _ => lam) c e a C E A hp
  have hpath : Threshold.IsPath α β γ δ η lam c e a Cf Ef Af :=
    ⟨hC0,hE0,hA0,hC,hE,hA⟩
  obtain ⟨hce,hee,hae⟩ := heq t ht
  rw [← hce,← hee,← hae]
  let D := |c|+|e-v|+|a-(1-v)|
  have hD0 : 0 ≤ D := by positivity
  change D < d*Rmax at hnear
  change |Cf t|+|Ef t-v|+|Af t-(1-v)| ≤ M*D*exp (-s*t)
  rcases hD0.lt_or_eq with hD | hD
  · let R := D/d
    have hR : 0 < R := div_pos hD hd
    have hRmax' : R ≤ Rmax := by
      dsimp [R]
      apply (div_le_iff₀ hd).2
      linarith
    have hdR : d*R = D := by
      rw [mul_comm]
      exact div_mul_cancel₀ D hd.ne'
    have hDR : D ≤ R := by
      rw [← hdR]
      have hh := mul_le_mul_of_nonneg_right hd1 hR.le
      linarith
    have hbR : R ≤ b*R := by
      have hh := mul_le_mul_of_nonneg_right (show 1≤b by linarith) hR.le
      linarith
    have hcR : c ≤ d*R := by
      rw [hdR]
      dsimp [D]
      linarith [le_abs_self c, abs_nonneg (e-v), abs_nonneg (a-(1-v))]
    have heR : |e-v| ≤ R := by
      have hh : |e-v| ≤ D := by dsimp [D]; linarith [abs_nonneg c,abs_nonneg (e-v),abs_nonneg (a-(1-v))]
      exact hh.trans hDR
    have haR : |a-(1-v)| ≤ b*R := by
      have hh : |a-(1-v)| ≤ D := by dsimp [D]; linarith [abs_nonneg c,abs_nonneg (e-v),abs_nonneg (a-(1-v))]
      exact hh.trans (hDR.trans hbR)
    have hh := upper_envelope α β γ δ η lam v b d R s c e a Cf Ef Af
      hα hβ hγ hδ hη hlam hv hv1 hrest hb hbv hd hd1 hbd hR
      ((mul_le_mul_of_nonneg_left hRmax' (by norm_num)).trans hRv)
      ((mul_le_mul_of_nonneg_left hRmax' hb0.le).trans hRb)
      ((mul_le_mul_of_nonneg_left hRmax' (by positivity)).trans hRm)
      hs hsm hse hsa hx hpath hcR heR haR t ht
    have hMR : M*D = (d+1+b)*R := by dsimp [M,R]; ring
    rw [hMR]; exact hh
  · have hDz : D = 0 := hD.symm
    have hc0 : c=0 := abs_eq_zero.mp (by dsimp [D] at hDz; linarith [abs_nonneg c,abs_nonneg (e-v),abs_nonneg (a-(1-v))])
    have he0 : e=v := by
      have hh : |e-v|=0 := by dsimp [D] at hDz; linarith [abs_nonneg c,abs_nonneg (e-v),abs_nonneg (a-(1-v))]
      exact sub_eq_zero.mp (abs_eq_zero.mp hh)
    have ha0 : a=1-v := by
      have hh : |a-(1-v)|=0 := by dsimp [D] at hDz; linarith [abs_nonneg c,abs_nonneg (e-v),abs_nonneg (a-(1-v))]
      exact sub_eq_zero.mp (abs_eq_zero.mp hh)
    have hrestpath : Threshold.IsPath α β γ δ η lam 0 v (1-v)
        (fun _ => 0) (fun _ => v) (fun _ => 1-v) := by
      refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
      · intro u hu; rw [hCrest]; exact hasDerivAt_const u _
      · intro u hu; rw [hErest]; exact hasDerivAt_const u _
      · intro u hu; rw [hArest]; exact hasDerivAt_const u _
    have hrestcube : Threshold.Cube 0 v (1-v) :=
      ⟨le_rfl, by norm_num, hv0.le, hv1.le, by linarith, by linarith⟩
    have hh := Threshold.paths_close α β γ δ η lam c e a 0 v (1-v) Cf Ef Af
      (fun _ => 0) (fun _ => v) (fun _ => 1-v) hα.le hγ.le hδ.le hη hL.le
      hpath hrestpath hx hrestcube t ht
    rw [hc0,he0,ha0,dist_self,zero_mul] at hh
    have hdist : dist ((Cf t,Ef t,Af t) : ℝ × ℝ × ℝ) (0,v,1-v) = 0 :=
      le_antisymm hh dist_nonneg
    have hvals := dist_eq_zero.mp hdist
    have h1 := congrArg Prod.fst hvals
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hvals
    have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hvals
    change Cf t=0 at h1
    change Ef t=v at h2
    change Af t=1-v at h3
    rw [h1,h2,h3,hDz]
    simp

/-- Subcritical force admits positive-C starts with different limits, not
just a trajectory on the invariant zero-C face. -/
theorem subcritical_distinct_outcomes (α β γ δ η lam : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η) (hlam : 0 < lam)
    (hbelow : lam < (if γ < α then (δ/β)*α*γ/(α+γ)^2 else δ/(4*β))) :
    ∃ v c : ℝ, 1/2 < v ∧ v < 1 ∧ δ*v*(1-v)=β*lam ∧ 0<c ∧ c≤1 ∧
      (∃ C E A, ForwardPath α β γ δ η (fun _ => lam) 1 0 1 C E A) ∧
      (∀ C E A, ForwardPath α β γ δ η (fun _ => lam) 1 0 1 C E A →
        Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((1,0,1) : ℝ × ℝ × ℝ))) ∧
      (∃ C E A, ForwardPath α β γ δ η (fun _ => lam) c v (1-v) C E A) ∧
      (∀ C E A, ForwardPath α β γ δ η (fun _ => lam) c v (1-v) C E A →
        Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((0,v,1-v) : ℝ × ℝ × ℝ))) := by
  obtain ⟨v,hv,hv1,hrest,_,_,_,_,r,M,s,hr,hM,hs,hnear⟩ :=
    vanature_local_exp α β γ δ η lam hα hβ hγ hδ hη hlam hbelow
  obtain ⟨_,_,_,r',M',s',hr',hM',hs',hnear'⟩ :=
    asis_local_exp α β γ δ η lam hα hβ hγ hδ hη hlam
  let c := min (r/2) (1/2)
  have hc : 0<c := lt_min (by positivity) (by norm_num)
  have hc1 : c≤1 := (min_le_right _ _).trans (by norm_num)
  have hcr : c<r := (min_le_left _ _).trans_lt (by linarith)
  have hbox : Threshold.Cube c v (1-v) :=
    ⟨hc.le,hc1,by linarith,hv1.le,by linarith,by linarith⟩
  obtain ⟨hex,hall⟩ := hnear c v (1-v) hbox (by simpa [abs_of_pos hc] using hcr)
  have hbox' : Threshold.Cube 1 0 1 :=
    ⟨by norm_num,le_rfl,le_rfl,by norm_num,by norm_num,le_rfl⟩
  obtain ⟨hex',hall'⟩ := hnear' 1 0 1 hbox' (by simpa using hr')
  refine ⟨v,c,hv,hv1,hrest,hc,hc1,hex',?_,hex,?_⟩
  · intro C E A hp
    have hh (t : ℝ) (ht : 0≤t) := hall' C E A hp t ht
    have hCl : Tendsto C atTop (𝓝 1) := by
      apply Threshold.tendsto_of_exp C 1 0 s' 0 (by norm_num) hs'
      intro t ht
      have h := hh t ht
      simp only [sub_self,abs_zero,add_zero,mul_zero] at h
      simp only [add_zero,zero_mul]
      linarith [abs_nonneg (E t),abs_nonneg (A t-1)]
    have hEl : Tendsto E atTop (𝓝 0) := by
      apply Threshold.tendsto_of_exp E 0 0 s' 0 (by norm_num) hs'
      intro t ht
      have h := hh t ht
      simp only [sub_self,abs_zero,add_zero,mul_zero] at h
      simp only [add_zero,sub_zero,zero_mul]
      linarith [abs_nonneg (C t-1),abs_nonneg (A t-1)]
    have hAl : Tendsto A atTop (𝓝 1) := by
      apply Threshold.tendsto_of_exp A 1 0 s' 0 (by norm_num) hs'
      intro t ht
      have h := hh t ht
      simp only [sub_self,abs_zero,add_zero,mul_zero] at h
      simp only [add_zero,zero_mul]
      linarith [abs_nonneg (C t-1),abs_nonneg (E t)]
    exact hCl.prodMk_nhds (hEl.prodMk_nhds hAl)
  · intro C E A hp
    have hh (t : ℝ) (ht : 0≤t) :
        |C t|+|E t-v|+|A t-(1-v)| ≤ M*c*exp (-s*t) := by
      simpa [abs_of_pos hc] using hall C E A hp t ht
    have hCl : Tendsto C atTop (𝓝 0) := by
      apply Threshold.tendsto_of_exp C 0 (M*c) s 0 (mul_pos hM hc).le hs
      intro t ht
      simp only [add_zero,sub_zero]
      linarith [hh t ht,abs_nonneg (E t-v),abs_nonneg (A t-(1-v))]
    have hEl : Tendsto E atTop (𝓝 v) := by
      apply Threshold.tendsto_of_exp E v (M*c) s 0 (mul_pos hM hc).le hs
      intro t ht
      simp only [add_zero]
      linarith [hh t ht,abs_nonneg (C t),abs_nonneg (A t-(1-v))]
    have hAl : Tendsto A atTop (𝓝 (1-v)) := by
      apply Threshold.tendsto_of_exp A (1-v) (M*c) s 0 (mul_pos hM hc).le hs
      intro t ht
      simp only [add_zero]
      linarith [hh t ht,abs_nonneg (C t),abs_nonneg (E t-v)]
    exact hCl.prodMk_nhds (hEl.prodMk_nhds hAl)

/-- The four recorded assertions of the published single-cell Theorem 3,
including nonvacuity and the initial-state dependence in assertion four. -/
theorem claim002_theorem3 (α β γ δ η : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η) :
    (∀ lam : ℝ, 0<lam →
      Return.exoC α γ 1 0 1 = 0 ∧ Return.exoE β δ lam 0 1 = 0 ∧ Return.exoA η 1 0 1 = 0 ∧
    ∃ r M s : ℝ, 0 < r ∧ 0 < M ∧ 0 < s ∧
      ∀ c e a, Threshold.Cube c e a → |c - 1| + |e| + |a - 1| < r →
        (∃ C E A, ForwardPath α β γ δ η (fun _ => lam) c e a C E A) ∧
        ∀ C E A, ForwardPath α β γ δ η (fun _ => lam) c e a C E A →
          ∀ t, 0 ≤ t →
            |C t - 1| + |E t| + |A t - 1| ≤
              M * (|c - 1| + |e| + |a - 1|) * exp (-s * t)) ∧
    (∀ lam c e a : ℝ, (if γ < α then (δ/β)*α*γ/(α+γ)^2 else δ/(4*β)) < lam → Threshold.Cube c e a → 0<c →
      (∃ C E A, ForwardPath α β γ δ η (fun _ => lam) c e a C E A) ∧
    ∀ C E A, ForwardPath α β γ δ η (fun _ => lam) c e a C E A →
      Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((1,0,1) : ℝ × ℝ × ℝ))) ∧
    (∀ (lam0 c e a : ℝ) (lam : ℝ → ℝ), δ/4 < β*lam0 → ContinuousOn lam (Ici 0) → (∀ t, 0≤t → lam0≤lam t) → Threshold.Cube c e a → 0<c →
      (∃ C E A, ForwardPath α β γ δ η lam c e a C E A) ∧
    ∀ C E A, ForwardPath α β γ δ η lam c e a C E A →
      Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((1,0,1) : ℝ × ℝ × ℝ))) ∧
    ((∀ lam : ℝ, 0<lam → lam < (if γ < α then (δ/β)*α*γ/(α+γ)^2 else δ/(4*β)) →
      ∃ v : ℝ, 1/2 < v ∧ v < 1 ∧ δ*v*(1-v)=β*lam ∧
      (∀ u : ℝ, δ*u*(1-u)=β*lam → u≤v) ∧
      Return.exoC α γ 0 v (1-v)=0 ∧ Return.exoE β δ lam v (1-v)=0 ∧
      Return.exoA η 0 v (1-v)=0 ∧
      ∃ r M s : ℝ, 0 < r ∧ 0 < M ∧ 0 < s ∧
        ∀ c e a, Threshold.Cube c e a → |c|+|e-v|+|a-(1-v)| < r →
          (∃ C E A, ForwardPath α β γ δ η (fun _ => lam) c e a C E A) ∧
          ∀ C E A, ForwardPath α β γ δ η (fun _ => lam) c e a C E A →
            ∀ t, 0 ≤ t →
              |C t|+|E t-v|+|A t-(1-v)| ≤
                M*(|c|+|e-v|+|a-(1-v)|)*exp (-s*t)) ∧
    (∀ lam : ℝ, 0<lam → lam < (if γ < α then (δ/β)*α*γ/(α+γ)^2 else δ/(4*β)) →
      ∃ v c : ℝ, 1/2 < v ∧ v < 1 ∧ δ*v*(1-v)=β*lam ∧ 0<c ∧ c≤1 ∧
      (∃ C E A, ForwardPath α β γ δ η (fun _ => lam) 1 0 1 C E A) ∧
      (∀ C E A, ForwardPath α β γ δ η (fun _ => lam) 1 0 1 C E A →
        Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((1,0,1) : ℝ × ℝ × ℝ))) ∧
      (∃ C E A, ForwardPath α β γ δ η (fun _ => lam) c v (1-v) C E A) ∧
      (∀ C E A, ForwardPath α β γ δ η (fun _ => lam) c v (1-v) C E A →
        Tendsto (fun t => (C t,E t,A t)) atTop (𝓝 ((0,v,1-v) : ℝ × ℝ × ℝ))))) := by
  exact ⟨fun lam h => asis_local_exp α β γ δ η lam hα hβ hγ hδ hη h,
    fun lam c e a h hx hc => supercritical_return α β γ δ η lam c e a hα hβ hγ hδ hη h hx hc,
    fun lam0 c e a lam h hl hh hx hc => moving_force_return α β γ δ η lam0 c e a lam hα hβ hγ hδ hη h hl hh hx hc,
    fun lam h hb => vanature_local_exp α β γ δ η lam hα hβ hγ hδ hη h hb,
    fun lam h hb => subcritical_distinct_outcomes α β γ δ η lam hα hβ hγ hδ hη h hb⟩

end Claim002
