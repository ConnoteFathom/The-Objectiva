import Return
import PathExists
import Lasting
import Confinite

/-!
# Networks come home whenever one self would

`Confinite.lean` proved Theorem 3 for networks (every respective comes home) when the
force beats δ/4. One self comes home for every force above λc (`Return.global_between`)
and, when α > γ, at exactly λc (`Lasting.home_at_lc`). This file carries both to
networks, for any number of respectives, any shares m i j ≥ 0 and any restoration
strength κᵣ ≥ 0:

* `barrierF`, `barrierF_weak`: the barrier argument for any finite set of margins.
* `net_order_kept`: Kamke's order (C up, E down, A up) is kept by the network equations,
  respective by respective: restoration only pulls a hold toward higher holds.
* `net_diag`: a single self's path, copied to every respective, is a network path
  (restoration adds nothing when all holds are equal).
* `single_close`: a single path with the exponential bound ends as close to Asis as
  wished.
* `net_home_of_single`: so if every single path that starts below the whole network
  (lowest hold, E = 1, A = 0) comes home, the network does too: it is squeezed between
  that path and Asis.
* `net_home_above`, `net_home_at_lc`: Theorem 3 for networks above λc, and at exactly λc
  when α > γ, for every start where each respective holds something.
-/

namespace NetHome

open Real Return Confinite

variable {n : ℕ}

/-- The barrier argument for any finite set of margins: margins that start above 0, and
that are pushed up whenever one of them touches 0 while all are at least 0, stay above 0. -/
theorem barrierF {ι : Type*} [Finite ι] (g g' : ι → ℝ → ℝ)
    (hd : ∀ i t, 0 ≤ t → HasDerivAt (g i) (g' i t) t) (h0 : ∀ i, 0 < g i 0)
    (hpush : ∀ t, 0 ≤ t → (∀ i, 0 ≤ g i t) → ∀ i, g i t = 0 → 0 < g' i t)
    (t1 : ℝ) (ht1 : 0 ≤ t1) : ∀ i, 0 < g i t1 := by
  have hc : ∀ i, ContinuousOn (g i) (Set.Ici 0) :=
    fun i t ht => (hd i t ht).continuousAt.continuousWithinAt
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj⟩ := hcon
  set S : Set ℝ := ⋃ i, Set.Icc 0 t1 ∩ (g i) ⁻¹' Set.Iic 0 with hS
  have hSc : IsClosed S := isClosed_iUnion_of_finite fun i =>
    ((hc i).mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨t1, Set.mem_iUnion.2 ⟨j, ⟨ht1, le_rfl⟩, hj⟩⟩
  have hSb : BddBelow S := ⟨0, fun t ht => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
    exact hi.1.1⟩
  have hτS : sInf S ∈ S := hSc.csInf_mem hSne hSb
  set τ := sInf S
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hτS
  have hτ0 : 0 ≤ τ := hk.1.1
  have hbefore : ∀ s, 0 ≤ s → s < τ → ∀ i, 0 < g i s := by
    intro s hs hsτ i
    by_contra h
    push Not at h
    have hmem : s ∈ S := Set.mem_iUnion.2 ⟨i, ⟨hs, hsτ.le.trans hk.1.2⟩, h⟩
    exact absurd (csInf_le hSb hmem) (not_le.2 hsτ)
  have hat : ∀ i, 0 ≤ g i τ := fun i =>
    first_touch_nonneg (g i) (hc i) (h0 i) τ hτ0 (fun s hs hst => hbefore s hs hst i)
  have hτpos : 0 < τ := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : g k 0 ≤ 0 := by
        have := hk.2
        rw [← h] at this
        exact this
      exact absurd hz (not_le.2 (h0 k))
  have hz : g k τ = 0 := le_antisymm hk.2 (hat k)
  exact touch_contra (g k) _ τ (hd k τ hτ0) (hpush τ hτ0 hat k hz) hz hτpos
    (fun s hs hst => hbefore s hs hst k)

/-- The weak barrier for any finite set of margins: margins that start at least 0, and
whose rate is at least −L·d whenever one of them is at −d while all are at least −d,
stay at least 0. -/
theorem barrierF_weak {ι : Type*} [Finite ι] (g g' : ι → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ i t, 0 ≤ t → HasDerivAt (g i) (g' i t) t) (h0 : ∀ i, 0 ≤ g i 0)
    (hpush : ∀ t, 0 ≤ t → ∀ d, 0 < d → (∀ i, -d ≤ g i t) → ∀ i, g i t = -d →
      -(L * d) ≤ g' i t)
    (t1 : ℝ) (ht1 : 0 ≤ t1) : ∀ i, 0 ≤ g i t1 := by
  have hlin : ∀ t, HasDerivAt (fun x => (L + 1) * x) (L + 1) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (L + 1)
  have key : ∀ ε, 0 < ε → ∀ i, 0 < g i t1 + ε * exp ((L + 1) * t1) := by
    intro ε hε
    have hexp : ∀ t, HasDerivAt (fun x => ε * exp ((L + 1) * x))
        (ε * (exp ((L + 1) * t) * (L + 1))) t := fun t => ((hlin t).exp).const_mul ε
    refine barrierF (fun i t => g i t + ε * exp ((L + 1) * t))
      (fun i t => g' i t + ε * (exp ((L + 1) * t) * (L + 1)))
      (fun i t ht => (hd i t ht).add (hexp t)) (fun i => ?_) ?_ t1 ht1
    · simp only [mul_zero, exp_zero, mul_one]
      linarith [h0 i]
    · intro t ht hall i hz
      have hdpos : 0 < ε * exp ((L + 1) * t) := mul_pos hε (exp_pos _)
      have h := hpush t ht _ hdpos (fun j => by linarith [hall j]) i (by linarith)
      have hLd : 0 ≤ L * (ε * exp ((L + 1) * t)) := mul_nonneg hL hdpos.le
      nlinarith
  intro i
  by_contra h
  push Not at h
  have he : (-g i t1 * exp (-((L + 1) * t1))) * exp ((L + 1) * t1) = -g i t1 := by
    rw [mul_assoc, ← Real.exp_add]
    simp
  have h' := key (-g i t1 * exp (-((L + 1) * t1))) (mul_pos (by linarith) (exp_pos _)) i
  rw [he] at h'
  linarith

/-- Restoration compares holds: the gap in the pulls is the shares times the gaps. -/
theorem restore_gap (κr : ℝ) (m : Fin n → Fin n → ℝ) (C₁ C₂ : Fin n → ℝ) (i : Fin n) :
    restore κr m C₂ i - restore κr m C₁ i
      = κr * ∑ j, m i j * ((C₂ j - C₁ j) - (C₂ i - C₁ i)) := by
  simp only [restore, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- KAMKE'S ORDER FOR NETWORKS: two network paths in the cube that start in the order
(C up, E down, A up), respective by respective, stay in it. -/
theorem net_order_kept (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C₁ E₁ A₁ C₂ E₂ A₂ : Fin n → ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP₁ : NetPath α β γ δ η lam κr m C₁ E₁ A₁) (hP₂ : NetPath α β γ δ η lam κr m C₂ E₂ A₂)
    (hw₁ : ∀ i t, 0 ≤ t → 0 ≤ E₁ i t ∧ E₁ i t ≤ 1 ∧ 0 ≤ A₁ i t ∧ A₁ i t ≤ 1)
    (hw₂ : ∀ i t, 0 ≤ t → 0 ≤ C₂ i t ∧ C₂ i t ≤ 1 ∧ 0 ≤ A₂ i t ∧ A₂ i t ≤ 1)
    (hoC : ∀ i, C₁ i 0 ≤ C₂ i 0) (hoE : ∀ i, E₂ i 0 ≤ E₁ i 0) (hoA : ∀ i, A₁ i 0 ≤ A₂ i 0) :
    ∀ t, 0 ≤ t → ∀ i, C₁ i t ≤ C₂ i t ∧ E₂ i t ≤ E₁ i t ∧ A₁ i t ≤ A₂ i t := by
  set N₁ : ℝ → Fin n → ℝ := fun t i =>
    netC α γ κr m (fun j => C₁ j t) (fun j => E₁ j t) (fun j => A₁ j t) i
  set N₂ : ℝ → Fin n → ℝ := fun t i =>
    netC α γ κr m (fun j => C₂ j t) (fun j => E₂ j t) (fun j => A₂ j t) i
  let g : Fin n ⊕ Fin n ⊕ Fin n → ℝ → ℝ :=
    Sum.elim (fun i t => C₂ i t - C₁ i t)
      (Sum.elim (fun i t => E₁ i t - E₂ i t) (fun i t => A₂ i t - A₁ i t))
  let g' : Fin n ⊕ Fin n ⊕ Fin n → ℝ → ℝ :=
    Sum.elim (fun i t => N₂ t i - N₁ t i)
      (Sum.elim (fun i t => exoE β δ lam (E₁ i t) (A₁ i t) - exoE β δ lam (E₂ i t) (A₂ i t))
        (fun i t => exoA η (C₂ i t) (E₂ i t) (A₂ i t) - exoA η (C₁ i t) (E₁ i t) (A₁ i t)))
  have hL : 0 ≤ 2 * α + γ + 2 * δ + η := by linarith
  have hb := barrierF_weak g g' (2 * α + γ + 2 * δ + η) hL ?_ ?_ ?_
  · intro t ht i
    have h1 := hb t ht (Sum.inl i)
    have h2 := hb t ht (Sum.inr (Sum.inl i))
    have h3 := hb t ht (Sum.inr (Sum.inr i))
    simp only [g, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro (i | i | i) t ht
    · exact (hP₂ i t ht).1.sub (hP₁ i t ht).1
    · exact (hP₁ i t ht).2.1.sub (hP₂ i t ht).2.1
    · exact (hP₂ i t ht).2.2.sub (hP₁ i t ht).2.2
  · rintro (i | i | i)
    · simp only [g, Sum.elim_inl]
      linarith [hoC i]
    · simp only [g, Sum.elim_inl, Sum.elim_inr]
      linarith [hoE i]
    · simp only [g, Sum.elim_inr]
      linarith [hoA i]
  · intro t ht d hd hall
    have hC : ∀ j, -d ≤ C₂ j t - C₁ j t := fun j => hall (Sum.inl j)
    have hE : ∀ j, -d ≤ E₁ j t - E₂ j t := fun j => hall (Sum.inr (Sum.inl j))
    have hA : ∀ j, -d ≤ A₂ j t - A₁ j t := fun j => hall (Sum.inr (Sum.inr j))
    have hαd := mul_nonneg hα hd.le
    have hγd := mul_nonneg hγ hd.le
    have hδd := mul_nonneg hδ hd.le
    have hηd := mul_nonneg hη.le hd.le
    rintro (i | i | i) hz
    · simp only [g, g', Sum.elim_inl] at hz ⊢
      obtain ⟨hE₁n, hE₁1, hA₁n, hA₁1⟩ := hw₁ i t ht
      obtain ⟨hC₂n, hC₂1, _, _⟩ := hw₂ i t ht
      have k := kamke_C α γ (C₁ i t) (E₁ i t) (A₁ i t) (C₂ i t) (E₂ i t) (A₂ i t) d hα hγ hd
        hC₂n hC₂1 hE₁n hA₁n hA₁1 (hE i) (hA i) hz
      have hr : 0 ≤ restore κr m (fun j => C₂ j t) i - restore κr m (fun j => C₁ j t) i := by
        rw [restore_gap]
        refine mul_nonneg hκ (Finset.sum_nonneg fun j _ => mul_nonneg (hm0 i j) ?_)
        linarith [hC j]
      simp only [N₁, N₂, netC]
      linarith
    · simp only [g, g', Sum.elim_inl, Sum.elim_inr] at hz ⊢
      obtain ⟨hE₁n, hE₁1, _, _⟩ := hw₁ i t ht
      obtain ⟨_, _, hA₂n, hA₂1⟩ := hw₂ i t ht
      have k := kamke_E β δ lam (E₁ i t) (A₁ i t) (E₂ i t) (A₂ i t) d hδ hβlam hd hE₁n hE₁1
        hA₂n hA₂1 (hA i) hz
      linarith
    · simp only [g, g', Sum.elim_inr] at hz ⊢
      have k := kamke_A η (C₁ i t) (E₁ i t) (A₁ i t) (C₂ i t) (E₂ i t) (A₂ i t) d hη hd
        (hC i) (hE i) hz
      linarith

/-- A single self's path, copied to every respective, is a network path: with all holds
equal, restoration adds nothing. -/
theorem net_diag (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : ℝ → ℝ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t) :
    NetPath α β γ δ η lam κr m (fun _ => C) (fun _ => E) (fun _ => A) := by
  intro i t ht
  refine ⟨?_, hE t ht, hA t ht⟩
  have h0 : restore κr m (fun _ => C t) i = 0 := restore_equal κr (C t) m i
  simp only [netC, h0, add_zero]
  exact hC t ht

/-- A single path in the cube with the exponential bound of `Return.global_between` ends
as close to Asis as wished: for any c < 1, from some time on C > c, 1 − A < 1 − c and
E < 1 − c. -/
theorem single_close (β δ lam : ℝ) (C E A : ℝ → ℝ) (hδ : 0 ≤ δ) (hL : 0 < β * lam)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hb : ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
        ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t))
    (c : ℝ) (hc : c < 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → c < C t ∧ 1 - A t < 1 - c ∧ E t < 1 - c := by
  obtain ⟨s, K, T, hs, hK, hT, hdec⟩ := hb
  set W0 := (1 - C T) + K * E T + (1 - A T) with hW0
  have hW0n : 0 ≤ W0 := by
    obtain ⟨_, h2, h3, _, _, h6⟩ := hw T hT
    nlinarith [mul_nonneg hK h3]
  set ε := min (1 - c) (β * lam / (2 * (δ + 1))) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
  have hε1 : ε ≤ 1 - c := min_le_left _ _
  have hε2 : ε ≤ β * lam / (2 * (δ + 1)) := min_le_right _ _
  obtain ⟨T1, hT1, hsmall⟩ := eventually_below W0 s ε hW0n hs hε0
  -- from T + T1 on, both 1 − C and 1 − A are below ε
  have hnear : ∀ t, T + T1 ≤ t → 1 - C t < ε ∧ 1 - A t < ε := by
    intro t ht
    have h := hdec (t - T) (by linarith)
    rw [show t - T + T = t by ring] at h
    have h2 := hsmall (t - T) (by linarith)
    obtain ⟨_, hC1, hEn, _, _, hA1⟩ := hw t (by linarith)
    have hKE := mul_nonneg hK hEn
    constructor <;> linarith
  -- then the outside word fades below e = min (1 − c) 1
  set e := min (1 - c) 1 with he
  have he0 : 0 < e := lt_min (by linarith) one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have hgap : δ * (1 - (1 - ε)) * (1 - e) < β * lam := by
    have h1e : 0 ≤ 1 - e := by linarith
    have h1 : δ * ε * (1 - e) ≤ δ * ε := by
      have := mul_nonneg hδ hε0.le
      nlinarith
    have h2 : δ * ε ≤ δ * (β * lam / (2 * (δ + 1))) := mul_le_mul_of_nonneg_left hε2 hδ
    have h3 : δ * (β * lam / (2 * (δ + 1))) < β * lam := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    have : δ * (1 - (1 - ε)) * (1 - e) = δ * ε * (1 - e) := by ring
    linarith
  obtain ⟨T2, hT2, hEsmall⟩ := e_down β δ lam (1 - ε) e (T + T1) E A hδ (by linarith) he0 he1
    hgap hE (fun t ht => ⟨(hw t ht).2.2.1, (hw t ht).2.2.2.2.2⟩)
    (fun t ht => by linarith [(hnear t ht).2])
  refine ⟨T2, by linarith, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hnear t (by linarith)
  refine ⟨by linarith, by linarith, ?_⟩
  have := hEsmall t ht
  have : e ≤ 1 - c := min_le_left _ _
  linarith

/-- THE NETWORK IS SQUEEZED HOME: if every single path that starts at (c₀, 1, 0) with
c₀ > 0 has the exponential bound, then every network path where each respective starts
with some hold ends as close to Asis as wished, every respective at once. -/
theorem net_home_of_single (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hsingle : ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 → ∀ Cs Es As : ℝ → ℝ, Cs 0 = c₀ → Es 0 = 1 →
      As 0 = 0 →
      (∀ t, 0 ≤ t → HasDerivAt Cs (exoC α γ (Cs t) (Es t) (As t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt Es (exoE β δ lam (Es t) (As t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt As (exoA η (Cs t) (Es t) (As t)) t) →
      ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
        (1 - Cs (t + T)) + K * Es (t + T) + (1 - As (t + T))
          ≤ ((1 - Cs T) + K * Es T + (1 - As T)) * exp (-s * t))
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 < C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (c : ℝ) (hc : c < 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ i,
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨0, le_rfl, fun t _ i => (IsEmpty.false i).elim⟩
  -- the lowest hold at the start
  set c₀ := Finset.univ.inf' Finset.univ_nonempty (fun i => C i 0) with hc₀
  have hc₀le : ∀ i, c₀ ≤ C i 0 := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => C i 0)
  have hc₀pos : 0 < c₀ := by rw [hc₀, hi₀]; exact h0 i₀
  have hc₀1 : c₀ ≤ 1 := by rw [hc₀, hi₀]; exact hC10 i₀
  -- the single path from (c₀, 1, 0)
  obtain ⟨Cs, Es, As, hCs0, hEs0, hAs0, hCs, hEs, hAs, hws⟩ :=
    PathExists.path_exists α β γ δ η lam c₀ 1 0 hα hγ hδ hη.le hL.le hc₀pos.le hc₀1
      zero_le_one le_rfl le_rfl zero_le_one
  have hb := hsingle c₀ hc₀pos hc₀1 Cs Es As hCs0 hEs0 hAs0 hCs hEs hAs
  obtain ⟨T, hT, hclose⟩ := single_close β δ lam Cs Es As hδ hL hEs hws hb c hc
  -- the network stays above it
  have hwN := net_walls α β γ δ η lam κr m C E A hκ hm0 hη hL.le hP h0 hE0 hE10 hA00 hA10
  have hle1 := net_c_le_one α β γ δ η lam κr m C E A hα hγ hκ hm0 hη hL.le hP
    (fun i => (h0 i).le) hC10 hE0 hE10 hA00 hA10
  have hord := net_order_kept α β γ δ η lam κr m (fun _ => Cs) (fun _ => Es) (fun _ => As)
    C E A hα hγ hδ hη hL.le hκ hm0 (net_diag α β γ δ η lam κr m Cs Es As hCs hEs hAs) hP
    (fun _ t ht => ⟨(hws t ht).2.2.1, (hws t ht).2.2.2.1, (hws t ht).2.2.2.2.1,
      (hws t ht).2.2.2.2.2⟩)
    (fun i t ht => ⟨(hwN i t ht).1.le, hle1 i t ht, (hwN i t ht).2.2.2.1,
      (hwN i t ht).2.2.2.2⟩)
    (fun i => by simp only [hCs0]; exact hc₀le i) (fun i => by simp only [hEs0]; exact hE10 i)
    (fun i => by simp only [hAs0]; exact hA00 i)
  refine ⟨T, hT, fun t ht i => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hclose t ht
  obtain ⟨o1, o2, o3⟩ := hord t (by linarith) i
  have hEn := (hwN i t (by linarith)).2.1
  exact ⟨by linarith, hle1 i t (by linarith), by linarith, by linarith⟩

/-- THEOREM 3 FOR NETWORKS ABOVE λc: under the conditions of `Return.global_between`
(any force above λc, and above δ/4 when α ≤ γ), every network where each respective
starts with some hold comes home, whatever the shares and the restoration strength. -/
theorem net_home_above (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam)) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 < C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (c : ℝ) (hc : c < 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ i,
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c :=
  net_home_of_single α β γ δ η lam κr m C E A hα.le hγ hδ hη hL hκ hm0
    (fun c₀ hc₀ hc₀1 Cs Es As hCs0 hEs0 hAs0 hCs hEs hAs =>
      global_between α β γ δ η lam Cs Es As hα hγ hδ hη hL hno hq hCs hEs hAs
        (by rw [hEs0]; exact zero_le_one) (by rw [hEs0]) (by rw [hCs0]; exact hc₀)
        (by rw [hCs0]; exact hc₀1) (by rw [hAs0]) (by rw [hAs0]; exact zero_le_one))
    hP h0 hC10 hE0 hE10 hA00 hA10 c hc

/-- THEOREM 3 FOR NETWORKS AT EXACTLY λc (α > γ): every network where each respective
starts with some hold comes home. -/
theorem net_home_at_lc (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α) (hδ : 0 < δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hlc : β * lam * (α + γ) ^ 2 = δ * α * γ)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 < C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (c : ℝ) (hc : c < 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ i,
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c :=
  net_home_of_single α β γ δ η lam κr m C E A hα.le hγ.le hδ.le hη hL hκ hm0
    (fun c₀ hc₀ hc₀1 Cs Es As hCs0 hEs0 hAs0 hCs hEs hAs =>
      Lasting.home_at_lc α β γ δ η lam Cs Es As hα hγ hαγ hδ hη hL hlc hCs hEs hAs
        (by rw [hEs0]; exact zero_le_one) (by rw [hEs0]) (by rw [hCs0]; exact hc₀)
        (by rw [hCs0]; exact hc₀1) (by rw [hAs0]) (by rw [hAs0]; exact zero_le_one))
    hP h0 hC10 hE0 hE10 hA00 hA10 c hc

end NetHome
