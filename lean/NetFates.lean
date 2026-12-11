import Return
import PathExists
import Lasting
import Confinite
import NetHome

/-!
# Groups where some selves have let go: the three fates

`NetHome.lean` proved that a network comes home for every force above λc (and at λc
when α > γ) when every respective starts with some hold. `Confinite.lean` allowed holds
that start at 0 (past selves), but only for βλ > δ/4 and only when every respective is
linked to a living one. This file drops both conditions: any start in the cube, any
shares m i j ≥ 0 (one-way shares allowed), any restoration strength κᵣ > 0, and every
force where one self comes home.

Shares point the way restoration pulls: respective i is pulled toward j when m i j > 0.
A *chain* from i to j is a run of such links (`Chain`); i is *reached* when a chain
leads from i to a respective alive at the start (`Reached`), *lost* when none does
(`Lost`), and *clear* when everything i has a chain to is reached (`Clear`).

* `lost_closed`, `lost_start`, `lost_stays`: a lost respective starts at 0 and stays at
  exactly 0 for good, with one-way shares too (no symmetry needed, unlike
  `Confinite.lost_group_stays`); its outside word and wholeness follow one self's
  equations on the let-go face (`lost_single`), and above δ/4 it ends at (0, 0, 1)
  (`lost_ends_dir`).
* `ceiling`, `drag`, `drag_chain`: a respective with a chain to a lost one is held back
  for good: from some time on its hold stays below a fixed c < 1, so it never comes
  home: restoration keeps pulling it toward the lost one's 0. If every link it has
  leads to a lost one and that pull, κᵣ Σ_k m i k, beats α, it is dragged all the way
  down to let go, at least like e^(−(κᵣ Σ_k m i k − α) t) (`drag_out`, `drag_out_zero`).
* `order_sub`, `home_sub`: Kamke's order and the squeeze of `NetHome` on any part of
  the network that is closed under links (no link leads out of it).
* `home_clear`, `home_clear_above`, `home_clear_at_lc`: a clear respective comes home.
* THE THREE FATES (`three_fates`, `three_fates_above`, `three_fates_at_lc`): every
  respective is exactly one of lost (its hold is 0 for good), clear (it comes home), or
  reached but with a chain to a lost one (alive at every moment after the start, never
  home; held partway or dragged toward let go). `fates_disjoint`: no respective is two of them.
* `sym_clear`, `two_fates_above`, `two_fates_at_lc`: with shares that go both ways (as
  in the paper, where m is mutual information), the third fate is impossible: every
  respective either stays lost or comes home.
* `all_reached_above`, `all_reached_at_lc`: if every respective is reached, the whole
  network comes home, past selves included, at every force where one self does.
* `no_restore`, `no_restore_above`, `no_restore_at_lc`: with no restoration (κᵣ = 0)
  each respective is one self: home if it starts with a hold, at 0 for good if not.
-/

namespace NetFates

open Real Return Confinite NetHome

variable {n : ℕ}

/-! ## Chains, reached, lost, clear -/

/-- A chain of shares from i to j (i to itself is a chain with no links). -/
def Chain (m : Fin n → Fin n → ℝ) (i j : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => 0 < m a b) i j

/-- Reached: a chain leads from i to a respective alive at the start. -/
def Reached (m : Fin n → Fin n → ℝ) (C0 : Fin n → ℝ) (i : Fin n) : Prop :=
  ∃ j, Chain m i j ∧ 0 < C0 j

/-- Lost: no chain leads from i to anyone alive at the start. -/
def Lost (m : Fin n → Fin n → ℝ) (C0 : Fin n → ℝ) (i : Fin n) : Prop :=
  ¬ Reached m C0 i

/-- Clear: every respective i has a chain to is reached. -/
def Clear (m : Fin n → Fin n → ℝ) (C0 : Fin n → ℝ) (i : Fin n) : Prop :=
  ∀ j, Chain m i j → Reached m C0 j

/-- A link out of a lost respective leads to a lost respective. -/
theorem lost_closed (m : Fin n → Fin n → ℝ) (C0 : Fin n → ℝ) (i j : Fin n)
    (hi : Lost m C0 i) (hij : 0 < m i j) : Lost m C0 j := by
  rintro ⟨k, hk, hk0⟩
  exact hi ⟨k, Relation.ReflTransGen.head hij hk, hk0⟩

/-- A lost respective holds nothing at the start. -/
theorem lost_start (m : Fin n → Fin n → ℝ) (C0 : Fin n → ℝ) (i : Fin n)
    (hi : Lost m C0 i) : C0 i ≤ 0 := by
  by_contra h
  push Not at h
  exact hi ⟨i, Relation.ReflTransGen.refl, h⟩

/-- A clear respective is reached. -/
theorem clear_reached (m : Fin n → Fin n → ℝ) (C0 : Fin n → ℝ) (i : Fin n)
    (hi : Clear m C0 i) : Reached m C0 i :=
  hi i Relation.ReflTransGen.refl

/-- With shares that go both ways, every reached respective is clear. -/
theorem sym_clear (m : Fin n → Fin n → ℝ) (C0 : Fin n → ℝ) (hm : ∀ a b, m a b = m b a)
    (i : Fin n) (hi : Reached m C0 i) : Clear m C0 i := by
  intro j hij
  obtain ⟨k, hik, hk⟩ := hi
  have hji : Chain m j i := by
    unfold Chain at hij ⊢
    induction hij with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (by rw [hm]; exact hbc) ih
  exact ⟨k, hji.trans hik, hk⟩

/-- No respective has two fates: lost and reached exclude each other, and so do clear and
a chain to a lost respective. -/
theorem fates_disjoint (m : Fin n → Fin n → ℝ) (C0 : Fin n → ℝ) (i : Fin n) :
    ¬ (Lost m C0 i ∧ Reached m C0 i) ∧
    ¬ (Clear m C0 i ∧ ∃ j, Chain m i j ∧ Lost m C0 j) := by
  refine ⟨fun h => h.1 h.2, ?_⟩
  rintro ⟨hc, j, hij, hj⟩
  exact hj (hc j hij)

/-! ## Lost respectives stay lost -/

/-- TOTAL LOSS WITH ONE-WAY SHARES: a lost respective keeps its hold at exactly 0 for
good. Every link out of a lost respective leads to a lost one, so the lost respectives'
total hold V grows at most at a fixed rate times itself, and it starts at 0. -/
theorem lost_stays (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hη : 0 < η)
    (hβlam : 0 ≤ β * lam) (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) :
    ∀ i, Lost m (fun j => C j 0) i → ∀ t, 0 ≤ t → C i t = 0 := by
  classical
  have hw := net_walls0 α β γ δ η lam κr m C E A hκ hm0 hη hβlam hP h0 hE0 hE10 hA00 hA10
  set S : Finset (Fin n) := Finset.univ.filter (fun i => Lost m (fun j => C j 0) i) with hS
  have hmemS : ∀ i, i ∈ S ↔ Lost m (fun j => C j 0) i := fun i => by simp [hS]
  set Mx : ℝ := ∑ a, ∑ b, m a b with hMxdef
  have hMx : 0 ≤ Mx := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hm0 a b))
  have hmle : ∀ a b, m a b ≤ Mx := fun a b => by
    have h1 : m a b ≤ ∑ b', m a b' :=
      Finset.single_le_sum (f := fun b' => m a b') (fun b' _ => hm0 a b') (Finset.mem_univ b)
    have h2 : ∑ b', m a b' ≤ Mx :=
      Finset.single_le_sum (f := fun a' => ∑ b', m a' b')
        (fun a' _ => Finset.sum_nonneg (fun b' _ => hm0 a' b')) (Finset.mem_univ a)
    linarith
  -- one lost hold grows at most at rate α, plus what it draws from the lost group
  have hrate : ∀ i ∈ S, ∀ s, 0 ≤ s →
      netC α γ κr m (fun j => C j s) (fun j => E j s) (fun j => A j s) i
        ≤ α * C i s + κr * Mx * ∑ j ∈ S, C j s := by
    intro i hi s hs
    obtain ⟨hCi, hEi, _, hAi, hA1⟩ := hw i s hs
    have hex : exoC α γ (C i s) (E i s) (A i s) ≤ α * C i s := by
      unfold exoC
      nlinarith [mul_nonneg (mul_nonneg hα hAi) (mul_nonneg hCi hCi),
        mul_nonneg (mul_nonneg hα hCi) (sub_nonneg.2 hA1), mul_nonneg (mul_nonneg hγ hEi) hCi]
    have h1 : ∑ j, m i j * (C j s - C i s) ≤ ∑ j, m i j * C j s :=
      Finset.sum_le_sum (fun j _ => by nlinarith [mul_nonneg (hm0 i j) hCi])
    have h2 : ∑ j, m i j * C j s = ∑ j ∈ S, m i j * C j s := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      have hnot : ¬ 0 < m i j := fun hpos =>
        hj ((hmemS j).2 (lost_closed m _ i j ((hmemS i).1 hi) hpos))
      rw [le_antisymm (not_lt.1 hnot) (hm0 i j), zero_mul]
    have h3 : ∑ j ∈ S, m i j * C j s ≤ ∑ j ∈ S, Mx * C j s :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hmle i j) (hw j s hs).1)
    rw [← Finset.mul_sum] at h3
    have hres : restore κr m (fun j => C j s) i ≤ κr * Mx * ∑ j ∈ S, C j s := by
      unfold restore
      have := mul_le_mul_of_nonneg_left (show ∑ j, m i j * (C j s - C i s)
        ≤ Mx * ∑ j ∈ S, C j s by linarith) hκ
      linarith [this, show κr * (Mx * ∑ j ∈ S, C j s) = κr * Mx * ∑ j ∈ S, C j s by ring]
    simp only [netC]
    linarith
  set K : ℝ := α + κr * Mx * n with hK
  have hsum : ∀ s, 0 ≤ s →
      ∑ i ∈ S, netC α γ κr m (fun j => C j s) (fun j => E j s) (fun j => A j s) i
        ≤ K * ∑ i ∈ S, C i s := by
    intro s hs
    have h := Finset.sum_le_sum (fun i hi => hrate i hi s hs)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    have hcard : (S.card : ℝ) ≤ n := by
      have := Finset.card_le_univ S
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hV : 0 ≤ ∑ j ∈ S, C j s := Finset.sum_nonneg (fun j _ => (hw j s hs).1)
    have hq : 0 ≤ κr * Mx * ∑ j ∈ S, C j s := mul_nonneg (mul_nonneg hκ hMx) hV
    have hc2 := mul_le_mul_of_nonneg_right hcard hq
    rw [hK]
    nlinarith
  have hV : ∀ t, 0 ≤ t → HasDerivAt (fun t => ∑ i ∈ S, C i t)
      (∑ i ∈ S, netC α γ κr m (fun j => C j t) (fun j => E j t) (fun j => A j t) i) t :=
    fun t ht => HasDerivAt.fun_sum (fun i _ => (hP i t ht).1)
  have hneg : ∀ t, 0 ≤ t → 0 ≤ -(∑ i ∈ S, C i t) := by
    intro t ht
    refine stays_nonneg (fun t => -(∑ i ∈ S, C i t))
      (fun t => -(∑ i ∈ S, netC α γ κr m (fun j => C j t) (fun j => E j t)
        (fun j => A j t) i))
      (fun _ => K) (fun t ht => (hV t ht).neg) continuousOn_const (fun s hs => ?_) ?_ t ht
    · have := hsum s hs
      change K * -(∑ i ∈ S, C i s) ≤ -(∑ i ∈ S, netC α γ κr m (fun j => C j s)
        (fun j => E j s) (fun j => A j s) i)
      linarith
    · show 0 ≤ -(∑ i ∈ S, C i 0)
      rw [Finset.sum_eq_zero (fun i hi =>
        le_antisymm (lost_start m _ i ((hmemS i).1 hi)) (h0 i))]
      norm_num
  intro i hi t ht
  have hsum0 : ∑ k ∈ S, C k t = 0 :=
    le_antisymm (by linarith [hneg t ht]) (Finset.sum_nonneg (fun k _ => (hw k t ht).1))
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => (hw k t ht).1)).1 hsum0 i ((hmemS i).2 hi)

/-- A lost respective is one self on the let-go face: its hold is 0 and its outside word
and wholeness follow one self's equations with C = 0, whatever the rest of the network
does. -/
theorem lost_single (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hη : 0 < η)
    (hβlam : 0 ≤ β * lam) (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (i : Fin n) (hi : Lost m (fun j => C j 0) i) :
    ∀ t, 0 ≤ t → C i t = 0 ∧ HasDerivAt (E i) (exoE β δ lam (E i t) (A i t)) t ∧
      HasDerivAt (A i) (exoA η 0 (E i t) (A i t)) t := by
  intro t ht
  have hz := lost_stays α β γ δ η lam κr m C E A hα hγ hκ hm0 hη hβlam hP h0 hE0 hE10 hA00
    hA10 i hi t ht
  refine ⟨hz, (hP i t ht).2.1, ?_⟩
  have h := (hP i t ht).2.2
  rw [hz] at h
  exact h

/-- Above δ/4 a lost respective ends with nothing left to be and nothing held against
it: (0, 0, 1), with one-way shares too. -/
theorem lost_ends_dir (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hδ : 0 ≤ δ) (hη : 0 < η) (hq : δ / 4 < β * lam)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ i, Lost m (fun j => C j 0) i →
      C i t = 0 ∧ 1 - A i t < ε ∧ E i t < ε := by
  have hL : 0 < β * lam := by linarith
  obtain ⟨ρ, M, hρ, hM, hfade⟩ :=
    net_fade α β γ δ η lam κr m C E A hκ hm0 hδ hη hq hP h0 hE0 hE10 hA00 hA10
  obtain ⟨T, hT, hlate⟩ := eventually_below M ρ ε hM hρ hε
  refine ⟨T, hT, fun t ht i hi => ?_⟩
  obtain ⟨h1, h2⟩ := hfade i t (le_trans hT ht)
  have h3 := hlate t ht
  exact ⟨lost_stays α β γ δ η lam κr m C E A hα hγ hκ hm0 hη hL.le hP h0 hE0 hE10 hA00
    hA10 i hi t (le_trans hT ht), by linarith, by linarith⟩

/-! ## Held back by a lost respective -/

/-- A ceiling: a quantity at most 1 whose rate is at most L(1 − C) − d, with d > 0, is
below 1 − d/(2(L + 1)) from some time on. -/
theorem ceiling (C C' : ℝ → ℝ) (L d T : ℝ) (hL : 0 ≤ L) (hd : 0 < d)
    (hC : ∀ t, T ≤ t → HasDerivAt C (C' t) t) (hle : ∀ t, T ≤ t → C t ≤ 1)
    (hrate : ∀ t, T ≤ t → C' t ≤ L * (1 - C t) - d) :
    ∃ T', T ≤ T' ∧ ∀ t, T' ≤ t → C t ≤ 1 - d / (2 * (L + 1)) := by
  set g := d / (2 * (L + 1)) with hg
  have hL1 : 0 < L + 1 := by linarith
  have hg0 : 0 < g := by positivity
  have hLg : L * g ≤ d / 2 := by
    have h2 : g * (2 * (L + 1)) = d := by
      rw [hg]
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith
  -- at or above 1 − g the quantity falls at rate at least d/2
  have hfall : ∀ t, T ≤ t → 1 - g ≤ C t → C' t ≤ -(d / 2) := by
    intro t ht hct
    have h1 : L * (1 - C t) ≤ L * g := mul_le_mul_of_nonneg_left (by linarith) hL
    linarith [hrate t ht]
  -- once at or below 1 − g, it stays there
  have hstay : ∀ s, T ≤ s → C s ≤ 1 - g → ∀ t, s ≤ t → C t ≤ 1 - g := by
    intro s hs hcs t hst
    have h := stays_nonneg (fun u => (1 - g) - C (u + s)) (fun u => -C' (u + s)) (fun _ => -L)
      (fun u hu => ((hC (u + s) (by linarith)).comp_add_const u s).const_sub (1 - g))
      continuousOn_const (fun u hu => ?_) (by simp only [zero_add]; linarith) (t - s)
      (by linarith)
    · simp only [sub_add_cancel] at h
      linarith
    · have hr := hrate (u + s) (by linarith)
      have h1 : L * (1 - C (u + s)) = L * g + L * ((1 - g) - C (u + s)) := by ring
      change -L * ((1 - g) - C (u + s)) ≤ -C' (u + s)
      nlinarith
  by_cases hex : ∃ s, T ≤ s ∧ s ≤ T + 2 / (L + 1) ∧ C s ≤ 1 - g
  · obtain ⟨s, hs1, _, hs3⟩ := hex
    exact ⟨s, hs1, hstay s hs1 hs3⟩
  · exfalso
    push Not at hex
    set τ := 2 / (L + 1) with hτ
    have hτ0 : 0 < τ := by positivity
    have hanti : AntitoneOn (fun t => C t + d / 2 * t) (Set.Icc T (T + τ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro t ht
        exact ((hC t ht.1).continuousAt.add
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact ((hC t ht.1.le).add ((hasDerivAt_id' t).const_mul (d / 2))).differentiableAt
          |>.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hD : HasDerivAt (fun t => C t + d / 2 * t) (C' t + d / 2 * 1) t :=
          (hC t ht.1.le).add ((hasDerivAt_id' t).const_mul (d / 2))
        rw [hD.deriv]
        have := hfall t ht.1.le (hex t ht.1.le ht.2.le).le
        linarith
    have h := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    simp only at h
    have hdτ : d / 2 * τ = 2 * g := by
      rw [hτ, hg]
      field_simp
    have h1 := hle T le_rfl
    have h2 := hex (T + τ) (by linarith) le_rfl
    nlinarith

/-- HELD BACK BY A LOST ONE: a respective with a link to one whose hold stays at most
c_j < 1 (for instance a lost one, c_j = 0) stays below a fixed c < 1 from some time on.
Restoration keeps pulling it toward the lower hold, so it never comes home. -/
theorem drag (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A)
    (hw : ∀ i t, 0 ≤ t → 0 ≤ C i t ∧ C i t ≤ 1 ∧ 0 ≤ E i t ∧ 0 ≤ A i t ∧ A i t ≤ 1)
    (i j : Fin n) (hij : 0 < m i j) (cj Tj : ℝ) (hcj : cj < 1) (hTj : 0 ≤ Tj)
    (hj : ∀ t, Tj ≤ t → C j t ≤ cj) :
    ∃ c T, c < 1 ∧ 0 ≤ T ∧ ∀ t, T ≤ t → C i t ≤ c := by
  set Mi := ∑ k, m i k with hMi
  have hMi0 : 0 ≤ Mi := Finset.sum_nonneg (fun k _ => hm0 i k)
  set L := α + κr * Mi with hL
  set d := κr * (m i j * (1 - cj)) with hd
  have hd0 : 0 < d := mul_pos hκ (mul_pos hij (by linarith))
  have hL0 : 0 ≤ L := add_nonneg hα (mul_nonneg hκ.le hMi0)
  have hrate : ∀ t, Tj ≤ t →
      netC α γ κr m (fun k => C k t) (fun k => E k t) (fun k => A k t) i
        ≤ L * (1 - C i t) - d := by
    intro t ht
    obtain ⟨hCi, hCi1, hEi, hAi, hAi1⟩ := hw i t (by linarith)
    have hAC : 0 ≤ 1 - A i t * C i t := by nlinarith
    have hex : exoC α γ (C i t) (E i t) (A i t) ≤ α * (1 - C i t) := by
      unfold exoC
      nlinarith [mul_nonneg (mul_nonneg hα (sub_nonneg.2 hCi1)) hAC,
        mul_nonneg (mul_nonneg hγ hEi) hCi]
    have hid : ∑ k, m i k * (C k t - C i t)
        = Mi * (1 - C i t) - ∑ k, m i k * (1 - C k t) := by
      rw [hMi, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hone : m i j * (1 - C j t) ≤ ∑ k, m i k * (1 - C k t) :=
      Finset.single_le_sum (f := fun k => m i k * (1 - C k t))
        (fun k _ => mul_nonneg (hm0 i k) (sub_nonneg.2 (hw k t (by linarith)).2.1))
        (Finset.mem_univ j)
    have hjt : m i j * (1 - cj) ≤ m i j * (1 - C j t) :=
      mul_le_mul_of_nonneg_left (by linarith [hj t ht]) (hm0 i j)
    have hres : restore κr m (fun k => C k t) i ≤ κr * Mi * (1 - C i t) - d := by
      unfold restore
      rw [hid]
      have := mul_le_mul_of_nonneg_left (show m i j * (1 - cj) ≤ ∑ k, m i k * (1 - C k t) by
        linarith) hκ.le
      rw [hd]
      nlinarith
    simp only [netC]
    rw [hL]
    nlinarith
  obtain ⟨T', hT', h⟩ := ceiling (C i)
    (fun t => netC α γ κr m (fun k => C k t) (fun k => E k t) (fun k => A k t) i) L d Tj hL0 hd0
    (fun t ht => (hP i t (by linarith)).1) (fun t ht => (hw i t (by linarith)).2.1) hrate
  refine ⟨1 - d / (2 * (L + 1)), T', ?_, by linarith, h⟩
  have : 0 < d / (2 * (L + 1)) := by positivity
  linarith

/-- A respective with a chain to one whose hold stays at most c_j < 1 (for instance a lost
one) is held back too: from some time on its hold stays below a fixed c < 1. -/
theorem drag_chain (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A)
    (hw : ∀ i t, 0 ≤ t → 0 ≤ C i t ∧ C i t ≤ 1 ∧ 0 ≤ E i t ∧ 0 ≤ A i t ∧ A i t ≤ 1)
    (i j : Fin n) (hc : Chain m i j) (cj Tj : ℝ) (hcj : cj < 1) (hTj : 0 ≤ Tj)
    (hj : ∀ t, Tj ≤ t → C j t ≤ cj) :
    ∃ c T, c < 1 ∧ 0 ≤ T ∧ ∀ t, T ≤ t → C i t ≤ c := by
  unfold Chain at hc
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨cj, Tj, hcj, hTj, hj⟩
  | head hac _ ih =>
    obtain ⟨c, T, hc1, hT, h⟩ := ih
    exact drag α β γ δ η lam κr m C E A hα hγ hκ hm0 hP hw _ _ hac c T hc1 hT h

/-- DRAGGED DOWN: a respective whose every link leads to a lost one has its hold below
C(0) e^(−(κᵣ Σ_k m i k − α) t) at every time: when that pull beats α, restoration drags it
down to let go (`drag_out_zero`). -/
theorem drag_out (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hη : 0 < η)
    (hβlam : 0 ≤ β * lam) (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (i : Fin n)
    (hlinks : ∀ k, 0 < m i k → Lost m (fun j => C j 0) k) :
    ∀ t, 0 ≤ t → C i t ≤ C i 0 * exp (-(κr * ∑ k, m i k - α) * t) := by
  have hw := net_walls0 α β γ δ η lam κr m C E A hκ hm0 hη hβlam hP h0 hE0 hE10 hA00 hA10
  have hz := lost_stays α β γ δ η lam κr m C E A hα hγ hκ hm0 hη hβlam hP h0 hE0 hE10 hA00
    hA10
  set r := κr * ∑ k, m i k - α with hr
  intro t ht
  have h := stays_nonneg (fun u => C i 0 * exp (-r * u) - C i u)
    (fun u => C i 0 * (exp (-r * u) * -r)
      - netC α γ κr m (fun j => C j u) (fun j => E j u) (fun j => A j u) i)
    (fun _ => -r) (fun u hu => ?_) continuousOn_const (fun u hu => ?_) (by simp) t ht
  · have h' : 0 ≤ C i 0 * exp (-r * t) - C i t := h
    linarith
  · have hd := ((((hasDerivAt_id' u).const_mul (-r)).exp).const_mul (C i 0)).sub (hP i u hu).1
    convert hd using 1
    ring
  · obtain ⟨hCi, hEi, _, hAi, hA1⟩ := hw i u hu
    have hex : exoC α γ (C i u) (E i u) (A i u) ≤ α * C i u := by
      unfold exoC
      nlinarith [mul_nonneg (mul_nonneg hα hAi) (mul_nonneg hCi hCi),
        mul_nonneg (mul_nonneg hα hCi) (sub_nonneg.2 hA1), mul_nonneg (mul_nonneg hγ hEi) hCi]
    have hsum : ∑ k, m i k * (C k u - C i u) = -((∑ k, m i k) * C i u) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rcases (hm0 i k).lt_or_eq with hpos | hzero
      · rw [hz k (hlinks k hpos) u hu]
        ring
      · rw [← hzero]
        ring
    change -r * (C i 0 * exp (-r * u) - C i u)
      ≤ C i 0 * (exp (-r * u) * -r)
        - netC α γ κr m (fun j => C j u) (fun j => E j u) (fun j => A j u) i
    simp only [netC, restore]
    rw [hsum, hr]
    nlinarith

/-- DRAGGED TO LET GO: a respective whose every link leads to a lost one, pulled with total
strength κᵣ Σ_k m i k above α, ends with as little hold as wished. -/
theorem drag_out_zero (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hη : 0 < η)
    (hβlam : 0 ≤ β * lam) (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (i : Fin n)
    (hlinks : ∀ k, 0 < m i k → Lost m (fun j => C j 0) k)
    (hpull : α < κr * ∑ k, m i k) (ε : ℝ) (hε : 0 < ε) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → C i t < ε := by
  obtain ⟨T, hT, hlate⟩ := eventually_below (C i 0) (κr * ∑ k, m i k - α) ε (h0 i)
    (by linarith) hε
  refine ⟨T, hT, fun t ht => ?_⟩
  have h := drag_out α β γ δ η lam κr m C E A hα hγ hκ hm0 hη hβlam hP h0 hE0 hE10 hA00 hA10
    i hlinks t (le_trans hT ht)
  have h2 := hlate t ht
  linarith

/-! ## Clear respectives come home -/

/-- KAMKE'S ORDER ON A CLOSED PART: a single path (C_s, E_s, A_s) that starts below the
network on a part S with no links out of it (C up, E down, A up) stays below it there. -/
theorem order_sub (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (Cs Es As : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hβlam : 0 ≤ β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A)
    (hCs : ∀ t, 0 ≤ t → HasDerivAt Cs (exoC α γ (Cs t) (Es t) (As t)) t)
    (hEs : ∀ t, 0 ≤ t → HasDerivAt Es (exoE β δ lam (Es t) (As t)) t)
    (hAs : ∀ t, 0 ≤ t → HasDerivAt As (exoA η (Cs t) (Es t) (As t)) t)
    (hws : ∀ t, 0 ≤ t → 0 ≤ Es t ∧ Es t ≤ 1 ∧ 0 ≤ As t ∧ As t ≤ 1)
    (hw : ∀ i t, 0 ≤ t → 0 ≤ C i t ∧ C i t ≤ 1 ∧ 0 ≤ A i t ∧ A i t ≤ 1)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, ∀ j, 0 < m i j → j ∈ S)
    (hoC : ∀ i ∈ S, Cs 0 ≤ C i 0) (hoE : ∀ i ∈ S, E i 0 ≤ Es 0)
    (hoA : ∀ i ∈ S, As 0 ≤ A i 0) :
    ∀ t, 0 ≤ t → ∀ i ∈ S, Cs t ≤ C i t ∧ E i t ≤ Es t ∧ As t ≤ A i t := by
  classical
  let g : Fin n ⊕ Fin n ⊕ Fin n → ℝ → ℝ :=
    Sum.elim (fun i => if i ∈ S then fun t => C i t - Cs t else fun _ => 1)
      (Sum.elim (fun i => if i ∈ S then fun t => Es t - E i t else fun _ => 1)
        (fun i => if i ∈ S then fun t => A i t - As t else fun _ => 1))
  let g' : Fin n ⊕ Fin n ⊕ Fin n → ℝ → ℝ :=
    Sum.elim (fun i t => if i ∈ S then
        netC α γ κr m (fun j => C j t) (fun j => E j t) (fun j => A j t) i
          - exoC α γ (Cs t) (Es t) (As t) else 0)
      (Sum.elim (fun i t => if i ∈ S then
          exoE β δ lam (Es t) (As t) - exoE β δ lam (E i t) (A i t) else 0)
        (fun i t => if i ∈ S then
          exoA η (C i t) (E i t) (A i t) - exoA η (Cs t) (Es t) (As t) else 0))
  have hb := barrierF_weak g g' (2 * α + γ + 2 * δ + η) (by linarith) ?_ ?_ ?_
  · intro t ht i hi
    have h1 := hb t ht (Sum.inl i)
    have h2 := hb t ht (Sum.inr (Sum.inl i))
    have h3 := hb t ht (Sum.inr (Sum.inr i))
    simp only [g, Sum.elim_inl, Sum.elim_inr, hi, ↓reduceIte] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro (i | i | i) t ht <;> by_cases hi : i ∈ S <;>
      simp only [g, g', Sum.elim_inl, Sum.elim_inr, hi, ↓reduceIte]
    · exact (hP i t ht).1.sub (hCs t ht)
    · exact hasDerivAt_const t 1
    · exact (hEs t ht).sub (hP i t ht).2.1
    · exact hasDerivAt_const t 1
    · exact (hP i t ht).2.2.sub (hAs t ht)
    · exact hasDerivAt_const t 1
  · rintro (i | i | i) <;> by_cases hi : i ∈ S <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr, hi, ↓reduceIte]
    · linarith [hoC i hi]
    · norm_num
    · linarith [hoE i hi]
    · norm_num
    · linarith [hoA i hi]
    · norm_num
  · intro t ht d hd hall
    have hgap : ∀ j ∈ S, -d ≤ C j t - Cs t ∧ -d ≤ Es t - E j t ∧ -d ≤ A j t - As t := by
      intro j hj
      have h1 := hall (Sum.inl j)
      have h2 := hall (Sum.inr (Sum.inl j))
      have h3 := hall (Sum.inr (Sum.inr j))
      simp only [g, Sum.elim_inl, Sum.elim_inr, hj, ↓reduceIte] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hαd := mul_nonneg hα hd.le
    have hγd := mul_nonneg hγ hd.le
    have hδd := mul_nonneg hδ hd.le
    have hηd := mul_nonneg hη.le hd.le
    obtain ⟨hEsn, hEs1, hAsn, hAs1⟩ := hws t ht
    rintro (i | i | i) hz <;> by_cases hi : i ∈ S
    · simp only [g, g', Sum.elim_inl, hi, ↓reduceIte] at hz ⊢
      obtain ⟨_, hE, hA⟩ := hgap i hi
      obtain ⟨hCn, hC1, _, _⟩ := hw i t ht
      have k := kamke_C α γ (Cs t) (Es t) (As t) (C i t) (E i t) (A i t) d hα hγ hd
        hCn hC1 hEsn hAsn hAs1 hE hA hz
      have hr : 0 ≤ restore κr m (fun j => C j t) i := by
        unfold restore
        refine mul_nonneg hκ (Finset.sum_nonneg fun j _ => ?_)
        rcases (hm0 i j).lt_or_eq with h | h
        · have := (hgap j (hS i hi j h)).1
          exact mul_nonneg (hm0 i j) (by linarith)
        · rw [← h, zero_mul]
      simp only [netC]
      linarith
    · simp only [g, Sum.elim_inl, hi, ↓reduceIte] at hz
      linarith
    · simp only [g, g', Sum.elim_inl, Sum.elim_inr, hi, ↓reduceIte] at hz ⊢
      obtain ⟨_, _, hA⟩ := hgap i hi
      obtain ⟨_, _, hAn, hA1⟩ := hw i t ht
      have k := kamke_E β δ lam (Es t) (As t) (E i t) (A i t) d hδ hβlam hd hEsn hEs1
        hAn hA1 hA hz
      linarith
    · simp only [g, Sum.elim_inl, Sum.elim_inr, hi, ↓reduceIte] at hz
      linarith
    · simp only [g, g', Sum.elim_inr, hi, ↓reduceIte] at hz ⊢
      obtain ⟨hC, hE, _⟩ := hgap i hi
      have k := kamke_A η (Cs t) (Es t) (As t) (C i t) (E i t) (A i t) d hη hd hC hE hz
      linarith
    · simp only [g, Sum.elim_inr, hi, ↓reduceIte] at hz
      linarith

/-- THE SQUEEZE ON A CLOSED PART: if every single path from (c₀, 1, 0) with c₀ > 0 has
the exponential bound, then on a part S with no links out of it, where every respective
starts with some hold, every respective of S ends as close to Asis as wished. The rest of
the network may hold anything, 0 included. -/
theorem home_sub (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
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
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (S : Finset (Fin n)) (hS : ∀ i ∈ S, ∀ j, 0 < m i j → j ∈ S)
    (hpos : ∀ i ∈ S, 0 < C i 0) (c : ℝ) (hc : c < 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ i ∈ S,
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c := by
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · exact ⟨0, le_rfl, fun t _ i hi => by simp [hSe] at hi⟩
  set c₀ := S.inf' hSne (fun i => C i 0) with hc₀
  have hc₀le : ∀ i ∈ S, c₀ ≤ C i 0 := fun i hi => Finset.inf'_le _ hi
  obtain ⟨i₀, hi₀S, hi₀⟩ := Finset.exists_mem_eq_inf' hSne (fun i => C i 0)
  have hc₀pos : 0 < c₀ := by rw [hc₀, hi₀]; exact hpos i₀ hi₀S
  have hc₀1 : c₀ ≤ 1 := by rw [hc₀, hi₀]; exact hC10 i₀
  obtain ⟨Cs, Es, As, hCs0, hEs0, hAs0, hCs, hEs, hAs, hws⟩ :=
    PathExists.path_exists α β γ δ η lam c₀ 1 0 hα hγ hδ hη.le hL.le hc₀pos.le hc₀1
      zero_le_one le_rfl le_rfl zero_le_one
  have hb := hsingle c₀ hc₀pos hc₀1 Cs Es As hCs0 hEs0 hAs0 hCs hEs hAs
  obtain ⟨T, hT, hclose⟩ := single_close β δ lam Cs Es As hδ hL hEs hws hb c hc
  have hwN := net_walls0 α β γ δ η lam κr m C E A hκ hm0 hη hL.le hP h0 hE0 hE10 hA00 hA10
  have hle1 := net_c_le_one α β γ δ η lam κr m C E A hα hγ hκ hm0 hη hL.le hP h0 hC10
    hE0 hE10 hA00 hA10
  have hord := order_sub α β γ δ η lam κr m C E A Cs Es As hα hγ hδ hη hL.le hκ hm0 hP
    hCs hEs hAs
    (fun t ht => ⟨(hws t ht).2.2.1, (hws t ht).2.2.2.1, (hws t ht).2.2.2.2.1,
      (hws t ht).2.2.2.2.2⟩)
    (fun i t ht => ⟨(hwN i t ht).1, hle1 i t ht, (hwN i t ht).2.2.2.1,
      (hwN i t ht).2.2.2.2⟩) S hS
    (fun i hi => by rw [hCs0]; exact hc₀le i hi) (fun i _ => by rw [hEs0]; exact hE10 i)
    (fun i _ => by rw [hAs0]; exact hA00 i)
  refine ⟨T, hT, fun t ht i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hclose t ht
  obtain ⟨o1, o2, o3⟩ := hord t (by linarith) i hi
  exact ⟨by linarith, hle1 i t (by linarith), by linarith, by linarith⟩

/-- A CLEAR RESPECTIVE COMES HOME, whenever every single path from (c₀, 1, 0) with
c₀ > 0 does: everything it has a chain to is alive from any time after the start on, and
that part of the network has no links out of it. -/
theorem home_clear (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hsingle : ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 → ∀ Cs Es As : ℝ → ℝ, Cs 0 = c₀ → Es 0 = 1 →
      As 0 = 0 →
      (∀ t, 0 ≤ t → HasDerivAt Cs (exoC α γ (Cs t) (Es t) (As t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt Es (exoE β δ lam (Es t) (As t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt As (exoA η (Cs t) (Es t) (As t)) t) →
      ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
        (1 - Cs (t + T)) + K * Es (t + T) + (1 - As (t + T))
          ≤ ((1 - Cs T) + K * Es T + (1 - As T)) * exp (-s * t))
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (i : Fin n) (hi : Clear m (fun j => C j 0) i)
    (c : ℝ) (hc : c < 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter (fun j => Chain m i j) with hSdef
  have hmem : ∀ j, j ∈ S ↔ Chain m i j := fun j => by simp [hSdef]
  have hS : ∀ a ∈ S, ∀ b, 0 < m a b → b ∈ S := fun a ha b hab =>
    (hmem b).2 (Relation.ReflTransGen.tail ((hmem a).1 ha) hab)
  have hpos1 : ∀ a ∈ S, 0 < C a 1 := by
    intro a ha
    obtain ⟨k, hak, hk⟩ := hi a ((hmem a).1 ha)
    exact reach_pos α β γ δ η lam κr m C E A hκ hm0 hP h0 a k hak hk 1 one_pos
  have hw := net_walls0 α β γ δ η lam κr m C E A hκ.le hm0 hη hL.le hP h0 hE0 hE10 hA00 hA10
  have hle1 := net_c_le_one α β γ δ η lam κr m C E A hα hγ hκ.le hm0 hη hL.le hP h0 hC10
    hE0 hE10 hA00 hA10
  have hP1 : NetPath α β γ δ η lam κr m (fun j t => C j (t + 1)) (fun j t => E j (t + 1))
      (fun j t => A j (t + 1)) := fun j t ht =>
    ⟨(hP j (t + 1) (by linarith)).1.comp_add_const t 1,
      (hP j (t + 1) (by linarith)).2.1.comp_add_const t 1,
      (hP j (t + 1) (by linarith)).2.2.comp_add_const t 1⟩
  obtain ⟨T, hT, h⟩ := home_sub α β γ δ η lam κr m (fun j t => C j (t + 1))
    (fun j t => E j (t + 1)) (fun j t => A j (t + 1)) hα hγ hδ hη hL hκ.le hm0 hsingle hP1
    (fun j => show 0 ≤ C j (0 + 1) by rw [zero_add]; exact (hw j 1 zero_le_one).1)
    (fun j => show C j (0 + 1) ≤ 1 by rw [zero_add]; exact hle1 j 1 zero_le_one)
    (fun j => show 0 ≤ E j (0 + 1) by rw [zero_add]; exact (hw j 1 zero_le_one).2.1)
    (fun j => show E j (0 + 1) ≤ 1 by rw [zero_add]; exact (hw j 1 zero_le_one).2.2.1)
    (fun j => show 0 ≤ A j (0 + 1) by rw [zero_add]; exact (hw j 1 zero_le_one).2.2.2.1)
    (fun j => show A j (0 + 1) ≤ 1 by rw [zero_add]; exact (hw j 1 zero_le_one).2.2.2.2)
    S hS (fun a ha => show 0 < C a (0 + 1) by rw [zero_add]; exact hpos1 a ha) c hc
  refine ⟨T + 1, by linarith, fun t ht => ?_⟩
  have h' := h (t - 1) (by linarith) i ((hmem i).2 Relation.ReflTransGen.refl)
  simp only [sub_add_cancel] at h'
  exact h'

/-! ## The three fates -/

/-- THE THREE FATES, whenever every single path from (c₀, 1, 0) with c₀ > 0 comes home
with the exponential bound. Every respective is exactly one of (`fates_disjoint`):
1. lost: its hold is 0 for good;
2. clear: it comes home (as close to Asis as wished, from some time on);
3. reached, with a chain to a lost one: alive at every moment after the start, and held
   below a fixed c < 1 from some time on, so never home. -/
theorem three_fates (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hsingle : ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 → ∀ Cs Es As : ℝ → ℝ, Cs 0 = c₀ → Es 0 = 1 →
      As 0 = 0 →
      (∀ t, 0 ≤ t → HasDerivAt Cs (exoC α γ (Cs t) (Es t) (As t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt Es (exoE β δ lam (Es t) (As t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt As (exoA η (Cs t) (Es t) (As t)) t) →
      ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
        (1 - Cs (t + T)) + K * Es (t + T) + (1 - As (t + T))
          ≤ ((1 - Cs T) + K * Es T + (1 - As T)) * exp (-s * t))
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (i : Fin n) :
    (Lost m (fun j => C j 0) i ∧ ∀ t, 0 ≤ t → C i t = 0) ∨
    (Clear m (fun j => C j 0) i ∧ ∀ c, c < 1 → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c) ∨
    (Reached m (fun j => C j 0) i ∧ (∃ j, Chain m i j ∧ Lost m (fun j => C j 0) j) ∧
      (∀ t, 0 < t → 0 < C i t) ∧ ∃ c T, c < 1 ∧ 0 ≤ T ∧ ∀ t, T ≤ t → C i t ≤ c) := by
  have hlost := lost_stays α β γ δ η lam κr m C E A hα hγ hκ.le hm0 hη hL.le hP h0 hE0 hE10
    hA00 hA10
  by_cases hl : Lost m (fun j => C j 0) i
  · exact Or.inl ⟨hl, hlost i hl⟩
  have hr : Reached m (fun j => C j 0) i := not_not.1 hl
  by_cases hcl : Clear m (fun j => C j 0) i
  · exact Or.inr (Or.inl ⟨hcl, fun c hc => home_clear α β γ δ η lam κr m C E A hα hγ hδ
      hη hL hκ hm0 hsingle hP h0 hC10 hE0 hE10 hA00 hA10 i hcl c hc⟩)
  refine Or.inr (Or.inr ⟨hr, ?_, ?_, ?_⟩)
  · unfold Clear at hcl
    push Not at hcl
    obtain ⟨j, hij, hj⟩ := hcl
    exact ⟨j, hij, hj⟩
  · obtain ⟨k, hik, hk⟩ := hr
    exact reach_pos α β γ δ η lam κr m C E A hκ hm0 hP h0 i k hik hk
  · unfold Clear at hcl
    push Not at hcl
    obtain ⟨j, hij, hj⟩ := hcl
    have hw := net_walls0 α β γ δ η lam κr m C E A hκ.le hm0 hη hL.le hP h0 hE0 hE10 hA00
      hA10
    have hle1 := net_c_le_one α β γ δ η lam κr m C E A hα hγ hκ.le hm0 hη hL.le hP h0 hC10
      hE0 hE10 hA00 hA10
    exact drag_chain α β γ δ η lam κr m C E A hα hγ hκ hm0 hP
      (fun a t ht => ⟨(hw a t ht).1, hle1 a t ht, (hw a t ht).2.1, (hw a t ht).2.2.2.1,
        (hw a t ht).2.2.2.2⟩)
      i j hij 0 0 one_pos le_rfl (fun t ht => (hlost j hj t ht).le)

/-- The single-path condition above λc: `Return.global_between`. -/
theorem single_above (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam)) :
    ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 → ∀ Cs Es As : ℝ → ℝ, Cs 0 = c₀ → Es 0 = 1 → As 0 = 0 →
      (∀ t, 0 ≤ t → HasDerivAt Cs (exoC α γ (Cs t) (Es t) (As t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt Es (exoE β δ lam (Es t) (As t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt As (exoA η (Cs t) (Es t) (As t)) t) →
      ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
        (1 - Cs (t + T)) + K * Es (t + T) + (1 - As (t + T))
          ≤ ((1 - Cs T) + K * Es T + (1 - As T)) * exp (-s * t) :=
  fun c₀ hc₀ hc₀1 Cs Es As hCs0 hEs0 hAs0 hCs hEs hAs =>
    global_between α β γ δ η lam Cs Es As hα hγ hδ hη hL hno hq hCs hEs hAs
      (by rw [hEs0]; exact zero_le_one) (by rw [hEs0]) (by rw [hCs0]; exact hc₀)
      (by rw [hCs0]; exact hc₀1) (by rw [hAs0]) (by rw [hAs0]; exact zero_le_one)

/-- The single-path condition at exactly λc (α > γ): `Lasting.home_at_lc`. -/
theorem single_at_lc (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α)
    (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam) (hlc : β * lam * (α + γ) ^ 2 = δ * α * γ) :
    ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 → ∀ Cs Es As : ℝ → ℝ, Cs 0 = c₀ → Es 0 = 1 → As 0 = 0 →
      (∀ t, 0 ≤ t → HasDerivAt Cs (exoC α γ (Cs t) (Es t) (As t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt Es (exoE β δ lam (Es t) (As t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt As (exoA η (Cs t) (Es t) (As t)) t) →
      ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
        (1 - Cs (t + T)) + K * Es (t + T) + (1 - As (t + T))
          ≤ ((1 - Cs T) + K * Es T + (1 - As T)) * exp (-s * t) :=
  fun c₀ hc₀ hc₀1 Cs Es As hCs0 hEs0 hAs0 hCs hEs hAs =>
    Lasting.home_at_lc α β γ δ η lam Cs Es As hα hγ hαγ hδ hη hL hlc hCs hEs hAs
      (by rw [hEs0]; exact zero_le_one) (by rw [hEs0]) (by rw [hCs0]; exact hc₀)
      (by rw [hCs0]; exact hc₀1) (by rw [hAs0]) (by rw [hAs0]; exact zero_le_one)

/-- A clear respective comes home under any force above λc (and above δ/4 when
α ≤ γ). -/
theorem home_clear_above (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam)) (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (i : Fin n) (hi : Clear m (fun j => C j 0) i)
    (c : ℝ) (hc : c < 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c :=
  home_clear α β γ δ η lam κr m C E A hα.le hγ hδ hη hL hκ hm0
    (single_above α β γ δ η lam hα hγ hδ hη hL hno hq) hP h0 hC10 hE0 hE10 hA00 hA10 i hi c hc

/-- A clear respective comes home at exactly λc (α > γ). -/
theorem home_clear_at_lc (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α) (hδ : 0 < δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hlc : β * lam * (α + γ) ^ 2 = δ * α * γ)
    (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (i : Fin n) (hi : Clear m (fun j => C j 0) i)
    (c : ℝ) (hc : c < 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c :=
  home_clear α β γ δ η lam κr m C E A hα.le hγ.le hδ.le hη hL hκ hm0
    (single_at_lc α β γ δ η lam hα hγ hαγ hδ hη hL hlc) hP h0 hC10 hE0 hE10 hA00 hA10 i hi c hc

/-- THE THREE FATES ABOVE λc (and above δ/4 when α ≤ γ), for any start in the cube. -/
theorem three_fates_above (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam)) (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (i : Fin n) :
    (Lost m (fun j => C j 0) i ∧ ∀ t, 0 ≤ t → C i t = 0) ∨
    (Clear m (fun j => C j 0) i ∧ ∀ c, c < 1 → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c) ∨
    (Reached m (fun j => C j 0) i ∧ (∃ j, Chain m i j ∧ Lost m (fun j => C j 0) j) ∧
      (∀ t, 0 < t → 0 < C i t) ∧ ∃ c T, c < 1 ∧ 0 ≤ T ∧ ∀ t, T ≤ t → C i t ≤ c) :=
  three_fates α β γ δ η lam κr m C E A hα.le hγ hδ hη hL hκ hm0
    (single_above α β γ δ η lam hα hγ hδ hη hL hno hq) hP h0 hC10 hE0 hE10 hA00 hA10 i

/-- THE THREE FATES AT EXACTLY λc (α > γ), for any start in the cube. -/
theorem three_fates_at_lc (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α) (hδ : 0 < δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hlc : β * lam * (α + γ) ^ 2 = δ * α * γ)
    (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (i : Fin n) :
    (Lost m (fun j => C j 0) i ∧ ∀ t, 0 ≤ t → C i t = 0) ∨
    (Clear m (fun j => C j 0) i ∧ ∀ c, c < 1 → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c) ∨
    (Reached m (fun j => C j 0) i ∧ (∃ j, Chain m i j ∧ Lost m (fun j => C j 0) j) ∧
      (∀ t, 0 < t → 0 < C i t) ∧ ∃ c T, c < 1 ∧ 0 ≤ T ∧ ∀ t, T ≤ t → C i t ≤ c) :=
  three_fates α β γ δ η lam κr m C E A hα.le hγ.le hδ.le hη hL hκ hm0
    (single_at_lc α β γ δ η lam hα hγ hαγ hδ hη hL hlc) hP h0 hC10 hE0 hE10 hA00 hA10 i

/-! ## Shares that go both ways: two fates -/

/-- TWO FATES ABOVE λc, with shares that go both ways (as in the paper): every respective
either stays lost (hold 0 for good) or comes home. -/
theorem two_fates_above (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam)) (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hm : ∀ i j, m i j = m j i)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (i : Fin n) :
    (Lost m (fun j => C j 0) i ∧ ∀ t, 0 ≤ t → C i t = 0) ∨
    (Reached m (fun j => C j 0) i ∧ ∀ c, c < 1 → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c) := by
  by_cases hl : Lost m (fun j => C j 0) i
  · exact Or.inl ⟨hl, lost_stays α β γ δ η lam κr m C E A hα.le hγ hκ.le hm0 hη hL.le hP h0
      hE0 hE10 hA00 hA10 i hl⟩
  have hr : Reached m (fun j => C j 0) i := not_not.1 hl
  exact Or.inr ⟨hr, fun c hc => home_clear_above α β γ δ η lam κr m C E A hα hγ hδ hη hL hno
    hq hκ hm0 hP h0 hC10 hE0 hE10 hA00 hA10 i (sym_clear m _ hm i hr) c hc⟩

/-- TWO FATES AT EXACTLY λc (α > γ), with shares that go both ways. -/
theorem two_fates_at_lc (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α) (hδ : 0 < δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hlc : β * lam * (α + γ) ^ 2 = δ * α * γ)
    (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j) (hm : ∀ i j, m i j = m j i)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (i : Fin n) :
    (Lost m (fun j => C j 0) i ∧ ∀ t, 0 ≤ t → C i t = 0) ∨
    (Reached m (fun j => C j 0) i ∧ ∀ c, c < 1 → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c) := by
  by_cases hl : Lost m (fun j => C j 0) i
  · exact Or.inl ⟨hl, lost_stays α β γ δ η lam κr m C E A hα.le hγ.le hκ.le hm0 hη hL.le hP
      h0 hE0 hE10 hA00 hA10 i hl⟩
  have hr : Reached m (fun j => C j 0) i := not_not.1 hl
  exact Or.inr ⟨hr, fun c hc => home_clear_at_lc α β γ δ η lam κr m C E A hα hγ hαγ hδ hη hL
    hlc hκ hm0 hP h0 hC10 hE0 hE10 hA00 hA10 i (sym_clear m _ hm i hr) c hc⟩

/-! ## Every respective reached: the whole network comes home -/

/-- If every respective is reached (each has a chain to one alive at the start), the
whole network comes home under any force above λc (and above δ/4 when α ≤ γ), past
selves included: `Confinite.net_repair_reach` without the δ/4 condition. -/
theorem all_reached_above (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam)) (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (hall : ∀ i, Reached m (fun j => C j 0) i)
    (c : ℝ) (hc : c < 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ i,
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c := by
  have h := fun i => home_clear_above α β γ δ η lam κr m C E A hα hγ hδ hη hL hno hq hκ hm0
    hP h0 hC10 hE0 hE10 hA00 hA10 i (fun j _ => hall j) c hc
  choose T hT hlate using h
  refine ⟨∑ i, T i, Finset.sum_nonneg (fun i _ => hT i), fun t ht i => hlate i t ?_⟩
  exact le_trans (Finset.single_le_sum (fun j _ => hT j) (Finset.mem_univ i)) ht

/-- If every respective is reached, the whole network comes home at exactly λc
(α > γ), past selves included. -/
theorem all_reached_at_lc (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α) (hδ : 0 < δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hlc : β * lam * (α + γ) ^ 2 = δ * α * γ)
    (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (hall : ∀ i, Reached m (fun j => C j 0) i)
    (c : ℝ) (hc : c < 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ i,
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c := by
  have h := fun i => home_clear_at_lc α β γ δ η lam κr m C E A hα hγ hαγ hδ hη hL hlc hκ hm0
    hP h0 hC10 hE0 hE10 hA00 hA10 i (fun j _ => hall j) c hc
  choose T hT hlate using h
  refine ⟨∑ i, T i, Finset.sum_nonneg (fun i _ => hT i), fun t ht i => hlate i t ?_⟩
  exact le_trans (Finset.single_le_sum (fun j _ => hT j) (Finset.mem_univ i)) ht

/-! ## No restoration -/

/-- With no restoration (κᵣ = 0), a network path is a network path with no shares (and
restoration strength 1): each respective is one self. -/
theorem no_restore (α β γ δ η lam : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hP : NetPath α β γ δ η lam 0 m C E A) :
    NetPath α β γ δ η lam 1 (fun _ _ => 0) C E A := by
  intro i t ht
  obtain ⟨h1, h2, h3⟩ := hP i t ht
  refine ⟨?_, h2, h3⟩
  have e : netC α γ 0 m (fun j => C j t) (fun j => E j t) (fun j => A j t) i
      = netC α γ 1 (fun _ _ => 0) (fun j => C j t) (fun j => E j t) (fun j => A j t) i := by
    simp [netC, restore]
  rw [← e]
  exact h1

/-- With no shares, a chain goes nowhere. -/
theorem chain_zero (i j : Fin n) (h : Chain (fun _ _ => (0 : ℝ)) i j) : i = j := by
  unfold Chain at h
  induction h with
  | refl => rfl
  | tail _ hbc _ => exact absurd hbc (lt_irrefl 0)

/-- NO RESTORATION, ABOVE λc: each respective that starts with a hold comes home, and
each that starts at 0 stays at 0 for good. -/
theorem no_restore_above (α β γ δ η lam : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam))
    (hP : NetPath α β γ δ η lam 0 m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (i : Fin n) :
    (0 < C i 0 → ∀ c, c < 1 → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c) ∧
    (C i 0 = 0 → ∀ t, 0 ≤ t → C i t = 0) := by
  have hP1 := no_restore α β γ δ η lam m C E A hP
  refine ⟨fun hpos c hc => home_clear_above α β γ δ η lam 1 (fun _ _ => 0) C E A hα hγ hδ hη
    hL hno hq one_pos (fun _ _ => le_rfl) hP1 h0 hC10 hE0 hE10 hA00 hA10 i
    (fun j hij => ⟨j, Relation.ReflTransGen.refl, by rw [← chain_zero i j hij]; exact hpos⟩)
    c hc, fun hz => ?_⟩
  refine lost_stays α β γ δ η lam 1 (fun _ _ => 0) C E A hα.le hγ zero_le_one
    (fun _ _ => le_rfl) hη hL.le hP1 h0 hE0 hE10 hA00 hA10 i ?_
  rintro ⟨j, hij, hj⟩
  rw [← chain_zero i j hij] at hj
  have hj' : 0 < C i 0 := hj
  rw [hz] at hj'
  exact lt_irrefl 0 hj'

/-- NO RESTORATION, AT EXACTLY λc (α > γ): each respective that starts with a hold comes
home, and each that starts at 0 stays at 0 for good. -/
theorem no_restore_at_lc (α β γ δ η lam : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α) (hδ : 0 < δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hlc : β * lam * (α + γ) ^ 2 = δ * α * γ)
    (hP : NetPath α β γ δ η lam 0 m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (i : Fin n) :
    (0 < C i 0 → ∀ c, c < 1 → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c) ∧
    (C i 0 = 0 → ∀ t, 0 ≤ t → C i t = 0) := by
  have hP1 := no_restore α β γ δ η lam m C E A hP
  refine ⟨fun hpos c hc => home_clear_at_lc α β γ δ η lam 1 (fun _ _ => 0) C E A hα hγ hαγ hδ
    hη hL hlc one_pos (fun _ _ => le_rfl) hP1 h0 hC10 hE0 hE10 hA00 hA10 i
    (fun j hij => ⟨j, Relation.ReflTransGen.refl, by rw [← chain_zero i j hij]; exact hpos⟩)
    c hc, fun hz => ?_⟩
  refine lost_stays α β γ δ η lam 1 (fun _ _ => 0) C E A hα.le hγ.le zero_le_one
    (fun _ _ => le_rfl) hη hL.le hP1 h0 hE0 hE10 hA00 hA10 i ?_
  rintro ⟨j, hij, hj⟩
  rw [← chain_zero i j hij] at hj
  have hj' : 0 < C i 0 := hj
  rw [hz] at hj'
  exact lt_irrefl 0 hj'

end NetFates
