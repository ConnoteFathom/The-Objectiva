import Mathlib
import Return
import WeLink
import Rivals

/-!
# The Confinite Theory of Infinity: respectives restore each other

The owner's third work (December 2026) links many selves ("respectives") into a
network. Each respective i follows the Exonegalysis equations, and its own hold is
also drawn toward the holds of the respectives it shares with:

  dC_i/dt = α A_i C_i (1 − C_i) − γ E_i C_i + κᵣ Σ_j m i j (C_j − C_i),

with E_i and A_i following the paper's equations unchanged. Here m i j ≥ 0 is how much
i and j share (the paper uses normalized mutual information, so m i j = m j i), and
κᵣ ≥ 0 is the restoration strength. (κᵣ is not the app's rival κ: restoration helps,
rivals compete.) In the engine this is `restore` / `rhs_restored` in dynamics.py.

Proved here, first about the equations themselves:
* restoration is the "we" coupling of WeLink.lean acting on holds instead of
  wholeness (`restore_is_share`); it adds nothing when all holds are equal
  (`restore_equal`), so a whole network at Asis is at rest (`net_asis_rest`,
  Proposition 4's rest point);
* it is sharing, not a source: over the whole network the pulls add to 0
  (`restore_total`), and it never moves the network away from wholeness
  (`restore_energy`);
* near Asis, the holds return at rate at least α (`net_expand_C`, `net_linear_energy`),
  and for two respectives the rates are exactly −α and −α − 2κᵣ m
  (`net_two_charpoly`, `net_two_stable`): Proposition 4;
* restoration keeps Kamke's order (a higher hold elsewhere never lowers mine:
  `restore_cooperative`, `netC_cooperative`); rivals break it (`rivals_compete`,
  `rivals_break_order`);
* Theorem 1, total loss, in the revised paper's wording "no chain to a living
  respective": a group of lost respectives with no links out of the group stays at rest
  (`lost_stay_lost`), and a lost respective linked to a living one is revived at once
  (`revived`).

Then about paths, for any number of respectives and any links:
* a respective alive at the start stays alive (`net_alive`), and the network stays
  in the cube (`net_walls`, `net_c_le_one`);
* Theorem 3, extended from βλ > δ to βλ > δ/4: every outside word and every wound
  fades at a fixed rate (`net_fade`), and every hold returns to whole
  (`net_repair`): the whole network reaches Asis.
* Holds that start at 0 (a self that used to be): holds never go below 0
  (`net_nonneg`); a past self linked by any chain of shares to a living respective is
  revived at once (`link_pos`, `reach_pos`), so Theorem 3 needs no condition on the
  start beyond that chain (`net_repair_reach`); a group of past selves with no living
  member and no links out stays at 0 for good (`lost_group_stays`) and ends at
  (0, 0, 1) (`lost_ends`).
-/

namespace Confinite

open Real Finset Return

variable {n : ℕ}

/-! ## The equations -/

/-- The restoration pull on respective i's hold: κᵣ Σ_j m i j (C_j − C_i). -/
def restore (κr : ℝ) (m : Fin n → Fin n → ℝ) (C : Fin n → ℝ) (i : Fin n) : ℝ :=
  κr * ∑ j, m i j * (C j - C i)

/-- Respective i's hold: the paper's equation plus restoration. -/
def netC (α γ κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ) (i : Fin n) : ℝ :=
  exoC α γ (C i) (E i) (A i) + restore κr m C i

/-- Restoration is WeLink's sharing, acting on holds instead of wholeness. -/
theorem restore_is_share (κr : ℝ) (m : Fin n → Fin n → ℝ) (C : Fin n → ℝ) (i : Fin n) :
    restore κr m C i = WeLink.share κr m C i := rfl

/-- When every hold is equal, restoration adds nothing. -/
theorem restore_equal (κr c : ℝ) (m : Fin n → Fin n → ℝ) (i : Fin n) :
    restore κr m (fun _ => c) i = 0 := by
  simp [restore]

/-- A whole network at Asis (every C = 1, E = 0, A = 1) is at rest. -/
theorem net_asis_rest (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (i : Fin n) :
    netC α γ κr m (fun _ => 1) (fun _ => 0) (fun _ => 1) i = 0 ∧
      exoE β δ lam 0 1 = 0 ∧ exoA η 1 0 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [netC, restore_equal]
    simp [exoC]
  · simp [exoE]
  · simp [exoA]

/-- Sharing, not a source: with links both ways, the pulls add to 0 over the network. -/
theorem restore_total (κr : ℝ) (m : Fin n → Fin n → ℝ) (hm : ∀ i j, m i j = m j i)
    (C : Fin n → ℝ) : ∑ i, restore κr m C i = 0 := by
  have h1 : ∑ i, ∑ j, m i j * (C j - C i) = ∑ i, ∑ j, m i j * (C i - C j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by rw [hm b a]))
  have h2 : ∑ i, ∑ j, m i j * (C i - C j) = -∑ i, ∑ j, m i j * (C j - C i) := by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  have h0 : ∑ i, ∑ j, m i j * (C j - C i) = 0 := by linarith
  simp only [restore, ← Finset.mul_sum, h0, mul_zero]

/-- Restoration never moves the network away from wholeness: with v_i = 1 − C_i, it
adds Σ v_i (restoration on i) ≥ 0 to the holds, so Σ v_i² can only shrink by it. -/
theorem restore_energy (κr : ℝ) (hκ : 0 ≤ κr) (m : Fin n → Fin n → ℝ)
    (hm0 : ∀ i j, 0 ≤ m i j) (hm : ∀ i j, m i j = m j i) (C : Fin n → ℝ) :
    0 ≤ ∑ i, (1 - C i) * restore κr m C i := by
  have hid : 2 * ∑ i, ∑ j, m i j * (1 - C i) * ((1 - C j) - (1 - C i))
      = -∑ i, ∑ j, m i j * ((1 - C i) - (1 - C j)) ^ 2 :=
    WeLink.share_sum_identity m hm (fun i => 1 - C i)
  have hsq : 0 ≤ ∑ i, ∑ j, m i j * ((1 - C i) - (1 - C j)) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hm0 i j) (sq_nonneg _)))
  have hS : ∑ i, ∑ j, m i j * (1 - C i) * ((1 - C j) - (1 - C i)) ≤ 0 := by linarith
  have hpt : ∀ i, (1 - C i) * restore κr m C i
      = -(κr * ∑ j, m i j * (1 - C i) * ((1 - C j) - (1 - C i))) := by
    intro i
    simp only [restore, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [hpt, Finset.sum_neg_distrib, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hS hκ]

/-! ## Near Asis (Proposition 4) -/

/-- The hold equation written around Asis: with C_i = 1 − v_i, E = 0, A = 1, the change
of hold is α v_i − κᵣ Σ m i j (v_j − v_i) − α v_i², so v_i changes by
−α v_i + κᵣ Σ m i j (v_j − v_i) up to the small term α v_i². -/
theorem net_expand_C (α γ κr : ℝ) (m : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (i : Fin n) :
    netC α γ κr m (fun j => 1 - v j) (fun _ => 0) (fun _ => 1) i
      = α * v i - κr * ∑ j, m i j * (v j - v i) - α * v i ^ 2 := by
  have hs : ∑ j, m i j * ((1 - v j) - (1 - v i)) = -∑ j, m i j * (v j - v i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [netC, restore, exoC]
  rw [hs]
  ring

/-- The straight-line part near Asis returns every hold at rate at least α:
Σ v_i v_i' ≤ −α Σ v_i² (WeLink's energy with η = α, ω = κᵣ). -/
theorem net_linear_energy (α κr : ℝ) (hκ : 0 ≤ κr) (m : Fin n → Fin n → ℝ)
    (hm0 : ∀ i j, 0 ≤ m i j) (hm : ∀ i j, m i j = m j i) (v : Fin n → ℝ) :
    ∑ i, v i * (-α * v i + κr * ∑ j, m i j * (v j - v i)) ≤ -α * ∑ i, v i ^ 2 :=
  WeLink.we_energy α κr hκ m hm0 hm v

/-- Two respectives sharing m at Asis: the holds' part of the straight-line system. -/
def netJ2 (α κr μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := WeLink.weJ α (κr * μ)

/-- Its rates are exactly −α and −α − 2κᵣ m. -/
theorem net_two_charpoly (α κr μ x : ℝ) :
    (netJ2 α κr μ - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det
      = (x + α) * (x + α + 2 * (κr * μ)) :=
  WeLink.we_two_charpoly α (κr * μ) x

/-- Both are negative, and with E and A's rates −βλ and −η (Asis.lean) the network's
Asis is stable: Proposition 4. -/
theorem net_two_stable (α κr μ : ℝ) (hα : 0 < α) (hκ : 0 ≤ κr) (hμ : 0 ≤ μ) :
    -α < 0 ∧ -α - 2 * (κr * μ) < 0 :=
  WeLink.we_two_stable α (κr * μ) hα (mul_nonneg hκ hμ)

/-! ## Order: restoration keeps it, rivals break it -/

/-- Kamke's condition for restoration: if every other hold is at least as high and
mine is the same, my restoration is at least as large. -/
theorem restore_cooperative (κr : ℝ) (hκ : 0 ≤ κr) (m : Fin n → Fin n → ℝ)
    (hm0 : ∀ i j, 0 ≤ m i j) (C C' : Fin n → ℝ) (i : Fin n) (hle : ∀ j, C j ≤ C' j)
    (heq : C i = C' i) : restore κr m C i ≤ restore κr m C' i := by
  unfold restore
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => ?_)) hκ
  rw [heq]
  exact mul_le_mul_of_nonneg_left (by linarith [hle j]) (hm0 i j)

/-- So the whole hold equation keeps the order (C up) with restoration on. -/
theorem netC_cooperative (α γ κr : ℝ) (hκ : 0 ≤ κr) (m : Fin n → Fin n → ℝ)
    (hm0 : ∀ i j, 0 ≤ m i j) (C C' E A : Fin n → ℝ) (i : Fin n) (hle : ∀ j, C j ≤ C' j)
    (heq : C i = C' i) : netC α γ κr m C E A i ≤ netC α γ κr m C' E A i := by
  have h := restore_cooperative κr hκ m hm0 C C' i hle heq
  unfold netC
  rw [heq]
  linarith

/-- Rivals push the other way: a higher rival hold lowers mine (Rivals.lean's equation). -/
theorem rivals_compete (α γ κ : ℝ) (r : Fin n → Fin n → ℝ) (C C' E A : Fin n → ℝ)
    (i : Fin n) (hk : 0 ≤ α * A i * C' i * κ) (hr : ∀ j, 0 ≤ r i j) (hle : ∀ j, C j ≤ C' j)
    (heq : C i = C' i) : Rivals.rivC α γ κ r C' E A i ≤ Rivals.rivC α γ κ r C E A i := by
  have hs : ∑ j, r i j * C j ≤ ∑ j, r i j * C' j :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hr j))
  unfold Rivals.rivC Rivals.pairC
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_left hs hk]

/-- And strictly, when a rival's hold is really higher: rivals break Kamke's order. -/
theorem rivals_break_order (α γ κ : ℝ) (r : Fin n → Fin n → ℝ) (C C' E A : Fin n → ℝ)
    (i j : Fin n) (hk : 0 < α * A i * C' i * κ) (hr : ∀ j, 0 ≤ r i j)
    (hle : ∀ j, C j ≤ C' j) (heq : C i = C' i) (hrj : 0 < r i j) (hlt : C j < C' j) :
    Rivals.rivC α γ κ r C' E A i < Rivals.rivC α γ κ r C E A i := by
  have hs : ∑ j, r i j * C j < ∑ j, r i j * C' j :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hr j))
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hlt hrj⟩
  unfold Rivals.rivC Rivals.pairC
  rw [heq]
  nlinarith [mul_lt_mul_of_pos_left hs hk]

/-! ## Theorem 1: total loss, and revival -/

/-- Lost respectives with no links out of their group stay at rest: nothing in the
equations can bring them back. -/
theorem lost_stay_lost (α γ κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ)
    (S : Finset (Fin n)) (hcl : ∀ i ∈ S, ∀ j, j ∉ S → m i j = 0)
    (hlost : ∀ i ∈ S, C i = 0) (i : Fin n) (hi : i ∈ S) :
    netC α γ κr m C E A i = 0 := by
  have hz : ∑ j, m i j * (C j - C i) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hj : j ∈ S
    · rw [hlost j hj, hlost i hi]
      ring
    · rw [hcl i hi j hj]
      ring
  unfold netC restore
  rw [hz]
  unfold exoC
  rw [hlost i hi]
  ring

/-- A lost respective linked to a living one starts to come back at once. -/
theorem revived (α γ κr : ℝ) (hκ : 0 < κr) (m : Fin n → Fin n → ℝ)
    (hm0 : ∀ i j, 0 ≤ m i j) (C E A : Fin n → ℝ) (hC : ∀ j, 0 ≤ C j) (i j : Fin n)
    (hi : C i = 0) (hmj : 0 < m i j) (hCj : 0 < C j) : 0 < netC α γ κr m C E A i := by
  have hpos : 0 < ∑ k, m i k * (C k - C i) := by
    refine Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · rw [hi, sub_zero]
      exact mul_nonneg (hm0 i k) (hC k)
    · rw [hi, sub_zero]
      exact mul_pos hmj hCj
  have hx : exoC α γ (C i) (E i) (A i) = 0 := by
    unfold exoC
    rw [hi]
    ring
  unfold netC restore
  rw [hx]
  nlinarith [mul_pos hκ hpos]

/-! ## Paths -/

/-- C, E, A (one function of time for each respective) follow the network's equations
from time 0 on. -/
def NetPath (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ) : Prop :=
  ∀ i t, 0 ≤ t →
    HasDerivAt (C i) (netC α γ κr m (fun j => C j t) (fun j => E j t) (fun j => A j t) i) t ∧
    HasDerivAt (E i) (exoE β δ lam (E i t) (A i t)) t ∧
    HasDerivAt (A i) (exoA η (C i t) (E i t) (A i t)) t

/-- Return.first_exit3 for any number of margins: margins that start above 0, and are
above 0 at any time τ up to which all have stayed at least 0, stay above 0 for good. -/
theorem first_exitN (g : Fin n → ℝ → ℝ) (hc : ∀ i, ContinuousOn (g i) (Set.Ici 0))
    (h0 : ∀ i, 0 < g i 0)
    (hstep : ∀ τ, 0 ≤ τ → (∀ s, 0 ≤ s → s ≤ τ → ∀ i, 0 ≤ g i s) → ∀ i, 0 < g i τ)
    (t1 : ℝ) (ht1 : 0 ≤ t1) (i : Fin n) : 0 < g i t1 := by
  by_contra hcon
  push Not at hcon
  set S : Set ℝ := ⋃ k, Set.Icc 0 t1 ∩ g k ⁻¹' Set.Iic 0
  have hSc : IsClosed S := isClosed_iUnion_of_finite (fun k =>
    ((hc k).mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have hSne : S.Nonempty := ⟨t1, Set.mem_iUnion.2 ⟨i, ⟨ht1, le_rfl⟩, hcon⟩⟩
  have hSb : BddBelow S := ⟨0, fun t ht => by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ht
    exact hk.1.1⟩
  have hτS : sInf S ∈ S := hSc.csInf_mem hSne hSb
  obtain ⟨k0, hk0⟩ := Set.mem_iUnion.1 hτS
  have hτ0 : 0 ≤ sInf S := hk0.1.1
  have hτt : sInf S ≤ t1 := hk0.1.2
  have hbefore : ∀ s, 0 ≤ s → s < sInf S → ∀ k, 0 < g k s := by
    intro s hs hsτ k
    by_contra h
    push Not at h
    have hmem : s ∈ S := Set.mem_iUnion.2 ⟨k, ⟨hs, hsτ.le.trans hτt⟩, h⟩
    exact absurd (csInf_le hSb hmem) (not_le.2 hsτ)
  have hall : ∀ s, 0 ≤ s → s ≤ sInf S → ∀ k, 0 ≤ g k s := by
    intro s hs hsτ k
    rcases hsτ.lt_or_eq with h | h
    · exact (hbefore s hs h k).le
    · rw [h]
      exact first_touch_nonneg (g k) (hc k) (h0 k) (sInf S) hτ0
        (fun s hs hst => hbefore s hs hst k)
  have hp := hstep (sInf S) hτ0 hall k0
  have hbad : g k0 (sInf S) ≤ 0 := hk0.2
  linarith

/-- A respective alive at the start stays alive: no hold reaches 0 in finite time, with
any links and any restoration strength. -/
theorem net_alive (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hP : NetPath α β γ δ η lam κr m C E A)
    (h0 : ∀ i, 0 < C i 0) : ∀ t, 0 ≤ t → ∀ i, 0 < C i t := by
  have hCc : ∀ i, ContinuousOn (C i) (Set.Ici 0) :=
    fun i t ht => (hP i t ht).1.continuousAt.continuousWithinAt
  have hEc : ∀ i, ContinuousOn (E i) (Set.Ici 0) :=
    fun i t ht => (hP i t ht).2.1.continuousAt.continuousWithinAt
  have hAc : ∀ i, ContinuousOn (A i) (Set.Ici 0) :=
    fun i t ht => (hP i t ht).2.2.continuousAt.continuousWithinAt
  intro t ht i
  refine first_exitN C hCc h0 ?_ t ht i
  intro τ hτ hall k
  have hAk := hAc k
  have hCk := hCc k
  have hEk := hEc k
  refine stays_pos_upto (C k)
    (fun s => netC α γ κr m (fun j => C j s) (fun j => E j s) (fun j => A j s) k)
    (fun s => α * A k s * (1 - C k s) - γ * E k s - κr * ∑ j, m k j) τ hτ
    (fun s hs => (hP k s hs).1) (by fun_prop) (fun s hs hsτ => ?_) (h0 k)
  have hsplit : ∑ j, m k j * (C j s - C k s) = ∑ j, m k j * C j s - (∑ j, m k j) * C k s := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hnn : 0 ≤ κr * ∑ j, m k j * C j s :=
    mul_nonneg hκ (Finset.sum_nonneg (fun j _ => mul_nonneg (hm0 k j) (hall s hs hsτ j)))
  simp only [netC, restore, exoC]
  rw [hsplit]
  nlinarith [hnn]

/-- One respective's outside word and wholeness stay in [0, 1], whatever its hold does,
as long as the hold stays at least 0 (only the E and A equations are used). -/
theorem ea_walls (β δ η lam : ℝ) (C E A : ℝ → ℝ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hCnn : ∀ t, 0 ≤ t → 0 ≤ C t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) :
    ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 := by
  have hEc : ContinuousOn E (Set.Ici 0) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Set.Ici 0) := fun t ht => (hA t ht).continuousAt.continuousWithinAt
  have hEnn : ∀ t, 0 ≤ t → 0 ≤ E t := by
    intro t ht
    refine stays_nonneg E (fun t => exoE β δ lam (E t) (A t))
      (fun t => -(β * lam) + δ * (1 - A t) * (1 - E t)) hE (by fun_prop)
      (fun s _ => le_of_eq (by simp only [exoE]; ring)) hE0 t ht
  have hE1 : ∀ t, 0 ≤ t → 0 ≤ 1 - E t := by
    intro t ht
    refine stays_nonneg (fun t => 1 - E t) (fun t => 0 - exoE β δ lam (E t) (A t))
      (fun t => -(δ * (1 - A t) * E t)) (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hE t ht))
      (by fun_prop) (fun s hs => ?_) (by linarith) t ht
    simp only [exoE]
    nlinarith [mul_nonneg hβlam (hEnn s hs)]
  have hA1 : ∀ t, 0 ≤ t → 0 ≤ 1 - A t := by
    intro t ht
    refine stays_nonneg (fun t => 1 - A t) (fun t => 0 - exoA η (C t) (E t) (A t))
      (fun _ => -η) (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hA t ht))
      continuousOn_const (fun s _ => ?_) (by linarith) t ht
    simp only [exoA]
    nlinarith [mul_nonneg hη.le (le_max_right (E s - C s) 0)]
  have hAnn : ∀ t, 0 ≤ t → 0 ≤ A t := by
    intro t ht
    refine stays_nonneg A (fun t => exoA η (C t) (E t) (A t)) (fun _ => -η) hA
      continuousOn_const (fun s hs => ?_) hA00 t ht
    have hmx : max (E s - C s) 0 ≤ 1 := max_le (by linarith [hE1 s hs, hCnn s hs]) zero_le_one
    simp only [exoA]
    nlinarith [mul_nonneg hη.le (sub_nonneg.2 hmx)]
  intro t ht
  exact ⟨hEnn t ht, by linarith [hE1 t ht], hAnn t ht, by linarith [hA1 t ht]⟩

/-- The network stays in the cube: every hold above 0, every outside word and every
wholeness in [0, 1]. -/
theorem net_walls (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 < C i 0)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) :
    ∀ i t, 0 ≤ t → 0 < C i t ∧ 0 ≤ E i t ∧ E i t ≤ 1 ∧ 0 ≤ A i t ∧ A i t ≤ 1 := by
  have halive := net_alive α β γ δ η lam κr m C E A hκ hm0 hP h0
  intro i t ht
  have hw := ea_walls β δ η lam (C i) (E i) (A i) hη hβlam (fun s hs => (hP i s hs).2.1)
    (fun s hs => (hP i s hs).2.2) (fun s hs => (halive s hs i).le) (hE0 i) (hE10 i) (hA00 i)
    (hA10 i) t ht
  exact ⟨halive t ht i, hw⟩

/-- `first_exitN` up to a time t1: the step need only hold up to t1. -/
theorem first_exitN_upto (g : Fin n → ℝ → ℝ) (t1 : ℝ) (ht1 : 0 ≤ t1)
    (hc : ∀ i, ContinuousOn (g i) (Set.Ici 0)) (h0 : ∀ i, 0 < g i 0)
    (hstep : ∀ τ, 0 ≤ τ → τ ≤ t1 → (∀ s, 0 ≤ s → s ≤ τ → ∀ i, 0 ≤ g i s) → ∀ i, 0 < g i τ)
    (i : Fin n) : 0 < g i t1 := by
  by_contra hcon
  push Not at hcon
  set S : Set ℝ := ⋃ k, Set.Icc 0 t1 ∩ g k ⁻¹' Set.Iic 0
  have hSc : IsClosed S := isClosed_iUnion_of_finite (fun k =>
    ((hc k).mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have hSne : S.Nonempty := ⟨t1, Set.mem_iUnion.2 ⟨i, ⟨ht1, le_rfl⟩, hcon⟩⟩
  have hSb : BddBelow S := ⟨0, fun t ht => by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ht
    exact hk.1.1⟩
  have hτS : sInf S ∈ S := hSc.csInf_mem hSne hSb
  obtain ⟨k0, hk0⟩ := Set.mem_iUnion.1 hτS
  have hτ0 : 0 ≤ sInf S := hk0.1.1
  have hτt : sInf S ≤ t1 := hk0.1.2
  have hbefore : ∀ s, 0 ≤ s → s < sInf S → ∀ k, 0 < g k s := by
    intro s hs hsτ k
    by_contra h
    push Not at h
    have hmem : s ∈ S := Set.mem_iUnion.2 ⟨k, ⟨hs, hsτ.le.trans hτt⟩, h⟩
    exact absurd (csInf_le hSb hmem) (not_le.2 hsτ)
  have hall : ∀ s, 0 ≤ s → s ≤ sInf S → ∀ k, 0 ≤ g k s := by
    intro s hs hsτ k
    rcases hsτ.lt_or_eq with h | h
    · exact (hbefore s hs h k).le
    · rw [h]
      exact first_touch_nonneg (g k) (hc k) (h0 k) (sInf S) hτ0
        (fun s hs hst => hbefore s hs hst k)
  have hp := hstep (sInf S) hτ0 hτt hall k0
  have hbad : g k0 (sInf S) ≤ 0 := hk0.2
  linarith

/-- A hold that starts at 0 or above never goes below 0, with any links. (Each hold is
lifted by ε e^(K t), with K above every self-growth rate up to the time asked about, and
ε then goes to 0.) -/
theorem net_nonneg (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hP : NetPath α β γ δ η lam κr m C E A)
    (h0 : ∀ i, 0 ≤ C i 0) : ∀ i t, 0 ≤ t → 0 ≤ C i t := by
  have hCc : ∀ i, ContinuousOn (C i) (Set.Ici 0) :=
    fun i t ht => (hP i t ht).1.continuousAt.continuousWithinAt
  have hEc : ∀ i, ContinuousOn (E i) (Set.Ici 0) :=
    fun i t ht => (hP i t ht).2.1.continuousAt.continuousWithinAt
  have hAc : ∀ i, ContinuousOn (A i) (Set.Ici 0) :=
    fun i t ht => (hP i t ht).2.2.continuousAt.continuousWithinAt
  intro i t1 ht1
  -- each self-growth rate α A (1 − C) − γ E is bounded on [0, t1]
  have hb : ∀ k, ∃ B : ℝ, ∀ x ∈ Set.Icc 0 t1,
      ‖α * A k x * (1 - C k x) - γ * E k x‖ ≤ B := by
    intro k
    have hAk := hAc k
    have hCk := hCc k
    have hEk := hEc k
    have hq : ContinuousOn (fun x => α * A k x * (1 - C k x) - γ * E k x) (Set.Ici 0) := by
      fun_prop
    exact isCompact_Icc.exists_bound_of_continuousOn (hq.mono Set.Icc_subset_Ici_self)
  choose B hB using hb
  obtain ⟨K, hK⟩ : ∃ y : ℝ, y = ∑ k, |B k| := ⟨_, rfl⟩
  have hqK : ∀ k x, x ∈ Set.Icc 0 t1 → α * A k x * (1 - C k x) - γ * E k x ≤ K := by
    intro k x hx
    have h1 := hB k x hx
    rw [Real.norm_eq_abs] at h1
    have h2 : |B k| ≤ K := by
      rw [hK]
      exact Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ k)
    linarith [le_abs_self (α * A k x * (1 - C k x) - γ * E k x), le_abs_self (B k)]
  by_contra hneg
  push Not at hneg
  obtain ⟨ε, hεdef⟩ : ∃ y : ℝ, y = -C i t1 / 2 * exp (-(K * t1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεdef]
    exact mul_pos (by linarith) (exp_pos _)
  have hεe : ε * exp (K * t1) = -C i t1 / 2 := by
    rw [hεdef, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hlin : ∀ s, HasDerivAt (fun x => K * x) K s := fun s => by
    simpa using (hasDerivAt_id s).const_mul K
  have hexpK : ∀ s, HasDerivAt (fun x => ε * exp (K * x)) (ε * (exp (K * s) * K)) s :=
    fun s => ((hlin s).exp).const_mul ε
  have hpos := first_exitN_upto (fun k s => C k s + ε * exp (K * s)) t1 ht1
    (fun k => (hCc k).add (by fun_prop))
    (fun k => show 0 < C k 0 + ε * exp (K * 0) by
      simp only [mul_zero, exp_zero, mul_one]
      linarith [h0 k]) ?_ i
  · have h : 0 < C i t1 + ε * exp (K * t1) := hpos
    linarith
  intro τ hτ hτt hall k
  have hAk := hAc k
  have hCk := hCc k
  have hEk := hEc k
  refine stays_pos_upto (fun s => C k s + ε * exp (K * s))
    (fun s => netC α γ κr m (fun j => C j s) (fun j => E j s) (fun j => A j s) k
      + ε * (exp (K * s) * K))
    (fun s => α * A k s * (1 - C k s) - γ * E k s - κr * ∑ j, m k j) τ hτ
    (fun s hs => (hP k s hs).1.add (hexpK s)) (by fun_prop) (fun s hs hsτ => ?_)
    (show 0 < C k 0 + ε * exp (K * 0) by
      simp only [mul_zero, exp_zero, mul_one]
      linarith [h0 k])
  have hq := hqK k s ⟨hs, hsτ.trans hτt⟩
  have hsum : ∑ j, m k j * (-(ε * exp (K * s))) ≤ ∑ j, m k j * C j s := by
    refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (hm0 k j))
    have h : 0 ≤ C j s + ε * exp (K * s) := hall s hs hsτ j
    linarith
  rw [← Finset.sum_mul] at hsum
  have h1 := mul_le_mul_of_nonneg_left hsum hκ
  have h2 : 0 ≤ ε * exp (K * s) * (K - (α * A k s * (1 - C k s) - γ * E k s)) :=
    mul_nonneg (mul_pos hε (exp_pos _)).le (by linarith)
  have hsplit : ∑ j, m k j * (C j s - C k s) = ∑ j, m k j * C j s - (∑ j, m k j) * C k s := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [netC, restore, exoC]
  rw [hsplit]
  linear_combination h1 + h2

/-- So the network stays in the cube from any start in it. -/
theorem net_walls0 (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) :
    ∀ i t, 0 ≤ t → 0 ≤ C i t ∧ 0 ≤ E i t ∧ E i t ≤ 1 ∧ 0 ≤ A i t ∧ A i t ≤ 1 := by
  have hnn := net_nonneg α β γ δ η lam κr m C E A hκ hm0 hP h0
  intro i t ht
  have hw := ea_walls β δ η lam (C i) (E i) (A i) hη hβlam (fun s hs => (hP i s hs).2.1)
    (fun s hs => (hP i s hs).2.2) (fun s hs => hnn i s hs) (hE0 i) (hE10 i) (hA00 i)
    (hA10 i) t ht
  exact ⟨hnn i t ht, hw⟩

/-- And no hold rises above 1. -/
theorem net_c_le_one (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hη : 0 < η)
    (hβlam : 0 ≤ β * lam) (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0)
    (hC10 : ∀ i, C i 0 ≤ 1) (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1)
    (hA00 : ∀ i, 0 ≤ A i 0) (hA10 : ∀ i, A i 0 ≤ 1) :
    ∀ i t, 0 ≤ t → C i t ≤ 1 := by
  have hw := net_walls0 α β γ δ η lam κr m C E A hκ hm0 hη hβlam hP h0 hE0 hE10 hA00 hA10
  have hCc : ∀ i, ContinuousOn (C i) (Set.Ici 0) :=
    fun i t ht => (hP i t ht).1.continuousAt.continuousWithinAt
  have hEc : ∀ i, ContinuousOn (E i) (Set.Ici 0) :=
    fun i t ht => (hP i t ht).2.1.continuousAt.continuousWithinAt
  have hAc : ∀ i, ContinuousOn (A i) (Set.Ici 0) :=
    fun i t ht => (hP i t ht).2.2.continuousAt.continuousWithinAt
  intro i t ht
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  have hb := first_exitN (fun k s => 1 + ε - C k s)
    (fun k => continuousOn_const.sub (hCc k))
    (fun k => show 0 < 1 + ε - C k 0 by linarith [hC10 k]) ?_ t ht i
  · have hb' : 0 < 1 + ε - C i t := hb
    linarith
  intro τ hτ hall k
  have hAk := hAc k
  have hCk := hCc k
  refine stays_pos_upto (fun s => 1 + ε - C k s)
    (fun s => 0 - netC α γ κr m (fun j => C j s) (fun j => E j s) (fun j => A j s) k)
    (fun s => -(α * A k s * C k s) - κr * ∑ j, m k j) τ hτ
    (fun s hs => (hasDerivAt_const s (1 + ε)).sub (hP k s hs).1) (by fun_prop)
    (fun s hs hsτ => ?_) (show 0 < 1 + ε - C k 0 by linarith [hC10 k])
  obtain ⟨hCnn, hEnn, _, hAnn, _⟩ := hw k s hs
  have hsplit : ∑ j, m k j * (C j s - C k s)
      = (∑ j, m k j) * (1 + ε - C k s) - ∑ j, m k j * (1 + ε - C j s) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hR : 0 ≤ ∑ j, m k j * (1 + ε - C j s) := by
    refine Finset.sum_nonneg (fun j _ => mul_nonneg (hm0 k j) ?_)
    exact hall s hs hsτ j
  simp only [netC, restore, exoC]
  rw [hsplit]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hα hAnn) hCnn) hε.le,
    mul_nonneg (mul_nonneg hγ hEnn) hCnn, mul_nonneg hκ hR]

/-! ## Theorem 3 for networks, βλ > δ/4 -/

/-- Return.quarter_box using only the E and A equations: with δ(1 + κ)/4 < βλ and ρ
below both rates, 1 − A and (1 + κ)E stay below M e^(−ρ t), for any hold C that
keeps the walls (so with restoration too). -/
theorem quarter_box_of (β δ η lam κ ρ x M : ℝ) (C E A : ℝ → ℝ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hκ : 0 ≤ κ)
    (hxid : (1 + κ) * x = η * κ) (hρx : ρ < x)
    (hρR : ρ < β * lam - δ * (1 + κ) / 4)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ E t ∧ 0 ≤ C t ∧ A t ≤ 1 ∧ E t ≤ 1)
    (hM1 : 1 - A 0 < M) (hM2 : (1 + κ) * E 0 < M) :
    ∀ t, 0 ≤ t → 1 - A t < M * exp (-ρ * t) ∧ (1 + κ) * E t < M * exp (-ρ * t) := by
  have hE0 : 0 ≤ E 0 := (hw 0 le_rfl).1
  have h1κ : 0 < 1 + κ := by linarith
  have hM : 0 < M := by linarith [mul_nonneg h1κ.le hE0]
  have hlin : ∀ t, HasDerivAt (fun x => -ρ * x) (-ρ) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (-ρ)
  have hexp : ∀ t, HasDerivAt (fun x => M * exp (-ρ * x)) (M * (exp (-ρ * t) * -ρ)) t :=
    fun t => ((hlin t).exp).const_mul M
  have hpush : ∀ t, 0 ≤ t → 0 ≤ M * exp (-ρ * t) - (1 - A t) →
      0 ≤ M * exp (-ρ * t) - (1 + κ) * E t → 0 ≤ (fun _ => (1 : ℝ)) t →
      (M * exp (-ρ * t) - (1 - A t) = 0 →
        0 < M * (exp (-ρ * t) * -ρ) - (0 - exoA η (C t) (E t) (A t))) ∧
      (M * exp (-ρ * t) - (1 + κ) * E t = 0 →
        0 < M * (exp (-ρ * t) * -ρ) - (1 + κ) * exoE β δ lam (E t) (A t)) ∧
      ((fun _ => (1 : ℝ)) t = 0 → 0 < (fun _ => (0 : ℝ)) t) := by
    intro t ht hg1 hg2 _
    obtain ⟨hEnn, hCnn, hA1, hE1⟩ := hw t ht
    have hX : 0 < M * exp (-ρ * t) := mul_pos hM (exp_pos _)
    refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
    · -- 1 − A is at the bound: wholeness returns faster than the bound falls
      have hAt : A t = 1 - M * exp (-ρ * t) := by linarith
      have hmx : max (E t - C t) 0 ≤ E t := max_le (by linarith) hEnn
      have h1 : η * (M * exp (-ρ * t) - E t) ≤ exoA η (C t) (E t) (A t) := by
        unfold exoA
        rw [hAt]
        nlinarith [mul_le_mul_of_nonneg_left hmx hη.le]
      have h2 : η * κ * (M * exp (-ρ * t)) ≤ (1 + κ) * (η * (M * exp (-ρ * t) - E t)) := by
        nlinarith [mul_nonneg hη.le hg2]
      have h3 : (1 + κ) * ρ * (M * exp (-ρ * t)) < η * κ * (M * exp (-ρ * t)) := by
        have hxX : (1 + κ) * x * (M * exp (-ρ * t)) = η * κ * (M * exp (-ρ * t)) := by
          rw [hxid]
        nlinarith [mul_pos (mul_pos h1κ (sub_pos.2 hρx)) hX]
      have h1' := mul_le_mul_of_nonneg_left h1 h1κ.le
      by_contra hneg
      push Not at hneg
      have h4 := mul_le_mul_of_nonneg_left hneg h1κ.le
      nlinarith
    · -- (1 + κ)E is at the bound: the outside word fades faster than the bound falls
      have hEX : (1 + κ) * E t = M * exp (-ρ * t) := by linarith
      have hEpos : 0 < E t := by
        by_contra h
        push Not at h
        nlinarith
      have hg1' : 1 - A t ≤ (1 + κ) * E t := by linarith
      have hq : (1 - A t) * (1 - E t) ≤ (1 + κ) / 4 := by
        nlinarith [mul_le_mul_of_nonneg_right hg1' (sub_nonneg.2 hE1),
          mul_nonneg h1κ.le (sq_nonneg (2 * E t - 1))]
      have hE' : exoE β δ lam (E t) (A t) ≤ -(β * lam - δ * (1 + κ) / 4) * E t := by
        unfold exoE
        nlinarith [mul_le_mul_of_nonneg_left hq (mul_nonneg hδ hEnn)]
      have hρX : ρ * (M * exp (-ρ * t)) = ρ * ((1 + κ) * E t) := by rw [hEX]
      nlinarith [mul_le_mul_of_nonneg_left hE' h1κ.le,
        mul_pos (mul_pos h1κ hEpos) (sub_pos.2 hρR)]
    · norm_num at hz
  have hb := barrier3 (fun t => M * exp (-ρ * t) - (1 - A t))
    (fun t => M * exp (-ρ * t) - (1 + κ) * E t) (fun _ => (1 : ℝ))
    (fun t => M * (exp (-ρ * t) * -ρ) - (0 - exoA η (C t) (E t) (A t)))
    (fun t => M * (exp (-ρ * t) * -ρ) - (1 + κ) * exoE β δ lam (E t) (A t))
    (fun _ => (0 : ℝ))
    (fun t ht => (hexp t).sub ((hasDerivAt_const t (1 : ℝ)).sub (hA t ht)))
    (fun t ht => (hexp t).sub ((hE t ht).const_mul (1 + κ)))
    (fun t _ => hasDerivAt_const t (1 : ℝ))
    (by simp only [mul_zero, exp_zero, mul_one]; linarith)
    (by simp only [mul_zero, exp_zero, mul_one]; linarith)
    (by norm_num) hpush
  intro t ht
  have h123 : 0 < M * exp (-ρ * t) - (1 - A t) ∧ 0 < M * exp (-ρ * t) - (1 + κ) * E t ∧
      (0 : ℝ) < 1 := hb t ht
  obtain ⟨h1, h2, _⟩ := h123
  exact ⟨by linarith, by linarith⟩

/-- Theorem 3, first half, for networks with βλ > δ/4: every outside word and every
wound fades, all at one rate: E_i(t) and 1 − A_i(t) stay below M e^(−ρ t). -/
theorem net_fade (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hκr : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hq : δ / 4 < β * lam) (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 ≤ M ∧ ∀ i t, 0 ≤ t →
      1 - A i t < M * exp (-ρ * t) ∧ E i t < M * exp (-ρ * t) := by
  have hL : 0 < β * lam := by linarith
  have hw := net_walls0 α β γ δ η lam κr m C E A hκr hm0 hη hL.le hP h0 hE0 hE10 hA00 hA10
  -- κ with δ κ < 4βλ − δ, then x = ηκ/(1 + κ) and ρ below both rates (as in global_quarter)
  have hD : 0 < 4 * (β * lam) - δ := by linarith
  have h2d : 0 < 2 * δ + 2 := by linarith
  obtain ⟨κ, hκid, hκ0⟩ : ∃ k : ℝ, (2 * δ + 2) * k = 4 * (β * lam) - δ ∧ 0 < k :=
    ⟨(4 * (β * lam) - δ) / (2 * δ + 2), mul_div_cancel₀ _ h2d.ne', div_pos hD h2d⟩
  have hδκ : 0 ≤ δ * κ := mul_nonneg hδ hκ0.le
  have hR : 0 < β * lam - δ * (1 + κ) / 4 := by nlinarith
  have h1κ : 0 < 1 + κ := by linarith
  obtain ⟨x, hxid, hx0⟩ : ∃ y : ℝ, (1 + κ) * y = η * κ ∧ 0 < y :=
    ⟨η * κ / (1 + κ), mul_div_cancel₀ _ h1κ.ne', div_pos (mul_pos hη hκ0) h1κ⟩
  have hρ0 : 0 < min (x / 2) ((β * lam - δ * (1 + κ) / 4) / 2) :=
    lt_min (by linarith) (by linarith)
  have hρx : min (x / 2) ((β * lam - δ * (1 + κ) / 4) / 2) < x :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρR : min (x / 2) ((β * lam - δ * (1 + κ) / 4) / 2) < β * lam - δ * (1 + κ) / 4 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨min (x / 2) ((β * lam - δ * (1 + κ) / 4) / 2), 2 + κ, hρ0, by linarith,
    fun i t ht => ?_⟩
  have hbox := quarter_box_of β δ η lam κ (min (x / 2) ((β * lam - δ * (1 + κ) / 4) / 2)) x
    (2 + κ) (C i) (E i) (A i) hδ hη hκ0.le hxid hρx hρR (fun s hs => (hP i s hs).2.1)
    (fun s hs => (hP i s hs).2.2)
    (fun s hs => by
      obtain ⟨hc, he, he1, _, ha1⟩ := hw i s hs
      exact ⟨he, hc, ha1, he1⟩)
    (by linarith [hA00 i]) (by nlinarith [mul_nonneg h1κ.le (sub_nonneg.2 (hE10 i))])
    t ht
  obtain ⟨hb1, hb2⟩ := hbox
  have hEnn := (hw i t ht).2.1
  exact ⟨hb1, by nlinarith [mul_nonneg hκ0.le hEnn]⟩

/-- Theorem 3 for networks, βλ > δ/4: the whole network reaches Asis. However close to
whole you ask for (any c < 1), from some time on every hold is above c (and at most 1),
and every wholeness and outside word is within 1 − c of Asis. -/
theorem net_repair (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hκr : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hq : δ / 4 < β * lam) (hP : NetPath α β γ δ η lam κr m C E A)
    (h0 : ∀ i, 0 < C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (c : ℝ) (hc : c < 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ i,
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c := by
  have hL : 0 < β * lam := by linarith
  have hw := net_walls α β γ δ η lam κr m C E A hκr hm0 hη hL.le hP h0 hE0 hE10 hA00 hA10
  have hle1 := net_c_le_one α β γ δ η lam κr m C E A hα.le hγ hκr hm0 hη hL.le hP
    (fun i => (h0 i).le) hC10 hE0 hE10 hA00 hA10
  obtain ⟨ρ, M, hρ, hM, hfade⟩ :=
    net_fade α β γ δ η lam κr m C E A hκr hm0 hδ hη hq hP (fun i => (h0 i).le) hE0 hE10 hA00 hA10
  -- the target c' between c and 1, and how small the outside word must be
  obtain ⟨c', hc'⟩ : ∃ y : ℝ, y = (1 + max c 0) / 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ max c 0 := le_max_right c 0
  have hcm : c ≤ max c 0 := le_max_left c 0
  have hm1 : max c 0 < 1 := max_lt hc (by norm_num)
  have hcc' : c < c' := by rw [hc']; linarith
  have hc'1 : c' < 1 := by rw [hc']; linarith
  have hc'0 : 0 < c' := by rw [hc']; linarith
  obtain ⟨e, he⟩ : ∃ y : ℝ, y = α * (1 - c') / (4 * (γ + 1)) := ⟨_, rfl⟩
  have hγ1 : 0 < 4 * (γ + 1) := by linarith
  have he0 : 0 < e := by
    rw [he]
    exact div_pos (mul_pos hα (by linarith)) hγ1
  have hγe : γ * e ≤ α * (1 - c') / 4 := by
    have h4 : e * (4 * (γ + 1)) = α * (1 - c') := by
      rw [he]
      exact div_mul_cancel₀ _ hγ1.ne'
    nlinarith [mul_nonneg hγ he0.le]
  obtain ⟨r, hr⟩ : ∃ y : ℝ, y = α * (1 / 2) * (1 - c') - γ * e := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    have : 0 < α * (1 - c') := mul_pos hα (by linarith)
    rw [hr]
    linarith
  -- first wait until every outside word is below e, 1 − c and 1/2, and every wound too
  obtain ⟨ε0, hε0⟩ : ∃ y : ℝ, y = min (min e (1 / 2)) (1 - c) := ⟨_, rfl⟩
  have hε00 : 0 < ε0 := by
    rw [hε0]
    exact lt_min (lt_min he0 (by norm_num)) (by linarith)
  have hεe : ε0 ≤ e := by
    rw [hε0]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hεh : ε0 ≤ 1 / 2 := by
    rw [hε0]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hε1 : ε0 ≤ 1 - c := by
    rw [hε0]
    exact min_le_right _ _
  obtain ⟨T1, hT1, hlate⟩ := eventually_below M ρ ε0 hM hρ hε00
  have hsmall : ∀ i t, T1 ≤ t → 1 - A i t < ε0 ∧ E i t < ε0 := by
    intro i t ht
    obtain ⟨h1, h2⟩ := hfade i t (le_trans hT1 ht)
    have h3 := hlate t ht
    exact ⟨by linarith, by linarith⟩
  -- a floor φ0 below every hold at T1 and below c'
  obtain ⟨S, hS⟩ : ∃ y : ℝ, y = ∑ i, 1 / C i T1 := ⟨_, rfl⟩
  have hpos : ∀ i, 0 < C i T1 := fun i => (hw i T1 hT1).1
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg (fun i _ => (one_div_pos.2 (hpos i)).le)
  obtain ⟨D, hD⟩ : ∃ y : ℝ, y = S + 1 / c' + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    have := one_div_pos.2 hc'0
    rw [hD]
    linarith
  obtain ⟨φ0, hφ0⟩ : ∃ y : ℝ, y = 1 / D := ⟨_, rfl⟩
  have hφ00 : 0 < φ0 := by
    rw [hφ0]
    exact one_div_pos.2 hD0
  have hφC : ∀ i, φ0 < C i T1 := by
    intro i
    have hi : 1 / C i T1 ≤ S := by
      rw [hS]
      exact Finset.single_le_sum (f := fun j => 1 / C j T1)
        (fun j _ => (one_div_pos.2 (hpos j)).le) (Finset.mem_univ i)
    have hlt : 1 / C i T1 < D := by
      have := one_div_pos.2 hc'0
      rw [hD]
      linarith
    have h := one_div_lt_one_div_of_lt (one_div_pos.2 (hpos i)) hlt
    rw [one_div_one_div] at h
    rw [hφ0]
    exact h
  have hφc' : φ0 < c' := by
    have hlt : 1 / c' < D := by
      rw [hD]
      linarith
    have h := one_div_lt_one_div_of_lt (one_div_pos.2 hc'0) hlt
    rw [one_div_one_div] at h
    rw [hφ0]
    exact h
  -- the rising floor φ(s) = c' − D0 e^(−μ s), from φ0 up toward c'
  obtain ⟨D0, hD0def⟩ : ∃ y : ℝ, y = c' - φ0 := ⟨_, rfl⟩
  have hD00 : 0 < D0 := by rw [hD0def]; linarith
  obtain ⟨μ, hμ⟩ : ∃ y : ℝ, y = r * φ0 / D0 := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by
    rw [hμ]
    exact div_pos (mul_pos hr0 hφ00) hD00
  have hμD : μ * D0 = r * φ0 := by
    rw [hμ]
    exact div_mul_cancel₀ _ hD00.ne'
  have hlin : ∀ s, HasDerivAt (fun x => -μ * x) (-μ) s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (-μ)
  have hφd : ∀ s, HasDerivAt (fun x => c' - D0 * exp (-μ * x))
      (-(D0 * (exp (-μ * s) * -μ))) s :=
    fun s => (((hlin s).exp).const_mul D0).const_sub c'
  have hφlo : ∀ s, 0 ≤ s → φ0 ≤ c' - D0 * exp (-μ * s) := by
    intro s hs
    have h1 : exp (-μ * s) ≤ 1 := by
      rw [← exp_zero]
      exact exp_le_exp.2 (by nlinarith [mul_nonneg hμ0.le hs])
    nlinarith [mul_nonneg hD00.le (sub_nonneg.2 h1)]
  have hφhi : ∀ s, c' - D0 * exp (-μ * s) < c' := by
    intro s
    nlinarith [mul_pos hD00 (exp_pos (-μ * s))]
  -- every hold stays above the floor from T1 on
  have hCc : ∀ i, ContinuousOn (fun s => C i (s + T1)) (Set.Ici 0) := fun i s hs =>
    ((hP i (s + T1) (by simp only [Set.mem_Ici] at hs; linarith)).1.comp_add_const s
      T1).continuousAt.continuousWithinAt
  have hEc : ∀ i, ContinuousOn (fun s => E i (s + T1)) (Set.Ici 0) := fun i s hs =>
    ((hP i (s + T1) (by simp only [Set.mem_Ici] at hs; linarith)).2.1.comp_add_const s
      T1).continuousAt.continuousWithinAt
  have hAc : ∀ i, ContinuousOn (fun s => A i (s + T1)) (Set.Ici 0) := fun i s hs =>
    ((hP i (s + T1) (by simp only [Set.mem_Ici] at hs; linarith)).2.2.comp_add_const s
      T1).continuousAt.continuousWithinAt
  have hφc : ContinuousOn (fun s => c' - D0 * exp (-μ * s)) (Set.Ici 0) := by fun_prop
  have hfloor : ∀ s, 0 ≤ s → ∀ i, 0 < C i (s + T1) - (c' - D0 * exp (-μ * s)) := by
    intro s hs i
    refine first_exitN (fun k s => C k (s + T1) - (c' - D0 * exp (-μ * s)))
      (fun k => (hCc k).sub hφc)
      (fun k => show 0 < C k (0 + T1) - (c' - D0 * exp (-μ * 0)) by
        simp only [zero_add, mul_zero, exp_zero, mul_one]
        rw [hD0def]
        linarith [hφC k]) ?_ s hs i
    intro τ hτ hall k
    have hAk := hAc k
    have hCk := hCc k
    have hEk := hEc k
    refine stays_pos_upto (fun s => C k (s + T1) - (c' - D0 * exp (-μ * s)))
      (fun s => netC α γ κr m (fun j => C j (s + T1)) (fun j => E j (s + T1))
        (fun j => A j (s + T1)) k - -(D0 * (exp (-μ * s) * -μ)))
      (fun s => α * A k (s + T1) * (1 - C k (s + T1) - (c' - D0 * exp (-μ * s)))
        - γ * E k (s + T1) - κr * ∑ j, m k j) τ hτ
      (fun s hs => ((hP k (s + T1) (by linarith)).1.comp_add_const s T1).sub (hφd s))
      ((((continuousOn_const.mul hAk).mul ((continuousOn_const.sub hCk).sub hφc)).sub
        (continuousOn_const.mul hEk)).sub continuousOn_const) (fun s hs hsτ => ?_) ?_
    · -- the push: the floor rises no faster than the hold can follow
      obtain ⟨hsA, hsE⟩ := hsmall k (s + T1) (by linarith)
      have hAh : 1 / 2 ≤ A k (s + T1) := by linarith
      have hEe : E k (s + T1) ≤ e := by linarith
      have hlo := hφlo s hs
      have hhi := hφhi s
      have hX : r ≤ α * A k (s + T1) * (1 - (c' - D0 * exp (-μ * s))) - γ * E k (s + T1) := by
        have h1 : α * (1 / 2) * (1 - c') ≤ α * A k (s + T1) * (1 - (c' - D0 * exp (-μ * s))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hAh hα.le) (by linarith)
            (by linarith) (mul_nonneg hα.le (by linarith))
        have h2 : γ * E k (s + T1) ≤ γ * e := mul_le_mul_of_nonneg_left hEe hγ
        rw [hr]
        linarith
      have hφX : φ0 * r ≤ (c' - D0 * exp (-μ * s)) *
          (α * A k (s + T1) * (1 - (c' - D0 * exp (-μ * s))) - γ * E k (s + T1)) :=
        mul_le_mul hlo hX hr0.le (by linarith)
      have hμe : μ * (D0 * exp (-μ * s)) ≤ r * φ0 := by
        have h1 : exp (-μ * s) ≤ 1 := by
          rw [← exp_zero]
          exact exp_le_exp.2 (by nlinarith [mul_nonneg hμ0.le hs])
        calc μ * (D0 * exp (-μ * s)) = (μ * D0) * exp (-μ * s) := by ring
          _ ≤ (μ * D0) * 1 := mul_le_mul_of_nonneg_left h1 (mul_pos hμ0 hD00).le
          _ = r * φ0 := by rw [hμD, mul_one]
      have hRj : 0 ≤ κr * ∑ j, m k j * (C j (s + T1) - (c' - D0 * exp (-μ * s))) :=
        mul_nonneg hκr (Finset.sum_nonneg (fun j _ =>
          mul_nonneg (hm0 k j) (hall s hs hsτ j)))
      have hsplit : ∑ j, m k j * (C j (s + T1) - C k (s + T1))
          = ∑ j, m k j * (C j (s + T1) - (c' - D0 * exp (-μ * s)))
            - (∑ j, m k j) * (C k (s + T1) - (c' - D0 * exp (-μ * s))) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      simp only [netC, restore, exoC]
      rw [hsplit]
      linear_combination hφX + hμe + hRj
    · show 0 < C k (0 + T1) - (c' - D0 * exp (-μ * 0))
      simp only [zero_add, mul_zero, exp_zero, mul_one]
      rw [hD0def]
      linarith [hφC k]
  -- and the floor passes c in time
  obtain ⟨T2, hT2, hpass⟩ := eventually_below D0 μ (c' - c) hD00.le hμ0 (by linarith)
  refine ⟨T1 + T2, by linarith, fun t ht i => ?_⟩
  have hs : 0 ≤ t - T1 := by linarith
  have hfl := hfloor (t - T1) hs i
  rw [sub_add_cancel] at hfl
  have hp := hpass (t - T1) (by linarith)
  obtain ⟨hsA, hsE⟩ := hsmall i t (by linarith)
  exact ⟨by linarith, hle1 i t (by linarith), by linarith, by linarith⟩

/-! ## A hold at 0: a past self

A respective whose hold is 0 has no "I am" left: its own term α A C (1 − C) is 0, so
nothing in it can start it again. Only another's hold can. So a hold at 0 is a self
that used to be, not a living one, and not an Eclipse (an Eclipse is alive, 0 < C < E).
What happens to it depends only on its links:
* linked by a chain of shares to a living respective, it is revived at every moment
  after the start (`link_pos`, `reach_pos`), and Theorem 3 then holds with no condition
  on the start: the whole network reaches Asis (`net_repair_reach`);
* in a group with no living member and no links out, it stays at 0 for good
  (`lost_group_stays`), and its wound and outside word still fade, so it ends at
  (0, 0, 1): nothing left to be, and nothing held against it (`lost_ends`). -/

/-- A hold above 0 at some time stays above 0 from then on. -/
theorem stay_pos_after (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0) (i : Fin n) (s0 : ℝ)
    (hs0 : 0 ≤ s0) (hpos : 0 < C i s0) : ∀ t, s0 ≤ t → 0 < C i t := by
  have hnn := net_nonneg α β γ δ η lam κr m C E A hκ hm0 hP h0
  have hCs : ContinuousOn (fun u => C i (u + s0)) (Set.Ici 0) := fun u hu =>
    ((hP i (u + s0) (by simp only [Set.mem_Ici] at hu; linarith)).1.comp_add_const u
      s0).continuousAt.continuousWithinAt
  have hEs : ContinuousOn (fun u => E i (u + s0)) (Set.Ici 0) := fun u hu =>
    ((hP i (u + s0) (by simp only [Set.mem_Ici] at hu; linarith)).2.1.comp_add_const u
      s0).continuousAt.continuousWithinAt
  have hAs : ContinuousOn (fun u => A i (u + s0)) (Set.Ici 0) := fun u hu =>
    ((hP i (u + s0) (by simp only [Set.mem_Ici] at hu; linarith)).2.2.comp_add_const u
      s0).continuousAt.continuousWithinAt
  intro t ht
  have h := stays_pos_upto (fun u => C i (u + s0))
    (fun u => netC α γ κr m (fun j => C j (u + s0)) (fun j => E j (u + s0))
      (fun j => A j (u + s0)) i)
    (fun u => α * A i (u + s0) * (1 - C i (u + s0)) - γ * E i (u + s0) - κr * ∑ j, m i j)
    (t - s0) (by linarith)
    (fun u hu => (hP i (u + s0) (by linarith)).1.comp_add_const u s0)
    ((((continuousOn_const.mul hAs).mul (continuousOn_const.sub hCs)).sub
      (continuousOn_const.mul hEs)).sub continuousOn_const) (fun u hu _ => ?_)
    (show 0 < C i (0 + s0) by rw [zero_add]; exact hpos)
  · have h' : 0 < C i (t - s0 + s0) := h
    rw [sub_add_cancel] at h'
    exact h'
  have hsplit : ∑ j, m i j * (C j (u + s0) - C i (u + s0))
      = ∑ j, m i j * C j (u + s0) - (∑ j, m i j) * C i (u + s0) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hnn' : 0 ≤ κr * ∑ j, m i j * C j (u + s0) :=
    mul_nonneg hκ (Finset.sum_nonneg (fun j _ => mul_nonneg (hm0 i j) (hnn j _ (by linarith))))
  simp only [netC, restore, exoC]
  rw [hsplit]
  nlinarith [hnn']

/-- A past self linked to a respective that is alive at every moment after the start is
alive at every moment after the start too: a living share brings it back at once. -/
theorem link_pos (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j) (hP : NetPath α β γ δ η lam κr m C E A)
    (h0 : ∀ i, 0 ≤ C i 0) (i j : Fin n) (hmij : 0 < m i j)
    (hj : ∀ t, 0 < t → 0 < C j t) : ∀ t, 0 < t → 0 < C i t := by
  have hnn := net_nonneg α β γ δ η lam κr m C E A hκ.le hm0 hP h0
  intro t ht
  by_contra hcon
  push Not at hcon
  -- then the hold was 0 all the way from 0 to t (once above 0 it would stay above 0)
  have hzero : ∀ s, 0 ≤ s → s ≤ t → C i s = 0 := by
    intro s hs hst
    rcases (hnn i s hs).lt_or_eq with h | h
    · exact absurd (stay_pos_after α β γ δ η lam κr m C E A hκ.le hm0 hP h0 i s hs h t hst)
        (not_lt.2 hcon)
    · exact h.symm
  -- so at t/2 its rate is 0; but the living share pushes it up
  have hs : 0 < t / 2 := by linarith
  have hev : C i =ᶠ[nhds (t / 2)] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hs (by linarith : t / 2 < t)] with x hx
    exact hzero x hx.1.le hx.2.le
  have hd0 : HasDerivAt (C i) 0 (t / 2) :=
    (hasDerivAt_const (t / 2) (0 : ℝ)).congr_of_eventuallyEq hev
  have heq := (hP i (t / 2) hs.le).1.unique hd0
  have hrev := revived α γ κr hκ m hm0 (fun k => C k (t / 2)) (fun k => E k (t / 2))
    (fun k => A k (t / 2)) (fun k => hnn k (t / 2) hs.le) i j (hzero _ hs.le (by linarith))
    hmij (hj _ hs)
  linarith

/-- Along any chain of shares to a respective alive at the start, every past self is
alive at every moment after the start. -/
theorem reach_pos (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hκ : 0 < κr) (hm0 : ∀ i j, 0 ≤ m i j) (hP : NetPath α β γ δ η lam κr m C E A)
    (h0 : ∀ i, 0 ≤ C i 0) (i j : Fin n)
    (hr : Relation.ReflTransGen (fun a b => 0 < m a b) i j) (hj : 0 < C j 0) :
    ∀ t, 0 < t → 0 < C i t := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact fun t ht =>
      stay_pos_after α β γ δ η lam κr m C E A hκ.le hm0 hP h0 j 0 le_rfl hj t ht.le
  | head hac _ ih =>
    exact link_pos α β γ δ η lam κr m C E A hκ hm0 hP h0 _ _ hac ih

/-- Theorem 3 for networks with no condition on the holds at the start: if every
respective is linked, by some chain of shares, to one alive at the start, the whole
network reaches Asis, past selves included. -/
theorem net_repair_reach (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hκr : 0 < κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hδ : 0 ≤ δ) (hη : 0 < η) (hq : δ / 4 < β * lam)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0) (hC10 : ∀ i, C i 0 ≤ 1)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1)
    (hreach : ∀ i, ∃ j, Relation.ReflTransGen (fun a b => 0 < m a b) i j ∧ 0 < C j 0)
    (c : ℝ) (hc : c < 1) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ i,
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c := by
  have hL : 0 < β * lam := by linarith
  have hpos1 : ∀ i, 0 < C i 1 := by
    intro i
    obtain ⟨j, hr, hj⟩ := hreach i
    exact reach_pos α β γ δ η lam κr m C E A hκr hm0 hP h0 i j hr hj 1 one_pos
  have hw := net_walls0 α β γ δ η lam κr m C E A hκr.le hm0 hη hL.le hP h0 hE0 hE10 hA00 hA10
  have hle1 := net_c_le_one α β γ δ η lam κr m C E A hα.le hγ hκr.le hm0 hη hL.le hP h0 hC10
    hE0 hE10 hA00 hA10
  -- from time 1 on, every hold is above 0: run Theorem 3 from there
  have hP1 : NetPath α β γ δ η lam κr m (fun i t => C i (t + 1)) (fun i t => E i (t + 1))
      (fun i t => A i (t + 1)) := fun i t ht =>
    ⟨(hP i (t + 1) (by linarith)).1.comp_add_const t 1,
      (hP i (t + 1) (by linarith)).2.1.comp_add_const t 1,
      (hP i (t + 1) (by linarith)).2.2.comp_add_const t 1⟩
  obtain ⟨T, hT, h⟩ := net_repair α β γ δ η lam κr m (fun i t => C i (t + 1))
    (fun i t => E i (t + 1)) (fun i t => A i (t + 1)) hα hγ hκr.le hm0 hδ hη hq hP1
    (fun i => show 0 < C i (0 + 1) by rw [zero_add]; exact hpos1 i)
    (fun i => show C i (0 + 1) ≤ 1 by rw [zero_add]; exact hle1 i 1 zero_le_one)
    (fun i => show 0 ≤ E i (0 + 1) by rw [zero_add]; exact (hw i 1 zero_le_one).2.1)
    (fun i => show E i (0 + 1) ≤ 1 by rw [zero_add]; exact (hw i 1 zero_le_one).2.2.1)
    (fun i => show 0 ≤ A i (0 + 1) by rw [zero_add]; exact (hw i 1 zero_le_one).2.2.2.1)
    (fun i => show A i (0 + 1) ≤ 1 by rw [zero_add]; exact (hw i 1 zero_le_one).2.2.2.2)
    c hc
  refine ⟨T + 1, by linarith, fun t ht i => ?_⟩
  have h' := h (t - 1) (by linarith) i
  simp only [sub_add_cancel] at h'
  exact h'

/-- Total loss on a path: a group whose holds all start at 0, with no links out and
shares that go both ways, keeps every hold at exactly 0 for good. -/
theorem lost_group_stays (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hm : ∀ i j, m i j = m j i) (hη : 0 < η)
    (hβlam : 0 ≤ β * lam) (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (S : Finset (Fin n))
    (hcl : ∀ i ∈ S, ∀ j, j ∉ S → m i j = 0) (hlost : ∀ i ∈ S, C i 0 = 0) :
    ∀ i ∈ S, ∀ t, 0 ≤ t → C i t = 0 := by
  have hw := net_walls0 α β γ δ η lam κr m C E A hκ hm0 hη hβlam hP h0 hE0 hE10 hA00 hA10
  -- inside the group, restoration only passes holds around: it adds to 0
  have hres : ∀ t, ∑ i ∈ S, restore κr m (fun j => C j t) i = 0 := by
    intro t
    have hin : ∀ i ∈ S, restore κr m (fun j => C j t) i
        = κr * ∑ j ∈ S, m i j * (C j t - C i t) := by
      intro i hi
      simp only [restore]
      congr 1
      exact (Finset.sum_subset (Finset.subset_univ S)
        (fun j _ hj => by rw [hcl i hi j hj]; ring)).symm
    rw [Finset.sum_congr rfl hin, ← Finset.mul_sum]
    have h1 : ∑ i ∈ S, ∑ j ∈ S, m i j * (C j t - C i t)
        = ∑ i ∈ S, ∑ j ∈ S, m i j * (C i t - C j t) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by rw [hm b a]))
    have h2 : ∑ i ∈ S, ∑ j ∈ S, m i j * (C i t - C j t)
        = -∑ i ∈ S, ∑ j ∈ S, m i j * (C j t - C i t) := by
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
    have h0' : ∑ i ∈ S, ∑ j ∈ S, m i j * (C j t - C i t) = 0 := by linarith
    rw [h0', mul_zero]
  -- so the group's total hold V grows at most at rate α, and it starts at 0
  have hV : ∀ t, 0 ≤ t → HasDerivAt (fun t => ∑ i ∈ S, C i t)
      (∑ i ∈ S, netC α γ κr m (fun j => C j t) (fun j => E j t) (fun j => A j t) i) t :=
    fun t ht => HasDerivAt.fun_sum (fun i _ => (hP i t ht).1)
  have hneg : ∀ t, 0 ≤ t → 0 ≤ -(∑ i ∈ S, C i t) := by
    intro t ht
    refine stays_nonneg (fun t => -(∑ i ∈ S, C i t))
      (fun t => -(∑ i ∈ S, netC α γ κr m (fun j => C j t) (fun j => E j t)
        (fun j => A j t) i))
      (fun _ => α) (fun t ht => (hV t ht).neg) continuousOn_const (fun s hs => ?_) ?_ t ht
    · have hsplit : ∑ i ∈ S, netC α γ κr m (fun j => C j s) (fun j => E j s)
          (fun j => A j s) i
          = ∑ i ∈ S, exoC α γ (C i s) (E i s) (A i s)
            + ∑ i ∈ S, restore κr m (fun j => C j s) i := by
        rw [← Finset.sum_add_distrib]
        rfl
      have hle : ∑ i ∈ S, exoC α γ (C i s) (E i s) (A i s) ≤ ∑ i ∈ S, α * C i s := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        obtain ⟨hCnn, hEnn, _, _, hA1⟩ := hw i s hs
        unfold exoC
        nlinarith [mul_nonneg (mul_nonneg hα hCnn) (sub_nonneg.2 hA1),
          mul_nonneg (mul_nonneg (mul_nonneg hα (hw i s hs).2.2.2.1) hCnn) hCnn,
          mul_nonneg (mul_nonneg hγ hEnn) hCnn]
      rw [← Finset.mul_sum] at hle
      change α * -(∑ i ∈ S, C i s) ≤ -(∑ i ∈ S, netC α γ κr m (fun j => C j s) (fun j => E j s)
        (fun j => A j s) i)
      rw [hsplit, hres s]
      linarith
    · show 0 ≤ -(∑ i ∈ S, C i 0)
      rw [Finset.sum_eq_zero hlost]
      norm_num
  intro i hi t ht
  have hsum0 : ∑ k ∈ S, C k t = 0 :=
    le_antisymm (by linarith [hneg t ht])
      (Finset.sum_nonneg (fun k _ => (hw k t ht).1))
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => (hw k t ht).1)).1 hsum0 i hi

/-- A lost respective ends with nothing left to be and nothing held against it: its hold
stays 0, while under βλ > δ/4 its outside word and wound still fade: it reaches (0, 0, 1). -/
theorem lost_ends (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hm : ∀ i j, m i j = m j i) (hδ : 0 ≤ δ) (hη : 0 < η) (hq : δ / 4 < β * lam)
    (hP : NetPath α β γ δ η lam κr m C E A) (h0 : ∀ i, 0 ≤ C i 0)
    (hE0 : ∀ i, 0 ≤ E i 0) (hE10 : ∀ i, E i 0 ≤ 1) (hA00 : ∀ i, 0 ≤ A i 0)
    (hA10 : ∀ i, A i 0 ≤ 1) (S : Finset (Fin n))
    (hcl : ∀ i ∈ S, ∀ j, j ∉ S → m i j = 0) (hlost : ∀ i ∈ S, C i 0 = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ i ∈ S, C i t = 0 ∧ 1 - A i t < ε ∧ E i t < ε := by
  have hL : 0 < β * lam := by linarith
  have hz := lost_group_stays α β γ δ η lam κr m C E A hα hγ hκ hm0 hm hη hL.le hP h0 hE0
    hE10 hA00 hA10 S hcl hlost
  obtain ⟨ρ, M, hρ, hM, hfade⟩ :=
    net_fade α β γ δ η lam κr m C E A hκ hm0 hδ hη hq hP h0 hE0 hE10 hA00 hA10
  obtain ⟨T, hT, hlate⟩ := eventually_below M ρ ε hM hρ hε
  refine ⟨T, hT, fun t ht i hi => ?_⟩
  obtain ⟨h1, h2⟩ := hfade i t (le_trans hT ht)
  have h3 := hlate t ht
  exact ⟨hz i hi t (le_trans hT ht), by linarith, by linarith⟩

end Confinite
