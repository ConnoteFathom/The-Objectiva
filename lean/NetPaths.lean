import Mathlib
import PathExists
import Confinite

/-!
# Every group has a path, one only, and nearby starts stay nearby

`PathExists.lean` proved that one self has a path from every start in the cube. This file
does the same for a network of respectives (`Confinite.NetPath`: the paper's equations for
each respective, plus restoration κᵣ Σ_j m i j (C_j − C_i) in the hold), for any number of
respectives, any shares m i j ≥ 0 (one-way too) and any κᵣ ≥ 0:

* `global_path`: a bounded Lipschitz field on any complete normed space has a path from
  every start, for all t ≥ 0 (Picard–Lindelöf on each span [−1, k], glued; the same
  argument as `PathExists.clamped_path`, for any space).
* `netF`: the network's equations on the clamped state; bounded (`netF_norm_le`) and
  Lipschitz (`netF_dist_le`), with constant `netK` = 3α + 2γ + βλ + 3δ + 3η + 2κᵣ Σ m.
* `net_path_exists`: from every start in the cube (each respective in [0, 1]³) the network
  has a path for all t ≥ 0.
* `net_paths_close`: two network paths from the cube stay as close as their starts, times
  e^(netK t) (Grönwall), so `net_unique`: one start, one path.
* `net_shift`: a network path moved on in time is a network path.

These are what the group threshold (`NetCurve.lean`) needs: a group start that "comes home"
means its one path does.
-/

namespace NetPaths

open Real Set Filter Topology Confinite
open scoped NNReal

variable {n : ℕ}

/-! ## A path for any bounded Lipschitz field -/

/-- A bounded Lipschitz field on a complete normed space has a path from every start, for
all t ≥ 0. -/
theorem global_path {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (F : X → X) (K L : ℝ≥0) (hFL : LipschitzWith K F) (hFb : ∀ p, ‖F p‖ ≤ L) (x₀ : X) :
    ∃ P : ℝ → X, P 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt P (F (P t)) t := by
  have hex : ∀ k : ℕ, ∃ y : ℝ → X, y 0 = x₀ ∧
      ∀ t ∈ Icc (-1 : ℝ) k, HasDerivWithinAt y (F (y t)) (Icc (-1 : ℝ) k) t := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hPL : IsPicardLindelof (fun _ => F) (tmin := -1) (tmax := (k : ℝ))
        ⟨0, ⟨by norm_num, hk⟩⟩ x₀ (L * ((k : ℝ≥0) + 1)) 0 L K := by
      apply IsPicardLindelof.of_time_independent
      · intro x _
        exact hFb x
      · exact hFL.lipschitzOnWith
      · change (L : ℝ) * max ((k : ℝ) - 0) (0 - -1) ≤ ((L * ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ) - 0
        rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, sub_zero,
          sub_zero]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) L.coe_nonneg
    obtain ⟨y, hy0, hy⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨y, hy0, hy⟩
  choose Y hY0 hYd using hex
  have hint : ∀ k : ℕ, ∀ t ∈ Ioo (-1 : ℝ) k, HasDerivAt (Y k) (F (Y k t)) t :=
    fun k t ht => (hYd k t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hcont : ∀ k : ℕ, ContinuousOn (Y k) (Icc (-1 : ℝ) k) :=
    fun k t ht => (hYd k t ht).continuousWithinAt
  have agree_le : ∀ k j : ℕ, 1 ≤ k → k ≤ j → EqOn (Y k) (Y j) (Icc (-1 : ℝ) k) := by
    intro k j hk hkj
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => F) (s := fun _ => Set.univ) (K := K)
      (fun _ _ => hFL.lipschitzOnWith) (⟨by norm_num, by linarith⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) k)
      (hcont k) (hint k) (fun _ _ => Set.mem_univ _)
      ((hcont j).mono (Icc_subset_Icc_right hkj'))
      (fun t ht => hint j t ⟨ht.1, lt_of_lt_of_le ht.2 hkj'⟩) (fun _ _ => Set.mem_univ _) ?_
    rw [hY0 k, hY0 j]
  have agree : ∀ k j : ℕ, 1 ≤ k → 1 ≤ j → ∀ t : ℝ, -1 ≤ t → t ≤ k → t ≤ j →
      Y k t = Y j t := by
    intro k j hk hj t h1 h2 h3
    rcases le_total k j with h | h
    · exact agree_le k j hk h ⟨h1, h2⟩
    · exact (agree_le j k hj h ⟨h1, h3⟩).symm
  refine ⟨fun t => Y (⌈t⌉₊ + 1) t, ?_, ?_⟩
  · change Y (⌈(0 : ℝ)⌉₊ + 1) 0 = x₀
    rw [Nat.ceil_zero]
    exact hY0 _
  · intro t ht
    obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈t⌉₊ + 2 := ⟨_, rfl⟩
    have htc : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    have hN : (N : ℝ) = (⌈t⌉₊ : ℝ) + 2 := by rw [hNdef]; norm_num
    have htN : t ∈ Ioo (-1 : ℝ) N := ⟨by linarith, by linarith⟩
    have heq : (fun s => Y (⌈s⌉₊ + 1) s) =ᶠ[𝓝 t] Y N := by
      refine Filter.mem_of_superset (Ioo_mem_nhds htN.1 htN.2) ?_
      intro s hs
      have hsc : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
      have hs1 : s ≤ ((⌈s⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact agree _ _ (by omega) (by omega) s hs.1.le hs1 hs.2.le
    have hval : Y (⌈t⌉₊ + 1) t = Y N t := heq.eq_of_nhds
    have h := (hint N t htN).congr_of_eventuallyEq heq
    change HasDerivAt (fun s => Y (⌈s⌉₊ + 1) s) (F (Y (⌈t⌉₊ + 1) t)) t
    rw [hval]
    exact h

/-! ## The network's equations on the clamped state -/

/-- The total of all shares. -/
def Ms (m : Fin n → Fin n → ℝ) : ℝ := ∑ a, ∑ b, m a b

/-- Restoration on the clamped holds. -/
def rcl (κr : ℝ) (m : Fin n → Fin n → ℝ) (p : Fin n → ℝ × ℝ × ℝ) (i : Fin n) : ℝ :=
  κr * ∑ j, m i j * (PathExists.cl (p j).1 - PathExists.cl (p i).1)

/-- The network's equations on the clamped state: one self's clamped field for each
respective, plus clamped restoration in the hold. -/
def netF (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (p : Fin n → ℝ × ℝ × ℝ) :
    Fin n → ℝ × ℝ × ℝ :=
  fun i => PathExists.flowF α β γ δ η lam (p i) + (rcl κr m p i, 0, 0)

/-- The Lipschitz constant of the network's clamped field. -/
def netK (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) : ℝ :=
  3 * α + 2 * γ + β * lam + 3 * δ + 3 * η + 2 * κr * Ms m

theorem Ms_nonneg (m : Fin n → Fin n → ℝ) (hm0 : ∀ i j, 0 ≤ m i j) : 0 ≤ Ms m :=
  Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hm0 a b))

/-- One respective's shares add to at most the total. -/
theorem row_le (m : Fin n → Fin n → ℝ) (hm0 : ∀ i j, 0 ≤ m i j) (i : Fin n) :
    ∑ j, m i j ≤ Ms m :=
  Finset.single_le_sum (f := fun a => ∑ b, m a b)
    (fun a _ => Finset.sum_nonneg (fun b _ => hm0 a b)) (Finset.mem_univ i)

/-- Clamped restoration is at most κᵣ Σ m in size. -/
theorem rcl_abs_le (κr : ℝ) (m : Fin n → Fin n → ℝ) (p : Fin n → ℝ × ℝ × ℝ) (i : Fin n)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) : |rcl κr m p i| ≤ κr * Ms m := by
  unfold rcl
  rw [abs_mul, abs_of_nonneg hκ]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
    (row_le m hm0 i))
  rw [abs_mul, abs_of_nonneg (hm0 i j)]
  obtain ⟨a0, a1⟩ := PathExists.cl_mem (p j).1
  obtain ⟨b0, b1⟩ := PathExists.cl_mem (p i).1
  have : |PathExists.cl (p j).1 - PathExists.cl (p i).1| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  exact mul_le_of_le_one_right (hm0 i j) this

/-- A first coordinate moves no more than the whole state. -/
theorem fst_le_dist (p q : Fin n → ℝ × ℝ × ℝ) (j : Fin n) : |(p j).1 - (q j).1| ≤ dist p q := by
  have h1 : dist (p j).1 (q j).1 ≤ dist (p j) (q j) := by
    rw [Prod.dist_eq]; exact le_max_left _ _
  rw [Real.dist_eq] at h1
  exact h1.trans (dist_le_pi_dist p q j)

/-- Clamped restoration is Lipschitz, with constant 2κᵣ Σ m. -/
theorem rcl_dist_le (κr : ℝ) (m : Fin n → Fin n → ℝ) (p q : Fin n → ℝ × ℝ × ℝ) (i : Fin n)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) :
    |rcl κr m p i - rcl κr m q i| ≤ 2 * κr * Ms m * dist p q := by
  have hd0 : 0 ≤ dist p q := dist_nonneg
  have hid : rcl κr m p i - rcl κr m q i = κr * ∑ j, m i j *
      ((PathExists.cl (p j).1 - PathExists.cl (q j).1)
        - (PathExists.cl (p i).1 - PathExists.cl (q i).1)) := by
    unfold rcl
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hid, abs_mul, abs_of_nonneg hκ]
  have hsum : |∑ j, m i j * ((PathExists.cl (p j).1 - PathExists.cl (q j).1)
        - (PathExists.cl (p i).1 - PathExists.cl (q i).1))| ≤ (∑ j, m i j) * (2 * dist p q) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hm0 i j)]
    refine mul_le_mul_of_nonneg_left ?_ (hm0 i j)
    have h1 := (PathExists.cl_lip (p j).1 (q j).1).trans (fst_le_dist p q j)
    have h2 := (PathExists.cl_lip (p i).1 (q i).1).trans (fst_le_dist p q i)
    have k1 := abs_le.1 h1
    have k2 := abs_le.1 h2
    rw [abs_le]
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  have hrow := row_le m hm0 i
  have h1 : (∑ j, m i j) * (2 * dist p q) ≤ Ms m * (2 * dist p q) :=
    mul_le_mul_of_nonneg_right hrow (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hsum hκ
  have h3 := mul_le_mul_of_nonneg_left h1 hκ
  linarith

/-- A state that moves only in its first coordinate moves by that much. -/
theorem dist_fst_only (x y : ℝ) : dist ((x, 0, 0) : ℝ × ℝ × ℝ) (y, 0, 0) = |x - y| := by
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [Real.dist_eq, sub_self, abs_zero, max_self]
  exact max_eq_left (abs_nonneg _)

theorem norm_fst_only (x : ℝ) : ‖((x, 0, 0) : ℝ × ℝ × ℝ)‖ = |x| := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only [norm_zero, max_self, Real.norm_eq_abs]
  exact max_eq_left (abs_nonneg _)

/-- The network's clamped field is bounded. -/
theorem netF_norm_le (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (p : Fin n → ℝ × ℝ × ℝ) :
    ‖netF α β γ δ η lam κr m p‖ ≤ α + γ + β * lam + δ + η + κr * Ms m := by
  have hM := Ms_nonneg m hm0
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  change ‖PathExists.flowF α β γ δ η lam (p i) + (rcl κr m p i, 0, 0)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_fst_only]
  have h1 := PathExists.flowF_norm_le α β γ δ η lam hα hγ hδ hη hβlam (p i)
  have h2 := rcl_abs_le κr m p i hκ hm0
  linarith

/-- The network's clamped field is Lipschitz, with constant `netK`. -/
theorem netF_dist_le (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (p q : Fin n → ℝ × ℝ × ℝ) :
    dist (netF α β γ δ η lam κr m p) (netF α β γ δ η lam κr m q)
      ≤ netK α β γ δ η lam κr m * dist p q := by
  have hM := Ms_nonneg m hm0
  have hd0 : 0 ≤ dist p q := dist_nonneg
  have hK0 : 0 ≤ netK α β γ δ η lam κr m := by unfold netK; positivity
  refine (dist_pi_le_iff (mul_nonneg hK0 hd0)).2 fun i => ?_
  change dist (PathExists.flowF α β γ δ η lam (p i) + (rcl κr m p i, 0, 0))
    (PathExists.flowF α β γ δ η lam (q i) + (rcl κr m q i, 0, 0)) ≤ _
  refine (dist_add_add_le _ _ _ _).trans ?_
  rw [dist_fst_only]
  have h1 := PathExists.flowF_dist_le α β γ δ η lam hα hγ hδ hη hβlam (p i) (q i)
  have h1' : dist (PathExists.flowF α β γ δ η lam (p i)) (PathExists.flowF α β γ δ η lam (q i))
      ≤ (3 * α + 2 * γ + β * lam + 3 * δ + 3 * η) * dist p q :=
    h1.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist p q i) (by linarith))
  have h2 := rcl_dist_le κr m p q i hκ hm0
  unfold netK
  nlinarith

/-! ## Every group start has a path -/

/-- The three numbers of respective i at time t, as one state of the network. -/
def st (C E A : Fin n → ℝ → ℝ) (t : ℝ) : Fin n → ℝ × ℝ × ℝ := fun i => (C i t, E i t, A i t)

/-- PathExists' equations and Return's are the same. -/
theorem exoC_eq (α γ c e a : ℝ) : PathExists.exoC α γ c e a = Return.exoC α γ c e a := rfl
theorem exoE_eq (β δ lam e a : ℝ) : PathExists.exoE β δ lam e a = Return.exoE β δ lam e a := rfl
theorem exoA_eq (η c e a : ℝ) : PathExists.exoA η c e a = Return.exoA η c e a := rfl

/-- **Every group start has a path.** From every start in the cube, for any shares m ≥ 0 and
κᵣ ≥ 0, the network has a path that follows its equations for all t ≥ 0. -/
theorem net_path_exists (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (c e a : Fin n → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, e i ≤ 1)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    ∃ C E A : Fin n → ℝ → ℝ, (∀ i, C i 0 = c i ∧ E i 0 = e i ∧ A i 0 = a i) ∧
      NetPath α β γ δ η lam κr m C E A := by
  have hM := Ms_nonneg m hm0
  have hK0 : 0 ≤ netK α β γ δ η lam κr m := by unfold netK; positivity
  have hL0 : 0 ≤ α + γ + β * lam + δ + η + κr * Ms m := by positivity
  obtain ⟨P, hP0, hP⟩ := global_path (netF α β γ δ η lam κr m) ⟨_, hK0⟩ ⟨_, hL0⟩
    (LipschitzWith.of_dist_le_mul fun p q => netF_dist_le α β γ δ η lam κr m hα hγ hδ hη hβlam
      hκ hm0 p q)
    (fun p => netF_norm_le α β γ δ η lam κr m hα hγ hδ hη hβlam hκ hm0 p)
    (fun i => (c i, e i, a i))
  set C : Fin n → ℝ → ℝ := fun i s => (P s i).1
  set E : Fin n → ℝ → ℝ := fun i s => (P s i).2.1
  set A : Fin n → ℝ → ℝ := fun i s => (P s i).2.2
  have hPi : ∀ i t, 0 ≤ t → HasDerivAt (fun s => P s i) (netF α β γ δ η lam κr m (P t) i) t :=
    fun i t ht => hasDerivAt_pi.1 (hP t ht) i
  have hdC : ∀ i t, 0 ≤ t → HasDerivAt (C i)
      (PathExists.exoC α γ (PathExists.cl (C i t)) (PathExists.cl (E i t)) (PathExists.cl (A i t))
        + rcl κr m (P t) i) t := by
    intro i t ht
    have h := PathExists.deriv_fst (hPi i t ht)
    simp only [netF, PathExists.flowF, Prod.fst_add] at h
    exact h
  have hdE : ∀ i t, 0 ≤ t → HasDerivAt (E i)
      (PathExists.exoE β δ lam (PathExists.cl (E i t)) (PathExists.cl (A i t))) t := by
    intro i t ht
    have h := PathExists.deriv_snd_fst (hPi i t ht)
    simp only [netF, PathExists.flowF, Prod.fst_add, Prod.snd_add, add_zero] at h
    exact h
  have hdA : ∀ i t, 0 ≤ t → HasDerivAt (A i)
      (PathExists.exoA η (PathExists.cl (C i t)) (PathExists.cl (E i t))
        (PathExists.cl (A i t))) t := by
    intro i t ht
    have h := PathExists.deriv_snd_snd (hPi i t ht)
    simp only [netF, PathExists.flowF, Prod.snd_add, add_zero] at h
    exact h
  have hC00 : ∀ i, C i 0 = c i := fun i => by simp only [C, hP0]
  have hE00 : ∀ i, E i 0 = e i := fun i => by simp only [E, hP0]
  have hA00 : ∀ i, A i 0 = a i := fun i => by simp only [A, hP0]
  have hrcl : ∀ t i,
      rcl κr m (P t) i = κr * ∑ j, m i j * (PathExists.cl (C j t) - PathExists.cl (C i t)) :=
    fun t i => rfl
  -- the six faces of each respective: the clamped field never pushes out
  have wC0 : ∀ i t, 0 ≤ t → 0 ≤ C i t := by
    intro i
    refine PathExists.floor_stays (C i) _ (hdC i) (by rw [hC00]; exact hc0 i) ?_
    intro t _ h
    show 0 ≤ PathExists.exoC α γ (PathExists.cl (C i t)) (PathExists.cl (E i t))
      (PathExists.cl (A i t)) + rcl κr m (P t) i
    rw [hrcl, PathExists.cl_of_neg _ h]
    have hs : 0 ≤ κr * ∑ j, m i j * (PathExists.cl (C j t) - 0) :=
      mul_nonneg hκ (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hm0 i j) (by rw [sub_zero]; exact (PathExists.cl_mem _).1))
    have : PathExists.exoC α γ 0 (PathExists.cl (E i t)) (PathExists.cl (A i t)) = 0 := by
      unfold PathExists.exoC; ring
    linarith
  have wC1 : ∀ i t, 0 ≤ t → 0 ≤ 1 - C i t := by
    intro i
    refine PathExists.floor_stays (fun s => 1 - C i s) (fun s => 0 - (PathExists.exoC α γ
      (PathExists.cl (C i s)) (PathExists.cl (E i s)) (PathExists.cl (A i s)) + rcl κr m (P s) i))
      (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hdC i t ht))
      (by show 0 ≤ 1 - C i 0; rw [hC00]; linarith [hc1 i]) ?_
    intro t _ h
    have h2 : 1 - C i t < 0 := h
    have h' : 1 < C i t := by linarith
    change 0 ≤ 0 - (PathExists.exoC α γ (PathExists.cl (C i t)) (PathExists.cl (E i t))
      (PathExists.cl (A i t))
      + rcl κr m (P t) i)
    rw [hrcl, PathExists.cl_of_gt _ h']
    have hs : κr * ∑ j, m i j * (PathExists.cl (C j t) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hκ (Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hm0 i j) (by linarith [(PathExists.cl_mem (C j t)).2]))
    have : PathExists.exoC α γ 1 (PathExists.cl (E i t)) (PathExists.cl (A i t)) ≤ 0 := by
      unfold PathExists.exoC
      nlinarith [mul_nonneg hγ (PathExists.cl_mem (E i t)).1]
    linarith
  have wE0 : ∀ i t, 0 ≤ t → 0 ≤ E i t := by
    intro i
    refine PathExists.floor_stays (E i) _ (hdE i) (by rw [hE00]; exact he0 i) ?_
    intro t _ h
    show 0 ≤ PathExists.exoE β δ lam (PathExists.cl (E i t)) (PathExists.cl (A i t))
    rw [PathExists.cl_of_neg _ h]
    unfold PathExists.exoE
    simp
  have wE1 : ∀ i t, 0 ≤ t → 0 ≤ 1 - E i t := by
    intro i
    refine PathExists.floor_stays (fun s => 1 - E i s)
      (fun s => 0 - PathExists.exoE β δ lam (PathExists.cl (E i s)) (PathExists.cl (A i s)))
      (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hdE i t ht))
      (by show 0 ≤ 1 - E i 0; rw [hE00]; linarith [he1 i]) ?_
    intro t _ h
    have h2 : 1 - E i t < 0 := h
    have h' : 1 < E i t := by linarith
    change 0 ≤ 0 - PathExists.exoE β δ lam (PathExists.cl (E i t)) (PathExists.cl (A i t))
    rw [PathExists.cl_of_gt _ h']
    unfold PathExists.exoE
    nlinarith
  have wA0 : ∀ i t, 0 ≤ t → 0 ≤ A i t := by
    intro i
    refine PathExists.floor_stays (A i) _ (hdA i) (by rw [hA00]; exact ha0 i) ?_
    intro t _ h
    show 0 ≤ PathExists.exoA η (PathExists.cl (C i t)) (PathExists.cl (E i t))
      (PathExists.cl (A i t))
    rw [PathExists.cl_of_neg _ h]
    unfold PathExists.exoA
    have hm : max (PathExists.cl (E i t) - PathExists.cl (C i t)) 0 ≤ 1 :=
      max_le (by linarith [(PathExists.cl_mem (E i t)).2, (PathExists.cl_mem (C i t)).1])
        zero_le_one
    nlinarith [mul_nonneg hη (sub_nonneg.2 hm)]
  have wA1 : ∀ i t, 0 ≤ t → 0 ≤ 1 - A i t := by
    intro i
    refine PathExists.floor_stays (fun s => 1 - A i s)
      (fun s => 0 - PathExists.exoA η (PathExists.cl (C i s)) (PathExists.cl (E i s))
        (PathExists.cl (A i s)))
      (fun t ht => (hasDerivAt_const t (1 : ℝ)).sub (hdA i t ht))
      (by show 0 ≤ 1 - A i 0; rw [hA00]; linarith [ha1 i]) ?_
    intro t _ h
    have h2 : 1 - A i t < 0 := h
    have h' : 1 < A i t := by linarith
    change 0 ≤ 0 - PathExists.exoA η (PathExists.cl (C i t)) (PathExists.cl (E i t))
      (PathExists.cl (A i t))
    rw [PathExists.cl_of_gt _ h']
    unfold PathExists.exoA
    nlinarith [mul_nonneg hη (le_max_right (PathExists.cl (E i t) - PathExists.cl (C i t)) 0)]
  -- in the cube the clamp does nothing
  have hin : ∀ i t, 0 ≤ t → PathExists.cl (C i t) = C i t ∧ PathExists.cl (E i t) = E i t ∧
      PathExists.cl (A i t) = A i t := by
    intro i t ht
    exact ⟨PathExists.cl_of_mem _ (wC0 i t ht) (by linarith [wC1 i t ht]),
      PathExists.cl_of_mem _ (wE0 i t ht) (by linarith [wE1 i t ht]),
      PathExists.cl_of_mem _ (wA0 i t ht) (by linarith [wA1 i t ht])⟩
  refine ⟨C, E, A, fun i => ⟨hC00 i, hE00 i, hA00 i⟩, fun i t ht => ⟨?_, ?_, ?_⟩⟩
  · have h := hdC i t ht
    have hr : rcl κr m (P t) i = restore κr m (fun j => C j t) i := by
      rw [hrcl]
      unfold restore
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hin j t ht).1, (hin i t ht).1]
    obtain ⟨h1, h2, h3⟩ := hin i t ht
    rw [h1, h2, h3, hr] at h
    exact h
  · have h := hdE i t ht
    obtain ⟨_, h2, h3⟩ := hin i t ht
    rw [h2, h3] at h
    exact h
  · have h := hdA i t ht
    obtain ⟨h1, h2, h3⟩ := hin i t ht
    rw [h1, h2, h3] at h
    exact h

/-! ## Nearby starts stay nearby; one start, one path -/

/-- A network path from the cube stays in the cube. -/
theorem net_cube (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hη : 0 < η)
    (hβlam : 0 ≤ β * lam) (hP : NetPath α β γ δ η lam κr m C E A) (hc0 : ∀ i, 0 ≤ C i 0)
    (hc1 : ∀ i, C i 0 ≤ 1) (he0 : ∀ i, 0 ≤ E i 0) (he1 : ∀ i, E i 0 ≤ 1)
    (ha0 : ∀ i, 0 ≤ A i 0) (ha1 : ∀ i, A i 0 ≤ 1) :
    ∀ i t, 0 ≤ t → 0 ≤ C i t ∧ C i t ≤ 1 ∧ 0 ≤ E i t ∧ E i t ≤ 1 ∧ 0 ≤ A i t ∧ A i t ≤ 1 := by
  have hw := net_walls0 α β γ δ η lam κr m C E A hκ hm0 hη hβlam hP hc0 he0 he1 ha0 ha1
  have hle := net_c_le_one α β γ δ η lam κr m C E A hα hγ hκ hm0 hη hβlam hP hc0 hc1 he0 he1
    ha0 ha1
  intro i t ht
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw i t ht
  exact ⟨w1, hle i t ht, w2, w3, w4, w5⟩

/-- In the cube a network path follows the clamped field. -/
theorem net_deriv (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hP : NetPath α β γ δ η lam κr m C E A)
    (hw : ∀ i t, 0 ≤ t → 0 ≤ C i t ∧ C i t ≤ 1 ∧ 0 ≤ E i t ∧ E i t ≤ 1 ∧ 0 ≤ A i t ∧ A i t ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (st C E A) (netF α β γ δ η lam κr m (st C E A t)) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  have hcl : ∀ j, PathExists.cl (C j t) = C j t ∧ PathExists.cl (E j t) = E j t ∧
      PathExists.cl (A j t) = A j t := fun j => by
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hw j t ht
    exact ⟨PathExists.cl_of_mem _ w1 w2, PathExists.cl_of_mem _ w3 w4,
      PathExists.cl_of_mem _ w5 w6⟩
  have hval : netF α β γ δ η lam κr m (st C E A t) i
      = (netC α γ κr m (fun j => C j t) (fun j => E j t) (fun j => A j t) i,
        Return.exoE β δ lam (E i t) (A i t), Return.exoA η (C i t) (E i t) (A i t)) := by
    simp only [netF, PathExists.flowF, rcl, st, netC, restore]
    rw [(hcl i).1, (hcl i).2.1, (hcl i).2.2]
    have hs : ∑ j, m i j * (PathExists.cl (C j t) - C i t) = ∑ j, m i j * (C j t - C i t) :=
      Finset.sum_congr rfl fun j _ => by rw [(hcl j).1]
    rw [hs]
    simp only [Prod.mk_add_mk, add_zero]
    rfl
  rw [hval]
  obtain ⟨h1, h2, h3⟩ := hP i t ht
  exact h1.prodMk (h2.prodMk h3)

/-- **Nearby starts stay nearby.** Two network paths from the cube stay as close as their
starts, times e^(netK t) (Grönwall). -/
theorem net_paths_close (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A C' E' A' : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hβlam : 0 ≤ β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A) (hP' : NetPath α β γ δ η lam κr m C' E' A')
    (hw : ∀ i t, 0 ≤ t → 0 ≤ C i t ∧ C i t ≤ 1 ∧ 0 ≤ E i t ∧ E i t ≤ 1 ∧ 0 ≤ A i t ∧ A i t ≤ 1)
    (hw' : ∀ i t, 0 ≤ t →
      0 ≤ C' i t ∧ C' i t ≤ 1 ∧ 0 ≤ E' i t ∧ E' i t ≤ 1 ∧ 0 ≤ A' i t ∧ A' i t ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    dist (st C E A t) (st C' E' A' t)
      ≤ dist (st C E A 0) (st C' E' A' 0) * exp (netK α β γ δ η lam κr m * (t - 0)) := by
  have hM := Ms_nonneg m hm0
  have hK0 : 0 ≤ netK α β γ δ η lam κr m := by unfold netK; positivity
  have hlip : ∀ _s : ℝ, LipschitzWith ⟨_, hK0⟩ (netF α β γ δ η lam κr m) :=
    fun _ => LipschitzWith.of_dist_le_mul fun p q =>
      netF_dist_le α β γ δ η lam κr m hα hγ hδ hη.le hβlam hκ hm0 p q
  have hd := net_deriv α β γ δ η lam κr m C E A hP hw
  have hd' := net_deriv α β γ δ η lam κr m C' E' A' hP' hw'
  exact dist_le_of_trajectories_ODE (v := fun _ p => netF α β γ δ η lam κr m p)
    (f := st C E A) (g := st C' E' A') (a := 0) (b := t)
    (δ := dist (st C E A 0) (st C' E' A' 0)) hlip
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt)
    (fun s hs => (hd' s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd' s hs.1).hasDerivWithinAt) le_rfl t ⟨ht, le_rfl⟩

/-- One respective's numbers move no more than the whole state. -/
theorem coord_le (p q : Fin n → ℝ × ℝ × ℝ) (i : Fin n) :
    |(p i).1 - (q i).1| ≤ dist p q ∧ |(p i).2.1 - (q i).2.1| ≤ dist p q ∧
      |(p i).2.2 - (q i).2.2| ≤ dist p q := by
  have h := dist_le_pi_dist p q i
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at h
  exact ⟨(le_max_left _ _).trans h, ((le_max_left _ _).trans (le_max_right _ _)).trans h,
    ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩

/-- A state is within r of another when every respective's three numbers are. -/
theorem dist_lt_of_coords (p q : Fin n → ℝ × ℝ × ℝ) (r : ℝ) (hr : 0 < r)
    (h : ∀ i, |(p i).1 - (q i).1| < r ∧ |(p i).2.1 - (q i).2.1| < r ∧
      |(p i).2.2 - (q i).2.2| < r) : dist p q < r := by
  refine (dist_pi_lt_iff hr).2 fun i => ?_
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  obtain ⟨h1, h2, h3⟩ := h i
  exact max_lt h1 (max_lt h2 h3)

/-- **One start, one path.** Two network paths from the same start in the cube are the
same path. -/
theorem net_unique (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (C E A C' E' A' : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hβlam : 0 ≤ β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hP : NetPath α β γ δ η lam κr m C E A) (hP' : NetPath α β γ δ η lam κr m C' E' A')
    (h0 : ∀ i, C i 0 = C' i 0 ∧ E i 0 = E' i 0 ∧ A i 0 = A' i 0)
    (hc0 : ∀ i, 0 ≤ C i 0) (hc1 : ∀ i, C i 0 ≤ 1) (he0 : ∀ i, 0 ≤ E i 0)
    (he1 : ∀ i, E i 0 ≤ 1) (ha0 : ∀ i, 0 ≤ A i 0) (ha1 : ∀ i, A i 0 ≤ 1) :
    ∀ i t, 0 ≤ t → C i t = C' i t ∧ E i t = E' i t ∧ A i t = A' i t := by
  have hw := net_cube α β γ δ η lam κr m C E A hα hγ hκ hm0 hη hβlam hP hc0 hc1 he0 he1 ha0 ha1
  have hw' := net_cube α β γ δ η lam κr m C' E' A' hα hγ hκ hm0 hη hβlam hP'
    (fun i => by rw [← (h0 i).1]; exact hc0 i) (fun i => by rw [← (h0 i).1]; exact hc1 i)
    (fun i => by rw [← (h0 i).2.1]; exact he0 i) (fun i => by rw [← (h0 i).2.1]; exact he1 i)
    (fun i => by rw [← (h0 i).2.2]; exact ha0 i) (fun i => by rw [← (h0 i).2.2]; exact ha1 i)
  have hs : st C E A 0 = st C' E' A' 0 := by
    funext i
    simp only [st, (h0 i).1, (h0 i).2.1, (h0 i).2.2]
  intro i t ht
  have h := net_paths_close α β γ δ η lam κr m C E A C' E' A' hα hγ hδ hη hβlam hκ hm0 hP hP'
    hw hw' t ht
  rw [hs, dist_self, zero_mul] at h
  have h0' := dist_le_zero.1 h
  have hi := congrFun h0' i
  simp only [st, Prod.mk.injEq] at hi
  exact hi

/-- A network path moved on by a time T is a network path. -/
theorem net_shift (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ → ℝ)
    (hP : NetPath α β γ δ η lam κr m C E A) (T : ℝ) (hT : 0 ≤ T) :
    NetPath α β γ δ η lam κr m (fun i t => C i (t + T)) (fun i t => E i (t + T))
      (fun i t => A i (t + T)) := by
  intro i t ht
  have hsh : HasDerivAt (fun x : ℝ => x + T) 1 t := (hasDerivAt_id t).add_const T
  obtain ⟨h1, h2, h3⟩ := hP i (t + T) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have h := h1.comp t hsh
    rw [mul_one] at h
    exact h
  · have h := h2.comp t hsh
    rw [mul_one] at h
    exact h
  · have h := h3.comp t hsh
    rw [mul_one] at h
    exact h

end NetPaths
