import Return
import PathExists
import Threshold
import Curve
import Split
import Lasting
import LastingAny
import Transition
import Confinite
import NetPaths
import NetCurve

/-!
# Lasting Eclipse for groups

For one self, `Lasting.lean` found a third ending at the app's constants (a box of starts that
never let go and never come home) and `LastingAny.lean` proved, for any constants, that every
lasting resting Eclipse holds a box of starts that settle at it, and found the exact window of
forces where one exists. This file proves the same for a group of respectives (any number,
any shares m i j ≥ 0, one-way too, any restoration κᵣ ≥ 0). The tool is the same squeeze as in
`NetCurve.lean`: one self's path from the lowest corner of the group's starts, copied to every
respective, stays below the group, and one from the highest corner stays above it (Kamke,
`NetHome.net_order_kept`); when both corners settle at the lasting Eclipse, so does every
respective.

* `n_lasting_attracts`: **every lasting rest holds groups too.** A resting Eclipse
  (0 < c < e < 1, A = 1 − e + c) with R(c, e) < 0 has a box of half-width r > 0 such that
  every group whose respectives all start in it, whatever the shares and restoration, keeps
  every self above c/2 and below its outside word, and every respective settles at the rest.
* `group_third_ending_any`: for any constants above the line 8α² > 18αγ + 27γ², some force
  below λc gives such a box: groups there never come home and never let go.
* `group_window`: the forces where groups have such an ending are exactly one self's window
  lo < βλ < hi (`LastingAny.lasting_window`), with hi ≤ βλc.
* `group_third_ending`: at the app's constants and a weak force (3/80 < βλ < 11/250), every
  group whose respectives all start in `Lasting.box_kept`'s box keeps every self between 0.73
  and 0.77 and every outside word above 0.96 for all time: no respective lets go or comes home.
* `group_band_app`, `group_band_any`: so the middle band of `NetCurve.three_bandsN` is a real
  band for groups too: at the app's constants, for any group whose outside words and
  wholeness are in that box, the group let-go surface is at most 0.73 and the group threshold
  at least 0.77.

In the engine: `dynamics.group_lasting` and `simulate_restored`.
-/

namespace NetLasting

open Real Set Filter Topology Threshold Return Curve Split Confinite NetPaths NetCurve

/-- A finite list of numbers has a smallest and a largest. -/
theorem fin_min_max {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    (∃ i₀, ∀ i, f i₀ ≤ f i) ∧ ∃ i₁, ∀ i, f i ≤ f i₁ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨Finite.exists_min f, Finite.exists_max f⟩

/-- **Every lasting rest holds groups too.** A resting Eclipse with R(c, e) < 0 has a box of
half-width r > 0: for any group (any number of respectives, any shares, any restoration)
whose respectives all start within r of the rest, every self stays above c/2 and below its
outside word for all time, and every respective settles at the rest. -/
theorem n_lasting_attracts (α β γ δ η lam c e : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ)
    (hη : 0 < η) (hc : 0 < c) (hce : c < e) (he1 : e < 1)
    (hrestC : α * (1 - (e - c)) * (1 - c) = γ * e) (hrestE : δ * (e - c) * (1 - e) = β * lam)
    (hR : Transition.detR α γ c e < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (κr : ℝ) (m : Fin n → Fin n → ℝ), 0 ≤ κr → (∀ i j, 0 ≤ m i j) →
      ∀ C E A : Fin n → ℝ → ℝ, NetPath α β γ δ η lam κr m C E A →
      (∀ i, |C i 0 - c| < r ∧ |E i 0 - e| < r ∧ |A i 0 - (1 - e + c)| < r) →
      ∀ i, (∀ t, 0 ≤ t → c / 2 < C i t ∧ C i t < E i t) ∧
        Tendsto (C i) atTop (𝓝 c) ∧ Tendsto (E i) atTop (𝓝 e) ∧
        Tendsto (A i) atTop (𝓝 (1 - e + c)) := by
  have hL : 0 ≤ β * lam := by
    rw [← hrestE]
    have : 0 < e - c := by linarith
    have : 0 < 1 - e := by linarith
    positivity
  obtain ⟨r₀, s, K, hr₀, hs, hK, hatt⟩ :=
    LastingAny.lasting_attracts α β γ δ η lam c e hα hγ hδ hη hc hce he1 hrestC hrestE hR
  set r := min r₀ (min c (min (1 - e) (e - c))) with hr
  have hr0 : 0 < r := lt_min hr₀ (lt_min hc (lt_min (by linarith) (by linarith)))
  have hr1 : r ≤ r₀ := min_le_left _ _
  have hr2 : r ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ 1 - e := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : r ≤ e - c := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, hr0, fun n κr m hκ hm0 C E A hP h0 i => ?_⟩
  have hn : 0 < n := i.pos
  -- the largest distance of any respective's start from the rest
  set g : Fin n → ℝ := fun j => max |C j 0 - c| (max |E j 0 - e| |A j 0 - (1 - e + c)|) with hg
  obtain ⟨j₀, hj₀⟩ := (fin_min_max hn g).2
  set ρ := g j₀ with hρ
  have hgle : ∀ j, |C j 0 - c| ≤ ρ ∧ |E j 0 - e| ≤ ρ ∧ |A j 0 - (1 - e + c)| ≤ ρ := fun j =>
    ⟨(le_max_left _ _).trans (hj₀ j), ((le_max_left _ _).trans (le_max_right _ _)).trans (hj₀ j),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (hj₀ j)⟩
  have hρr : ρ < r := max_lt (h0 j₀).1 (max_lt (h0 j₀).2.1 (h0 j₀).2.2)
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hgle j₀).1
  -- the two corners
  have hxL : Cube (c - ρ) (e + ρ) ((1 - e + c) - ρ) := ⟨by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩
  have hxU : Cube (c + ρ) (e - ρ) ((1 - e + c) + ρ) := ⟨by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩
  obtain ⟨CL, EL, AL, l1, l2, l3, l4, l5, l6, -⟩ := PathExists.path_exists α β γ δ η lam _ _ _
    hα.le hγ.le hδ.le hη.le hL hxL.1 hxL.2.1 hxL.2.2.1 hxL.2.2.2.1 hxL.2.2.2.2.1 hxL.2.2.2.2.2
  have hpL : IsPath α β γ δ η lam _ _ _ CL EL AL := ⟨l1, l2, l3, l4, l5, l6⟩
  obtain ⟨CU, EU, AU, u1, u2, u3, u4, u5, u6, -⟩ := PathExists.path_exists α β γ δ η lam _ _ _
    hα.le hγ.le hδ.le hη.le hL hxU.1 hxU.2.1 hxU.2.2.1 hxU.2.2.2.1 hxU.2.2.2.2.1 hxU.2.2.2.2.2
  have hpU : IsPath α β γ δ η lam _ _ _ CU EU AU := ⟨u1, u2, u3, u4, u5, u6⟩
  have habs : |ρ| < r₀ := by rw [abs_of_nonneg hρ0]; linarith
  have habs' : |-ρ| < r₀ := by rw [abs_neg]; exact habs
  obtain ⟨kL, tCL, tEL, tAL⟩ := hatt CL EL AL hpL.2.2.2.1 hpL.2.2.2.2.1 hpL.2.2.2.2.2
    (by rw [hpL.1, show c - ρ - c = -ρ by ring]; exact habs')
    (by rw [hpL.2.1, show e + ρ - e = ρ by ring]; exact habs)
    (by rw [hpL.2.2.1, show (1 - e + c) - ρ - (1 - e + c) = -ρ by ring]; exact habs')
  obtain ⟨kU, tCU, tEU, tAU⟩ := hatt CU EU AU hpU.2.2.2.1 hpU.2.2.2.2.1 hpU.2.2.2.2.2
    (by rw [hpU.1, show c + ρ - c = ρ by ring]; exact habs)
    (by rw [hpU.2.1, show e - ρ - e = -ρ by ring]; exact habs')
    (by rw [hpU.2.2.1, show (1 - e + c) + ρ - (1 - e + c) = ρ by ring]; exact habs)
  -- the group between them
  have hp : NIsPath α β γ δ η lam κr m (fun j => C j 0) (fun j => E j 0) (fun j => A j 0) C E A :=
    ⟨fun j => ⟨rfl, rfl, rfl⟩, hP⟩
  have hx : NCube (fun j => C j 0) (fun j => E j 0) (fun j => A j 0) := by
    intro j
    obtain ⟨b1, b2, b3⟩ := hgle j
    rw [abs_le] at b1 b2 b3
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have ho1 := n_order α β γ δ η lam κr m _ _ _ _ _ _ _ _ _ C E A hα.le hγ.le hδ.le hη hL hκ hm0
    (n_diag α β γ δ η lam κr m _ _ _ CL EL AL hpL) hp (n_cube_alike _ _ _ hxL) hx
    (fun j => by have := abs_le.1 (hgle j).1; linarith)
    (fun j => by have := abs_le.1 (hgle j).2.1; linarith)
    (fun j => by have := abs_le.1 (hgle j).2.2; linarith)
  have ho2 := n_order α β γ δ η lam κr m _ _ _ _ _ _ C E A _ _ _ hα.le hγ.le hδ.le hη hL hκ hm0
    hp (n_diag α β γ δ η lam κr m _ _ _ CU EU AU hpU) hx (n_cube_alike _ _ _ hxU)
    (fun j => by have := abs_le.1 (hgle j).1; linarith)
    (fun j => by have := abs_le.1 (hgle j).2.1; linarith)
    (fun j => by have := abs_le.1 (hgle j).2.2; linarith)
  have hev : ∀ᶠ t : ℝ in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
  refine ⟨fun t ht => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · linarith [(kL t ht).2.2.2.1, (ho1 t ht i).1]
  · linarith [(kU t ht).2.2.2.2, (ho2 t ht i).1, (ho2 t ht i).2.1]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tCL tCU
      (hev.mono fun t ht => (ho1 t ht i).1) (hev.mono fun t ht => (ho2 t ht i).1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tEU tEL
      (hev.mono fun t ht => (ho2 t ht i).2.1) (hev.mono fun t ht => (ho1 t ht i).2.1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tAL tAU
      (hev.mono fun t ht => (ho1 t ht i).2.2) (hev.mono fun t ht => (ho2 t ht i).2.2)

/-- **A third ending for groups, for any constants above the line** 8α² > 18αγ + 27γ²: some
force below λc has a resting Eclipse with a box of group starts (any group, any shares, any
restoration) where every self stays above c/2 and below its outside word and every respective
settles at the Eclipse: no respective comes home and none lets go. -/
theorem group_third_ending_any (α β γ δ η : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) (hη : 0 < η) (h : 18 * α * γ + 27 * γ ^ 2 < 8 * α ^ 2) :
    ∃ lam c e r : ℝ, 0 < lam ∧ β * lam * (α + γ) ^ 2 < δ * α * γ ∧ 0 < c ∧ c < e ∧ e < 1 ∧
      0 < r ∧ ∀ (n : ℕ) (κr : ℝ) (m : Fin n → Fin n → ℝ), 0 ≤ κr → (∀ i j, 0 ≤ m i j) →
      ∀ C E A : Fin n → ℝ → ℝ, NetPath α β γ δ η lam κr m C E A →
      (∀ i, |C i 0 - c| < r ∧ |E i 0 - e| < r ∧ |A i 0 - (1 - e + c)| < r) →
      ∀ i, (∀ t, 0 ≤ t → c / 2 < C i t ∧ C i t < E i t) ∧
        Tendsto (C i) atTop (𝓝 c) ∧ Tendsto (E i) atTop (𝓝 e) ∧
        ¬ GoesHome (C i) (E i) (A i) ∧ ∀ v, ¬ GoesV v (C i) (E i) (A i) := by
  obtain ⟨lam, c, e, hlam, hlc, hc, hce, he1, e1, e2, -, hst⟩ :=
    Lasting.lasting_eclipse_exists α β γ δ η hα hβ hγ hδ hη h
  obtain ⟨hrestC, hrestE, hR⟩ := LastingAny.lasting_rest_R α β γ δ η lam c e hδ hη hc hce e1 e2 hst
  obtain ⟨r, hr, hatt⟩ :=
    n_lasting_attracts α β γ δ η lam c e hα hγ hδ hη hc hce he1 hrestC hrestE hR
  refine ⟨lam, c, e, r, hlam, hlc, hc, hce, he1, hr, fun n κr m hκ hm0 C E A hP h0 i => ?_⟩
  obtain ⟨hk, tC, tE, -⟩ := hatt n κr m hκ hm0 C E A hP h0 i
  refine ⟨hk, tC, tE, fun hg => ?_, fun v hg => ?_⟩
  · have := tendsto_nhds_unique tC hg.1
    linarith
  · have := tendsto_nhds_unique tC hg.1
    linarith

/-- **Exactly which forces give groups a lasting Eclipse**, for any constants above the line:
one self's window lo < βλ < hi (with hi ≤ βλc) is where a lasting resting Eclipse exists
(`LastingAny.lasting_window`), and at every force in it, every group (any number of
respectives, any shares, any restoration) has a box of starts that settle at it. -/
theorem group_window (α β γ δ η : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hη : 0 < η) (h : 18 * α * γ + 27 * γ ^ 2 < 8 * α ^ 2) :
    ∃ lo hi : ℝ, 0 ≤ lo ∧ lo < hi ∧ hi ≤ δ * α * γ / (α + γ) ^ 2 ∧
      (∀ lam, LastingAny.lastingAt α β γ δ η lam ↔ lo < β * lam ∧ β * lam < hi) ∧
      ∀ lam, lo < β * lam → β * lam < hi →
        ∃ c e r : ℝ, 0 < c ∧ c < e ∧ e < 1 ∧ 0 < r ∧
          ∀ (n : ℕ) (κr : ℝ) (m : Fin n → Fin n → ℝ), 0 ≤ κr → (∀ i j, 0 ≤ m i j) →
          ∀ C E A : Fin n → ℝ → ℝ, NetPath α β γ δ η lam κr m C E A →
          (∀ i, |C i 0 - c| < r ∧ |E i 0 - e| < r ∧ |A i 0 - (1 - e + c)| < r) →
          ∀ i, (∀ t, 0 ≤ t → c / 2 < C i t ∧ C i t < E i t) ∧
            Tendsto (C i) atTop (𝓝 c) ∧ Tendsto (E i) atTop (𝓝 e) ∧
            Tendsto (A i) atTop (𝓝 (1 - e + c)) := by
  obtain ⟨lo, hi, hlo, hlohi, hhi, hiff⟩ := LastingAny.lasting_window α β γ δ η hα hβ hγ hδ hη h
  refine ⟨lo, hi, hlo, hlohi, hhi, hiff, fun lam h1 h2 => ?_⟩
  obtain ⟨c, e, hc, hce, he1, e1, e2, hst⟩ := (hiff lam).2 ⟨h1, h2⟩
  obtain ⟨hrestC, hrestE, hR⟩ := LastingAny.lasting_rest_R α β γ δ η lam c e hδ hη hc hce e1 e2 hst
  obtain ⟨r, hr, hatt⟩ :=
    n_lasting_attracts α β γ δ η lam c e hα hγ hδ hη hc hce he1 hrestC hrestE hR
  exact ⟨c, e, r, hc, hce, he1, hr, hatt⟩

/-- **A third ending for groups at the app's constants.** For every force with
3/80 < βλ < 11/250 (below λc), every group (any shares, any restoration) whose respectives all
start in `Lasting.box_kept`'s box keeps every self between 0.73 and 0.77 and every outside word
above 0.96 for all time: no respective lets go, none comes home. -/
theorem group_third_ending (lam : ℝ) (hlo : 3 / 80 < 27 * lam) (hhi : 27 * lam < 11 / 250)
    {n : ℕ} (κr : ℝ) (m : Fin n → Fin n → ℝ) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (C E A : Fin n → ℝ → ℝ) (hP : NetPath 5 27 1 7 1 lam κr m C E A)
    (h0 : ∀ i, 73 / 100 < C i 0 ∧ C i 0 < 77 / 100 ∧ 4339 / 4500 < E i 0 ∧
      E i 0 < 4411 / 4500 ∧ 1319 / 1800 < A i 0 ∧ A i 0 < 1481 / 1800) :
    ∀ i, (∀ t, 0 ≤ t → 73 / 100 < C i t ∧ C i t < 77 / 100 ∧ 96 / 100 < E i t) ∧
      ¬ Tendsto (C i) atTop (𝓝 0) ∧ ¬ GoesHome (C i) (E i) (A i) := by
  intro i
  have hn : 0 < n := i.pos
  have hL : 0 ≤ 27 * lam := by linarith
  obtain ⟨⟨k₁, hk₁⟩, -⟩ := fin_min_max hn (fun j => C j 0)
  obtain ⟨-, ⟨k₂, hk₂⟩⟩ := fin_min_max hn (fun j => C j 0)
  obtain ⟨⟨k₃, hk₃⟩, -⟩ := fin_min_max hn (fun j => E j 0)
  obtain ⟨-, ⟨k₄, hk₄⟩⟩ := fin_min_max hn (fun j => E j 0)
  obtain ⟨⟨k₅, hk₅⟩, -⟩ := fin_min_max hn (fun j => A j 0)
  obtain ⟨-, ⟨k₆, hk₆⟩⟩ := fin_min_max hn (fun j => A j 0)
  -- lowest corner (least self, most outside word, least wholeness) and highest corner
  have hxL : Cube (C k₁ 0) (E k₄ 0) (A k₅ 0) := ⟨by linarith [(h0 k₁).1], by linarith [(h0 k₁).2.1],
    by linarith [(h0 k₄).2.2.1], by linarith [(h0 k₄).2.2.2.1], by linarith [(h0 k₅).2.2.2.2.1],
    by linarith [(h0 k₅).2.2.2.2.2]⟩
  have hxU : Cube (C k₂ 0) (E k₃ 0) (A k₆ 0) := ⟨by linarith [(h0 k₂).1], by linarith [(h0 k₂).2.1],
    by linarith [(h0 k₃).2.2.1], by linarith [(h0 k₃).2.2.2.1], by linarith [(h0 k₆).2.2.2.2.1],
    by linarith [(h0 k₆).2.2.2.2.2]⟩
  obtain ⟨CL, EL, AL, hpL⟩ := path_of 5 27 1 7 1 lam _ _ _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hL hxL
  obtain ⟨CU, EU, AU, hpU⟩ := path_of 5 27 1 7 1 lam _ _ _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hL hxU
  have bL := Lasting.box_kept lam hlo hhi CL EL AL hpL.2.2.2.1 hpL.2.2.2.2.1 hpL.2.2.2.2.2
    (by rw [hpL.1]; exact (h0 k₁).1) (by rw [hpL.1]; exact (h0 k₁).2.1)
    (by rw [hpL.2.1]; exact (h0 k₄).2.2.1) (by rw [hpL.2.1]; exact (h0 k₄).2.2.2.1)
    (by rw [hpL.2.2.1]; exact (h0 k₅).2.2.2.2.1) (by rw [hpL.2.2.1]; exact (h0 k₅).2.2.2.2.2)
  have bU := Lasting.box_kept lam hlo hhi CU EU AU hpU.2.2.2.1 hpU.2.2.2.2.1 hpU.2.2.2.2.2
    (by rw [hpU.1]; exact (h0 k₂).1) (by rw [hpU.1]; exact (h0 k₂).2.1)
    (by rw [hpU.2.1]; exact (h0 k₃).2.2.1) (by rw [hpU.2.1]; exact (h0 k₃).2.2.2.1)
    (by rw [hpU.2.2.1]; exact (h0 k₆).2.2.2.2.1) (by rw [hpU.2.2.1]; exact (h0 k₆).2.2.2.2.2)
  have hp : NIsPath 5 27 1 7 1 lam κr m (fun j => C j 0) (fun j => E j 0) (fun j => A j 0) C E A :=
    ⟨fun j => ⟨rfl, rfl, rfl⟩, hP⟩
  have hx : NCube (fun j => C j 0) (fun j => E j 0) (fun j => A j 0) := fun j =>
    ⟨by linarith [(h0 j).1], by linarith [(h0 j).2.1], by linarith [(h0 j).2.2.1],
      by linarith [(h0 j).2.2.2.1], by linarith [(h0 j).2.2.2.2.1], by linarith [(h0 j).2.2.2.2.2]⟩
  have ho1 := n_order 5 27 1 7 1 lam κr m _ _ _ _ _ _ _ _ _ C E A (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hL hκ hm0 (n_diag 5 27 1 7 1 lam κr m _ _ _ CL EL AL hpL) hp
    (n_cube_alike _ _ _ hxL) hx hk₁ hk₄ hk₅
  have ho2 := n_order 5 27 1 7 1 lam κr m _ _ _ _ _ _ C E A _ _ _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hL hκ hm0 hp (n_diag 5 27 1 7 1 lam κr m _ _ _ CU EU AU hpU) hx
    (n_cube_alike _ _ _ hxU) hk₂ hk₃ hk₆
  have hkey : ∀ t, 0 ≤ t → 73 / 100 < C i t ∧ C i t < 77 / 100 ∧ 96 / 100 < E i t := by
    intro t ht
    obtain ⟨l1, -, -, -, -, -⟩ := bL t ht
    obtain ⟨-, u2, u3, -, -, -⟩ := bU t ht
    have o1 := (ho1 t ht i).1
    have o2 := (ho2 t ht i).1
    have o3 := (ho2 t ht i).2.1
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨hkey, fun hlim => ?_, fun hg => ?_⟩
  · have := ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun t ht => (hkey t ht).1.le⟩)
    linarith
  · have := le_of_tendsto hg.1 (eventually_atTop.2 ⟨0, fun t ht => (hkey t ht).2.1.le⟩)
    linarith

/-- **The middle band is a real band for groups, at the app's constants.** For a weak force
(3/80 < βλ < 11/250) and any group of n ≥ 1 respectives (any shares, any restoration) whose
outside words and wholeness are all in `Lasting.box_kept`'s box, the group let-go surface is at
most 0.73 and the group threshold at least 0.77: every common self in between neither lets go
nor comes home. -/
theorem group_band_app (lam v : ℝ) (hlo : 3 / 80 < 27 * lam) (hhi : 27 * lam < 11 / 250)
    {n : ℕ} (hn : 0 < n) (κr : ℝ) (m : Fin n → Fin n → ℝ) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (e a : Fin n → ℝ) (he : ∀ i, 4339 / 4500 < e i ∧ e i < 4411 / 4500)
    (ha : ∀ i, 1319 / 1800 < a i ∧ a i < 1481 / 1800) :
    lgN 5 27 1 7 1 lam κr m v e a ≤ 73 / 100 ∧ 77 / 100 ≤ thrN 5 27 1 7 1 lam κr m e a := by
  have hL : 0 ≤ 27 * lam := by linarith
  have hea : EA e a := fun i => ⟨by linarith [(he i).1], by linarith [(he i).2],
    by linarith [(ha i).1], by linarith [(ha i).2]⟩
  obtain ⟨⟨k₃, hk₃⟩, ⟨k₄, hk₄⟩⟩ := fin_min_max hn e
  obtain ⟨⟨k₅, hk₅⟩, ⟨k₆, hk₆⟩⟩ := fin_min_max hn a
  constructor
  · refine csSup_le ⟨0, Or.inr rfl⟩ (fun x hx => ?_)
    rcases hx with ⟨h0, h1, hl⟩ | hx
    · by_contra hgt
      push Not at hgt
      set c := min x (75 / 100) with hc
      have hc1 : 73 / 100 < c := lt_min hgt (by norm_num)
      have hc2 : c ≤ x := min_le_left _ _
      have hc3 : c ≤ 75 / 100 := min_le_right _ _
      -- one self below the whole group, in the box
      have hxs : Cube c (e k₄) (a k₅) := ⟨by linarith, by linarith, by linarith [(he k₄).1],
        by linarith [(he k₄).2], by linarith [(ha k₅).1], by linarith [(ha k₅).2]⟩
      obtain ⟨Cs, Es, As, hps⟩ := path_of 5 27 1 7 1 lam _ _ _ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hL hxs
      have hb := Lasting.box_kept lam hlo hhi Cs Es As hps.2.2.2.1 hps.2.2.2.2.1 hps.2.2.2.2.2
        (by rw [hps.1]; exact hc1) (by rw [hps.1]; linarith)
        (by rw [hps.2.1]; exact (he k₄).1) (by rw [hps.2.1]; exact (he k₄).2)
        (by rw [hps.2.2.1]; exact (ha k₅).1) (by rw [hps.2.2.1]; exact (ha k₅).2)
      have hx' := n_cube_of x e a h0 h1 hea
      obtain ⟨C, E, A, hp⟩ := n_path_of 5 27 1 7 1 lam κr m (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hL hκ hm0 _ e a hx'
      have ho := n_order 5 27 1 7 1 lam κr m _ _ _ _ e a _ _ _ C E A (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hL hκ hm0 (n_diag 5 27 1 7 1 lam κr m _ _ _ Cs Es As hps) hp
        (n_cube_alike _ _ _ hxs) hx' (fun _ => hc2) hk₄ hk₅
      set i₀ : Fin n := ⟨0, hn⟩
      have hlim := (hl C E A hp i₀).1
      have := ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun t ht =>
        ((hb t ht).1.trans_le (ho t ht i₀).1).le⟩)
      linarith
    · rw [mem_singleton_iff.1 hx]; norm_num
  · have h1 := le_thrN 5 27 1 7 1 lam κr m e a (e k₃) (a k₆) hn (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hL hκ hm0 hea (hea k₃).1 (hea k₃).2.1 (hea k₆).2.2.1
      (hea k₆).2.2.2 hk₃ hk₆
    have h2 := thr_high_lasting lam (e k₃) (a k₆) hlo hhi (he k₃).1 (he k₃).2 (ha k₆).1 (ha k₆).2
    linarith

/-- **The middle band is a real band for groups, for any constants above the line**: some
force below λc and some (E, A) give, for every group of n ≥ 1 respectives that all start with
that outside word and wholeness (any shares, any restoration), a group let-go surface strictly
below the group threshold. -/
theorem group_band_any (α β γ δ η : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hη : 0 < η) (h : 18 * α * γ + 27 * γ ^ 2 < 8 * α ^ 2) :
    ∃ lam e a : ℝ, 0 < lam ∧ β * lam * (α + γ) ^ 2 < δ * α * γ ∧ 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ a ∧
      a ≤ 1 ∧ ∀ (n : ℕ) (κr v : ℝ) (m : Fin n → Fin n → ℝ), 0 < n → 0 ≤ κr →
        (∀ i j, 0 ≤ m i j) → 1 / 2 < v → v < 1 → δ * v * (1 - v) = β * lam →
        lgN α β γ δ η lam κr m v (fun _ => e) (fun _ => a)
          < thrN α β γ δ η lam κr m (fun _ => e) (fun _ => a) := by
  obtain ⟨lam, e, a, hlam, hlc, he0, he1, ha0, ha1, hband⟩ :=
    band_thick_any α β γ δ η hα hβ hγ hδ hη h
  refine ⟨lam, e, a, hlam, hlc, he0, he1, ha0, ha1, fun n κr v m hn hκ hm0 hv1 hv2 hvL => ?_⟩
  have hL : 0 ≤ β * lam := (mul_pos hβ hlam).le
  rw [lgN_alike α β γ δ η lam κr v m e a hn hα.le hγ.le hδ hη hv1 hv2 hvL hκ hm0 he0 he1 ha0 ha1,
    thrN_alike α β γ δ η lam κr m e a hn hα.le hγ.le hδ.le hη hL hκ hm0 he0 he1 ha0 ha1]
  exact hband v

end NetLasting
