import Return
import PathExists
import Threshold
import Curve
import Split
import Confinite
import NetHome
import NetFates
import NetPaths

/-!
# The threshold curve and the let-go surface for groups

For one self, `Threshold.lean`, `Curve.lean` and `Split.lean` proved: a start comes home
exactly when its self is above a threshold `thr(E, A)`, lets go exactly when its self is
below a let-go surface `lg(E, A)`, and does neither in between (a lasting Eclipse, or the
saddle's surface). This file proves the same for a group of n ≥ 1 respectives
(`Confinite.NetPath`: each respective follows the paper's equations, with restoration
κᵣ Σ_j m i j (C_j − C_i) in the hold), for any shares m i j ≥ 0 (one-way too), any κᵣ ≥ 0,
and any force βλ > 0. A group *comes home* (`NHome`) when every respective goes to Asis,
and *lets go* (`NLetGo`) when every respective goes to the let-go rest (0, v, 1 − v).

* `n_home_up`, `n_letgo_down`: coming home is kept when any respective starts higher in the
  order (more self, less outside word, more wholeness); letting go is kept when any starts
  lower (Kamke, `NetHome.net_order_kept`).
* `n_home_open`, `n_letgo_open`: both are kept by small changes of the start (Grönwall,
  `NetPaths.net_paths_close`, then one self's `Threshold.home_open` near Asis and
  `Split.letgo_open` near the let-go rest).
* **The group threshold** `thrN e a`: for a group whose respectives start with the same self
  c and any outside words e i and wholeness a i, `n_home_iff`: the group comes home exactly
  when c > thrN e a. **The group let-go surface** `lgN e a`, `n_letgo_iff`: it lets go exactly
  when c < lgN e a. `lgN_le_thrN`, `three_bandsN`: in between it does neither.
* **Squeezed by one self** (`thrN_between`, `lgN_between`): if every e i is in [e₀, e₁] and
  every a i in [a₁, a₀], then thr(e₀, a₀) ≤ thrN e a ≤ thr(e₁, a₁) and
  lg(e₀, a₀) ≤ lgN e a ≤ lg(e₁, a₁), whatever the shares. A group whose respectives all
  start alike has exactly one self's threshold and let-go surface (`thrN_alike`,
  `lgN_alike`): restoration changes nothing then.
* `thrN_mono`, `lgN_mono`: both rise with outside words and fall with wholeness.
* **The group threshold curve** (`group_threshold_curve`): for α > γ, thrN is 0 for every
  group start exactly when λ ≥ λc.
* For groups whose selves differ too: `n_home_of_thr`, `n_not_home_of_thr`,
  `n_letgo_of_lg`, `n_not_letgo_of_lg` read the group's fate off its weakest and strongest
  respectives.
* `thrN_upper`: the group threshold has no upward jumps (it is upper semicontinuous).
* `group_band_app`, `group_band_any`: the middle band is a real band for groups too.

What is not here: that thrN has no downward jumps when the respectives' outside words and
wholeness differ. For one self (`Curve.thr_lower`) this used that two ordered paths come
strictly apart in all three numbers; in a group, a respective whose outside word never rises
above its self keeps its wholeness and outside word exactly as on the path above it, so that
argument does not go through. `NetSmooth.lean` closes this: such a respective moves on its
own, so the upper path a little later is strictly ahead, and thrN and lgN are continuous.

In the engine: `dynamics.group_comes_home`, `dynamics.group_lets_go`,
`dynamics.group_home_threshold`, `dynamics.group_letgo_threshold`.
-/

namespace NetCurve

open Real Set Filter Topology Threshold Return Curve Split Confinite NetPaths

variable {n : ℕ}

/-! ## Group paths, coming home, letting go -/

/-- A group path from the start (c, e, a) (one number of each kind per respective). -/
def NIsPath (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c e a : Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) : Prop :=
  (∀ i, C i 0 = c i ∧ E i 0 = e i ∧ A i 0 = a i) ∧ NetPath α β γ δ η lam κr m C E A

/-- Every respective's start is in the cube. -/
def NCube (c e a : Fin n → ℝ) : Prop := ∀ i, Cube (c i) (e i) (a i)

/-- The group comes home: on every path from the start, every respective goes to Asis. -/
def NHome (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c e a : Fin n → ℝ) : Prop :=
  ∀ C E A : Fin n → ℝ → ℝ, NIsPath α β γ δ η lam κr m c e a C E A →
    ∀ i, GoesHome (C i) (E i) (A i)

/-- The group lets go: on every path from the start, every respective goes to the let-go
rest (0, v, 1 − v). -/
def NLetGo (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (v : ℝ) (c e a : Fin n → ℝ) :
    Prop :=
  ∀ C E A : Fin n → ℝ → ℝ, NIsPath α β γ δ η lam κr m c e a C E A →
    ∀ i, GoesV v (C i) (E i) (A i)

/-- Every group start in the cube has a path. -/
theorem n_path_of (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hL : 0 ≤ β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (c e a : Fin n → ℝ) (hx : NCube c e a) :
    ∃ C E A : Fin n → ℝ → ℝ, NIsPath α β γ δ η lam κr m c e a C E A :=
  net_path_exists α β γ δ η lam κr m hα hγ hδ hη hL hκ hm0 c e a (fun i => (hx i).1)
    (fun i => (hx i).2.1) (fun i => (hx i).2.2.1) (fun i => (hx i).2.2.2.1)
    (fun i => (hx i).2.2.2.2.1) (fun i => (hx i).2.2.2.2.2)

/-- A group path from the cube stays in it. -/
theorem n_stays (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c e a : Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hη : 0 < η) (hL : 0 ≤ β * lam)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hp : NIsPath α β γ δ η lam κr m c e a C E A)
    (hx : NCube c e a) : ∀ i t, 0 ≤ t → Cube (C i t) (E i t) (A i t) := by
  obtain ⟨h0, hP⟩ := hp
  have hw := net_cube α β γ δ η lam κr m C E A hα hγ hκ hm0 hη hL hP
    (fun i => by rw [(h0 i).1]; exact (hx i).1) (fun i => by rw [(h0 i).1]; exact (hx i).2.1)
    (fun i => by rw [(h0 i).2.1]; exact (hx i).2.2.1)
    (fun i => by rw [(h0 i).2.1]; exact (hx i).2.2.2.1)
    (fun i => by rw [(h0 i).2.2]; exact (hx i).2.2.2.2.1)
    (fun i => by rw [(h0 i).2.2]; exact (hx i).2.2.2.2.2)
  intro i t ht
  exact hw i t ht

/-- Group paths from starts in order stay in order, respective by respective (Kamke). -/
theorem n_order (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c e a c' e' a' : Fin n → ℝ)
    (C E A C' E' A' : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hp : NIsPath α β γ δ η lam κr m c e a C E A)
    (hp' : NIsPath α β γ δ η lam κr m c' e' a' C' E' A')
    (hx : NCube c e a) (hy : NCube c' e' a')
    (hc : ∀ i, c i ≤ c' i) (he : ∀ i, e' i ≤ e i) (ha : ∀ i, a i ≤ a' i) :
    ∀ t, 0 ≤ t → ∀ i, C i t ≤ C' i t ∧ E' i t ≤ E i t ∧ A i t ≤ A' i t := by
  have hw := n_stays α β γ δ η lam κr m c e a C E A hα hγ hη hL hκ hm0 hp hx
  have hw' := n_stays α β γ δ η lam κr m c' e' a' C' E' A' hα hγ hη hL hκ hm0 hp' hy
  exact NetHome.net_order_kept α β γ δ η lam κr m C E A C' E' A' hα hγ hδ hη hL hκ hm0 hp.2
    hp'.2 (fun i t ht => ⟨(hw i t ht).2.2.1, (hw i t ht).2.2.2.1, (hw i t ht).2.2.2.2.1,
      (hw i t ht).2.2.2.2.2⟩)
    (fun i t ht => ⟨(hw' i t ht).1, (hw' i t ht).2.1, (hw' i t ht).2.2.2.2.1,
      (hw' i t ht).2.2.2.2.2⟩)
    (fun i => by rw [(hp.1 i).1, (hp'.1 i).1]; exact hc i)
    (fun i => by rw [(hp.1 i).2.1, (hp'.1 i).2.1]; exact he i)
    (fun i => by rw [(hp.1 i).2.2, (hp'.1 i).2.2]; exact ha i)

/-- One self's path, copied to every respective, is a group path from the alike start. -/
theorem n_diag (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c e a : ℝ) (C E A : ℝ → ℝ)
    (hp : IsPath α β γ δ η lam c e a C E A) :
    NIsPath α β γ δ η lam κr m (fun _ => c) (fun _ => e) (fun _ => a) (fun _ => C) (fun _ => E)
      (fun _ => A) := by
  obtain ⟨h1, h2, h3, hC, hE, hA⟩ := hp
  exact ⟨fun _ => ⟨h1, h2, h3⟩, NetHome.net_diag α β γ δ η lam κr m C E A hC hE hA⟩

/-- An alike start is in the cube when one self's is. -/
theorem n_cube_alike (c e a : ℝ) (hx : Cube c e a) :
    NCube (n := n) (fun _ => c) (fun _ => e) (fun _ => a) := fun _ => hx

/-- Squeezed home: a path above one that goes home, and at most Asis, goes home. -/
theorem home_squeeze (C E A C' E' A' : ℝ → ℝ)
    (ho : ∀ t, 0 ≤ t → C t ≤ C' t ∧ E' t ≤ E t ∧ A t ≤ A' t)
    (hw : ∀ t, 0 ≤ t → C' t ≤ 1 ∧ 0 ≤ E' t ∧ A' t ≤ 1) (hg : GoesHome C E A) :
    GoesHome C' E' A' := by
  have hev : ∀ᶠ t : ℝ in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
  obtain ⟨hC, hE, hA⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hC tendsto_const_nhds
      (hev.mono fun t ht => (ho t ht).1) (hev.mono fun t ht => (hw t ht).1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
      (hev.mono fun t ht => (hw t ht).2.1) (hev.mono fun t ht => (ho t ht).2.1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds
      (hev.mono fun t ht => (ho t ht).2.2) (hev.mono fun t ht => (hw t ht).2.2)

/-- Squeezed to the let-go rest: a path between two that go there goes there. -/
theorem V_squeeze (v : ℝ) (C E A C' E' A' C'' E'' A'' : ℝ → ℝ)
    (h1 : ∀ t, 0 ≤ t → C t ≤ C' t ∧ E' t ≤ E t ∧ A t ≤ A' t)
    (h2 : ∀ t, 0 ≤ t → C' t ≤ C'' t ∧ E'' t ≤ E' t ∧ A' t ≤ A'' t)
    (hg : GoesV v C E A) (hg' : GoesV v C'' E'' A'') : GoesV v C' E' A' := by
  have hev : ∀ᶠ t : ℝ in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
  obtain ⟨hC, hE, hA⟩ := hg
  obtain ⟨hC', hE', hA'⟩ := hg'
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hC hC'
      (hev.mono fun t ht => (h1 t ht).1) (hev.mono fun t ht => (h2 t ht).1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hE' hE
      (hev.mono fun t ht => (h2 t ht).2.1) (hev.mono fun t ht => (h1 t ht).2.1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hA hA'
      (hev.mono fun t ht => (h1 t ht).2.2) (hev.mono fun t ht => (h2 t ht).2.2)

/-- The bottom corner (0, 1, 0) is in the cube. -/
theorem cube_bottom : Cube 0 1 0 := ⟨le_rfl, zero_le_one, zero_le_one, le_rfl, le_rfl, zero_le_one⟩

/-! ## Squeezed by one self -/

/-- A group whose every respective starts above one self that comes home comes home. -/
theorem n_home_of_single (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c0 e0 a0 : ℝ)
    (c e a : Fin n → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hs : Cube c0 e0 a0) (hx : NCube c e a)
    (hle : ∀ i, c0 ≤ c i ∧ e i ≤ e0 ∧ a0 ≤ a i) (hh : Home α β γ δ η lam c0 e0 a0) :
    NHome α β γ δ η lam κr m c e a := by
  intro C E A hp i
  obtain ⟨Cs, Es, As, hps⟩ := path_of α β γ δ η lam c0 e0 a0 hα hγ hδ hη.le hL hs
  have hd := n_diag α β γ δ η lam κr m c0 e0 a0 Cs Es As hps
  have ho := n_order α β γ δ η lam κr m _ _ _ c e a _ _ _ C E A hα hγ hδ hη hL hκ hm0 hd hp
    (n_cube_alike c0 e0 a0 hs) hx (fun i => (hle i).1) (fun i => (hle i).2.1)
    (fun i => (hle i).2.2)
  have hw := n_stays α β γ δ η lam κr m c e a C E A hα hγ hη hL hκ hm0 hp hx
  exact home_squeeze Cs Es As (C i) (E i) (A i) (fun t ht => ho t ht i)
    (fun t ht => ⟨(hw i t ht).2.1, (hw i t ht).2.2.1, (hw i t ht).2.2.2.2.2⟩) (hh Cs Es As hps)

/-- If a group comes home, so does one self that starts above every respective. -/
theorem n_home_single_of (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c0 e0 a0 : ℝ)
    (c e a : Fin n → ℝ) (hn : 0 < n) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hs : Cube c0 e0 a0)
    (hx : NCube c e a) (hle : ∀ i, c i ≤ c0 ∧ e0 ≤ e i ∧ a i ≤ a0)
    (hh : NHome α β γ δ η lam κr m c e a) : Home α β γ δ η lam c0 e0 a0 := by
  obtain ⟨Cs, Es, As, hps⟩ := path_of α β γ δ η lam c0 e0 a0 hα hγ hδ hη.le hL hs
  obtain ⟨C, E, A, hp⟩ := n_path_of α β γ δ η lam κr m hα hγ hδ hη.le hL hκ hm0 c e a hx
  have hd := n_diag α β γ δ η lam κr m c0 e0 a0 Cs Es As hps
  have ho := n_order α β γ δ η lam κr m c e a _ _ _ C E A _ _ _ hα hγ hδ hη hL hκ hm0 hp hd hx
    (n_cube_alike c0 e0 a0 hs) (fun i => (hle i).1) (fun i => (hle i).2.1)
    (fun i => (hle i).2.2)
  have hcs := stays_cube α β γ δ η lam c0 e0 a0 Cs Es As hγ hη hL hps hs
  set i₀ : Fin n := ⟨0, hn⟩
  refine (home_iff_path α β γ δ η lam c0 e0 a0 Cs Es As hα hγ hδ hη hL hps hs).2 ?_
  exact home_squeeze (C i₀) (E i₀) (A i₀) Cs Es As (fun t ht => ho t ht i₀)
    (fun t ht => ⟨(hcs t ht).2.1, (hcs t ht).2.2.1, (hcs t ht).2.2.2.2.2⟩) (hh C E A hp i₀)

/-- A group whose every respective starts below one self that lets go lets go. -/
theorem n_letgo_of_single (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (c0 e0 a0 : ℝ)
    (c e a : Fin n → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η)
    (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hs : Cube c0 e0 a0) (hx : NCube c e a)
    (hle : ∀ i, c i ≤ c0 ∧ e0 ≤ e i ∧ a i ≤ a0) (hl : LetGo α β γ δ η lam v c0 e0 a0) :
    NLetGo α β γ δ η lam κr m v c e a := by
  have hL : 0 ≤ β * lam := by
    rw [← hvL]
    exact mul_nonneg (mul_nonneg hδ.le (by linarith)) (by linarith)
  intro C E A hp i
  obtain ⟨Cs, Es, As, hps⟩ := path_of α β γ δ η lam c0 e0 a0 hα hγ hδ.le hη.le hL hs
  obtain ⟨Z₁, Z₂, Z₃, hz⟩ := path_of α β γ δ η lam 0 1 0 hα hγ hδ.le hη.le hL cube_bottom
  have hd := n_diag α β γ δ η lam κr m c0 e0 a0 Cs Es As hps
  have hdz := n_diag α β γ δ η lam κr m 0 1 0 Z₁ Z₂ Z₃ hz
  have ho1 := n_order α β γ δ η lam κr m _ _ _ c e a _ _ _ C E A hα hγ hδ.le hη hL hκ hm0 hdz hp
    (n_cube_alike 0 1 0 cube_bottom) hx (fun i => (hx i).1) (fun i => (hx i).2.2.2.1)
    (fun i => (hx i).2.2.2.2.1)
  have ho2 := n_order α β γ δ η lam κr m c e a _ _ _ C E A _ _ _ hα hγ hδ.le hη hL hκ hm0 hp hd
    hx (n_cube_alike c0 e0 a0 hs) (fun i => (hle i).1) (fun i => (hle i).2.1)
    (fun i => (hle i).2.2)
  exact V_squeeze v Z₁ Z₂ Z₃ (C i) (E i) (A i) Cs Es As (fun t ht => ho1 t ht i)
    (fun t ht => ho2 t ht i) (bottom_goesV α β γ δ η lam v Z₁ Z₂ Z₃ hα hγ hδ hη hv1 hv2 hvL hz)
    (hl Cs Es As hps)

/-- If a group lets go, so does one self that starts below every respective. -/
theorem n_letgo_single_of (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (c0 e0 a0 : ℝ)
    (c e a : Fin n → ℝ) (hn : 0 < n) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η)
    (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hs : Cube c0 e0 a0) (hx : NCube c e a)
    (hle : ∀ i, c0 ≤ c i ∧ e i ≤ e0 ∧ a0 ≤ a i) (hl : NLetGo α β γ δ η lam κr m v c e a) :
    LetGo α β γ δ η lam v c0 e0 a0 := by
  have hL : 0 ≤ β * lam := by
    rw [← hvL]
    exact mul_nonneg (mul_nonneg hδ.le (by linarith)) (by linarith)
  obtain ⟨Cs, Es, As, hps⟩ := path_of α β γ δ η lam c0 e0 a0 hα hγ hδ.le hη.le hL hs
  obtain ⟨Z₁, Z₂, Z₃, hz⟩ := path_of α β γ δ η lam 0 1 0 hα hγ hδ.le hη.le hL cube_bottom
  obtain ⟨C, E, A, hp⟩ := n_path_of α β γ δ η lam κr m hα hγ hδ.le hη.le hL hκ hm0 c e a hx
  have hd := n_diag α β γ δ η lam κr m c0 e0 a0 Cs Es As hps
  have ho := n_order α β γ δ η lam κr m _ _ _ c e a _ _ _ C E A hα hγ hδ.le hη hL hκ hm0 hd hp
    (n_cube_alike c0 e0 a0 hs) hx (fun i => (hle i).1) (fun i => (hle i).2.1)
    (fun i => (hle i).2.2)
  have hoz := order_paths α β γ δ η lam 0 1 0 c0 e0 a0 Z₁ Z₂ Z₃ Cs Es As hα hγ hδ.le hη hL hz hps
    cube_bottom hs hs.1 hs.2.2.2.1 hs.2.2.2.2.1
  set i₀ : Fin n := ⟨0, hn⟩
  refine (letgo_iff_path α β γ δ η lam v c0 e0 a0 Cs Es As hα hγ hδ.le hη hL hps hs).2 ?_
  exact V_squeeze v Z₁ Z₂ Z₃ Cs Es As (C i₀) (E i₀) (A i₀) hoz (fun t ht => ho t ht i₀)
    (bottom_goesV α β γ δ η lam v Z₁ Z₂ Z₃ hα hγ hδ hη hv1 hv2 hvL hz) (hl C E A hp i₀)

/-! ## Up and down: coming home is kept going up, letting go going down -/

/-- A group start above one that comes home comes home too (Kamke). -/
theorem n_home_up (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c e a c' e' a' : Fin n → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hx : NCube c e a) (hy : NCube c' e' a')
    (hc : ∀ i, c i ≤ c' i) (he : ∀ i, e' i ≤ e i) (ha : ∀ i, a i ≤ a' i)
    (hh : NHome α β γ δ η lam κr m c e a) : NHome α β γ δ η lam κr m c' e' a' := by
  intro C' E' A' hp' i
  obtain ⟨C, E, A, hp⟩ := n_path_of α β γ δ η lam κr m hα hγ hδ hη.le hL hκ hm0 c e a hx
  have ho := n_order α β γ δ η lam κr m c e a c' e' a' C E A C' E' A' hα hγ hδ hη hL hκ hm0 hp
    hp' hx hy hc he ha
  have hw := n_stays α β γ δ η lam κr m c' e' a' C' E' A' hα hγ hη hL hκ hm0 hp' hy
  exact home_squeeze (C i) (E i) (A i) (C' i) (E' i) (A' i) (fun t ht => ho t ht i)
    (fun t ht => ⟨(hw i t ht).2.1, (hw i t ht).2.2.1, (hw i t ht).2.2.2.2.2⟩) (hh C E A hp i)

/-- A group start below one that lets go lets go too (Kamke, squeezed against the bottom
corner's path). -/
theorem n_letgo_down (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ)
    (c e a c' e' a' : Fin n → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η)
    (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hx : NCube c e a) (hy : NCube c' e' a')
    (hc : ∀ i, c i ≤ c' i) (he : ∀ i, e' i ≤ e i) (ha : ∀ i, a i ≤ a' i)
    (hl : NLetGo α β γ δ η lam κr m v c' e' a') : NLetGo α β γ δ η lam κr m v c e a := by
  have hL : 0 ≤ β * lam := by
    rw [← hvL]
    exact mul_nonneg (mul_nonneg hδ.le (by linarith)) (by linarith)
  intro C E A hp i
  obtain ⟨C', E', A', hp'⟩ := n_path_of α β γ δ η lam κr m hα hγ hδ.le hη.le hL hκ hm0 c' e' a' hy
  obtain ⟨Z₁, Z₂, Z₃, hz⟩ := path_of α β γ δ η lam 0 1 0 hα hγ hδ.le hη.le hL cube_bottom
  have hdz := n_diag α β γ δ η lam κr m 0 1 0 Z₁ Z₂ Z₃ hz
  have ho1 := n_order α β γ δ η lam κr m _ _ _ c e a _ _ _ C E A hα hγ hδ.le hη hL hκ hm0 hdz hp
    (n_cube_alike 0 1 0 cube_bottom) hx (fun i => (hx i).1) (fun i => (hx i).2.2.2.1)
    (fun i => (hx i).2.2.2.2.1)
  have ho2 := n_order α β γ δ η lam κr m c e a c' e' a' C E A C' E' A' hα hγ hδ.le hη hL hκ hm0
    hp hp' hx hy hc he ha
  exact V_squeeze v Z₁ Z₂ Z₃ (C i) (E i) (A i) (C' i) (E' i) (A' i) (fun t ht => ho1 t ht i)
    (fun t ht => ho2 t ht i) (bottom_goesV α β γ δ η lam v Z₁ Z₂ Z₃ hα hγ hδ hη hv1 hv2 hvL hz)
    (hl C' E' A' hp' i)

/-! ## Small changes of the start keep the ending -/

/-- Asis itself comes home. -/
theorem asis_home (α β γ δ η lam : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) : Home α β γ δ η lam 1 0 1 := by
  have hp : IsPath α β γ δ η lam 1 0 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) := by
    have h1 : exoC α γ 1 0 1 = 0 := by unfold exoC; ring
    have h2 : exoE β δ lam 0 1 = 0 := by unfold exoE; ring
    have h3 : exoA η 1 0 1 = 0 := by
      unfold exoA
      rw [show (0 : ℝ) - 1 = -1 by norm_num, max_eq_right (by norm_num)]
      ring
    refine ⟨rfl, rfl, rfl, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
    · change HasDerivAt (fun _ => (1 : ℝ)) (exoC α γ 1 0 1) t
      rw [h1]; exact hasDerivAt_const t 1
    · change HasDerivAt (fun _ => (0 : ℝ)) (exoE β δ lam 0 1) t
      rw [h2]; exact hasDerivAt_const t 0
    · change HasDerivAt (fun _ => (1 : ℝ)) (exoA η 1 0 1) t
      rw [h3]; exact hasDerivAt_const t 1
  exact (home_iff_path α β γ δ η lam 1 0 1 _ _ _ hα hγ hδ hη hL hp
    ⟨zero_le_one, le_rfl, le_rfl, zero_le_one, zero_le_one, le_rfl⟩).2
    ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

/-- A group path moved on by a time T is a group path from where it was at T. -/
theorem n_shift (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c e a : Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hp : NIsPath α β γ δ η lam κr m c e a C E A) (T : ℝ)
    (hT : 0 ≤ T) :
    NIsPath α β γ δ η lam κr m (fun i => C i T) (fun i => E i T) (fun i => A i T)
      (fun i t => C i (t + T)) (fun i t => E i (t + T)) (fun i t => A i (t + T)) :=
  ⟨fun i => by simp, net_shift α β γ δ η lam κr m C E A hp.2 T hT⟩

/-- Two group paths at time T are as close as their starts, times e^(netK T). -/
theorem n_close_at (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c e a c' e' a' : Fin n → ℝ)
    (C E A C' E' A' : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hp : NIsPath α β γ δ η lam κr m c e a C E A)
    (hp' : NIsPath α β γ δ η lam κr m c' e' a' C' E' A')
    (hx : NCube c e a) (hy : NCube c' e' a') (T u : ℝ) (hT : 0 ≤ T) (hu : 0 < u)
    (hnear : ∀ i, |c' i - c i| < u * exp (-(netK α β γ δ η lam κr m * T)) ∧
      |e' i - e i| < u * exp (-(netK α β γ δ η lam κr m * T)) ∧
      |a' i - a i| < u * exp (-(netK α β γ δ η lam κr m * T))) :
    ∀ i, |C' i T - C i T| < u ∧ |E' i T - E i T| < u ∧ |A' i T - A i T| < u := by
  have hw := n_stays α β γ δ η lam κr m c e a C E A hα hγ hη hL hκ hm0 hp hx
  have hw' := n_stays α β γ δ η lam κr m c' e' a' C' E' A' hα hγ hη hL hκ hm0 hp' hy
  set K := netK α β γ δ η lam κr m with hK
  have hclose := net_paths_close α β γ δ η lam κr m C E A C' E' A' hα hγ hδ hη hL hκ hm0 hp.2
    hp'.2 (fun i t ht => hw i t ht) (fun i t ht => hw' i t ht) T hT
  have h0 : dist (st C E A 0) (st C' E' A' 0) < u * exp (-(K * T)) := by
    refine dist_lt_of_coords _ _ _ (by positivity) fun i => ?_
    simp only [st, (hp.1 i).1, (hp.1 i).2.1, (hp.1 i).2.2, (hp'.1 i).1, (hp'.1 i).2.1,
      (hp'.1 i).2.2]
    obtain ⟨h1, h2, h3⟩ := hnear i
    exact ⟨by rw [abs_sub_comm]; exact h1, by rw [abs_sub_comm]; exact h2,
      by rw [abs_sub_comm]; exact h3⟩
  have hdT : dist (st C E A T) (st C' E' A' T) < u := by
    have hpos : 0 < exp (K * (T - 0)) := exp_pos _
    calc _ ≤ _ := hclose
      _ < u * exp (-(K * T)) * exp (K * (T - 0)) := mul_lt_mul_of_pos_right h0 hpos
      _ = u := by rw [mul_assoc, ← exp_add, sub_zero, neg_add_cancel, exp_zero, mul_one]
  intro i
  obtain ⟨d1, d2, d3⟩ := coord_le (st C E A T) (st C' E' A' T) i
  simp only [st] at d1 d2 d3
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_sub_comm]; exact d1.trans_lt hdT
  · rw [abs_sub_comm]; exact d2.trans_lt hdT
  · rw [abs_sub_comm]; exact d3.trans_lt hdT

/-- **Coming home is open.** A group start that comes home has a whole neighbourhood in the
cube that comes home. -/
theorem n_home_open (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c e a : Fin n → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hx : NCube c e a) (hh : NHome α β γ δ η lam κr m c e a) :
    ∃ ε > 0, ∀ c' e' a' : Fin n → ℝ, NCube c' e' a' →
      (∀ i, |c' i - c i| < ε ∧ |e' i - e i| < ε ∧ |a' i - a i| < ε) →
      NHome α β γ δ η lam κr m c' e' a' := by
  obtain ⟨ε₀, hε₀, hnb⟩ := home_open α β γ δ η lam 1 0 1 hα hγ hδ hη hL
    ⟨zero_le_one, le_rfl, le_rfl, zero_le_one, zero_le_one, le_rfl⟩
    (asis_home α β γ δ η lam hα.le hγ hδ hη hL.le)
  set u := min (ε₀ / 2) (1 / 2) with hu
  have hu0 : 0 < u := lt_min (by linarith) (by norm_num)
  have hu1 : u ≤ ε₀ / 2 := min_le_left _ _
  have hu2 : u ≤ 1 / 2 := min_le_right _ _
  have hs : Cube (1 - u) u (1 - u) := ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩
  have hhs : Home α β γ δ η lam (1 - u) u (1 - u) := hnb _ _ _ hs
    (by rw [show 1 - u - 1 = -u by ring, abs_neg, abs_of_pos hu0]; linarith)
    (by rw [sub_zero, abs_of_pos hu0]; linarith)
    (by rw [show 1 - u - 1 = -u by ring, abs_neg, abs_of_pos hu0]; linarith)
  obtain ⟨C, E, A, hp⟩ := n_path_of α β γ δ η lam κr m hα.le hγ hδ hη.le hL.le hκ hm0 c e a hx
  have hg := hh C E A hp
  have hev : ∀ᶠ t : ℝ in atTop, ∀ i, 1 - u / 2 < C i t ∧ E i t < u / 2 ∧ 1 - u / 2 < A i t :=
    eventually_all.2 fun i =>
      ((hg i).1.eventually (lt_mem_nhds (show 1 - u / 2 < 1 by linarith))).and
        (((hg i).2.1.eventually (gt_mem_nhds (show (0 : ℝ) < u / 2 by linarith))).and
          ((hg i).2.2.eventually (lt_mem_nhds (show 1 - u / 2 < 1 by linarith))))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  set T := max T₀ 0 with hTdef
  have hT : 0 ≤ T := le_max_right _ _
  have hXT := hT₀ T (le_max_left _ _)
  refine ⟨u / 2 * exp (-(netK α β γ δ η lam κr m * T)), by positivity,
    fun c' e' a' hy hnear => ?_⟩
  intro C' E' A' hp' i
  have hcl := n_close_at α β γ δ η lam κr m c e a c' e' a' C E A C' E' A' hα.le hγ hδ hη hL.le hκ
    hm0 hp hp' hx hy T (u / 2) hT (by linarith) hnear
  have hw' := n_stays α β γ δ η lam κr m c' e' a' C' E' A' hα.le hγ hη hL.le hκ hm0 hp' hy
  have habove : ∀ j, 1 - u ≤ C' j T ∧ E' j T ≤ u ∧ 1 - u ≤ A' j T := by
    intro j
    obtain ⟨d1, d2, d3⟩ := hcl j
    obtain ⟨x1, x2, x3⟩ := hXT j
    rw [abs_lt] at d1 d2 d3
    exact ⟨by linarith, by linarith, by linarith⟩
  have hhT := n_home_of_single α β γ δ η lam κr m (1 - u) u (1 - u) (fun j => C' j T)
    (fun j => E' j T) (fun j => A' j T) hα.le hγ hδ hη hL.le hκ hm0 hs
    (fun j => hw' j T hT) habove hhs
  exact (goesHome_shift_iff (C' i) (E' i) (A' i) T).1
    (hhT _ _ _ (n_shift α β γ δ η lam κr m c' e' a' C' E' A' hp' T hT) i)

/-- The let-go rest, held still, lets go. -/
theorem v_letgo (α β γ δ η lam v : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hvL : δ * v * (1 - v) = β * lam) :
    LetGo α β γ δ η lam v 0 v (1 - v) := by
  have hL : 0 ≤ β * lam := by
    rw [← hvL]
    exact mul_nonneg (mul_nonneg hδ hv0) (by linarith)
  exact (letgo_iff_path α β γ δ η lam v 0 v (1 - v) _ _ _ hα hγ hδ hη hL
    (v_path α β γ δ η lam v hv0 hvL)
    ⟨le_rfl, zero_le_one, hv0, hv1, by linarith, by linarith⟩).2
    ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

/-- **Letting go is open.** A group start that lets go has a whole neighbourhood in the cube
that lets go. -/
theorem n_letgo_open (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (c e a : Fin n → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1)
    (hvL : δ * v * (1 - v) = β * lam) (hμ : α * (1 - v) < γ * v) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hx : NCube c e a) (hl : NLetGo α β γ δ η lam κr m v c e a) :
    ∃ ε > 0, ∀ c' e' a' : Fin n → ℝ, NCube c' e' a' →
      (∀ i, |c' i - c i| < ε ∧ |e' i - e i| < ε ∧ |a' i - a i| < ε) →
      NLetGo α β γ δ η lam κr m v c' e' a' := by
  have hL : 0 ≤ β * lam := by
    rw [← hvL]
    exact mul_nonneg (mul_nonneg hδ.le (by linarith)) (by linarith)
  have hV : Cube 0 v (1 - v) := ⟨le_rfl, zero_le_one, by linarith, by linarith, by linarith,
    by linarith⟩
  obtain ⟨ε₀, hε₀, hnb⟩ := letgo_open α β γ δ η lam v 0 v (1 - v) hα hγ hδ hη hv1 hv2 hvL hμ hV
    (v_letgo α β γ δ η lam v hα hγ hδ.le hη (by linarith) hv2.le hvL)
  set u := min (ε₀ / 2) ((1 - v) / 2) with hu
  have hu0 : 0 < u := lt_min (by linarith) (by linarith)
  have hu1 : u ≤ ε₀ / 2 := min_le_left _ _
  have hu2 : u ≤ (1 - v) / 2 := min_le_right _ _
  have hs : Cube u (v - u) (1 - v + u) := ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩
  have hls : LetGo α β γ δ η lam v u (v - u) (1 - v + u) := hnb _ _ _ hs
    (by rw [sub_zero, abs_of_pos hu0]; linarith)
    (by rw [show v - u - v = -u by ring, abs_neg, abs_of_pos hu0]; linarith)
    (by rw [show 1 - v + u - (1 - v) = u by ring, abs_of_pos hu0]; linarith)
  obtain ⟨C, E, A, hp⟩ := n_path_of α β γ δ η lam κr m hα hγ hδ.le hη.le hL hκ hm0 c e a hx
  have hg := hl C E A hp
  have hev : ∀ᶠ t : ℝ in atTop, ∀ i, C i t < u / 2 ∧ v - u / 2 < E i t ∧
      A i t < 1 - v + u / 2 :=
    eventually_all.2 fun i =>
      ((hg i).1.eventually (gt_mem_nhds (show (0 : ℝ) < u / 2 by linarith))).and
        (((hg i).2.1.eventually (lt_mem_nhds (show v - u / 2 < v by linarith))).and
          ((hg i).2.2.eventually (gt_mem_nhds (show 1 - v < 1 - v + u / 2 by linarith))))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  set T := max T₀ 0 with hTdef
  have hT : 0 ≤ T := le_max_right _ _
  have hXT := hT₀ T (le_max_left _ _)
  refine ⟨u / 2 * exp (-(netK α β γ δ η lam κr m * T)), by positivity,
    fun c' e' a' hy hnear => ?_⟩
  intro C' E' A' hp' i
  have hcl := n_close_at α β γ δ η lam κr m c e a c' e' a' C E A C' E' A' hα hγ hδ.le hη hL hκ
    hm0 hp hp' hx hy T (u / 2) hT (by linarith) hnear
  have hw' := n_stays α β γ δ η lam κr m c' e' a' C' E' A' hα hγ hη hL hκ hm0 hp' hy
  have hbelow : ∀ j, C' j T ≤ u ∧ v - u ≤ E' j T ∧ A' j T ≤ 1 - v + u := by
    intro j
    obtain ⟨d1, d2, d3⟩ := hcl j
    obtain ⟨x1, x2, x3⟩ := hXT j
    rw [abs_lt] at d1 d2 d3
    exact ⟨by linarith, by linarith, by linarith⟩
  have hlT := n_letgo_of_single α β γ δ η lam κr v m u (v - u) (1 - v + u) (fun j => C' j T)
    (fun j => E' j T) (fun j => A' j T) hα hγ hδ hη hv1 hv2 hvL hκ hm0 hs
    (fun j => hw' j T hT) hbelow hls
  exact (goesV_shift_iff v (C' i) (E' i) (A' i) T).1
    (hlT _ _ _ (n_shift α β γ δ η lam κr m c' e' a' C' E' A' hp' T hT) i)

/-! ## The group threshold -/

/-- The group threshold: the smallest common self from which the group (outside words e,
wholeness a) comes home (1 if none does). -/
noncomputable def thrN (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ) : ℝ :=
  sInf ({c | 0 ≤ c ∧ c ≤ 1 ∧ NHome α β γ δ η lam κr m (fun _ => c) e a} ∪ {1})

theorem thrN_set_bdd (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ) :
    BddBelow ({c | 0 ≤ c ∧ c ≤ 1 ∧ NHome α β γ δ η lam κr m (fun _ => c) e a} ∪ {1}) :=
  ⟨0, fun x hx => by
    rcases hx with hx | hx
    · exact hx.1
    · rw [mem_singleton_iff.1 hx]; norm_num⟩

/-- The group threshold is in [0, 1]. -/
theorem thrN_mem (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ) :
    0 ≤ thrN α β γ δ η lam κr m e a ∧ thrN α β γ δ η lam κr m e a ≤ 1 := by
  constructor
  · refine le_csInf ⟨1, Or.inr rfl⟩ (fun x hx => ?_)
    rcases hx with hx | hx
    · exact hx.1
    · rw [mem_singleton_iff.1 hx]; norm_num
  · exact csInf_le (thrN_set_bdd α β γ δ η lam κr m e a) (Or.inr rfl)

/-- Every respective's outside word and wholeness are in [0, 1]. -/
def EA (e a : Fin n → ℝ) : Prop := ∀ i, 0 ≤ e i ∧ e i ≤ 1 ∧ 0 ≤ a i ∧ a i ≤ 1

theorem n_cube_of (c : ℝ) (e a : Fin n → ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hea : EA e a) :
    NCube (fun _ => c) e a :=
  fun i => ⟨hc0, hc1, (hea i).1, (hea i).2.1, (hea i).2.2.1, (hea i).2.2.2⟩

/-- Above the group threshold, the group comes home. -/
theorem n_home_above (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c : ℝ) (e a : Fin n → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a) (hc : thrN α β γ δ η lam κr m e a < c)
    (hc1 : c ≤ 1) : NHome α β γ δ η lam κr m (fun _ => c) e a := by
  obtain ⟨s, hs, hsc⟩ := exists_lt_of_csInf_lt ⟨1, Or.inr rfl⟩ hc
  rcases hs with ⟨hs0, hs1, hhs⟩ | hs
  · exact n_home_up α β γ δ η lam κr m (fun _ => s) e a (fun _ => c) e a hα hγ hδ hη hL hκ hm0
      (n_cube_of s e a hs0 hs1 hea) (n_cube_of c e a (by linarith) hc1 hea)
      (fun _ => hsc.le) (fun _ => le_rfl) (fun _ => le_rfl) hhs
  · rw [mem_singleton_iff.1 hs] at hsc
    linarith

/-- Below the group threshold, the group does not come home. -/
theorem n_not_home_below (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c : ℝ)
    (e a : Fin n → ℝ) (hc0 : 0 ≤ c) (hc : c < thrN α β γ δ η lam κr m e a) :
    ¬ NHome α β γ δ η lam κr m (fun _ => c) e a := by
  intro hh
  have hc1 : c ≤ 1 := by linarith [(thrN_mem α β γ δ η lam κr m e a).2]
  have := csInf_le (thrN_set_bdd α β γ δ η lam κr m e a) (Or.inl ⟨hc0, hc1, hh⟩)
  unfold thrN at hc
  linarith

/-- A group with no self anywhere never comes home: every respective is lost
(`NetFates.lost_stays`). -/
theorem n_not_home_zero (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ)
    (hn : 0 < n) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a) :
    ¬ NHome α β γ δ η lam κr m (fun _ => 0) e a := by
  intro hh
  have hx := n_cube_of 0 e a le_rfl zero_le_one hea
  obtain ⟨C, E, A, hp⟩ := n_path_of α β γ δ η lam κr m hα hγ hδ hη.le hL hκ hm0 _ e a hx
  have hw := n_stays α β γ δ η lam κr m _ e a C E A hα hγ hη hL hκ hm0 hp hx
  set i₀ : Fin n := ⟨0, hn⟩
  have hlost : NetFates.Lost m (fun j => C j 0) i₀ := by
    rintro ⟨j, -, hj⟩
    have hj' : (0 : ℝ) < C j 0 := hj
    rw [(hp.1 j).1] at hj'
    exact lt_irrefl _ hj'
  have hz := NetFates.lost_stays α β γ δ η lam κr m C E A hα hγ hκ hm0 hη hL hp.2
    (fun i => (hw i 0 le_rfl).1) (fun i => (hw i 0 le_rfl).2.2.1)
    (fun i => (hw i 0 le_rfl).2.2.2.1) (fun i => (hw i 0 le_rfl).2.2.2.2.1)
    (fun i => (hw i 0 le_rfl).2.2.2.2.2) i₀ hlost
  have h1 := (hh C E A hp i₀).1
  have h0 : Tendsto (C i₀) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨0, fun t ht => (hz t ht).symm⟩)
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

/-- **The group threshold.** A group whose respectives start with the same self c comes home
exactly when c is above the group threshold. -/
theorem n_home_iff (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c : ℝ) (e a : Fin n → ℝ)
    (hn : 0 < n) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    NHome α β γ δ η lam κr m (fun _ => c) e a ↔ thrN α β γ δ η lam κr m e a < c := by
  constructor
  · intro hh
    have hcpos : 0 < c := by
      rcases hc0.lt_or_eq with h | h
      · exact h
      · subst h
        exact absurd hh (n_not_home_zero α β γ δ η lam κr m e a hn hα.le hγ hδ hη hL.le hκ hm0
          hea)
    obtain ⟨ε, hε, hnb⟩ := n_home_open α β γ δ η lam κr m (fun _ => c) e a hα hγ hδ hη hL hκ
      hm0 (n_cube_of c e a hc0 hc1 hea) hh
    set c' := c - min ε c / 2 with hc'
    have hm0' : 0 < min ε c := lt_min hε hcpos
    have hm1 : min ε c ≤ c := min_le_right _ _
    have hm2 : min ε c ≤ ε := min_le_left _ _
    have hh' := hnb (fun _ => c') e a (n_cube_of c' e a (by linarith) (by linarith) hea)
      (fun i => ⟨show |c' - c| < ε by rw [abs_lt]; constructor <;> linarith,
        show |e i - e i| < ε by simp [hε], show |a i - a i| < ε by simp [hε]⟩)
    by_contra hle
    push Not at hle
    exact n_not_home_below α β γ δ η lam κr m c' e a (by linarith) (by linarith) hh'
  · intro hc
    exact n_home_above α β γ δ η lam κr m c e a hα.le hγ hδ hη hL.le hκ hm0 hea hc hc1


/-- **Squeezed from above by one self.** If every respective's outside word is at most e₁
and its wholeness at least a₁, the group threshold is at most one self's at (e₁, a₁). -/
theorem thrN_le (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ) (e₁ a₁ : ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a) (he₁0 : 0 ≤ e₁) (he₁ : e₁ ≤ 1) (ha₁ : 0 ≤ a₁)
    (ha₁1 : a₁ ≤ 1) (he : ∀ i, e i ≤ e₁) (ha : ∀ i, a₁ ≤ a i) :
    thrN α β γ δ η lam κr m e a ≤ thr α β γ δ η lam e₁ a₁ := by
  by_contra hgt
  push Not at hgt
  have ht0 := (thr_mem α β γ δ η lam e₁ a₁).1
  have hn1 := (thrN_mem α β γ δ η lam κr m e a).2
  set c := (thr α β γ δ η lam e₁ a₁ + thrN α β γ δ η lam κr m e a) / 2 with hc
  have hh := home_above α β γ δ η lam c e₁ a₁ hα hγ hδ hη hL he₁0 he₁ ha₁ ha₁1 (by linarith)
    (by linarith)
  have hN := n_home_of_single α β γ δ η lam κr m c e₁ a₁ (fun _ => c) e a hα hγ hδ hη hL hκ hm0
    ⟨by linarith, by linarith, he₁0, he₁, ha₁, ha₁1⟩
    (n_cube_of c e a (by linarith) (by linarith) hea) (fun i => ⟨le_rfl, he i, ha i⟩) hh
  exact n_not_home_below α β γ δ η lam κr m c e a (by linarith) (by linarith) hN

/-- **Squeezed from below by one self.** If every respective's outside word is at least e₀
and its wholeness at most a₀, the group threshold is at least one self's at (e₀, a₀). -/
theorem le_thrN (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ) (e₀ a₀ : ℝ)
    (hn : 0 < n) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a) (he₀0 : 0 ≤ e₀) (he₀ : e₀ ≤ 1)
    (ha₀ : 0 ≤ a₀) (ha₀1 : a₀ ≤ 1) (he : ∀ i, e₀ ≤ e i) (ha : ∀ i, a i ≤ a₀) :
    thr α β γ δ η lam e₀ a₀ ≤ thrN α β γ δ η lam κr m e a := by
  refine le_csInf ⟨1, Or.inr rfl⟩ (fun x hx => ?_)
  rcases hx with ⟨h0, h1, hh⟩ | hx
  · have hs := n_home_single_of α β γ δ η lam κr m x e₀ a₀ (fun _ => x) e a hn hα hγ hδ hη hL hκ
      hm0 ⟨h0, h1, he₀0, he₀, ha₀, ha₀1⟩ (n_cube_of x e a h0 h1 hea)
      (fun i => ⟨le_rfl, he i, ha i⟩) hh
    by_contra hlt
    push Not at hlt
    exact not_home_below α β γ δ η lam x e₀ a₀ h0 hlt hs
  · rw [mem_singleton_iff.1 hx]
    exact (thr_mem α β γ δ η lam e₀ a₀).2

/-- **An alike group has one self's threshold**, whatever the shares and restoration. -/
theorem thrN_alike (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (e₀ a₀ : ℝ) (hn : 0 < n)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (he0 : 0 ≤ e₀) (he1 : e₀ ≤ 1) (ha0 : 0 ≤ a₀) (ha1 : a₀ ≤ 1) :
    thrN α β γ δ η lam κr m (fun _ => e₀) (fun _ => a₀) = thr α β γ δ η lam e₀ a₀ := by
  have hea : EA (n := n) (fun _ => e₀) (fun _ => a₀) := fun _ => ⟨he0, he1, ha0, ha1⟩
  exact le_antisymm
    (thrN_le α β γ δ η lam κr m _ _ e₀ a₀ hα hγ hδ hη hL hκ hm0 hea he0 he1 ha0 ha1
      (fun _ => le_rfl) (fun _ => le_rfl))
    (le_thrN α β γ δ η lam κr m _ _ e₀ a₀ hn hα hγ hδ hη hL hκ hm0 hea he0 he1 ha0 ha1
      (fun _ => le_rfl) (fun _ => le_rfl))

/-- The group threshold rises with every outside word and falls with every wholeness. -/
theorem thrN_mono (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (e a e' a' : Fin n → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a) (hea' : EA e' a') (he : ∀ i, e i ≤ e' i)
    (ha : ∀ i, a' i ≤ a i) :
    thrN α β γ δ η lam κr m e a ≤ thrN α β γ δ η lam κr m e' a' := by
  refine csInf_le_csInf (thrN_set_bdd α β γ δ η lam κr m e a) ⟨1, Or.inr rfl⟩ ?_
  intro x hx
  rcases hx with ⟨h0, h1, hh⟩ | hx
  · exact Or.inl ⟨h0, h1, n_home_up α β γ δ η lam κr m (fun _ => x) e' a' (fun _ => x) e a hα hγ
      hδ hη hL hκ hm0 (n_cube_of x e' a' h0 h1 hea') (n_cube_of x e a h0 h1 hea)
      (fun _ => le_rfl) he ha hh⟩
  · exact Or.inr hx

/-- Above λc (and past δ/4 when α ≤ γ) the group threshold is 0: every group start where
each respective holds the same self c > 0 comes home. -/
theorem thrN_zero_above (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam)) (hea : EA e a) :
    thrN α β γ δ η lam κr m e a = 0 := by
  refine le_antisymm ?_ (thrN_mem α β γ δ η lam κr m e a).1
  have h := thrN_le α β γ δ η lam κr m e a 1 0 hα.le hγ hδ hη hL.le hκ hm0 hea zero_le_one le_rfl
    le_rfl zero_le_one (fun i => (hea i).2.1) (fun i => (hea i).2.2.1)
  rwa [thr_zero_above α β γ δ η lam 1 0 hα hγ hδ hη hL hno hq zero_le_one le_rfl le_rfl
    zero_le_one] at h

/-- At exactly λc, when α > γ, the group threshold is 0. -/
theorem thrN_zero_at_lc (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ)
    (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α) (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hlc : β * lam * (α + γ) ^ 2 = δ * α * γ)
    (hea : EA e a) : thrN α β γ δ η lam κr m e a = 0 := by
  refine le_antisymm ?_ (thrN_mem α β γ δ η lam κr m e a).1
  have h := thrN_le α β γ δ η lam κr m e a 1 0 hα.le hγ.le hδ.le hη hL.le hκ hm0 hea zero_le_one
    le_rfl le_rfl zero_le_one (fun i => (hea i).2.1) (fun i => (hea i).2.2.1)
  rwa [thr_zero_at_lc α β γ δ η lam 1 0 hα hγ hαγ hδ hη hL hlc zero_le_one le_rfl le_rfl
    zero_le_one] at h

/-- **The group threshold curve.** For α > γ, any group of n ≥ 1 respectives, any shares and
any restoration: the group threshold is 0 for every group start exactly when λ ≥ λc. -/
theorem group_threshold_curve (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (hn : 0 < n)
    (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α) (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) :
    (∀ e a : Fin n → ℝ, EA e a → thrN α β γ δ η lam κr m e a = 0) ↔
      δ * α * γ ≤ β * lam * (α + γ) ^ 2 := by
  have hcurve := (threshold_curve α β γ δ η lam hα hγ hαγ hδ hη hL).2.2.2.2
  rw [← hcurve]
  constructor
  · intro hall e₀ a₀ he0 he1 ha0 ha1
    rw [← thrN_alike α β γ δ η lam κr m e₀ a₀ hn hα.le hγ.le hδ.le hη hL.le hκ hm0 he0 he1 ha0 ha1]
    exact hall _ _ fun _ => ⟨he0, he1, ha0, ha1⟩
  · intro hall e a hea
    refine le_antisymm ?_ (thrN_mem α β γ δ η lam κr m e a).1
    have h := thrN_le α β γ δ η lam κr m e a 1 0 hα.le hγ.le hδ.le hη hL.le hκ hm0 hea zero_le_one
      le_rfl le_rfl zero_le_one (fun i => (hea i).2.1) (fun i => (hea i).2.2.1)
    rwa [hall 1 0 zero_le_one le_rfl le_rfl zero_le_one] at h

/-- **No upward jumps.** Near any group of outside words and wholeness, the group threshold
stays below anything above it there. -/
theorem thrN_upper (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ) (s : ℝ)
    (hn : 0 < n) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a)
    (hs : thrN α β γ δ η lam κr m e a < s) :
    ∃ ε > 0, ∀ e' a' : Fin n → ℝ, EA e' a' → (∀ i, |e' i - e i| < ε ∧ |a' i - a i| < ε) →
      thrN α β γ δ η lam κr m e' a' < s := by
  rcases lt_or_ge 1 s with hs1 | hs1
  · exact ⟨1, one_pos, fun e' a' _ _ =>
      lt_of_le_of_lt (thrN_mem α β γ δ η lam κr m e' a').2 hs1⟩
  set θ := thrN α β γ δ η lam κr m e a with hθ
  have hθ0 := (thrN_mem α β γ δ η lam κr m e a).1
  set c := (θ + s) / 2 with hc
  have hh := n_home_above α β γ δ η lam κr m c e a hα.le hγ hδ hη hL.le hκ hm0 hea
    (by linarith) (by linarith)
  obtain ⟨ε, hε, hnb⟩ := n_home_open α β γ δ η lam κr m (fun _ => c) e a hα hγ hδ hη hL hκ hm0
    (n_cube_of c e a (by linarith) (by linarith) hea) hh
  refine ⟨ε, hε, fun e' a' hea' hnear => ?_⟩
  have hh' := hnb (fun _ => c) e' a' (n_cube_of c e' a' (by linarith) (by linarith) hea')
    (fun i => ⟨show |c - c| < ε by simp [hε], (hnear i).1, (hnear i).2⟩)
  have := (n_home_iff α β γ δ η lam κr m c e' a' hn hα hγ hδ hη hL hκ hm0 hea' (by linarith)
    (by linarith)).1 hh'
  linarith

/-! ## The group let-go surface -/

/-- The group let-go surface: the largest common self from which the group lets go (0 if
none does). -/
noncomputable def lgN (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (v : ℝ) (e a : Fin n → ℝ) :
    ℝ :=
  sSup ({c | 0 ≤ c ∧ c ≤ 1 ∧ NLetGo α β γ δ η lam κr m v (fun _ => c) e a} ∪ {0})

theorem lgN_set_bdd (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (v : ℝ) (e a : Fin n → ℝ) :
    BddAbove ({c | 0 ≤ c ∧ c ≤ 1 ∧ NLetGo α β γ δ η lam κr m v (fun _ => c) e a} ∪ {0}) :=
  ⟨1, fun x hx => by
    rcases hx with hx | hx
    · exact hx.2.1
    · rw [mem_singleton_iff.1 hx]; norm_num⟩

/-- The group let-go surface is in [0, 1]. -/
theorem lgN_mem (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (v : ℝ) (e a : Fin n → ℝ) :
    0 ≤ lgN α β γ δ η lam κr m v e a ∧ lgN α β γ δ η lam κr m v e a ≤ 1 := by
  constructor
  · exact le_csSup (lgN_set_bdd α β γ δ η lam κr m v e a) (Or.inr rfl)
  · refine csSup_le ⟨0, Or.inr rfl⟩ (fun x hx => ?_)
    rcases hx with hx | hx
    · exact hx.2.1
    · rw [mem_singleton_iff.1 hx]; norm_num

/-- Below the group let-go surface, the group lets go. -/
theorem n_letgo_of_lt (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (c : ℝ) (e a : Fin n → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1)
    (hvL : δ * v * (1 - v) = β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a)
    (hc0 : 0 ≤ c) (hc : c < lgN α β γ δ η lam κr m v e a) :
    NLetGo α β γ δ η lam κr m v (fun _ => c) e a := by
  obtain ⟨s, hs, hcs⟩ := exists_lt_of_lt_csSup ⟨0, Or.inr rfl⟩ hc
  rcases hs with ⟨hs0, hs1, hls⟩ | hs
  · exact n_letgo_down α β γ δ η lam κr v m (fun _ => c) e a (fun _ => s) e a hα hγ hδ hη hv1 hv2
      hvL hκ hm0 (n_cube_of c e a hc0 (by linarith) hea) (n_cube_of s e a hs0 hs1 hea)
      (fun _ => hcs.le) (fun _ => le_rfl) (fun _ => le_rfl) hls
  · rw [mem_singleton_iff.1 hs] at hcs
    linarith

/-- A group start that lets go is at most the group let-go surface. -/
theorem le_lgN_of_letgo (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (c : ℝ)
    (e a : Fin n → ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hl : NLetGo α β γ δ η lam κr m v (fun _ => c) e a) : c ≤ lgN α β γ δ η lam κr m v e a :=
  le_csSup (lgN_set_bdd α β γ δ η lam κr m v e a) (Or.inl ⟨hc0, hc1, hl⟩)

/-- **The group let-go surface.** A group whose respectives start with the same self c < 1
lets go exactly when c is below the group let-go surface. -/
theorem n_letgo_iff (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (c : ℝ) (e a : Fin n → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1)
    (hvL : δ * v * (1 - v) = β * lam) (hμ : α * (1 - v) < γ * v) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    NLetGo α β γ δ η lam κr m v (fun _ => c) e a ↔ c < lgN α β γ δ η lam κr m v e a := by
  constructor
  · intro hl
    obtain ⟨ε, hε, hnb⟩ := n_letgo_open α β γ δ η lam κr v m (fun _ => c) e a hα hγ hδ hη hv1 hv2
      hvL hμ hκ hm0 (n_cube_of c e a hc0 hc1.le hea) hl
    set c' := c + min ε (1 - c) / 2 with hc'
    have hm0' : 0 < min ε (1 - c) := lt_min hε (by linarith)
    have hm1 : min ε (1 - c) ≤ 1 - c := min_le_right _ _
    have hm2 : min ε (1 - c) ≤ ε := min_le_left _ _
    have hl' := hnb (fun _ => c') e a (n_cube_of c' e a (by linarith) (by linarith) hea)
      (fun i => ⟨show |c' - c| < ε by rw [abs_lt]; constructor <;> linarith,
        show |e i - e i| < ε by simp [hε], show |a i - a i| < ε by simp [hε]⟩)
    have := le_lgN_of_letgo α β γ δ η lam κr v m c' e a (by linarith) (by linarith) hl'
    linarith
  · exact n_letgo_of_lt α β γ δ η lam κr v m c e a hα hγ hδ hη hv1 hv2 hvL hκ hm0 hea hc0

/-- **Let-go surface squeezed from below by one self.** If every respective's outside word is
at least e₀ and its wholeness at most a₀, the group let-go surface is at least one self's at
(e₀, a₀). -/
theorem lg_le_lgN (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ)
    (e₀ a₀ : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v)
    (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hea : EA e a) (he₀0 : 0 ≤ e₀) (he₀ : e₀ ≤ 1) (ha₀ : 0 ≤ a₀) (ha₀1 : a₀ ≤ 1)
    (he : ∀ i, e₀ ≤ e i) (ha : ∀ i, a i ≤ a₀) :
    lg α β γ δ η lam v e₀ a₀ ≤ lgN α β γ δ η lam κr m v e a := by
  refine csSup_le ⟨0, Or.inr rfl⟩ (fun x hx => ?_)
  rcases hx with ⟨h0, h1, hl⟩ | hx
  · have hN := n_letgo_of_single α β γ δ η lam κr v m x e₀ a₀ (fun _ => x) e a hα hγ hδ hη hv1
      hv2 hvL hκ hm0 ⟨h0, h1, he₀0, he₀, ha₀, ha₀1⟩ (n_cube_of x e a h0 h1 hea)
      (fun i => ⟨le_rfl, he i, ha i⟩) hl
    exact le_lgN_of_letgo α β γ δ η lam κr v m x e a h0 h1 hN
  · rw [mem_singleton_iff.1 hx]
    exact (lgN_mem α β γ δ η lam κr m v e a).1

/-- **Let-go surface squeezed from above by one self.** If every respective's outside word is
at most e₁ and its wholeness at least a₁, the group let-go surface is at most one self's at
(e₁, a₁). -/
theorem lgN_le_lg (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ)
    (e₁ a₁ : ℝ) (hn : 0 < n) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η)
    (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a) (he₁0 : 0 ≤ e₁) (he₁ : e₁ ≤ 1) (ha₁ : 0 ≤ a₁)
    (ha₁1 : a₁ ≤ 1) (he : ∀ i, e i ≤ e₁) (ha : ∀ i, a₁ ≤ a i) :
    lgN α β γ δ η lam κr m v e a ≤ lg α β γ δ η lam v e₁ a₁ := by
  refine csSup_le ⟨0, Or.inr rfl⟩ (fun x hx => ?_)
  rcases hx with ⟨h0, h1, hl⟩ | hx
  · have hs := n_letgo_single_of α β γ δ η lam κr v m x e₁ a₁ (fun _ => x) e a hn hα hγ hδ hη hv1
      hv2 hvL hκ hm0 ⟨h0, h1, he₁0, he₁, ha₁, ha₁1⟩ (n_cube_of x e a h0 h1 hea)
      (fun i => ⟨le_rfl, he i, ha i⟩) hl
    exact le_lg_of_letgo α β γ δ η lam v x e₁ a₁ ⟨h0, h1, he₁0, he₁, ha₁, ha₁1⟩ hs
  · rw [mem_singleton_iff.1 hx]
    exact (lg_mem α β γ δ η lam v e₁ a₁).1

/-- **An alike group has one self's let-go surface**, whatever the shares and restoration. -/
theorem lgN_alike (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (e₀ a₀ : ℝ) (hn : 0 < n)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1)
    (hvL : δ * v * (1 - v) = β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (he0 : 0 ≤ e₀)
    (he1 : e₀ ≤ 1) (ha0 : 0 ≤ a₀) (ha1 : a₀ ≤ 1) :
    lgN α β γ δ η lam κr m v (fun _ => e₀) (fun _ => a₀) = lg α β γ δ η lam v e₀ a₀ := by
  have hea : EA (n := n) (fun _ => e₀) (fun _ => a₀) := fun _ => ⟨he0, he1, ha0, ha1⟩
  exact le_antisymm
    (lgN_le_lg α β γ δ η lam κr v m _ _ e₀ a₀ hn hα hγ hδ hη hv1 hv2 hvL hκ hm0 hea he0 he1 ha0
      ha1 (fun _ => le_rfl) (fun _ => le_rfl))
    (lg_le_lgN α β γ δ η lam κr v m _ _ e₀ a₀ hα hγ hδ hη hv1 hv2 hvL hκ hm0 hea he0 he1 ha0 ha1
      (fun _ => le_rfl) (fun _ => le_rfl))

/-- The group let-go surface rises with every outside word and falls with every wholeness. -/
theorem lgN_mono (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (e a e' a' : Fin n → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1)
    (hvL : δ * v * (1 - v) = β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a)
    (hea' : EA e' a') (he : ∀ i, e i ≤ e' i) (ha : ∀ i, a' i ≤ a i) :
    lgN α β γ δ η lam κr m v e a ≤ lgN α β γ δ η lam κr m v e' a' := by
  refine csSup_le_csSup (lgN_set_bdd α β γ δ η lam κr m v e' a') ⟨0, Or.inr rfl⟩ ?_
  intro x hx
  rcases hx with ⟨h0, h1, hl⟩ | hx
  · exact Or.inl ⟨h0, h1, n_letgo_down α β γ δ η lam κr v m (fun _ => x) e' a' (fun _ => x) e a
      hα hγ hδ hη hv1 hv2 hvL hκ hm0 (n_cube_of x e' a' h0 h1 hea') (n_cube_of x e a h0 h1 hea)
      (fun _ => le_rfl) he ha hl⟩
  · exact Or.inr hx

/-- A group cannot both come home and let go. -/
theorem n_not_both (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (c e a : Fin n → ℝ)
    (hn : 0 < n) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hx : NCube c e a)
    (hh : NHome α β γ δ η lam κr m c e a) : ¬ NLetGo α β γ δ η lam κr m v c e a := by
  intro hl
  obtain ⟨C, E, A, hp⟩ := n_path_of α β γ δ η lam κr m hα hγ hδ hη.le hL hκ hm0 c e a hx
  exact not_both v (C ⟨0, hn⟩) (E ⟨0, hn⟩) (A ⟨0, hn⟩) (hh C E A hp _) (hl C E A hp _)

/-- The group let-go surface is on or under the group threshold. -/
theorem lgN_le_thrN (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ)
    (hn : 0 < n) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v)
    (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hea : EA e a) : lgN α β γ δ η lam κr m v e a ≤ thrN α β γ δ η lam κr m e a := by
  have hL : 0 < β * lam := by
    rw [← hvL]
    exact mul_pos (mul_pos hδ (by linarith)) (by linarith)
  by_contra hgt
  push Not at hgt
  have ht0 := (thrN_mem α β γ δ η lam κr m e a).1
  have hl1 := (lgN_mem α β γ δ η lam κr m v e a).2
  set c := (thrN α β γ δ η lam κr m e a + lgN α β γ δ η lam κr m v e a) / 2 with hc
  have hl := n_letgo_of_lt α β γ δ η lam κr v m c e a hα.le hγ hδ hη hv1 hv2 hvL hκ hm0 hea
    (by linarith) (by linarith)
  have hh := n_home_above α β γ δ η lam κr m c e a hα.le hγ hδ.le hη hL.le hκ hm0 hea
    (by linarith) (by linarith)
  exact n_not_both α β γ δ η lam κr v m _ e a hn hα.le hγ hδ.le hη hL.le hκ hm0
    (n_cube_of c e a (by linarith) (by linarith) hea) hh hl

/-- **Three bands for groups.** For a group whose respectives start with the same self c < 1:
it lets go exactly when c < lgN; it comes home exactly when c > thrN; and it does neither
exactly when lgN ≤ c ≤ thrN. -/
theorem three_bandsN (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (c : ℝ) (e a : Fin n → ℝ)
    (hn : 0 < n) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v)
    (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam) (hμ : α * (1 - v) < γ * v) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    (NLetGo α β γ δ η lam κr m v (fun _ => c) e a ↔ c < lgN α β γ δ η lam κr m v e a) ∧
    (NHome α β γ δ η lam κr m (fun _ => c) e a ↔ thrN α β γ δ η lam κr m e a < c) ∧
    (¬ NLetGo α β γ δ η lam κr m v (fun _ => c) e a ∧ ¬ NHome α β γ δ η lam κr m (fun _ => c) e a
      ↔ lgN α β γ δ η lam κr m v e a ≤ c ∧ c ≤ thrN α β γ δ η lam κr m e a) := by
  have hL : 0 < β * lam := by
    rw [← hvL]
    exact mul_pos (mul_pos hδ (by linarith)) (by linarith)
  have h1 := n_letgo_iff α β γ δ η lam κr v m c e a hα.le hγ hδ hη hv1 hv2 hvL hμ hκ hm0 hea hc0
    hc1
  have h2 := n_home_iff α β γ δ η lam κr m c e a hn hα hγ hδ.le hη hL hκ hm0 hea hc0 hc1.le
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, not_lt, not_lt]

/-! ## Groups whose selves differ too -/

/-- A group comes home if its weakest respective is above one self's threshold: every
respective has self at least c₀, outside word at most e₀, wholeness at least a₀, and
c₀ > thr(e₀, a₀). -/
theorem n_home_of_thr (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c e a : Fin n → ℝ)
    (c₀ e₀ a₀ : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam)
    (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hx : NCube c e a) (hs : Cube c₀ e₀ a₀)
    (hle : ∀ i, c₀ ≤ c i ∧ e i ≤ e₀ ∧ a₀ ≤ a i) (hc : thr α β γ δ η lam e₀ a₀ < c₀) :
    NHome α β γ δ η lam κr m c e a :=
  n_home_of_single α β γ δ η lam κr m c₀ e₀ a₀ c e a hα hγ hδ hη hL hκ hm0 hs hx hle
    (home_above α β γ δ η lam c₀ e₀ a₀ hα hγ hδ hη hL hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
      hs.2.2.2.2.2 hc hs.2.1)

/-- A group does not come home if its strongest respective is on or below one self's
threshold: every respective has self at most c₀, outside word at least e₀, wholeness at most
a₀, and c₀ ≤ thr(e₀, a₀). -/
theorem n_not_home_of_thr (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c e a : Fin n → ℝ)
    (c₀ e₀ a₀ : ℝ) (hn : 0 < n) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hx : NCube c e a)
    (hs : Cube c₀ e₀ a₀) (hle : ∀ i, c i ≤ c₀ ∧ e₀ ≤ e i ∧ a i ≤ a₀)
    (hc : c₀ ≤ thr α β γ δ η lam e₀ a₀) : ¬ NHome α β γ δ η lam κr m c e a := by
  intro hh
  have h := n_home_single_of α β γ δ η lam κr m c₀ e₀ a₀ c e a hn hα.le hγ hδ hη hL.le hκ hm0 hs
    hx hle hh
  have := (home_iff α β γ δ η lam c₀ e₀ a₀ hα hγ hδ hη hL hs).1 h
  linarith

/-- A group lets go if its strongest respective is below one self's let-go surface. -/
theorem n_letgo_of_lg (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (c e a : Fin n → ℝ)
    (c₀ e₀ a₀ : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v)
    (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hx : NCube c e a) (hs : Cube c₀ e₀ a₀) (hle : ∀ i, c i ≤ c₀ ∧ e₀ ≤ e i ∧ a i ≤ a₀)
    (hc : c₀ < lg α β γ δ η lam v e₀ a₀) : NLetGo α β γ δ η lam κr m v c e a :=
  n_letgo_of_single α β γ δ η lam κr v m c₀ e₀ a₀ c e a hα hγ hδ hη hv1 hv2 hvL hκ hm0 hs hx hle
    (letgo_of_lt α β γ δ η lam v c₀ e₀ a₀ hα hγ hδ hη hv1 hv2 hvL hs hc)

/-- A group does not let go if its weakest respective is on or above one self's let-go
surface (and below 1). -/
theorem n_not_letgo_of_lg (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (c e a : Fin n → ℝ)
    (c₀ e₀ a₀ : ℝ) (hn : 0 < n) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η)
    (hv1 : 1 / 2 < v) (hv2 : v < 1) (hvL : δ * v * (1 - v) = β * lam)
    (hμ : α * (1 - v) < γ * v) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hx : NCube c e a)
    (hs : Cube c₀ e₀ a₀) (hc1 : c₀ < 1) (hle : ∀ i, c₀ ≤ c i ∧ e i ≤ e₀ ∧ a₀ ≤ a i)
    (hc : lg α β γ δ η lam v e₀ a₀ ≤ c₀) : ¬ NLetGo α β γ δ η lam κr m v c e a := by
  intro hl
  have h := n_letgo_single_of α β γ δ η lam κr v m c₀ e₀ a₀ c e a hn hα hγ hδ hη hv1 hv2 hvL hκ
    hm0 hs hx hle hl
  have := (letgo_iff α β γ δ η lam v c₀ e₀ a₀ hα hγ hδ hη hv1 hv2 hvL hμ hs hc1).1 h
  linarith

end NetCurve
