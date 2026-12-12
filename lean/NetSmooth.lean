import Return
import PathExists
import Threshold
import Curve
import Split
import Confinite
import NetHome
import NetPaths
import NetCurve

/-!
# No jumps in the group threshold or the group let-go surface, however the respectives start

`NetCurve.lean` proved that a group whose respectives start with the same self c comes home
exactly when c is above the group threshold `thrN e a`, and lets go exactly when c is below
the group let-go surface `lgN e a`, and that thrN has no upward jumps. It left open whether
thrN has downward jumps when the respectives' outside words e i and wholeness a i differ.
For one self (`Curve.thr_lower`) the proof used that two ordered paths come strictly apart in
all three numbers. In a group that fails: a respective whose outside word never rises above
its self has `A′ = η (1 − A)`, and its outside word follows A, so on the two paths its
outside word and wholeness are exactly the same for good.

The way round: such a respective is not stuck, it *moves*. Its wholeness rises strictly
(unless it is already whole) and, from some time on, its outside word falls strictly (unless it
is 0) (`safe_A_up`, `safe_A_one`, `safe_E_down`, `E_zero_stays`). So instead of comparing the
two paths at the same moment, compare the lower path at a time T with the upper path a little
later, at y > T (`n_ahead`): every respective that came strictly apart is still apart a moment
later, and every respective that moves on its own is further along at y than at T. Then every
start near enough to the lower one is, at time T, below the upper path at time y, and Kamke's
order does the rest.

For the let-go surface the same respectives are handled by a corner: an outside word below ε₁
next to wholeness above 1 − ε₂ (ε₁ < ε₂, δε₂ < βλ) stays so for good, whatever the self does
(`corner_kept`), and such a respective ends in that corner (`safe_corner`). A group with a
respective stuck in the corner can never let go.

* `n_C_gap`: with strictly more self at the start in every respective, the upper path keeps
  strictly more self for good (restoration only pulls up, toward higher holds).
* `n_strict_after`: a respective whose outside word is ever above its self on the lower path
  comes strictly apart from the upper one in outside word and wholeness, for good.
* `n_split`: so every respective either comes strictly apart, or never has its outside word
  above its self and moves on its own.
* `n_ahead`: the upper path a little later is strictly ahead of the lower one now (up to the
  cube's edges).
* **`thrN_lower`: no downward jumps** in the group threshold. With `NetCurve.thrN_upper`:
  **`thrN_continuous`: the group threshold is continuous** on the whole cube of starts.
* **`lgN_lower`, `lgN_upper`, `lgN_continuous`: the group let-go surface is continuous** on
  the whole cube of starts too.
* `lgN_face`: if some respective starts with no outside word at all, it keeps none, so the
  group never lets go: lgN = 0 there (and, by continuity, close to 0 nearby).

All for any number of respectives, any shares m i j ≥ 0 (one-way too), any κᵣ ≥ 0 and any
force βλ > 0 (for lgN, any force where the let-go rest V = (0, v, 1 − v) traps, as in
`Split.lean`).

In the engine: `dynamics.group_home_threshold` and `dynamics.group_letgo_threshold`.
-/

namespace NetSmooth

open Real Set Filter Topology Threshold Return Curve Split Confinite NetPaths NetCurve

variable {n : ℕ}

/-! ## Small tools -/

/-- Finitely many numbers above 0 have one number above 0 below them all. -/
theorem pos_below_all (f : Fin n → ℝ) (hf : ∀ i, 0 < f i) : ∃ μ > 0, ∀ i, μ ≤ f i := by
  set S := ∑ i, 1 / f i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (one_div_pos.2 (hf i)).le
  refine ⟨1 / (1 + S), by positivity, fun i => ?_⟩
  have h1 : 1 / f i ≤ S := Finset.single_le_sum (f := fun j => 1 / f j)
    (fun j _ => (one_div_pos.2 (hf j)).le) (Finset.mem_univ i)
  rw [div_le_iff₀ (hf i)] at h1
  rw [div_le_iff₀ (by linarith)]
  nlinarith [hf i]

/-- A start comes home when one path from it brings every respective home (one start, one
path). -/
theorem n_home_of_path (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c e a : Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hp : NIsPath α β γ δ η lam κr m c e a C E A) (hx : NCube c e a)
    (hg : ∀ i, GoesHome (C i) (E i) (A i)) : NHome α β γ δ η lam κr m c e a := by
  intro C' E' A' hp' i
  have hu := net_unique α β γ δ η lam κr m C E A C' E' A' hα hγ hδ hη hL hκ hm0 hp.2 hp'.2
    (fun j => ⟨by rw [(hp.1 j).1, (hp'.1 j).1], by rw [(hp.1 j).2.1, (hp'.1 j).2.1],
      by rw [(hp.1 j).2.2, (hp'.1 j).2.2]⟩)
    (fun j => by rw [(hp.1 j).1]; exact (hx j).1) (fun j => by rw [(hp.1 j).1]; exact (hx j).2.1)
    (fun j => by rw [(hp.1 j).2.1]; exact (hx j).2.2.1)
    (fun j => by rw [(hp.1 j).2.1]; exact (hx j).2.2.2.1)
    (fun j => by rw [(hp.1 j).2.2]; exact (hx j).2.2.2.2.1)
    (fun j => by rw [(hp.1 j).2.2]; exact (hx j).2.2.2.2.2)
  have hev : ∀ᶠ t : ℝ in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
  obtain ⟨h1, h2, h3⟩ := hg i
  exact ⟨h1.congr' (hev.mono fun t ht => (hu i t ht).1),
    h2.congr' (hev.mono fun t ht => (hu i t ht).2.1),
    h3.congr' (hev.mono fun t ht => (hu i t ht).2.2)⟩

/-- A start lets go when one path from it takes every respective to the let-go rest. -/
theorem n_letgo_of_path (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (c e a : Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hp : NIsPath α β γ δ η lam κr m c e a C E A) (hx : NCube c e a)
    (hg : ∀ i, GoesV v (C i) (E i) (A i)) : NLetGo α β γ δ η lam κr m v c e a := by
  intro C' E' A' hp' i
  have hu := net_unique α β γ δ η lam κr m C E A C' E' A' hα hγ hδ hη hL hκ hm0 hp.2 hp'.2
    (fun j => ⟨by rw [(hp.1 j).1, (hp'.1 j).1], by rw [(hp.1 j).2.1, (hp'.1 j).2.1],
      by rw [(hp.1 j).2.2, (hp'.1 j).2.2]⟩)
    (fun j => by rw [(hp.1 j).1]; exact (hx j).1) (fun j => by rw [(hp.1 j).1]; exact (hx j).2.1)
    (fun j => by rw [(hp.1 j).2.1]; exact (hx j).2.2.1)
    (fun j => by rw [(hp.1 j).2.1]; exact (hx j).2.2.2.1)
    (fun j => by rw [(hp.1 j).2.2]; exact (hx j).2.2.2.2.1)
    (fun j => by rw [(hp.1 j).2.2]; exact (hx j).2.2.2.2.2)
  have hev : ∀ᶠ t : ℝ in atTop, (0 : ℝ) ≤ t := eventually_ge_atTop 0
  obtain ⟨h1, h2, h3⟩ := hg i
  exact ⟨h1.congr' (hev.mono fun t ht => (hu i t ht).1),
    h2.congr' (hev.mono fun t ht => (hu i t ht).2.1),
    h3.congr' (hev.mono fun t ht => (hu i t ht).2.2)⟩

/-! ## Two ordered group paths: the self gap, and coming strictly apart -/

/-- **The self gap stays open.** Two group paths in the order, the upper one starting with
strictly more self in every respective: it keeps strictly more self in every respective for
good. Restoration can only help, since every other hold on the upper path is higher too. -/
theorem n_C_gap (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (c e a c' e' a' : Fin n → ℝ)
    (C E A C' E' A' : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hp : NIsPath α β γ δ η lam κr m c e a C E A)
    (hp' : NIsPath α β γ δ η lam κr m c' e' a' C' E' A')
    (hx : NCube c e a) (hy : NCube c' e' a')
    (hc : ∀ i, c i < c' i) (he : ∀ i, e' i ≤ e i) (ha : ∀ i, a i ≤ a' i) :
    ∀ i t, 0 ≤ t → C i t < C' i t := by
  have ord := n_order α β γ δ η lam κr m c e a c' e' a' C E A C' E' A' hα hγ hδ hη hL hκ hm0
    hp hp' hx hy (fun i => (hc i).le) he ha
  have hw := n_stays α β γ δ η lam κr m c e a C E A hα hγ hη hL hκ hm0 hp hx
  have hw' := n_stays α β γ δ η lam κr m c' e' a' C' E' A' hα hγ hη hL hκ hm0 hp' hy
  intro i t ht
  have hpos : 0 < C' i t - C i t := by
    refine gw_pos (fun t => C' i t - C i t)
      (fun t => netC α γ κr m (fun j => C' j t) (fun j => E' j t) (fun j => A' j t) i -
        netC α γ κr m (fun j => C j t) (fun j => E j t) (fun j => A j t) i)
      (α + γ + κr * ∑ j, m i j) (fun s hs => (hp'.2 i s hs).1.sub (hp.2 i s hs).1)
      (fun s hs => ?_) 0 t le_rfl ht ?_
    · obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hw i s hs
      obtain ⟨d0, d1, f0, f1, b0, b1⟩ := hw' i s hs
      obtain ⟨o1, o2, o3⟩ := ord s hs i
      have hrg : restore κr m (fun j => C' j s) i - restore κr m (fun j => C j s) i
          = κr * ∑ j, m i j * ((C' j s - C j s) - (C' i s - C i s)) :=
        NetHome.restore_gap κr m (fun j => C j s) (fun j => C' j s) i
      have hsum : -((∑ j, m i j) * (C' i s - C i s)) ≤
          ∑ j, m i j * ((C' j s - C j s) - (C' i s - C i s)) := by
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun j _ => by
          nlinarith [mul_nonneg (hm0 i j) (sub_nonneg.2 (ord s hs j).1)]
      have hR := mul_le_mul_of_nonneg_left hsum hκ
      have hX : -(α + γ) * (C' i s - C i s) ≤
          exoC α γ (C' i s) (E' i s) (A' i s) - exoC α γ (C i s) (E i s) (A i s) := by
        unfold exoC
        have h1 : 0 ≤ (C' i s - C i s) *
            ((1 - A' i s) + A' i s * (1 - C i s) + A' i s * (1 - C' i s)) :=
          mul_nonneg (by linarith) (add_nonneg (add_nonneg (by linarith)
            (mul_nonneg b0 (by linarith))) (mul_nonneg b0 (by linarith)))
        have h2 : 0 ≤ (A' i s - A i s) * (C i s * (1 - C i s)) :=
          mul_nonneg (by linarith) (mul_nonneg c0 (by linarith))
        have h3 : 0 ≤ (E i s - E' i s) * C i s := mul_nonneg (by linarith) c0
        have h4 : 0 ≤ (C' i s - C i s) * (1 - E' i s) := mul_nonneg (by linarith) (by linarith)
        nlinarith [mul_nonneg hα h1, mul_nonneg hα h2, mul_nonneg hγ h3, mul_nonneg hγ h4]
      simp only [netC]
      linarith
    · rw [(hp.1 i).1, (hp'.1 i).1]
      linarith [hc i]
  linarith

/-- **Coming strictly apart.** Two group paths in the order, the upper one with strictly more
self in every respective. If respective i ever has more outside word than self on the lower
path, then from some time on, for good, it has strictly less outside word and strictly more
wholeness on the upper path (as `Curve.strict_after`, respective by respective). -/
theorem n_strict_after (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (c e a c' e' a' : Fin n → ℝ) (C E A C' E' A' : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hp : NIsPath α β γ δ η lam κr m c e a C E A)
    (hp' : NIsPath α β γ δ η lam κr m c' e' a' C' E' A')
    (hx : NCube c e a) (hy : NCube c' e' a')
    (hc : ∀ i, c i < c' i) (he : ∀ i, e' i ≤ e i) (ha : ∀ i, a i ≤ a' i)
    (i : Fin n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (hcross : C i t₀ < E i t₀) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → E' i t < E i t ∧ A i t < A' i t := by
  have ord := n_order α β γ δ η lam κr m c e a c' e' a' C E A C' E' A' hα hγ hδ.le hη hL.le hκ
    hm0 hp hp' hx hy (fun i => (hc i).le) he ha
  have hw := n_stays α β γ δ η lam κr m c e a C E A hα hγ hη hL.le hκ hm0 hp hx
  have hw' := n_stays α β γ δ η lam κr m c' e' a' C' E' A' hα hγ hη hL.le hκ hm0 hp' hy
  have hD := n_C_gap α β γ δ η lam κr m c e a c' e' a' C E A C' E' A' hα hγ hδ.le hη hL.le hκ
    hm0 hp hp' hx hy hc he ha
  -- the wholeness gap opens at t₀ and stays open
  have hFge : ∀ t, 0 ≤ t → -η * (A' i t - A i t) ≤
      exoA η (C' i t) (E' i t) (A' i t) - exoA η (C i t) (E i t) (A i t) := by
    intro t ht
    obtain ⟨o1, o2, o3⟩ := ord t ht i
    unfold exoA
    have hm : max (E' i t - C' i t) 0 ≤ max (E i t - C i t) 0 :=
      max_le_max (by linarith) le_rfl
    nlinarith [mul_le_mul_of_nonneg_left hm hη.le]
  obtain ⟨t₁, ht₁, hF⟩ := gw_strict (fun t => A' i t - A i t)
    (fun t => exoA η (C' i t) (E' i t) (A' i t) - exoA η (C i t) (E i t) (A i t)) η
    (fun t ht => (hp'.2 i t ht).2.2.sub (hp.2 i t ht).2.2) hFge t₀ ht₀ (by
      linarith [(ord t₀ ht₀ i).2.2]) (by
      obtain ⟨o1, o2, o3⟩ := ord t₀ ht₀ i
      have hD0 := hD i t₀ ht₀
      unfold exoA
      have hm : max (E' i t₀ - C' i t₀) 0 < max (E i t₀ - C i t₀) 0 := by
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ E i t₀ - C i t₀)]
        exact max_lt (by linarith) (by linarith)
      nlinarith [mul_lt_mul_of_pos_left hm hη])
  -- the outside word of the lower path stays above 0 after t₀
  have hEpos : ∀ t, t₀ ≤ t → 0 < E i t := by
    intro t ht
    refine gw_pos (E i) (fun t => exoE β δ lam (E i t) (A i t)) (β * lam)
      (fun s hs => (hp.2 i s hs).2.1) (fun s hs => ?_) t₀ t ht₀ ht
      (by linarith [(hw i t₀ ht₀).1])
    obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hw i s hs
    change -(β * lam) * E i s ≤ -β * lam * E i s + δ * (1 - A i s) * (1 - E i s) * E i s
    have := mul_nonneg (mul_nonneg (mul_nonneg hδ.le (by linarith : 0 ≤ 1 - A i s))
      (by linarith : 0 ≤ 1 - E i s)) e0
    nlinarith
  -- and is below 1 at some time after t₁
  have hEone : ∃ t₂, t₁ ≤ t₂ ∧ E i t₂ < 1 := by
    by_contra hno
    push Not at hno
    set τ := t₁ + 1 with hτ
    have hτ0 : 0 ≤ τ := by linarith
    have heq : E i =ᶠ[𝓝 τ] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (show t₁ < τ by linarith)] with x hx
      exact le_antisymm (hw i x (by simp only [mem_Ioi] at hx; linarith)).2.2.2.1
        (hno x (le_of_lt hx))
    have hd := ((hasDerivAt_const τ (1 : ℝ)).congr_of_eventuallyEq heq).unique
      (hp.2 i τ hτ0).2.1
    have hE1 : E i τ = 1 := heq.eq_of_nhds
    unfold exoE at hd
    rw [hE1] at hd
    nlinarith
  obtain ⟨t₂, ht₂, hE₂⟩ := hEone
  -- the outside word gap opens at t₂ and stays open
  have hHge : ∀ t, 0 ≤ t → -(β * lam + δ) * (E i t - E' i t) ≤
      exoE β δ lam (E i t) (A i t) - exoE β δ lam (E' i t) (A' i t) := by
    intro t ht
    obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hw i t ht
    obtain ⟨d0, d1, f0, f1, b0, b1⟩ := hw' i t ht
    obtain ⟨o1, o2, o3⟩ := ord t ht i
    unfold exoE
    have h1 : 0 ≤ (E i t - E' i t) * ((1 - A' i t) * (2 - E i t - E' i t) + A' i t) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith)) b0)
    have h2 : 0 ≤ (A' i t - A i t) * (E i t * (1 - E i t)) :=
      mul_nonneg (by linarith) (mul_nonneg e0 (by linarith))
    nlinarith [mul_nonneg hδ.le h1, mul_nonneg hδ.le h2]
  obtain ⟨t₃, ht₃, hH⟩ := gw_strict (fun t => E i t - E' i t)
    (fun t => exoE β δ lam (E i t) (A i t) - exoE β δ lam (E' i t) (A' i t)) (β * lam + δ)
    (fun t ht => (hp.2 i t ht).2.1.sub (hp'.2 i t ht).2.1) hHge t₂ (by linarith) (by
      linarith [(ord t₂ (by linarith) i).2.1]) (by
      have ht₂0 : 0 ≤ t₂ := by linarith
      change -(β * lam + δ) * (E i t₂ - E' i t₂) <
        exoE β δ lam (E i t₂) (A i t₂) - exoE β δ lam (E' i t₂) (A' i t₂)
      obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hw i t₂ ht₂0
      obtain ⟨d0, d1, f0, f1, b0, b1⟩ := hw' i t₂ ht₂0
      obtain ⟨o1, o2, o3⟩ := ord t₂ ht₂0 i
      unfold exoE
      have h1 : 0 ≤ (E i t₂ - E' i t₂) * ((1 - A' i t₂) * (2 - E i t₂ - E' i t₂) + A' i t₂) :=
        mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith)) b0)
      have h2 : 0 < (A' i t₂ - A i t₂) * (E i t₂ * (1 - E i t₂)) :=
        mul_pos (hF t₂ ht₂) (mul_pos (hEpos t₂ (by linarith)) (by linarith))
      nlinarith [mul_nonneg hδ.le h1, mul_pos hδ h2])
  refine ⟨t₃, by linarith, fun t ht => ⟨?_, ?_⟩⟩
  · linarith [hH t ht]
  · linarith [hF t (by linarith)]

/-! ## A respective that never has more outside word than self moves on its own -/

/-- With its outside word never above its self, wholeness that starts below 1 rises strictly
for good (it returns at exactly rate η). -/
theorem safe_A_up (η : ℝ) (C E A : ℝ → ℝ) (hη : 0 < η)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hsafe : ∀ t, 0 ≤ t → E t ≤ C t) (ha : A 0 < 1) : StrictMonoOn A (Ici 0) := by
  have hpos : ∀ t, 0 ≤ t → 0 < 1 - A t := by
    intro t ht
    refine gw_pos (fun t => 1 - A t) (fun t => -exoA η (C t) (E t) (A t)) η
      (fun s hs => (hA s hs).const_sub 1) (fun s hs => ?_) 0 t le_rfl ht
      (by linarith)
    rw [settle_A_rate η (C s) (E s) (A s) (hsafe s hs)]
    linarith
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · intro x hx
    exact (hA x (mem_Ici.1 hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [(hA x hx0).deriv, settle_A_rate η (C x) (E x) (A x) (hsafe x hx0)]
    exact mul_pos hη (hpos x hx0)

/-- With its outside word never above its self, wholeness that starts whole stays whole. -/
theorem safe_A_one (η : ℝ) (C E A : ℝ → ℝ)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hsafe : ∀ t, 0 ≤ t → E t ≤ C t) (hA1 : ∀ t, 0 ≤ t → A t ≤ 1) (ha : A 0 = 1) :
    ∀ t, 0 ≤ t → A t = 1 := by
  intro t ht
  have h := Return.decay (fun t => 1 - A t) (fun t => -exoA η (C t) (E t) (A t)) η
    (fun s hs => (hA s hs).const_sub 1) (fun s hs => by
      rw [settle_A_rate η (C s) (E s) (A s) (hsafe s hs)]
      linarith) t ht
  have h' : 1 - A t ≤ (1 - A 0) * exp (-η * t) := h
  rw [ha, sub_self, zero_mul] at h'
  exact le_antisymm (hA1 t ht) (by linarith)

/-- An outside word that starts at 0 stays at 0. -/
theorem E_zero_stays (β δ lam : ℝ) (E A : ℝ → ℝ) (hδ : 0 ≤ δ) (hL : 0 ≤ β * lam)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1) (he : E 0 = 0) :
    ∀ t, 0 ≤ t → E t = 0 := by
  intro t ht
  have h := Return.decay E (fun t => exoE β δ lam (E t) (A t)) (-δ) hE (fun s hs => by
      obtain ⟨e0, e1, a0, a1⟩ := hw s hs
      unfold exoE
      have h1 : (1 - A s) * (1 - E s) ≤ 1 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hδ e0)
      nlinarith [mul_nonneg hL e0]) t ht
  rw [he, zero_mul] at h
  exact le_antisymm h (hw t ht).1

/-- An outside word that starts above 0 stays above 0. -/
theorem E_pos_stays (β δ lam : ℝ) (E A : ℝ → ℝ) (hδ : 0 ≤ δ)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1) (he : 0 < E 0) :
    ∀ t, 0 ≤ t → 0 < E t := by
  intro t ht
  refine gw_pos E (fun t => exoE β δ lam (E t) (A t)) (β * lam) hE (fun s hs => ?_) 0 t le_rfl
    ht he
  obtain ⟨e0, e1, a0, a1⟩ := hw s hs
  change -(β * lam) * E s ≤ -β * lam * E s + δ * (1 - A s) * (1 - E s) * E s
  have := mul_nonneg (mul_nonneg (mul_nonneg hδ (by linarith : 0 ≤ 1 - A s))
    (by linarith : 0 ≤ 1 - E s)) e0
  nlinarith

/-- With its outside word never above its self, an outside word above 0 falls strictly from
some time on: wholeness returns, and then the force wins. -/
theorem safe_E_down (β δ lam η : ℝ) (C E A : ℝ → ℝ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hsafe : ∀ t, 0 ≤ t → E t ≤ C t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1) (he : 0 < E 0) :
    ∃ τ, 0 ≤ τ ∧ StrictAntiOn E (Ici τ) := by
  have hEp := E_pos_stays β δ lam E A hδ hE hw he
  have hW := Return.decay (fun t => 1 - A t) (fun t => -exoA η (C t) (E t) (A t)) η
    (fun t ht => (hA t ht).const_sub 1) (fun t ht => by
      rw [settle_A_rate η (C t) (E t) (A t) (hsafe t ht)]
      linarith)
  set u := β * lam / (2 * (δ + 1)) with hu
  have hu0 : 0 < u := div_pos hL (by linarith)
  have hδu : δ * u < β * lam := by
    rw [hu, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨T₁, hT₁0, hT₁⟩ := Return.eventually_below (1 - A 0) η u
    (by linarith [(hw 0 le_rfl).2.2.2]) hη hu0
  refine ⟨T₁, hT₁0, ?_⟩
  apply strictAntiOn_of_deriv_neg (convex_Ici T₁)
  · intro x hx
    exact (hE x (hT₁0.trans (mem_Ici.1 hx))).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := hT₁0.trans (le_of_lt hx)
    rw [(hE x hx0).deriv]
    obtain ⟨e0, e1, a0, a1⟩ := hw x hx0
    have hW' : 1 - A x ≤ (1 - A 0) * exp (-η * x) := hW x hx0
    have h1 : 1 - A x < u := lt_of_le_of_lt hW' (hT₁ x (le_of_lt hx))
    have hEx := hEp x hx0
    have h2 : (1 - A x) * (1 - E x) ≤ u := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hδ
    have h4 := mul_le_mul_of_nonneg_right h3 hEx.le
    have h5 := mul_lt_mul_of_pos_right hδu hEx
    unfold exoE
    nlinarith

/-! ## The corner: a small outside word next to near-whole wholeness stays small -/

/-- **The corner keeps an outside word small.** Whatever a respective's self does (only
C ≥ 0 is used): once its outside word is below ε₁ and its wholeness above 1 − ε₂, with
ε₁ < ε₂ and δ ε₂ < βλ, both stay so for good. On the corner's E-edge the force wins
(E′ ≤ E (δ ε₂ − βλ) < 0); on its A-edge wholeness returns faster than the outside word can
wound it (A′ ≥ η (ε₂ − ε₁) > 0). -/
theorem corner_kept (β δ lam η ε₁ ε₂ : ℝ) (C E A : ℝ → ℝ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ A t ≤ 1)
    (h12 : ε₁ < ε₂) (h2 : δ * ε₂ < β * lam) (hE0 : E 0 < ε₁) (hA0 : 1 - ε₂ < A 0) :
    ∀ t, 0 ≤ t → E t < ε₁ ∧ 1 - ε₂ < A t := by
  have hε₁ : 0 < ε₁ := lt_of_le_of_lt (hw 0 le_rfl).2.1 hE0
  have hstep : ∀ τ, 0 ≤ τ → (∀ s, 0 ≤ s → s ≤ τ →
      0 ≤ ε₁ - E s ∧ 0 ≤ A s - (1 - ε₂) ∧ (0 : ℝ) ≤ 1) →
      0 < ε₁ - E τ ∧ 0 < A τ - (1 - ε₂) ∧ (0 : ℝ) < 1 := by
    intro τ hτ hall
    have hbox : ∀ s, 0 ≤ s → s ≤ τ → E s ≤ ε₁ ∧ 1 - ε₂ ≤ A s := fun s hs hsτ => by
      obtain ⟨h1, h2, -⟩ := hall s hs hsτ
      exact ⟨by linarith, by linarith⟩
    -- the outside word does not rise on [0, τ]
    have hanti : AntitoneOn E (Icc 0 τ) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => exoE β δ lam (E x) (A x))
        (convex_Icc 0 τ)
      · exact fun x hx => (hE x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hE x hx.1.le).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        obtain ⟨b1, b2⟩ := hbox x hx.1.le hx.2.le
        obtain ⟨c0, e0, e1, a1⟩ := hw x hx.1.le
        unfold exoE
        have h3 : (1 - A x) * (1 - E x) ≤ ε₂ := by nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hδ e0)
        nlinarith [mul_nonneg e0 (sub_nonneg.2 h2.le)]
    -- wholeness climbs back toward 1 − ε₁ on [0, τ]
    have hmono : MonotoneOn (fun x => (A x - (1 - ε₁)) * exp (η * x)) (Icc 0 τ) := by
      have hd : ∀ x, 0 ≤ x → HasDerivAt (fun x => (A x - (1 - ε₁)) * exp (η * x))
          (exoA η (C x) (E x) (A x) * exp (η * x) + (A x - (1 - ε₁)) * (exp (η * x) * η)) x := by
        intro x hx
        have h1 : HasDerivAt (fun x => η * x) η x := by
          simpa using (hasDerivAt_id x).const_mul η
        exact ((hA x hx).sub_const (1 - ε₁)).mul h1.exp
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x =>
        exoA η (C x) (E x) (A x) * exp (η * x) + (A x - (1 - ε₁)) * (exp (η * x) * η))
        (convex_Icc 0 τ)
      · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hd x hx.1.le).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        obtain ⟨b1, b2⟩ := hbox x hx.1.le hx.2.le
        obtain ⟨c0, e0, e1, a1⟩ := hw x hx.1.le
        have hm : max (E x - C x) 0 ≤ ε₁ := max_le (by linarith) hε₁.le
        have hex : η * (1 - ε₁ - A x) ≤ exoA η (C x) (E x) (A x) := by
          unfold exoA
          nlinarith [mul_le_mul_of_nonneg_left hm hη.le]
        have hpe := exp_pos (η * x)
        change 0 ≤ exoA η (C x) (E x) (A x) * exp (η * x) + (A x - (1 - ε₁)) * (exp (η * x) * η)
        nlinarith [mul_nonneg (sub_nonneg.2 hex) hpe.le]
    have hEτ : E τ ≤ E 0 := hanti ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
    have hh : (A 0 - (1 - ε₁)) * exp (η * 0) ≤ (A τ - (1 - ε₁)) * exp (η * τ) :=
      hmono ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
    rw [mul_zero, exp_zero, mul_one] at hh
    refine ⟨by linarith, ?_, one_pos⟩
    by_contra hA'
    push Not at hA'
    have hexp : 1 ≤ exp (η * τ) := Real.one_le_exp (mul_nonneg hη.le hτ)
    have := mul_le_mul_of_nonpos_left hexp (by linarith : A τ - (1 - ε₁) ≤ 0)
    linarith
  intro t ht
  have key := first_exit3 (fun t => ε₁ - E t) (fun t => A t - (1 - ε₂)) (fun _ => (1 : ℝ))
    (fun x hx => (continuousAt_const.sub (hE x (mem_Ici.1 hx)).continuousAt).continuousWithinAt)
    (fun x hx => ((hA x (mem_Ici.1 hx)).continuousAt.sub continuousAt_const).continuousWithinAt)
    continuousOn_const (by linarith) (by linarith)
    one_pos hstep t ht
  have k1 : 0 < ε₁ - E t := key.1
  have k2 : 0 < A t - (1 - ε₂) := key.2.1
  exact ⟨by linarith, by linarith⟩

/-- With its outside word never above its self, a respective ends in the corner: for any
ε > 0 there is a time when its outside word is below ε and its wholeness above 1 − ε. -/
theorem safe_corner (β δ lam η : ℝ) (C E A : ℝ → ℝ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA η (C t) (E t) (A t)) t)
    (hsafe : ∀ t, 0 ≤ t → E t ≤ C t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ T, 0 ≤ T ∧ E T < ε ∧ 1 - ε < A T := by
  have hW := Return.decay (fun t => 1 - A t) (fun t => -exoA η (C t) (E t) (A t)) η
    (fun t ht => (hA t ht).const_sub 1) (fun t ht => by
      rw [settle_A_rate η (C t) (E t) (A t) (hsafe t ht)]
      linarith)
  set u := β * lam / (2 * (δ + 1)) with hu
  have hu0 : 0 < u := div_pos hL (by linarith)
  have hδu : δ * u < β * lam := by
    rw [hu, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  have hA0 : 0 ≤ 1 - A 0 := by linarith [(hw 0 le_rfl).2.2.2]
  obtain ⟨T₁, hT₁0, hT₁⟩ := Return.eventually_below (1 - A 0) η (min u ε) hA0 hη
    (lt_min hu0 hε)
  -- from T₁ on, the outside word shrinks at rate r = βλ − δu
  set r := β * lam - δ * u with hr
  have hr0 : 0 < r := by linarith
  have hD := Return.decay (fun t => E (t + T₁))
    (fun t => exoE β δ lam (E (t + T₁)) (A (t + T₁))) r
    (Return.shift_deriv E (fun t => exoE β δ lam (E t) (A t)) T₁ hT₁0 hE) (fun t ht => by
      have htT : 0 ≤ t + T₁ := by linarith
      obtain ⟨e0, e1, a0, a1⟩ := hw (t + T₁) htT
      have hW' : 1 - A (t + T₁) ≤ (1 - A 0) * exp (-η * (t + T₁)) := hW (t + T₁) htT
      have h1 : 1 - A (t + T₁) < u :=
        lt_of_le_of_lt hW' ((hT₁ (t + T₁) (by linarith)).trans_le (min_le_left _ _))
      change exoE β δ lam (E (t + T₁)) (A (t + T₁)) ≤ -r * E (t + T₁)
      unfold exoE
      have h2 : (1 - A (t + T₁)) * (1 - E (t + T₁)) ≤ u := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hδ e0)
      rw [hr]
      nlinarith)
  obtain ⟨T₂, hT₂0, hT₂⟩ := Return.eventually_below 1 r ε zero_le_one hr0 hε
  refine ⟨T₂ + T₁, by linarith, ?_, ?_⟩
  · have h' : E (T₂ + T₁) ≤ E (0 + T₁) * exp (-r * T₂) := hD T₂ hT₂0
    have hE1 : E (0 + T₁) ≤ 1 := (hw (0 + T₁) (by linarith)).2.1
    have h2 := hT₂ T₂ le_rfl
    have hpos := exp_pos (-r * T₂)
    nlinarith [mul_nonneg (sub_nonneg.2 hE1) hpos.le]
  · have hW' : 1 - A (T₂ + T₁) ≤ (1 - A 0) * exp (-η * (T₂ + T₁)) := hW _ (by linarith)
    have := (hT₁ (T₂ + T₁) (by linarith)).trans_le (min_le_right _ _)
    linarith

/-! ## Every respective either comes strictly apart or moves on its own -/

/-- **The split.** Two group paths in the order, the upper one with strictly more self in
every respective. Each respective i has a time τ from which either its outside word and
wholeness are strictly apart on the two paths for good, or (it never has more outside word
than self on the lower path and) on the lower path its outside word falls strictly or is 0
for good, and its wholeness rises strictly or is 1 for good. -/
theorem n_split (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (c e a c' e' a' : Fin n → ℝ) (C E A C' E' A' : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hp : NIsPath α β γ δ η lam κr m c e a C E A)
    (hp' : NIsPath α β γ δ η lam κr m c' e' a' C' E' A')
    (hx : NCube c e a) (hy : NCube c' e' a')
    (hc : ∀ i, c i < c' i) (he : ∀ i, e' i ≤ e i) (ha : ∀ i, a i ≤ a' i) (i : Fin n) :
    ∃ τ, 0 ≤ τ ∧ ((∀ t, τ ≤ t → E' i t < E i t ∧ A i t < A' i t) ∨
      ((∀ t, 0 ≤ t → E i t ≤ C i t) ∧ ∀ s t, τ ≤ s → s < t →
        (E i t < E i s ∨ (E i t = 0 ∧ e i = 0)) ∧ (A i s < A i t ∨ (A i t = 1 ∧ a i = 1)))) := by
  by_cases hcross : ∃ t₀, 0 ≤ t₀ ∧ C i t₀ < E i t₀
  · obtain ⟨t₀, ht₀, hct⟩ := hcross
    obtain ⟨T, hT, hTg⟩ := n_strict_after α β γ δ η lam κr m c e a c' e' a' C E A C' E' A' hα
      hγ hδ hη hL hκ hm0 hp hp' hx hy hc he ha i t₀ ht₀ hct
    exact ⟨T, hT, Or.inl hTg⟩
  · push Not at hcross
    have hw := n_stays α β γ δ η lam κr m c e a C E A hα hγ hη hL.le hκ hm0 hp hx
    have hwi : ∀ t, 0 ≤ t → 0 ≤ E i t ∧ E i t ≤ 1 ∧ 0 ≤ A i t ∧ A i t ≤ 1 := fun t ht =>
      ⟨(hw i t ht).2.2.1, (hw i t ht).2.2.2.1, (hw i t ht).2.2.2.2.1, (hw i t ht).2.2.2.2.2⟩
    have hEd : ∀ t, 0 ≤ t → HasDerivAt (E i) (exoE β δ lam (E i t) (A i t)) t :=
      fun t ht => (hp.2 i t ht).2.1
    have hAd : ∀ t, 0 ≤ t → HasDerivAt (A i) (exoA η (C i t) (E i t) (A i t)) t :=
      fun t ht => (hp.2 i t ht).2.2
    have hEpart : ∃ τ, 0 ≤ τ ∧ ∀ s t, τ ≤ s → s < t →
        (E i t < E i s ∨ (E i t = 0 ∧ e i = 0)) := by
      rcases (hx i).2.2.1.lt_or_eq with he0 | he0
      · obtain ⟨τ, hτ, hanti⟩ := safe_E_down β δ lam η (C i) (E i) (A i) hδ.le hη hL hEd hAd
          hcross hwi (by rw [(hp.1 i).2.1]; exact he0)
        exact ⟨τ, hτ, fun s t hs hst =>
          Or.inl (hanti (mem_Ici.2 hs) (mem_Ici.2 (hs.trans hst.le)) hst)⟩
      · have hz := E_zero_stays β δ lam (E i) (A i) hδ.le hL.le hEd hwi
          (by rw [(hp.1 i).2.1]; exact he0.symm)
        exact ⟨0, le_rfl, fun s t hs hst => Or.inr ⟨hz t (by linarith), he0.symm⟩⟩
    obtain ⟨τ, hτ, hEp⟩ := hEpart
    refine ⟨τ, hτ, Or.inr ⟨hcross, fun s t hs hst => ⟨hEp s t hs hst, ?_⟩⟩⟩
    rcases (hx i).2.2.2.2.2.lt_or_eq with ha1 | ha1
    · exact Or.inl (safe_A_up η (C i) (E i) (A i) hη hAd hcross
        (by rw [(hp.1 i).2.2]; exact ha1) (mem_Ici.2 (by linarith))
        (mem_Ici.2 (by linarith)) hst)
    · exact Or.inr ⟨safe_A_one η (C i) (E i) (A i) hAd hcross (fun t ht => (hwi t ht).2.2.2)
        (by rw [(hp.1 i).2.2]; exact ha1) t (by linarith), ha1⟩

/-! ## Ahead and behind -/

/-- **A little later, the upper path is strictly ahead.** Two group paths in the order, the
upper one with strictly more self in every respective: there are times T ≤ y and a margin
μ > 0 such that the upper path at y beats the lower path at T by μ in every number of every
respective, except an outside word already at 0 or a wholeness already at 1. -/
theorem n_ahead (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ)
    (c e a c' e' a' : Fin n → ℝ) (C E A C' E' A' : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hp : NIsPath α β γ δ η lam κr m c e a C E A)
    (hp' : NIsPath α β γ δ η lam κr m c' e' a' C' E' A')
    (hx : NCube c e a) (hy : NCube c' e' a')
    (hc : ∀ i, c i < c' i) (he : ∀ i, e' i ≤ e i) (ha : ∀ i, a i ≤ a' i) :
    ∃ T y μ, 0 ≤ T ∧ T ≤ y ∧ 0 < μ ∧ ∀ i, C i T + μ ≤ C' i y ∧
      (E' i y + μ ≤ E i T ∨ E' i y = 0) ∧ (A i T + μ ≤ A' i y ∨ A' i y = 1) := by
  have ord := n_order α β γ δ η lam κr m c e a c' e' a' C E A C' E' A' hα hγ hδ.le hη hL.le hκ
    hm0 hp hp' hx hy (fun i => (hc i).le) he ha
  have hw' := n_stays α β γ δ η lam κr m c' e' a' C' E' A' hα hγ hη hL.le hκ hm0 hp' hy
  have hD := n_C_gap α β γ δ η lam κr m c e a c' e' a' C E A C' E' A' hα hγ hδ.le hη hL.le hκ
    hm0 hp hp' hx hy hc he ha
  have hsp := fun i => n_split α β γ δ η lam κr m c e a c' e' a' C E A C' E' A' hα hγ hδ hη hL
    hκ hm0 hp hp' hx hy hc he ha i
  choose τ hτ0 hτ using hsp
  set T := ∑ i, τ i with hTdef
  have hτT : ∀ i, τ i ≤ T := fun i =>
    Finset.single_le_sum (f := τ) (fun j _ => hτ0 j) (Finset.mem_univ i)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => hτ0 j
  -- near T, the upper path keeps every strict gap it has at T
  have hev : ∀ᶠ y in 𝓝 T, ∀ i, C i T < C' i y ∧ (E' i T < E i T → E' i y < E i T) ∧
      (A i T < A' i T → A i T < A' i y) := by
    refine eventually_all.2 fun i => ?_
    have hcC := (hp'.2 i T hT0).1.continuousAt
    have hcE := (hp'.2 i T hT0).2.1.continuousAt
    have hcA := (hp'.2 i T hT0).2.2.continuousAt
    refine (hcC.tendsto.eventually (lt_mem_nhds (hD i T hT0))).and
      (Filter.Eventually.and ?_ ?_)
    · by_cases h : E' i T < E i T
      · exact (hcE.tendsto.eventually (gt_mem_nhds h)).mono fun y hy _ => hy
      · exact Eventually.of_forall fun y h' => absurd h' h
    · by_cases h : A i T < A' i T
      · exact (hcA.tendsto.eventually (lt_mem_nhds h)).mono fun y hy _ => hy
      · exact Eventually.of_forall fun y h' => absurd h' h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set y := T + r / 2 with hydef
  have hyT : T < y := by linarith
  have hgood := hball (show dist y T < r by
    rw [Real.dist_eq, show y - T = r / 2 by rw [hydef]; ring, abs_of_pos (by linarith)]
    linarith)
  have hE : ∀ i, E' i y < E i T ∨ E' i y = 0 := by
    intro i
    rcases hτ i with hgap | ⟨-, hmove⟩
    · exact Or.inl ((hgood i).2.1 (hgap T (hτT i)).1)
    · have ho := (ord y (by linarith) i).2.1
      rcases (hmove T y (hτT i) hyT).1 with h | ⟨h0, -⟩
      · exact Or.inl (lt_of_le_of_lt ho h)
      · exact Or.inr (le_antisymm (by linarith) (hw' i y (by linarith)).2.2.1)
  have hA : ∀ i, A i T < A' i y ∨ A' i y = 1 := by
    intro i
    rcases hτ i with hgap | ⟨-, hmove⟩
    · exact Or.inl ((hgood i).2.2 (hgap T (hτT i)).2)
    · have ho := (ord y (by linarith) i).2.2
      rcases (hmove T y (hτT i) hyT).2 with h | ⟨h1, -⟩
      · exact Or.inl (lt_of_lt_of_le h ho)
      · exact Or.inr (le_antisymm (hw' i y (by linarith)).2.2.2.2.2 (by linarith))
  have hf : ∀ i, 0 < min (C' i y - C i T) (min (if E' i y < E i T then E i T - E' i y else 1)
      (if A i T < A' i y then A' i y - A i T else 1)) := by
    intro i
    refine lt_min (by linarith [(hgood i).1]) (lt_min ?_ ?_)
    · split_ifs with h
      · linarith
      · exact one_pos
    · split_ifs with h
      · linarith
      · exact one_pos
  obtain ⟨μ, hμ, hμf⟩ := pos_below_all _ hf
  refine ⟨T, y, μ, hT0, hyT.le, hμ, fun i => ⟨?_, ?_, ?_⟩⟩
  · have h : μ ≤ min (C' i y - C i T) (min (if E' i y < E i T then E i T - E' i y else 1)
        (if A i T < A' i y then A' i y - A i T else 1)) := hμf i
    linarith [min_le_left (C' i y - C i T) (min (if E' i y < E i T then E i T - E' i y else 1)
        (if A i T < A' i y then A' i y - A i T else 1))]
  · rcases hE i with h | h
    · have h' : μ ≤ min (C' i y - C i T) (min (if E' i y < E i T then E i T - E' i y else 1)
          (if A i T < A' i y then A' i y - A i T else 1)) := hμf i
      have h2 := h'.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [ite_eq_left h] at h2
      exact Or.inl (by linarith)
    · exact Or.inr h
  · rcases hA i with h | h
    · have h' : μ ≤ min (C' i y - C i T) (min (if E' i y < E i T then E i T - E' i y else 1)
          (if A i T < A' i y then A' i y - A i T else 1)) := hμf i
      have h3 := h'.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [ite_eq_left h] at h3
      exact Or.inl (by linarith)
    · exact Or.inr h

/-! ## The group threshold has no jumps -/

/-- **No downward jumps.** Near any outside words and wholeness of a group, the group
threshold stays above anything below it there: for any shares (one-way too), any κᵣ ≥ 0, any
force, and respectives that start with any outside words and wholeness in [0, 1]. -/
theorem thrN_lower (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ) (s : ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a) (hs : s < thrN α β γ δ η lam κr m e a) :
    ∃ ε > 0, ∀ e' a' : Fin n → ℝ, EA e' a' → (∀ i, |e' i - e i| < ε ∧ |a' i - a i| < ε) →
      s < thrN α β γ δ η lam κr m e' a' := by
  rcases lt_or_ge s 0 with hs0 | hs0
  · exact ⟨1, one_pos, fun e' a' _ _ =>
      lt_of_lt_of_le hs0 (thrN_mem α β γ δ η lam κr m e' a').1⟩
  set θ := thrN α β γ δ η lam κr m e a with hθ
  have hθ1 := (thrN_mem α β γ δ η lam κr m e a).2
  set c := s + (θ - s) / 3 with hcdef
  set c' := s + 2 * (θ - s) / 3 with hc'def
  have hx := n_cube_of c e a (by linarith) (by linarith) hea
  have hy := n_cube_of c' e a (by linarith) (by linarith) hea
  obtain ⟨C, E, A, hp⟩ := n_path_of α β γ δ η lam κr m hα.le hγ hδ.le hη.le hL.le hκ hm0 _ e a hx
  obtain ⟨C', E', A', hp'⟩ := n_path_of α β γ δ η lam κr m hα.le hγ hδ.le hη.le hL.le hκ hm0 _ e
    a hy
  have hnot := n_not_home_below α β γ δ η lam κr m c' e a (by linarith) (by linarith)
  obtain ⟨T, y, μ, hT, hTy, hμ, hgap⟩ := n_ahead α β γ δ η lam κr m (fun _ => c) e a
    (fun _ => c') e a C E A C' E' A' hα.le hγ hδ hη hL hκ hm0 hp hp' hx hy
    (fun _ => show c < c' by linarith) (fun _ => le_rfl) (fun _ => le_rfl)
  have hy0 : 0 ≤ y := hT.trans hTy
  have hw' := n_stays α β γ δ η lam κr m _ e a C' E' A' hα.le hγ hη hL.le hκ hm0 hp' hy
  refine ⟨μ * exp (-(netK α β γ δ η lam κr m * T)), by positivity,
    fun e' a' hea' hnear => ?_⟩
  by_contra hle
  push Not at hle
  have hz := n_cube_of c e' a' (by linarith) (by linarith) hea'
  have hh := n_home_above α β γ δ η lam κr m c e' a' hα.le hγ hδ.le hη hL.le hκ hm0 hea'
    (by linarith) (by linarith)
  obtain ⟨Q₁, Q₂, Q₃, hq⟩ := n_path_of α β γ δ η lam κr m hα.le hγ hδ.le hη.le hL.le hκ hm0 _
    e' a' hz
  have hwq := n_stays α β γ δ η lam κr m _ e' a' Q₁ Q₂ Q₃ hα.le hγ hη hL.le hκ hm0 hq hz
  have hcl := n_close_at α β γ δ η lam κr m (fun _ => c) e a (fun _ => c) e' a' C E A Q₁ Q₂ Q₃
    hα.le hγ hδ.le hη hL.le hκ hm0 hp hq hx hz T μ hT hμ
    (fun i => ⟨by simp only [sub_self, abs_zero]; positivity, (hnear i).1, (hnear i).2⟩)
  -- the group from the near start, at time T, comes home
  have hQT : NHome α β γ δ η lam κr m (fun i => Q₁ i T) (fun i => Q₂ i T) (fun i => Q₃ i T) :=
    n_home_of_path α β γ δ η lam κr m _ _ _ (fun i t => Q₁ i (t + T)) (fun i t => Q₂ i (t + T))
      (fun i t => Q₃ i (t + T)) hα.le hγ hδ.le hη hL.le hκ hm0
      (n_shift α β γ δ η lam κr m _ e' a' Q₁ Q₂ Q₃ hq T hT) (fun i => hwq i T hT)
      (fun i => (goesHome_shift_iff (Q₁ i) (Q₂ i) (Q₃ i) T).2 (hh Q₁ Q₂ Q₃ hq i))
  -- and the upper path at time y is above it, so it comes home too
  have hPy : NHome α β γ δ η lam κr m (fun i => C' i y) (fun i => E' i y) (fun i => A' i y) := by
    refine n_home_up α β γ δ η lam κr m _ _ _ _ _ _ hα.le hγ hδ.le hη hL.le hκ hm0
      (fun i => hwq i T hT) (fun i => hw' i y hy0) (fun i => ?_) (fun i => ?_) (fun i => ?_) hQT
    · obtain ⟨d1, -, -⟩ := hcl i
      obtain ⟨d1, d1'⟩ := abs_lt.1 d1
      linarith [(hgap i).1]
    · obtain ⟨-, d2, -⟩ := hcl i
      obtain ⟨d2, d2'⟩ := abs_lt.1 d2
      rcases (hgap i).2.1 with h | h
      · linarith
      · rw [h]; exact (hwq i T hT).2.2.1
    · obtain ⟨-, -, d3⟩ := hcl i
      obtain ⟨d3, d3'⟩ := abs_lt.1 d3
      rcases (hgap i).2.2 with h | h
      · linarith
      · rw [h]; exact (hwq i T hT).2.2.2.2.2
  apply hnot
  refine n_home_of_path α β γ δ η lam κr m _ e a C' E' A' hα.le hγ hδ.le hη hL.le hκ hm0 hp' hy
    (fun i => ?_)
  exact (goesHome_shift_iff (C' i) (E' i) (A' i) y).1
    (hPy _ _ _ (n_shift α β γ δ η lam κr m _ e a C' E' A' hp' y hy0) i)

/-- **No jumps.** The group threshold is continuous on the whole cube of outside words and
wholeness, for any number n ≥ 1 of respectives, any shares (one-way too), any κᵣ ≥ 0 and any
force: a small change in where the respectives start moves the threshold only a little. -/
theorem thrN_continuous (α β γ δ η lam κr : ℝ) (m : Fin n → Fin n → ℝ) (hn : 0 < n)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) :
    ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) => thrN α β γ δ η lam κr m p.1 p.2)
      {p | EA p.1 p.2} := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨ε₁, hε₁, h₁⟩ := thrN_lower α β γ δ η lam κr m p.1 p.2
    (thrN α β γ δ η lam κr m p.1 p.2 - ε) hα hγ hδ hη hL hκ hm0 hp (by linarith)
  obtain ⟨ε₂, hε₂, h₂⟩ := thrN_upper α β γ δ η lam κr m p.1 p.2
    (thrN α β γ δ η lam κr m p.1 p.2 + ε) hn hα hγ hδ.le hη hL hκ hm0 hp (by linarith)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq hd => ?_⟩
  have hcoord : ∀ i, |q.1 i - p.1 i| < min ε₁ ε₂ ∧ |q.2 i - p.2 i| < min ε₁ ε₂ := by
    intro i
    rw [Prod.dist_eq] at hd
    have d1 : dist q.1 p.1 < min ε₁ ε₂ := (le_max_left _ _).trans_lt hd
    have d2 : dist q.2 p.2 < min ε₁ ε₂ := (le_max_right _ _).trans_lt hd
    exact ⟨by rw [← Real.dist_eq]; exact (dist_le_pi_dist q.1 p.1 i).trans_lt d1,
      by rw [← Real.dist_eq]; exact (dist_le_pi_dist q.2 p.2 i).trans_lt d2⟩
  have l := h₁ q.1 q.2 hq fun i =>
    ⟨(hcoord i).1.trans_le (min_le_left _ _), (hcoord i).2.trans_le (min_le_left _ _)⟩
  have u := h₂ q.1 q.2 hq fun i =>
    ⟨(hcoord i).1.trans_le (min_le_right _ _), (hcoord i).2.trans_le (min_le_right _ _)⟩
  change dist (thrN α β γ δ η lam κr m q.1 q.2) (thrN α β γ δ η lam κr m p.1 p.2) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## The group let-go surface -/

/-- **No downward jumps for the let-go surface**, anywhere: near any outside words and
wholeness, lgN stays above anything below it there (letting go is open). -/
theorem lgN_lower (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ) (s : ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1)
    (hvL : δ * v * (1 - v) = β * lam) (hμ : α * (1 - v) < γ * v) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a) (hs : s < lgN α β γ δ η lam κr m v e a) :
    ∃ ε > 0, ∀ e' a' : Fin n → ℝ, EA e' a' → (∀ i, |e' i - e i| < ε ∧ |a' i - a i| < ε) →
      s < lgN α β γ δ η lam κr m v e' a' := by
  rcases lt_or_ge s 0 with hs0 | hs0
  · exact ⟨1, one_pos, fun e' a' _ _ =>
      lt_of_lt_of_le hs0 (lgN_mem α β γ δ η lam κr m v e' a').1⟩
  have hl1 := (lgN_mem α β γ δ η lam κr m v e a).2
  set c := (s + lgN α β γ δ η lam κr m v e a) / 2 with hcdef
  have hl := n_letgo_of_lt α β γ δ η lam κr v m c e a hα hγ hδ hη hv1 hv2 hvL hκ hm0 hea
    (by linarith) (by linarith)
  obtain ⟨ε, hε, hnb⟩ := n_letgo_open α β γ δ η lam κr v m (fun _ => c) e a hα hγ hδ hη hv1 hv2
    hvL hμ hκ hm0 (n_cube_of c e a (by linarith) (by linarith) hea) hl
  refine ⟨ε, hε, fun e' a' hea' hnear => ?_⟩
  have hl' := hnb (fun _ => c) e' a' (n_cube_of c e' a' (by linarith) (by linarith) hea')
    (fun i => ⟨by simp [hε], (hnear i).1, (hnear i).2⟩)
  have := le_lgN_of_letgo α β γ δ η lam κr v m c e' a' (by linarith) (by linarith) hl'
  linarith

/-- **No upward jumps for the let-go surface**, anywhere: near any outside words and
wholeness, lgN stays below anything above it there. Two cases. If some respective never has
more outside word than self on a start just above lgN, it ends in the corner, and every near
start keeps that respective's outside word small for good, so it cannot let go. Otherwise
every respective comes strictly apart, and a near start is above that start's path. -/
theorem lgN_upper (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ) (s : ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1)
    (hvL : δ * v * (1 - v) = β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j)
    (hea : EA e a) (hs : lgN α β γ δ η lam κr m v e a < s) :
    ∃ ε > 0, ∀ e' a' : Fin n → ℝ, EA e' a' → (∀ i, |e' i - e i| < ε ∧ |a' i - a i| < ε) →
      lgN α β γ δ η lam κr m v e' a' < s := by
  have hL : 0 < β * lam := by
    rw [← hvL]
    exact mul_pos (mul_pos hδ (by linarith)) (by linarith)
  rcases lt_or_ge 1 s with hs1 | hs1
  · exact ⟨1, one_pos, fun e' a' _ _ =>
      lt_of_le_of_lt (lgN_mem α β γ δ η lam κr m v e' a').2 hs1⟩
  have hl0 := (lgN_mem α β γ δ η lam κr m v e a).1
  set θ := lgN α β γ δ η lam κr m v e a with hθ
  set c' := θ + (s - θ) / 3 with hc'def
  set c := θ + 2 * (s - θ) / 3 with hcdef
  have hy := n_cube_of c' e a (by linarith) (by linarith) hea
  have hx := n_cube_of c e a (by linarith) (by linarith) hea
  obtain ⟨C', E', A', hp'⟩ := n_path_of α β γ δ η lam κr m hα hγ hδ.le hη.le hL.le hκ hm0 _ e a
    hy
  obtain ⟨C, E, A, hp⟩ := n_path_of α β γ δ η lam κr m hα hγ hδ.le hη.le hL.le hκ hm0 _ e a hx
  have hw' := n_stays α β γ δ η lam κr m _ e a C' E' A' hα hγ hη hL.le hκ hm0 hp' hy
  have ord := n_order α β γ δ η lam κr m (fun _ => c') e a (fun _ => c) e a C' E' A' C E A hα hγ
    hδ.le hη hL.le hκ hm0 hp' hp hy hx (fun _ => show c' ≤ c by linarith) (fun _ => le_rfl)
    (fun _ => le_rfl)
  -- the start just above lgN does not let go
  have hnl : ¬ NLetGo α β γ δ η lam κr m v (fun _ => c') e a := fun hl => by
    have := le_lgN_of_letgo α β γ δ η lam κr v m c' e a (by linarith) (by linarith) hl
    linarith
  -- a start (c, e', a') that does not let go puts lgN below s
  have hfin : ∀ e' a' : Fin n → ℝ, EA e' a' →
      ¬ NLetGo α β γ δ η lam κr m v (fun _ => c) e' a' → lgN α β γ δ η lam κr m v e' a' < s := by
    intro e' a' hea' hn
    by_contra hge
    push Not at hge
    exact hn (n_letgo_of_lt α β γ δ η lam κr v m c e' a' hα hγ hδ hη hv1 hv2 hvL hκ hm0 hea'
      (by linarith) (by linarith))
  by_cases hsafe : ∃ i, ∀ t, 0 ≤ t → E' i t ≤ C' i t
  · -- that respective ends in the corner, and near starts keep it there
    obtain ⟨i, hi⟩ := hsafe
    set ε₂ := min (β * lam / (2 * (δ + 1))) (1 / 2) with hε₂
    have hε₂0 : 0 < ε₂ := lt_min (div_pos hL (by linarith)) (by norm_num)
    have hε₂1 : ε₂ ≤ 1 / 2 := min_le_right _ _
    have hδε₂ : δ * ε₂ < β * lam := by
      have h1 : ε₂ ≤ β * lam / (2 * (δ + 1)) := min_le_left _ _
      have h2 : δ * (β * lam / (2 * (δ + 1))) < β * lam := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le]
    set ε₁ := ε₂ / 2 with hε₁
    have hε₁0 : 0 < ε₁ := by linarith
    obtain ⟨T, hT0, hET, hAT⟩ := safe_corner β δ lam η (C' i) (E' i) (A' i) hδ.le hη hL
      (fun t ht => (hp'.2 i t ht).2.1) (fun t ht => (hp'.2 i t ht).2.2) hi
      (fun t ht => ⟨(hw' i t ht).2.2.1, (hw' i t ht).2.2.2.1, (hw' i t ht).2.2.2.2.1,
        (hw' i t ht).2.2.2.2.2⟩) (ε₁ / 2) (by linarith)
    obtain ⟨o1, o2, o3⟩ := ord T hT0 i
    refine ⟨ε₁ / 2 * exp (-(netK α β γ δ η lam κr m * T)), by positivity,
      fun e' a' hea' hnear => hfin e' a' hea' fun hl => ?_⟩
    have hz := n_cube_of c e' a' (by linarith) (by linarith) hea'
    obtain ⟨Q₁, Q₂, Q₃, hq⟩ := n_path_of α β γ δ η lam κr m hα hγ hδ.le hη.le hL.le hκ hm0 _
      e' a' hz
    have hwq := n_stays α β γ δ η lam κr m _ e' a' Q₁ Q₂ Q₃ hα hγ hη hL.le hκ hm0 hq hz
    have hcl := n_close_at α β γ δ η lam κr m (fun _ => c) e a (fun _ => c) e' a' C E A Q₁ Q₂ Q₃
      hα hγ hδ.le hη hL.le hκ hm0 hp hq hx hz T (ε₁ / 2) hT0 (by linarith)
      (fun j => ⟨by simp only [sub_self, abs_zero]; positivity, (hnear j).1, (hnear j).2⟩)
    obtain ⟨-, d2, d3⟩ := hcl i
    obtain ⟨d2, d2'⟩ := abs_lt.1 d2
    obtain ⟨d3, d3'⟩ := abs_lt.1 d3
    have hk := corner_kept β δ lam η ε₁ ε₂ (fun t => Q₁ i (t + T)) (fun t => Q₂ i (t + T))
      (fun t => Q₃ i (t + T)) hδ.le hη
      (Return.shift_deriv (Q₂ i) (fun t => exoE β δ lam (Q₂ i t) (Q₃ i t)) T hT0
        fun t ht => (hq.2 i t ht).2.1)
      (Return.shift_deriv (Q₃ i) (fun t => exoA η (Q₁ i t) (Q₂ i t) (Q₃ i t)) T hT0
        fun t ht => (hq.2 i t ht).2.2)
      (fun t ht => ⟨(hwq i (t + T) (by linarith)).1, (hwq i (t + T) (by linarith)).2.2.1,
        (hwq i (t + T) (by linarith)).2.2.2.1, (hwq i (t + T) (by linarith)).2.2.2.2.2⟩)
      (by linarith) hδε₂ (by rw [zero_add]; linarith)
      (by rw [zero_add]; linarith)
    have hlim := (hl Q₁ Q₂ Q₃ hq i).2.1
    -- the outside word stays below ε₁ ≤ 1/4 < v from T on, so it cannot tend to v
    have hev : ∀ᶠ t in atTop, Q₂ i t ≤ ε₁ := eventually_atTop.2 ⟨T, fun t ht => by
      have h := (hk (t - T) (by linarith)).1
      simp only [sub_add_cancel] at h
      exact h.le⟩
    have := le_of_tendsto hlim hev
    linarith
  · -- every respective comes strictly apart
    push Not at hsafe
    choose t₀ ht₀ hcr using hsafe
    have hsa := fun i => n_strict_after α β γ δ η lam κr m (fun _ => c') e a (fun _ => c) e a C'
      E' A' C E A hα hγ hδ hη hL hκ hm0 hp' hp hy hx (fun _ => show c' < c by linarith)
      (fun _ => le_rfl) (fun _ => le_rfl) i (t₀ i) (ht₀ i) (hcr i)
    choose τ hτ0 hτ using hsa
    set T := ∑ i, τ i with hTdef
    have hτT : ∀ i, τ i ≤ T := fun i =>
      Finset.single_le_sum (f := τ) (fun j _ => hτ0 j) (Finset.mem_univ i)
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => hτ0 j
    have hD := n_C_gap α β γ δ η lam κr m (fun _ => c') e a (fun _ => c) e a C' E' A' C E A hα hγ
      hδ.le hη hL.le hκ hm0 hp' hp hy hx (fun _ => show c' < c by linarith) (fun _ => le_rfl)
      (fun _ => le_rfl)
    have hf : ∀ i, 0 < min (C i T - C' i T) (min (E' i T - E i T) (A i T - A' i T)) := fun i =>
      lt_min (by linarith [hD i T hT0]) (lt_min (by linarith [(hτ i T (hτT i)).1])
        (by linarith [(hτ i T (hτT i)).2]))
    obtain ⟨μ, hμ, hμf⟩ := pos_below_all _ hf
    refine ⟨μ * exp (-(netK α β γ δ η lam κr m * T)), by positivity,
      fun e' a' hea' hnear => hfin e' a' hea' fun hl => ?_⟩
    have hz := n_cube_of c e' a' (by linarith) (by linarith) hea'
    obtain ⟨Q₁, Q₂, Q₃, hq⟩ := n_path_of α β γ δ η lam κr m hα hγ hδ.le hη.le hL.le hκ hm0 _
      e' a' hz
    have hwq := n_stays α β γ δ η lam κr m _ e' a' Q₁ Q₂ Q₃ hα hγ hη hL.le hκ hm0 hq hz
    have hcl := n_close_at α β γ δ η lam κr m (fun _ => c) e a (fun _ => c) e' a' C E A Q₁ Q₂ Q₃
      hα hγ hδ.le hη hL.le hκ hm0 hp hq hx hz T μ hT0 hμ
      (fun j => ⟨by simp only [sub_self, abs_zero]; positivity, (hnear j).1, (hnear j).2⟩)
    -- the group from the near start, at time T, lets go
    have hQT : NLetGo α β γ δ η lam κr m v (fun j => Q₁ j T) (fun j => Q₂ j T)
        (fun j => Q₃ j T) :=
      n_letgo_of_path α β γ δ η lam κr v m _ _ _ (fun j t => Q₁ j (t + T))
        (fun j t => Q₂ j (t + T)) (fun j t => Q₃ j (t + T)) hα hγ hδ.le hη hL.le hκ hm0
        (n_shift α β γ δ η lam κr m _ e' a' Q₁ Q₂ Q₃ hq T hT0) (fun j => hwq j T hT0)
        (fun j => (goesV_shift_iff v (Q₁ j) (Q₂ j) (Q₃ j) T).2 (hl Q₁ Q₂ Q₃ hq j))
    -- the lower path at time T is below it, so it lets go too
    have hPT : NLetGo α β γ δ η lam κr m v (fun j => C' j T) (fun j => E' j T)
        (fun j => A' j T) := by
      refine n_letgo_down α β γ δ η lam κr v m _ _ _ _ _ _ hα hγ hδ hη hv1 hv2 hvL hκ hm0
        (fun j => hw' j T hT0) (fun j => hwq j T hT0) (fun j => ?_) (fun j => ?_)
        (fun j => ?_) hQT
      all_goals
        have h : μ ≤ min (C j T - C' j T) (min (E' j T - E j T) (A j T - A' j T)) := hμf j
        have h1 := h.trans (min_le_left _ _)
        have h2 := h.trans ((min_le_right _ _).trans (min_le_left _ _))
        have h3 := h.trans ((min_le_right _ _).trans (min_le_right _ _))
        obtain ⟨d1, d2, d3⟩ := hcl j
        obtain ⟨d1, d1'⟩ := abs_lt.1 d1
        obtain ⟨d2, d2'⟩ := abs_lt.1 d2
        obtain ⟨d3, d3'⟩ := abs_lt.1 d3
      · change C' j T ≤ Q₁ j T
        linarith
      · change Q₂ j T ≤ E' j T
        linarith
      · change A' j T ≤ Q₃ j T
        linarith
    apply hnl
    exact n_letgo_of_path α β γ δ η lam κr v m _ e a C' E' A' hα hγ hδ.le hη hL.le hκ hm0 hp' hy
      (fun j => (goesV_shift_iff v (C' j) (E' j) (A' j) T).1
        (hPT _ _ _ (n_shift α β γ δ η lam κr m _ e a C' E' A' hp' T hT0) j))

/-- **The let-go surface has no jumps.** The group let-go surface is continuous on the whole
cube of outside words and wholeness, for any shares (one-way too) and any κᵣ ≥ 0. -/
theorem lgN_continuous (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1)
    (hvL : δ * v * (1 - v) = β * lam) (hμ : α * (1 - v) < γ * v) (hκ : 0 ≤ κr)
    (hm0 : ∀ i j, 0 ≤ m i j) :
    ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) => lgN α β γ δ η lam κr m v p.1 p.2)
      {p | EA p.1 p.2} := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨ε₁, hε₁, h₁⟩ := lgN_lower α β γ δ η lam κr v m p.1 p.2
    (lgN α β γ δ η lam κr m v p.1 p.2 - ε) hα hγ hδ hη hv1 hv2 hvL hμ hκ hm0 hp (by linarith)
  obtain ⟨ε₂, hε₂, h₂⟩ := lgN_upper α β γ δ η lam κr v m p.1 p.2
    (lgN α β γ δ η lam κr m v p.1 p.2 + ε) hα hγ hδ hη hv1 hv2 hvL hκ hm0 hp (by linarith)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq hd => ?_⟩
  have hcoord : ∀ i, |q.1 i - p.1 i| < min ε₁ ε₂ ∧ |q.2 i - p.2 i| < min ε₁ ε₂ := by
    intro i
    rw [Prod.dist_eq] at hd
    have d1 : dist q.1 p.1 < min ε₁ ε₂ := (le_max_left _ _).trans_lt hd
    have d2 : dist q.2 p.2 < min ε₁ ε₂ := (le_max_right _ _).trans_lt hd
    exact ⟨by rw [← Real.dist_eq]; exact (dist_le_pi_dist q.1 p.1 i).trans_lt d1,
      by rw [← Real.dist_eq]; exact (dist_le_pi_dist q.2 p.2 i).trans_lt d2⟩
  have l := h₁ q.1 q.2 hq fun i =>
    ⟨(hcoord i).1.trans_le (min_le_left _ _), (hcoord i).2.trans_le (min_le_left _ _)⟩
  have u := h₂ q.1 q.2 hq fun i =>
    ⟨(hcoord i).1.trans_le (min_le_right _ _), (hcoord i).2.trans_le (min_le_right _ _)⟩
  change dist (lgN α β γ δ η lam κr m v q.1 q.2) (lgN α β γ δ η lam κr m v p.1 p.2) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **The face with no outside word.** If some respective starts with no outside word at all,
it keeps none, so the group never lets go and its let-go surface is 0 there. -/
theorem lgN_face (α β γ δ η lam κr v : ℝ) (m : Fin n → Fin n → ℝ) (e a : Fin n → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hη : 0 < η) (hv1 : 1 / 2 < v) (hv2 : v < 1)
    (hvL : δ * v * (1 - v) = β * lam) (hκ : 0 ≤ κr) (hm0 : ∀ i j, 0 ≤ m i j) (hea : EA e a)
    (i : Fin n) (hei : e i = 0) : lgN α β γ δ η lam κr m v e a = 0 := by
  refine le_antisymm (csSup_le ⟨0, Or.inr rfl⟩ fun x hx => ?_)
    (lgN_mem α β γ δ η lam κr m v e a).1
  rcases hx with ⟨hx0, hx1, hl⟩ | hx
  · exfalso
    have hv0 : 0 < v := by linarith
    have hL : 0 ≤ β * lam := by
      rw [← hvL]
      exact mul_nonneg (mul_nonneg hδ.le hv0.le) (by linarith)
    have hx' := n_cube_of x e a hx0 hx1 hea
    obtain ⟨C, E, A, hp⟩ := n_path_of α β γ δ η lam κr m hα hγ hδ.le hη.le hL hκ hm0 _ e a hx'
    have hw := n_stays α β γ δ η lam κr m _ e a C E A hα hγ hη hL hκ hm0 hp hx'
    have hz := E_zero_stays β δ lam (E i) (A i) hδ.le hL (fun t ht => (hp.2 i t ht).2.1)
      (fun t ht => ⟨(hw i t ht).2.2.1, (hw i t ht).2.2.2.1, (hw i t ht).2.2.2.2.1,
        (hw i t ht).2.2.2.2.2⟩) (by rw [(hp.1 i).2.1]; exact hei)
    have h1 := (hl C E A hp i).2.1
    have h0 : Tendsto (E i) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨0, fun t ht => (hz t ht).symm⟩)
    have := tendsto_nhds_unique h0 h1
    linarith
  · exact (mem_singleton_iff.1 hx).le

end NetSmooth
