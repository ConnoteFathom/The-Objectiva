import Return
import Threshold

/-!
# No fractal edge for one self

Is the edge between "comes home" and "does not" a fractal? For one self it is not.
Threshold.lean proved that a start (c, e, a) comes home exactly when c is above a threshold
thr(e, a), and that thr rises with the outside word e and falls with wholeness a. So the edge
is the surface c = thr(e, a) over the square of (e, a).

A fractal surface in three numbers needs about N^d boxes of side 1/N to cover it, with d
above 2. Here we count the boxes the edge meets at every scale and find it always needs
between N² and 4N²: the count of an ordinary surface. So its box-counting dimension is
exactly 2 (`thr_box_dim`): the edge can wrinkle, but it has no fractal detail, at any force
and any constants. Above λc it lies flat on the floor and meets exactly N² boxes (`flat_above`).

Method: for any f on the square that rises in one number and falls in the other, with values
in [0, 1]: in the grid cell (i, j) every value lies between two corner values, so the cell
meets at most N(hi − lo) + 2 boxes; summed over the grid, the corner differences telescope
along rows and columns to at most 2N. Each cell meets at least one box, which gives N².
-/

namespace NoFractal

open Real Finset Filter Topology

/-- The boxes of side 1/N that the graph of f meets over the unit square: (i, j, k) when some
(e, a) in the cell [i/N, (i+1)/N] × [j/N, (j+1)/N] has f(e, a) in the k-th layer
(⌊N f(e, a)⌋ = k). -/
noncomputable def boxes (f : ℝ → ℝ → ℝ) (N : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (range N ×ˢ range N ×ˢ range (N + 1)).filter (fun p => ∃ e a : ℝ,
    (p.1 : ℝ) / N ≤ e ∧ e ≤ ((p.1 : ℝ) + 1) / N ∧ (p.2.1 : ℝ) / N ≤ a ∧ a ≤ ((p.2.1 : ℝ) + 1) / N ∧
    ⌊(N : ℝ) * f e a⌋₊ = p.2.2)

/-- The shape of f the count needs: values in [0, 1] on the square, rising in e, falling in a. -/
structure Shape (f : ℝ → ℝ → ℝ) : Prop where
  mem : ∀ e a, 0 ≤ e → e ≤ 1 → 0 ≤ a → a ≤ 1 → 0 ≤ f e a ∧ f e a ≤ 1
  mono : ∀ e e' a, 0 ≤ e → e ≤ e' → e' ≤ 1 → 0 ≤ a → a ≤ 1 → f e a ≤ f e' a
  anti : ∀ e a a', 0 ≤ e → e ≤ 1 → 0 ≤ a → a ≤ a' → a' ≤ 1 → f e a' ≤ f e a

theorem grid_mem {N i : ℕ} (hi : i ≤ N) : 0 ≤ (i : ℝ) / N ∧ (i : ℝ) / N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · refine ⟨by positivity, ?_⟩
    rw [div_le_one (by exact_mod_cast hN)]
    exact_mod_cast hi

/-- The grid's corner values: g i j = f(i/N, j/N). -/
noncomputable def g (f : ℝ → ℝ → ℝ) (N i j : ℕ) : ℝ := f ((i : ℝ) / N) ((j : ℝ) / N)

/-- Inside a grid cell, f lies between the corner values. -/
theorem cell_bounds {f : ℝ → ℝ → ℝ} (hf : Shape f) {N i j : ℕ} (hi : i < N) (hj : j < N)
    {e a : ℝ} (he0 : (i : ℝ) / N ≤ e) (he1 : e ≤ ((i : ℝ) + 1) / N) (ha0 : (j : ℝ) / N ≤ a)
    (ha1 : a ≤ ((j : ℝ) + 1) / N) :
    g f N i (j + 1) ≤ f e a ∧ f e a ≤ g f N (i + 1) j := by
  unfold g
  have gi := grid_mem hi.le
  have gi1 := grid_mem (Nat.succ_le_of_lt hi)
  have gj := grid_mem hj.le
  have gj1 := grid_mem (Nat.succ_le_of_lt hj)
  push_cast at gi1 gj1 ⊢
  have e0 : 0 ≤ e := gi.1.trans he0
  have e1 : e ≤ 1 := he1.trans gi1.2
  have a0 : 0 ≤ a := gj.1.trans ha0
  have a1 : a ≤ 1 := ha1.trans gj1.2
  constructor
  · exact (hf.anti _ _ _ gi.1 gi.2 a0 ha1 gj1.2).trans (hf.mono _ _ _ gi.1 he0 e1 a0 a1)
  · exact (hf.mono _ _ _ e0 he1 gi1.2 a0 a1).trans (hf.anti _ _ _ gi1.1 gi1.2 gj.1 ha0 a1)

/-- How many layers a cell can meet: at most N(hi − lo) + 2. -/
theorem layers_le (N : ℕ) (lo hi : ℝ) (hlo : 0 ≤ lo) (hlh : lo ≤ hi) :
    (((Icc ⌊(N : ℝ) * lo⌋₊ ⌊(N : ℝ) * hi⌋₊).card : ℕ) : ℝ) ≤ N * (hi - lo) + 2 := by
  rw [Nat.card_Icc]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (⌊(N : ℝ) * hi⌋₊ : ℝ) ≤ N * hi := Nat.floor_le (mul_nonneg hN (hlo.trans hlh))
  have h2 : (N : ℝ) * lo < ⌊(N : ℝ) * lo⌋₊ + 1 := Nat.lt_floor_add_one _
  by_cases h : ⌊(N : ℝ) * lo⌋₊ ≤ ⌊(N : ℝ) * hi⌋₊ + 1
  · rw [Nat.cast_sub h]
    push_cast
    nlinarith
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    push_cast
    nlinarith

theorem g_mem {f : ℝ → ℝ → ℝ} (hf : Shape f) {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    0 ≤ g f N i j ∧ g f N i j ≤ 1 :=
  hf.mem _ _ (grid_mem hi).1 (grid_mem hi).2 (grid_mem hj).1 (grid_mem hj).2

/-- The corner differences telescope: summed over the grid they are at most 2N. -/
theorem corner_sum {f : ℝ → ℝ → ℝ} (hf : Shape f) (N : ℕ) :
    ∑ p ∈ range N ×ˢ range N, (g f N (p.1 + 1) p.2 - g f N p.1 (p.2 + 1)) ≤ 2 * N := by
  rw [sum_product]
  have split : ∀ i ∈ range N, ∑ j ∈ range N, (g f N (i + 1) j - g f N i (j + 1)) =
      ∑ j ∈ range N, (g f N (i + 1) j - g f N i j) + (g f N i 0 - g f N i N) := by
    intro i _
    have := sum_range_sub' (fun j => g f N i j) N
    rw [← this, ← sum_add_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  rw [sum_congr rfl split, sum_add_distrib, sum_comm]
  have rows : ∀ j ∈ range N, ∑ i ∈ range N, (g f N (i + 1) j - g f N i j) ≤ 1 := by
    intro j hj
    rw [sum_range_sub (fun i => g f N i j) N]
    have := g_mem hf (i := N) (j := j) le_rfl (mem_range.1 hj).le
    have := g_mem hf (i := 0) (j := j) (Nat.zero_le _) (mem_range.1 hj).le
    linarith
  have cols : ∀ i ∈ range N, g f N i 0 - g f N i N ≤ 1 := by
    intro i hi
    have := g_mem hf (i := i) (j := 0) (mem_range.1 hi).le (Nat.zero_le _)
    have := g_mem hf (i := i) (j := N) (mem_range.1 hi).le le_rfl
    linarith
  have h1 := sum_le_sum rows
  have h2 := sum_le_sum cols
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h1 h2
  linarith

/-- **At most 4N² boxes.** -/
theorem boxes_le {f : ℝ → ℝ → ℝ} (hf : Shape f) (N : ℕ) :
    ((boxes f N).card : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
  classical
  set lo : ℕ × ℕ → ℝ := fun p => g f N p.1 (p.2 + 1)
  set hi : ℕ × ℕ → ℝ := fun p => g f N (p.1 + 1) p.2
  have sub : boxes f N ⊆ (range N ×ˢ range N).biUnion (fun p =>
      ({p.1} : Finset ℕ) ×ˢ ({p.2} : Finset ℕ) ×ˢ Icc ⌊(N : ℝ) * lo p⌋₊ ⌊(N : ℝ) * hi p⌋₊) := by
    intro q hq
    unfold boxes at hq
    rw [mem_filter] at hq
    obtain ⟨hq, e, a, he0, he1, ha0, ha1, hk⟩ := hq
    simp only [mem_product, mem_range] at hq
    rw [mem_biUnion]
    refine ⟨(q.1, q.2.1), by simp [hq.1, hq.2.1], ?_⟩
    have cb := cell_bounds hf hq.1 hq.2.1 he0 he1 ha0 ha1
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    simp only [mem_product, mem_singleton, mem_Icc, true_and]
    refine ⟨?_, ?_⟩
    · rw [← hk]
      refine Nat.floor_le_floor (mul_le_mul_of_nonneg_left ?_ hN)
      exact cb.1
    · rw [← hk]
      refine Nat.floor_le_floor (mul_le_mul_of_nonneg_left ?_ hN)
      exact cb.2
  have hc := (card_le_card sub).trans card_biUnion_le
  have hc' : ((boxes f N).card : ℝ) ≤ ∑ p ∈ range N ×ˢ range N,
      (((Icc ⌊(N : ℝ) * lo p⌋₊ ⌊(N : ℝ) * hi p⌋₊).card : ℕ) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 hc
    push_cast at this
    simpa [card_product] using this
  have each : ∀ p ∈ range N ×ˢ range N,
      (((Icc ⌊(N : ℝ) * lo p⌋₊ ⌊(N : ℝ) * hi p⌋₊).card : ℕ) : ℝ) ≤ N * (hi p - lo p) + 2 := by
    intro p hp
    simp only [mem_product, mem_range] at hp
    have g1 := g_mem hf (i := p.1) (j := p.2 + 1) hp.1.le hp.2
    have hlh : lo p ≤ hi p := by
      have := cell_bounds hf hp.1 hp.2 (e := (p.1 : ℝ) / N) (a := (p.2 : ℝ) / N) le_rfl
        (by gcongr; linarith) le_rfl (by gcongr; linarith)
      exact this.1.trans this.2
    exact layers_le N (lo p) (hi p) g1.1 hlh
  have cs := corner_sum hf N
  have hs := sum_le_sum each
  rw [sum_add_distrib, ← mul_sum] at hs
  simp only [sum_const, card_product, card_range, nsmul_eq_mul] at hs
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have : (N : ℝ) * ∑ p ∈ range N ×ˢ range N, (hi p - lo p) ≤ N * (2 * N) :=
    mul_le_mul_of_nonneg_left cs hN
  push_cast at hs
  nlinarith

/-- **At least N² boxes**: every cell of the grid meets the graph. -/
theorem le_boxes {f : ℝ → ℝ → ℝ} (hf : Shape f) (N : ℕ) : N ^ 2 ≤ (boxes f N).card := by
  classical
  have : (range N ×ˢ range N).card ≤ (boxes f N).card := by
    refine card_le_card_of_injOn (fun p => (p.1, p.2, ⌊(N : ℝ) * g f N p.1 p.2⌋₊)) ?_ ?_
    · intro p hp
      have hp' := mem_product.1 hp
      simp only [mem_range] at hp'
      have gm := g_mem hf (i := p.1) (j := p.2) hp'.1.le hp'.2.le
      rw [Finset.mem_coe]
      unfold boxes
      rw [mem_filter]
      refine ⟨?_, (p.1 : ℝ) / N, (p.2 : ℝ) / N, le_rfl, ?_, le_rfl, ?_, rfl⟩
      · simp only [mem_product, mem_range]
        refine ⟨hp'.1, hp'.2, Nat.lt_succ_of_le ?_⟩
        refine Nat.floor_le_of_le ?_
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith
      · exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
      · exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  simpa [card_product, sq] using this

/-- **Box-counting dimension exactly 2.** The number of boxes of side 1/N the graph meets,
on the log scale against N, tends to 2: an ordinary surface, not a fractal. -/
theorem box_dim {f : ℝ → ℝ → ℝ} (hf : Shape f) :
    Tendsto (fun N : ℕ => Real.log (boxes f N).card / Real.log N) atTop (𝓝 2) := by
  have upper : Tendsto (fun N : ℕ => 2 + Real.log 4 / Real.log N) atTop (𝓝 2) := by
    have : Tendsto (fun N : ℕ => Real.log 4 / Real.log N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using this.const_add 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
    have hl : 0 < Real.log N := Real.log_pos hN1
    have hb : ((N : ℝ)) ^ 2 ≤ (boxes f N).card := by exact_mod_cast le_boxes hf N
    rw [le_div_iff₀ hl]
    calc 2 * Real.log N = Real.log ((N : ℝ) ^ 2) := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log (boxes f N).card := Real.log_le_log (by positivity) hb
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
    have hl : 0 < Real.log N := Real.log_pos hN1
    have hb := boxes_le hf N
    have hpos : (0 : ℝ) < (boxes f N).card := by
      have := le_boxes hf N
      have : 0 < N ^ 2 := by positivity
      exact_mod_cast (show 0 < (boxes f N).card by omega)
    rw [div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
    calc Real.log (boxes f N).card ≤ Real.log (4 * (N : ℝ) ^ 2) := Real.log_le_log hpos hb
      _ = 2 * Real.log N + Real.log 4 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

/-- One self's threshold has the shape: in [0, 1], rising with the outside word, falling with
wholeness (Threshold.lean). -/
theorem thr_shape (α β γ δ η lam : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) : Shape (Threshold.thr α β γ δ η lam) where
  mem e a _ _ _ _ := Threshold.thr_mem α β γ δ η lam e a
  mono e e' a he0 hee he1 ha0 ha1 :=
    Threshold.thr_mono_e α β γ δ η lam e e' a hα hγ hδ hη hL he0 hee he1 ha0 ha1
  anti e a a' he0 he1 ha0 haa ha1 :=
    Threshold.thr_anti_a α β γ δ η lam e a a' hα hγ hδ hη hL he0 he1 ha0 haa ha1

/-- **One self's home edge meets between N² and 4N² boxes of side 1/N**, at every force
λ ≥ 0 and all constants. -/
theorem thr_boxes (α β γ δ η lam : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) (N : ℕ) :
    N ^ 2 ≤ (boxes (Threshold.thr α β γ δ η lam) N).card ∧
      ((boxes (Threshold.thr α β γ δ η lam) N).card : ℝ) ≤ 4 * (N : ℝ) ^ 2 :=
  ⟨le_boxes (thr_shape α β γ δ η lam hα hγ hδ hη hL) N,
    boxes_le (thr_shape α β γ δ η lam hα hγ hδ hη hL) N⟩

/-- **No fractal edge for one self.** The edge between coming home and not (c = thr(e, a),
Threshold.home_iff) has box-counting dimension exactly 2. -/
theorem thr_box_dim (α β γ δ η lam : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) :
    Tendsto (fun N : ℕ => Real.log (boxes (Threshold.thr α β γ δ η lam) N).card / Real.log N)
      atTop (𝓝 2) :=
  box_dim (thr_shape α β γ δ η lam hα hγ hδ hη hL)

/-- A flat edge (f = 0 on the square) meets exactly N² boxes: one layer over every cell. -/
theorem flat_count {f : ℝ → ℝ → ℝ} (hf : Shape f)
    (h0 : ∀ e a, 0 ≤ e → e ≤ 1 → 0 ≤ a → a ≤ 1 → f e a = 0) (N : ℕ) :
    (boxes f N).card = N ^ 2 := by
  classical
  refine le_antisymm ?_ (le_boxes hf N)
  have sub : boxes f N ⊆ (range N ×ˢ range N).image (fun p => (p.1, p.2, 0)) := by
    intro q hq
    unfold boxes at hq
    rw [mem_filter] at hq
    obtain ⟨hq, e, a, he0, he1, ha0, ha1, hk⟩ := hq
    simp only [mem_product, mem_range] at hq
    have gi := grid_mem hq.1.le
    have gi1 := grid_mem (Nat.succ_le_of_lt hq.1)
    have gj := grid_mem hq.2.1.le
    have gj1 := grid_mem (Nat.succ_le_of_lt hq.2.1)
    push_cast at gi1 gj1
    rw [h0 e a (gi.1.trans he0) (he1.trans gi1.2) (gj.1.trans ha0) (ha1.trans gj1.2)] at hk
    simp only [mul_zero, Nat.floor_zero] at hk
    rw [mem_image]
    exact ⟨(q.1, q.2.1), by simp [hq.1, hq.2.1], by simp [hk]⟩
  calc (boxes f N).card ≤ ((range N ×ˢ range N).image (fun p => (p.1, p.2, 0))).card :=
        card_le_card sub
    _ ≤ (range N ×ˢ range N).card := card_image_le
    _ = N ^ 2 := by simp [card_product, sq]

/-- **Above λc the edge lies flat on the floor** (every start with a self comes home,
Return.global_between): it meets exactly N² boxes at every scale. -/
theorem flat_above (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam)) (N : ℕ) :
    (boxes (Threshold.thr α β γ δ η lam) N).card = N ^ 2 := by
  refine flat_count (thr_shape α β γ δ η lam hα.le hγ hδ hη hL.le) (fun e a he0 he1 ha0 ha1 => ?_) N
  refine Threshold.thr_zero_of_all α β γ δ η lam e a (fun c hc hc1 C E A hp => ?_)
  obtain ⟨hC0, hE0, hA0, hC, hE, hA⟩ := hp
  obtain ⟨s, K, T, hs, hK, hT, hW⟩ := Return.global_between α β γ δ η lam C E A hα hγ hδ hη hL
    hno hq hC hE hA (by rw [hE0]; exact he0) (by rw [hE0]; exact he1) (by rw [hC0]; exact hc)
    (by rw [hC0]; exact hc1) (by rw [hA0]; exact ha0) (by rw [hA0]; exact ha1)
  exact Threshold.home_of_W α β γ δ η lam c e a s K T C E A hγ hδ hη hL
    ⟨hC0, hE0, hA0, hC, hE, hA⟩ ⟨hc.le, hc1, he0, he1, ha0, ha1⟩ hs hK hT hW

end NoFractal
