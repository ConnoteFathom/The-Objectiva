import Mathlib
import Confinite
import Logic
import Words

/-!
# Links to known physics: what is a theorem, and what is not

The frameworks have been compared with physics before (time, entropy, phase changes,
quantum logic). This file keeps only the comparisons that can be stated exactly, and
proves them. Each section says which known equation or object it matches, and where
the match stops.

1. **Restoration is heat flow on a network.** The Confinite restoration pull
   κᵣ Σ m (C_j − C_i) is exactly −κᵣ (L C)_i, with L the network's Laplacian: Fourier's
   law of heat (Fick's law of diffusion) on a graph (`lap_mulVec`, `restore_is_heat`). With
   links of strength 1 along a graph it is Mathlib's own graph Laplacian
   (`restore_graph`). On a connected network it rests only when every hold is equal:
   the network's "thermal equilibrium" (`heat_rest_equal`).
2. **A second law for restoration, and only for restoration.** Restoration on its own
   raises Σ φ(C_i) for every concave φ (`restore_entropy`, `h_theorem`); with φ the
   binary entropy, the network's total entropy never falls (`entropy_grows`), as heat
   flow's does. The full equations do not obey this: self-repair lowers the entropy of
   a hold above 1/2 (`repair_lowers_entropy`). So the system is like an open, driven
   system (a living one), not a closed one, and its inner time is not entropy's arrow.
3. **With no outside word, the network is the lattice Fisher–KPP equation**
   (`fisher_kpp`, `fisher_kpp_graph`): C_i' = α C_i (1 − C_i) − κᵣ (L C)_i, the
   reaction–diffusion equation of fronts that invade an unstable state (Fisher 1937;
   Kolmogorov, Petrovsky, Piskunov 1937; physics: van Saarloos 2003).
4. **Let go is an absorbing state.** The hold equation has no term that makes a self
   from nothing (`hold_absorbing`, `lost_is_rest`): once C = 0 it stays 0, as an extinct
   population or an emptied lattice does in the contact process. With E and A held fixed
   it is exactly the mean-field contact-process (logistic) rate equation
   ρ' = aρ − bρ² (`contact_form`), whose active density is a/b (`active_density`).
   The threshold where the let-go state stops being absorbing is λc
   (`Timescales.mu_threshold`). This is the noise-free, mean-field level only: the
   real contact process has noise, and its exponents in low dimensions are not these.
5. **The four verdicts are not a quantum logic.** "x and not x" is not always false
   (`knot_not_false`), so "not" is not an orthocomplement; and the four verdicts are
   distributive (`belnap_distributive`), while the subspaces of a qubit's plane are not
   (`qubit_not_distributive`, Birkhoff and von Neumann 1936). Belnap's logic is two
   classical records side by side, with no superposition.
6. **The one I as a limit.** The reader's records n/(n + 1) tend to 1
   (`sat_tendsto_one`); 1 is their least upper bound (`one_is_lub`) and is never reached
   (`one_not_reached`). In that exact sense the whole self, 1, is a limit point that
   counting approaches and never lands on.

Each theorem has a check in tests/test_lean.py, against the engine's own code.
-/

namespace Physics

open Real Finset Filter Topology Matrix

variable {n : ℕ}

/-! ## 1. Restoration is heat flow on the network -/

/-- The network's Laplacian L = D − M, with D_ii = Σ_j m i j. -/
def lap (m : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => ∑ j, m i j) - Matrix.of m

/-- (L C)_i = Σ_j m i j (C_i − C_j). -/
theorem lap_mulVec (m : Fin n → Fin n → ℝ) (C : Fin n → ℝ) (i : Fin n) :
    (lap m *ᵥ C) i = ∑ j, m i j * (C i - C j) := by
  simp only [lap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, mul_sub,
    Finset.sum_sub_distrib]

/-- Restoration is exactly heat flow (Fourier's law) on the network: −κᵣ (L C)_i. -/
theorem restore_is_heat (κr : ℝ) (m : Fin n → Fin n → ℝ) (C : Fin n → ℝ) (i : Fin n) :
    Confinite.restore κr m C i = -κr * (lap m *ᵥ C) i := by
  rw [lap_mulVec, Confinite.restore, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- Along a graph's edges (links of strength 1), L is Mathlib's graph Laplacian. -/
theorem restore_graph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (κr : ℝ)
    (C : Fin n → ℝ) (i : Fin n) :
    Confinite.restore κr (fun a b => G.adjMatrix ℝ a b) C i = -κr * (G.lapMatrix ℝ *ᵥ C) i := by
  rw [Confinite.restore, SimpleGraph.lapMatrix_mulVec_apply', neg_mul, ← mul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => G.Adj i j)]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬ G.Adj i j),
      G.adjMatrix ℝ i j * (C j - C i) = 0 :=
    Finset.sum_eq_zero (fun j hj => by
      rw [Finset.mem_filter] at hj
      simp [SimpleGraph.adjMatrix_apply, hj.2])
  rw [h0, add_zero, SimpleGraph.neighborFinset_eq_filter]
  exact Finset.sum_congr rfl (fun j hj => by
    rw [Finset.mem_filter] at hj
    simp [SimpleGraph.adjMatrix_apply, hj.2])

/-- On a connected network, heat flow rests only when every hold is equal. -/
theorem heat_rest_equal (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    (C : Fin n → ℝ) (h : G.lapMatrix ℝ *ᵥ C = 0) (i j : Fin n) : C i = C j := by
  have h0 : Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) C C = 0 := by
    rw [Matrix.toLinearMap₂'_apply', h, dotProduct_zero]
  exact (SimpleGraph.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ G C).1 h0 i j
    (hG.preconnected i j)

/-! ## 2. A second law for restoration -/

/-- For any g that falls as C rises (g = φ′ with φ concave), restoration pushes
Σ g(C_i)·(pull on i) up: the symmetrised sum is Σ m (g_i − g_j)(C_j − C_i) ≥ 0. -/
theorem restore_entropy (κr : ℝ) (hκ : 0 ≤ κr) (m : Fin n → Fin n → ℝ)
    (hm0 : ∀ i j, 0 ≤ m i j) (hm : ∀ i j, m i j = m j i) (g : ℝ → ℝ) (C : Fin n → ℝ)
    (hg : ∀ i j, C i ≤ C j → g (C j) ≤ g (C i)) :
    0 ≤ ∑ i, g (C i) * Confinite.restore κr m C i := by
  set S := ∑ i, ∑ j, m i j * g (C i) * (C j - C i) with hS
  have h1 : S = ∑ i, ∑ j, m i j * g (C j) * (C i - C j) := by
    rw [hS, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by rw [hm b a]))
  have h2 : 2 * S = ∑ i, ∑ j, m i j * ((g (C i) - g (C j)) * (C j - C i)) := by
    have : 2 * S = S + S := by ring
    rw [this]
    conv_lhs => rhs; rw [h1]
    rw [hS, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun b _ => by ring))
  have h3 : 0 ≤ ∑ i, ∑ j, m i j * ((g (C i) - g (C j)) * (C j - C i)) := by
    refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
    refine mul_nonneg (hm0 i j) ?_
    rcases le_total (C i) (C j) with hij | hji
    · exact mul_nonneg (by linarith [hg i j hij]) (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hg j i hji]) (by linarith)
  have hpt : ∑ i, g (C i) * Confinite.restore κr m C i = κr * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [Confinite.restore, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring))
  rw [hpt]
  exact mul_nonneg hκ (by linarith)

/-- The H-theorem for restoration: along a path that follows restoration alone, the
total Σ φ(C_i) never falls, for every φ whose slope g falls as C rises. -/
theorem h_theorem (κr : ℝ) (hκ : 0 ≤ κr) (m : Fin n → Fin n → ℝ)
    (hm0 : ∀ i j, 0 ≤ m i j) (hm : ∀ i j, m i j = m j i) (φ g : ℝ → ℝ)
    (C : Fin n → ℝ → ℝ)
    (hC : ∀ i t, 0 ≤ t → HasDerivAt (C i) (Confinite.restore κr m (fun j => C j t) i) t)
    (hφ : ∀ i t, 0 ≤ t → HasDerivAt φ (g (C i t)) (C i t))
    (hg : ∀ t, 0 ≤ t → ∀ i j, C i t ≤ C j t → g (C j t) ≤ g (C i t)) :
    MonotoneOn (fun t => ∑ i, φ (C i t)) (Set.Ici 0) := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun s => ∑ i, φ (C i s))
      (∑ i, g (C i t) * Confinite.restore κr m (fun j => C j t) i) t := by
    intro t ht
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hφ i t ht).comp t (hC i t ht))
    simpa only [Function.comp_def] using this
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hd t (le_of_lt ht)).deriv]
    exact restore_entropy κr hκ m hm0 hm g (fun j => C j t) (hg t (le_of_lt ht))

/-- Binary entropy's slope, log(1 − x) − log x, falls as x rises on (0, 1). -/
theorem binEntropy_slope_falls {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    log (1 - y) - log y ≤ log (1 - x) - log x := by
  have h1 : log (1 - y) ≤ log (1 - x) := log_le_log (by linarith) (by linarith)
  have h2 : log x ≤ log y := log_le_log hx hxy
  linarith

/-- So under restoration alone the network's total binary entropy never falls. -/
theorem entropy_grows (κr : ℝ) (hκ : 0 ≤ κr) (m : Fin n → Fin n → ℝ)
    (hm0 : ∀ i j, 0 ≤ m i j) (hm : ∀ i j, m i j = m j i) (C : Fin n → ℝ → ℝ)
    (hC : ∀ i t, 0 ≤ t → HasDerivAt (C i) (Confinite.restore κr m (fun j => C j t) i) t)
    (hin : ∀ i t, 0 ≤ t → 0 < C i t ∧ C i t < 1) :
    MonotoneOn (fun t => ∑ i, binEntropy (C i t)) (Set.Ici 0) :=
  h_theorem κr hκ m hm0 hm binEntropy (fun x => log (1 - x) - log x) C hC
    (fun i t ht => hasDerivAt_binEntropy (hin i t ht).1.ne' (hin i t ht).2.ne)
    (fun t ht i j hij => binEntropy_slope_falls (hin i t ht).1 hij (hin j t ht).2)

/-- The full equations break that law: with no outside word, self-repair moves a hold
above 1/2 toward 1, and its entropy falls (slope × rate < 0). -/
theorem repair_lowers_entropy (α γ C : ℝ) (hα : 0 < α) (h1 : 1 / 2 < C) (h2 : C < 1) :
    (log (1 - C) - log C) * Return.exoC α γ C 0 1 < 0 := by
  have hl : log (1 - C) < log C := log_lt_log (by linarith) (by linarith)
  have hr : 0 < Return.exoC α γ C 0 1 := by
    simp only [Return.exoC]
    have : 0 < α * 1 * C * (1 - C) := by
      have : 0 < C * (1 - C) := mul_pos (by linarith) (by linarith)
      nlinarith
    linarith
  exact mul_neg_of_neg_of_pos (by linarith) hr

/-! ## 3. The lattice Fisher–KPP equation -/

/-- With no outside word (E = 0) and whole (A = 1), each hold follows
C_i' = α C_i (1 − C_i) − κᵣ (L C)_i: logistic growth plus diffusion. -/
theorem fisher_kpp (α γ κr : ℝ) (m : Fin n → Fin n → ℝ) (C : Fin n → ℝ) (i : Fin n) :
    Confinite.netC α γ κr m C (fun _ => 0) (fun _ => 1) i
      = α * C i * (1 - C i) - κr * (lap m *ᵥ C) i := by
  rw [Confinite.netC, restore_is_heat]
  simp only [Return.exoC]
  ring

/-- The same along a graph, with Mathlib's graph Laplacian. -/
theorem fisher_kpp_graph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (α γ κr : ℝ)
    (C : Fin n → ℝ) (i : Fin n) :
    Confinite.netC α γ κr (fun a b => G.adjMatrix ℝ a b) C (fun _ => 0) (fun _ => 1) i
      = α * C i * (1 - C i) - κr * (G.lapMatrix ℝ *ᵥ C) i := by
  rw [Confinite.netC, restore_graph]
  simp only [Return.exoC]
  ring

/-! ## 4. Let go is an absorbing state -/

/-- Every term of the hold equation carries C: nothing makes a self from nothing. -/
theorem hold_absorbing (α γ C E A : ℝ) :
    Return.exoC α γ C E A = C * (α * A * (1 - C) - γ * E) := by
  simp only [Return.exoC]
  ring

/-- So a lost self (C = 0) stays at rest, whatever E and A are. -/
theorem lost_is_rest (α γ E A : ℝ) : Return.exoC α γ 0 E A = 0 := by
  simp [Return.exoC]

/-- With E and A held fixed, it is the mean-field contact-process (logistic) equation
ρ' = aρ − bρ² with a = αA − γE and b = αA. -/
theorem contact_form (α γ C E A : ℝ) :
    Return.exoC α γ C E A = (α * A - γ * E) * C - α * A * C ^ 2 := by
  simp only [Return.exoC]
  ring

/-- Its active rest is ρ = a/b = 1 − γE/(αA). -/
theorem active_density (α γ E A : ℝ) (hb : α * A ≠ 0) :
    Return.exoC α γ ((α * A - γ * E) / (α * A)) E A = 0 := by
  rw [hold_absorbing]
  have h : α * A * (1 - (α * A - γ * E) / (α * A)) - γ * E = 0 := by
    rw [mul_sub, mul_div_cancel₀ _ hb]
    ring
  rw [h, mul_zero]

/-! ## 5. The four verdicts are not a quantum logic -/

open Logic in
/-- "x and not x" at a knot is the knot itself, not "false": the logic's "not" is not
an orthocomplement. -/
theorem knot_not_false : conj vB (neg vB) = vB ∧ conj vB (neg vB) ≠ vF := by decide

open Logic in
/-- And distributes over or for all four verdicts. -/
theorem belnap_distributive (u w z : Verdict) :
    conj u (disj w z) = disj (conj u w) (conj u z) := by
  rcases u with ⟨a, b⟩
  rcases w with ⟨c, d⟩
  rcases z with ⟨e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- A qubit's plane is not distributive: with x the line of (1, 0), y of (0, 1) and d of
(1, 1), x ⊓ (y ⊔ d) contains (1, 0), while (x ⊓ y) ⊔ (x ⊓ d) is only 0. -/
theorem qubit_not_distributive :
    let x := Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}
    let y := Submodule.span ℝ {((0 : ℝ), (1 : ℝ))}
    let d := Submodule.span ℝ {((1 : ℝ), (1 : ℝ))}
    x ⊓ (y ⊔ d) ≠ (x ⊓ y) ⊔ (x ⊓ d) := by
  intro x y d h
  have hxy : x ⊓ y = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hv
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hv
    rw [Submodule.mem_bot]
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd hb
    have h3 := congrArg Prod.fst hb
    have h4 := congrArg Prod.snd ha
    simp at h1 h2 h3 h4
    exact Prod.ext (by simp; linarith) (by simp; linarith)
  have hxd : x ⊓ d = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hv
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hv
    rw [Submodule.mem_bot]
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd ha
    have h3 := congrArg Prod.fst hb
    have h4 := congrArg Prod.snd hb
    simp at h1 h2 h3 h4
    exact Prod.ext (by simp; linarith) (by simp; linarith)
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ x ⊓ (y ⊔ d) := by
    rw [Submodule.mem_inf]
    refine ⟨Submodule.mem_span_singleton_self _, ?_⟩
    have hy : ((0 : ℝ), (-1 : ℝ)) ∈ y := by
      rw [Submodule.mem_span_singleton]
      exact ⟨-1, by simp⟩
    have hd : ((1 : ℝ), (1 : ℝ)) ∈ d := Submodule.mem_span_singleton_self _
    have := Submodule.add_mem_sup hy hd
    simpa using this
  rw [h, hxy, hxd, sup_bot_eq, Submodule.mem_bot] at hmem
  simp at hmem

/-! ## 6. The one I as a limit -/

/-- The reader's records n/(n + 1) tend to 1. -/
theorem sat_tendsto_one : Tendsto Words.sat atTop (𝓝 1) := by
  have h := tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1
  have hs : Words.sat = fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1) := rfl
  rw [hs]
  exact h

/-- 1 is their least upper bound. -/
theorem one_is_lub : IsLUB (Set.range Words.sat) 1 := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact (Words.sat_lt_one k).le
  · intro b hb
    exact le_of_tendsto' sat_tendsto_one (fun k => hb ⟨k, rfl⟩)

/-- And they never reach it. -/
theorem one_not_reached : (1 : ℝ) ∉ Set.range Words.sat := by
  rintro ⟨k, hk⟩
  exact (Words.sat_lt_one k).ne hk

end Physics
