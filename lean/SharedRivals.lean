import Mathlib
import Return
import Rivals
import Confinite
import NetHome
import NetFates

/-!
# Shared hold together with rivals

The app's "shared hold κᵣ" setting (restoration along "we" links, PR 192) can be turned on
together with rivals (κ), rehearsal (ρ) and the "we" coupling (ω). Then the app runs, for
every cell i (`_simulate_shared` in dynamics.py, with r i j = 1 when j is a rival of i,
w i j = m i j = 1 when i and j are linked by a "we"):

  dC_i/dt = α A_i C_i (1 − C_i − κ Σ_j r i j C_j) − γ E_i C_i + κᵣ Σ_j m i j (C_j − C_i)
  dE_i/dt = −(β λ + ρ C_i) E_i + δ (1 − A_i)(1 − E_i) E_i
  dA_i/dt = η (1 − (E_i − C_i)⁺ − A_i) + ω Σ_j w i j (A_j − A_i)

Proved here, for these exact equations, with every part on at once:

* **Same equations** (`srC_eq`, `shared_off`, `rivals_off`, `path_off`): with κᵣ = 0 this is
  `Rivals.lean`'s system; with no rivals, ρ = 0 and ω = 0 it is `Confinite.lean`'s network.
* **The cube is never left** (`sr_walls`): from any start in [0, 1]³ every C, E and A stays
  in [0, 1] for good, any constants ≥ 0, any rivals, links and strengths. So the app's
  clamping to [0, 1] never changes a value (`clamp_inside`). A general tool for this:
  `lin_nonneg` (quantities pushed up by their own size and by others' sizes stay ≥ 0).
* **Living, lost, revived** (`sr_alive_after`, `sr_link_pos`, `sr_reach_pos`,
  `sr_lost_group`): rivals never make a self hit 0 in finite time; a cell linked by a chain
  of links to a living one is alive at every moment after the start, even if a rival holds
  it down; a group that starts at 0 with no links out stays at exactly 0 for good.
* **Above δ/4 every outside word and every wound fades** (`sr_fade`): with rehearsal, the
  "we" coupling and rivals on, every E_i and 1 − A_i stay below M e^(−s t).
* **Order** (`order_free`, `rival_step`, `order_broken`): a cell with no rivals keeps
  Kamke's order; for a rival j the exact effect of raising C_j by h on i's rate is
  (κᵣ m i j − α κ r i j A_i C_i) h, so the order breaks exactly where rivalry outweighs the
  shared hold.
* **Two rivals never both come home** (`rivals_not_both_home`, `rivals_never_both_asis`,
  `rivals_not_both_home_above`): at any force two rivals never both reach Asis, and above δ/4
  they cannot even both end near C = 1, whatever the links.
* **Rests** (`asis_rate`, `asis_rest_iff`, `link_revives`): the whole network at Asis is at
  rest exactly when no cell has rivals; a gone rival linked to a living one is pushed back
  up at once, so `Rivals.winner_rest` is not a rest once the two are linked.
* **Two linked rivals** (`pair_rest`, `pair_expand`, `pair_charpoly`, `pair_rates`,
  `pair_stable_iff`, `pair_app`): they rest together at C = 1/(1 + κ) each, and that shared
  rest attracts (both hold rates negative) exactly when 2 κᵣ μ (1 + κ) > α (κ − 1); at the
  app's α = 5, κ = 2 and links of weight 1, exactly when κᵣ > 5/6. Below that the shared
  hold no longer makes them equal: one leads, but the linked loser is never lost.
* **Groups free of rivals keep all of `NetFates.lean`** (`free_path`, `free_three_fates_above`,
  `free_three_fates_at_lc`): a group of cells none of which has a rival, with no links
  out of it, is exactly a network of `Confinite.lean` (at the app's ρ = 0, ω = 0), whatever
  the rivals elsewhere do. So each of its cells is lost, comes home, or is held back, at
  every force above λc, and at λc when α > γ.
-/

namespace SharedRivals

open Real Finset Return Confinite

variable {n : ℕ}

/-! ## 1. The equations the app runs -/

/-- dC/dt with rivals and the shared hold on together. -/
def srC (α γ κ κr : ℝ) (r m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ) (i : Fin n) : ℝ :=
  Rivals.rivC α γ κ r C E A i + restore κr m C i

/-- C, E, A follow the combined equations from time 0 on. -/
def SRPath (α β γ δ η lam κ ρ ω κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) : Prop :=
  ∀ i t, 0 ≤ t →
    HasDerivAt (C i)
      (srC α γ κ κr r m (fun j => C j t) (fun j => E j t) (fun j => A j t) i) t ∧
    HasDerivAt (E i)
      (Rivals.rivE β δ lam ρ (fun j => C j t) (fun j => E j t) (fun j => A j t) i) t ∧
    HasDerivAt (A i)
      (Rivals.rivA η ω w (fun j => C j t) (fun j => E j t) (fun j => A j t) i) t

/-- A weighted sum of differences, split. -/
theorem sum_split (m x : Fin n → ℝ) (y : ℝ) :
    ∑ j, m j * (x j - y) = ∑ j, m j * x j - (∑ j, m j) * y := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The hold's rate written out: its own growth, the rivals' crowding and the shared hold. -/
theorem srC_eq (α γ κ κr : ℝ) (r m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ) (i : Fin n) :
    srC α γ κ κr r m C E A i
      = C i * (α * A i * (1 - C i - κ * ∑ j, r i j * C j) - γ * E i)
        + κr * ∑ j, m i j * C j - κr * (∑ j, m i j) * C i := by
  simp only [srC, Rivals.rivC, Rivals.pairC, restore]
  rw [sum_split]
  ring

/-- The outside word's rate written out. -/
theorem rivE_eq (β δ lam ρ : ℝ) (C E A : Fin n → ℝ) (i : Fin n) :
    Rivals.rivE β δ lam ρ C E A i
      = E i * (-(β * lam + ρ * C i) + δ * (1 - A i) * (1 - E i)) := by
  simp only [Rivals.rivE, Rivals.rehE]
  ring

/-- Wholeness's rate written out. -/
theorem rivA_eq (η ω : ℝ) (w : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ) (i : Fin n) :
    Rivals.rivA η ω w C E A i
      = η * (1 - max (E i - C i) 0) - (η + ω * ∑ j, w i j) * A i + ω * ∑ j, w i j * A j := by
  simp only [Rivals.rivA]
  rw [sum_split]
  ring

/-- With the shared hold off, the app runs `Rivals.lean`'s equation. -/
theorem shared_off (α γ κ : ℝ) (r m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ) (i : Fin n) :
    srC α γ κ 0 r m C E A i = Rivals.rivC α γ κ r C E A i := by
  simp only [srC, restore, zero_mul, add_zero]

/-- With no rivals named for a cell, it follows `Confinite.lean`'s hold equation. -/
theorem rivals_off (α γ κ κr : ℝ) (r m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ) (i : Fin n)
    (h : ∀ j, r i j = 0) : srC α γ κ κr r m C E A i = netC α γ κr m C E A i := by
  simp only [srC, netC, Rivals.rivals_none α γ κ r C E A i h, exoC]

/-- With no rivals, ρ = 0 and ω = 0, a path of the app's equations is a path of
`Confinite.lean`'s network: everything proved there holds for it. -/
theorem path_off (α β γ δ η lam κ κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hr : ∀ i j, r i j = 0)
    (hP : SRPath α β γ δ η lam κ 0 0 κr r w m C E A) :
    NetPath α β γ δ η lam κr m C E A := by
  intro i t ht
  obtain ⟨h1, h2, h3⟩ := hP i t ht
  obtain ⟨_, hE, hA⟩ := Rivals.together_off α β γ δ η lam r w (fun j => C j t)
    (fun j => E j t) (fun j => A j t) i
  refine ⟨?_, ?_, ?_⟩
  · rw [← rivals_off α γ κ κr r m _ _ _ i (hr i)]
    exact h1
  · have he : exoE β δ lam (E i t) (A i t)
        = Rivals.rivE β δ lam 0 (fun j => C j t) (fun j => E j t) (fun j => A j t) i := by
      rw [hE, exoE]
    rw [he]
    exact h2
  · have ha : exoA η (C i t) (E i t) (A i t)
        = Rivals.rivA η 0 w (fun j => C j t) (fun j => E j t) (fun j => A j t) i := by
      rw [hA, exoA]
    rw [ha]
    exact h3

/-- The app clamps C and A to [0, 1] before using them; inside the cube that changes
nothing, and `sr_walls` proves paths never leave the cube. -/
theorem clamp_inside (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : min (max x 0) 1 = x := by
  rw [max_eq_left h0, min_eq_left h1]

/-! ## 2. Rests -/

/-- At Asis (every C = 1, E = 0, A = 1) a cell's hold moves at rate −α κ Σ_j r i j:
its rivals crowd it, and the shared hold adds nothing. -/
theorem asis_rate (α γ κ κr : ℝ) (r m : Fin n → Fin n → ℝ) (i : Fin n) :
    srC α γ κ κr r m (fun _ => 1) (fun _ => 0) (fun _ => 1) i = -(α * κ * ∑ j, r i j) := by
  rw [srC_eq]
  simp only [mul_one, sub_self]
  ring

/-- So Asis is a rest for a cell exactly when it has no rivals (α, κ > 0). -/
theorem asis_rest_iff (α γ κ κr : ℝ) (hα : 0 < α) (hκ : 0 < κ) (r m : Fin n → Fin n → ℝ)
    (hr : ∀ i j, 0 ≤ r i j) (i : Fin n) :
    srC α γ κ κr r m (fun _ => 1) (fun _ => 0) (fun _ => 1) i = 0 ↔ ∀ j, r i j = 0 := by
  rw [asis_rate]
  constructor
  · intro h j
    have hs : ∑ j, r i j = 0 := by
      have hακ : α * κ ≠ 0 := (mul_pos hα hκ).ne'
      have : α * κ * ∑ j, r i j = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hακ
      · exact h'
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hr i j)).1 hs j (Finset.mem_univ j)
  · intro h
    simp [h]

/-- A gone cell linked to a living one is pushed up at once, rivals or not. So the
winner-takes-all rest of `Rivals.winner_rest` is not a rest once winner and loser share
a link. -/
theorem link_revives (α γ κ κr : ℝ) (hκr : 0 < κr) (r m : Fin n → Fin n → ℝ)
    (hm : ∀ i j, 0 ≤ m i j) (C E A : Fin n → ℝ) (hC : ∀ j, 0 ≤ C j) (i j : Fin n)
    (hi : C i = 0) (hmij : 0 < m i j) (hj : 0 < C j) :
    0 < srC α γ κ κr r m C E A i := by
  rw [srC_eq, hi]
  have h : m i j * C j ≤ ∑ k, m i k * C k :=
    Finset.single_le_sum (f := fun k => m i k * C k) (fun k _ => mul_nonneg (hm i k) (hC k))
      (Finset.mem_univ j)
  have := mul_pos hmij hj
  nlinarith [mul_pos hκr this]

/-! ### Two linked rivals -/

/-- Two cells, each the other's rival. -/
def pr : Fin 2 → Fin 2 → ℝ := fun a b => if a = b then 0 else 1

/-- Two cells linked both ways with weight μ. -/
def pm (μ : ℝ) : Fin 2 → Fin 2 → ℝ := fun a b => if a = b then 0 else μ

/-- They rest together at C = c each, with c (1 + κ) = 1, E = 0, A = 1 (any ρ, ω, w). -/
theorem pair_rest (α β γ δ η lam κ ρ ω κr μ c : ℝ) (w : Fin 2 → Fin 2 → ℝ)
    (hκ : 0 ≤ κ) (hc : c * (1 + κ) = 1) (i : Fin 2) :
    srC α γ κ κr pr (pm μ) (fun _ => c) (fun _ => 0) (fun _ => 1) i = 0 ∧
    Rivals.rivE β δ lam ρ (fun _ => c) (fun _ => 0) (fun _ => 1) i = 0 ∧
    Rivals.rivA η ω w (fun _ => c) (fun _ => 0) (fun _ => 1) i = 0 := by
  have hc0 : 0 < c := by
    by_contra h
    push Not at h
    nlinarith
  have hsum : ∀ a : Fin 2, ∑ j, pr a j * c = c := by
    intro a
    fin_cases a <;> simp [pr, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · simp only [srC, Rivals.rivC, Rivals.pairC, restore, sub_self, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [hsum i]
    linear_combination (-(α * c)) * hc
  · simp only [Rivals.rivE, Rivals.rehE]
    ring
  · simp only [Rivals.rivA, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    have : max (0 - c) 0 = 0 := max_eq_right (by linarith)
    rw [this]
    ring

/-- Around the shared rest, with E = 0 and A = 1: cell 0's hold rate is a straight-line
part plus a square part (exactly). -/
theorem pair_expand (α γ κ κr μ c u v : ℝ) (hc : c * (1 + κ) = 1) :
    srC α γ κ κr pr (pm μ) ![c + u, c + v] (fun _ => 0) (fun _ => 1) 0
      = (-(α * c) - κr * μ) * u + (-(α * κ * c) + κr * μ) * v - α * u * (u + κ * v) := by
  simp only [srC, Rivals.rivC, Rivals.pairC, restore]
  simp [pr, pm, Fin.sum_univ_two]
  linear_combination (-(α * (c + u))) * hc

/-- The holds' straight-line part at the shared rest. -/
def pairJ (α κ κr μ c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(α * c) - κr * μ, -(α * κ * c) + κr * μ; -(α * κ * c) + κr * μ, -(α * c) - κr * μ]

/-- Its rates are a + b and a − b, with a the diagonal and b the off-diagonal entry. -/
theorem pair_charpoly (α κ κr μ c x : ℝ) :
    (pairJ α κ κr μ c - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det
      = ((-(α * c) - κr * μ) + (-(α * κ * c) + κr * μ) - x)
        * ((-(α * c) - κr * μ) - (-(α * κ * c) + κr * μ) - x) := by
  rw [Matrix.det_fin_two]
  simp [pairJ, Matrix.sub_apply, Matrix.smul_apply]
  ring

/-- The two rates: −α (moving together, always pulled back) and α c (κ − 1) − 2 κᵣ μ
(moving apart). -/
theorem pair_rates (α κ κr μ c : ℝ) (hc : c * (1 + κ) = 1) :
    (-(α * c) - κr * μ) + (-(α * κ * c) + κr * μ) = -α ∧
    (-(α * c) - κr * μ) - (-(α * κ * c) + κr * μ) = α * c * (κ - 1) - 2 * (κr * μ) := by
  constructor
  · linear_combination (-α) * hc
  · ring

/-- The shared rest attracts (both hold rates negative) exactly when
2 κᵣ μ (1 + κ) > α (κ − 1). -/
theorem pair_stable_iff (α κ κr μ c : ℝ) (hα : 0 < α) (hκ : 0 ≤ κ) (hc : c * (1 + κ) = 1) :
    ((-(α * c) - κr * μ) + (-(α * κ * c) + κr * μ) < 0 ∧
      (-(α * c) - κr * μ) - (-(α * κ * c) + κr * μ) < 0)
      ↔ α * (κ - 1) < 2 * (κr * μ) * (1 + κ) := by
  obtain ⟨h1, h2⟩ := pair_rates α κ κr μ c hc
  rw [h1, h2]
  have h1κ : 0 < 1 + κ := by linarith
  have hkey : (α * c * (κ - 1) - 2 * (κr * μ)) * (1 + κ)
      = α * (κ - 1) - 2 * (κr * μ) * (1 + κ) := by
    linear_combination (α * (κ - 1)) * hc
  constructor
  · rintro ⟨_, h⟩
    nlinarith [mul_neg_of_neg_of_pos h h1κ]
  · intro h
    refine ⟨by linarith, ?_⟩
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hn h1κ.le]

/-- At the app's α = 5 and κ = 2, with links of weight 1: the shared rest at C = 1/3
attracts exactly when κᵣ > 5/6. -/
theorem pair_app (κr : ℝ) :
    ((-(5 * (1 / 3 : ℝ)) - κr * 1) + (-(5 * 2 * (1 / 3 : ℝ)) + κr * 1) < 0 ∧
      (-(5 * (1 / 3 : ℝ)) - κr * 1) - (-(5 * 2 * (1 / 3 : ℝ)) + κr * 1) < 0)
      ↔ 5 / 6 < κr := by
  rw [pair_stable_iff 5 2 κr 1 (1 / 3) (by norm_num) (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

/-! ## 3. Order -/

/-- A cell with no rivals keeps Kamke's order (C up): higher holds elsewhere never lower
its rate. -/
theorem order_free (α γ κ κr : ℝ) (hκr : 0 ≤ κr) (r m : Fin n → Fin n → ℝ)
    (hm : ∀ i j, 0 ≤ m i j) (C C' E A : Fin n → ℝ) (i : Fin n) (hr : ∀ j, r i j = 0)
    (hle : ∀ j, C j ≤ C' j) (heq : C i = C' i) :
    srC α γ κ κr r m C E A i ≤ srC α γ κ κr r m C' E A i := by
  rw [rivals_off α γ κ κr r m C E A i hr, rivals_off α γ κ κr r m C' E A i hr]
  exact netC_cooperative α γ κr hκr m hm C C' E A i hle heq

/-- The exact effect of raising another cell's hold by h on cell i's rate:
(κᵣ m i j − α κ r i j A_i C_i) h. -/
theorem rival_step (α γ κ κr : ℝ) (r m : Fin n → Fin n → ℝ) (C C' E A : Fin n → ℝ)
    (i j : Fin n) (hij : j ≠ i) (h : ℝ) (hj : C' j = C j + h)
    (hk : ∀ k, k ≠ j → C' k = C k) :
    srC α γ κ κr r m C' E A i - srC α γ κ κr r m C E A i
      = (κr * m i j - α * κ * r i j * A i * C i) * h := by
  have hi : C' i = C i := hk i hij.symm
  have hd : ∀ (f : Fin n → ℝ), ∑ k, f k * C' k = ∑ k, f k * C k + f j * h := by
    intro f
    have : ∑ k, f k * C' k - ∑ k, f k * C k = f j * h := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j]
      · rw [hj]; ring
      · intro k _ hkj
        rw [hk k hkj]; ring
      · intro hn
        exact absurd (Finset.mem_univ j) hn
    linarith
  rw [srC_eq, srC_eq, hd (r i), hd (m i), hi]
  ring

/-- So rivals break the order exactly where rivalry outweighs the shared hold: if
α κ r i j A_i C_i > κᵣ m i j, a higher hold of j strictly lowers i's rate. -/
theorem order_broken (α γ κ κr : ℝ) (r m : Fin n → Fin n → ℝ) (C C' E A : Fin n → ℝ)
    (i j : Fin n) (hij : j ≠ i) (h : ℝ) (hh : 0 < h) (hj : C' j = C j + h)
    (hk : ∀ k, k ≠ j → C' k = C k) (hwin : κr * m i j < α * κ * r i j * A i * C i) :
    srC α γ κ κr r m C' E A i < srC α γ κ κr r m C E A i := by
  have := rival_step α γ κ κr r m C C' E A i j hij h hj hk
  nlinarith [mul_pos (sub_pos.2 hwin) hh]

/-! ## 4. The cube is never left -/

/-- Quantities g_i pushed up by their own size (any continuous rate q_i) and by the others'
sizes (weights c i j ≥ 0) stay at least 0 when they start there. (Each is lifted by
ε e^(K t), with K above every q_i + Σ_j c i j up to the time asked about.) -/
theorem lin_nonneg (g g' q : Fin n → ℝ → ℝ) (c : Fin n → Fin n → ℝ)
    (hd : ∀ i t, 0 ≤ t → HasDerivAt (g i) (g' i t) t)
    (hq : ∀ i, ContinuousOn (q i) (Set.Ici 0)) (hc : ∀ i j, 0 ≤ c i j)
    (hge : ∀ i t, 0 ≤ t → q i t * g i t + ∑ j, c i j * g j t ≤ g' i t)
    (h0 : ∀ i, 0 ≤ g i 0) : ∀ i t, 0 ≤ t → 0 ≤ g i t := by
  have hgc : ∀ i, ContinuousOn (g i) (Set.Ici 0) :=
    fun i t ht => (hd i t ht).continuousAt.continuousWithinAt
  intro i t1 ht1
  have hb : ∀ k, ∃ B : ℝ, ∀ x ∈ Set.Icc 0 t1, ‖q k x‖ ≤ B := fun k =>
    isCompact_Icc.exists_bound_of_continuousOn ((hq k).mono Set.Icc_subset_Ici_self)
  choose B hB using hb
  obtain ⟨K, hK⟩ : ∃ y : ℝ, y = ∑ k, |B k| + ∑ k, ∑ j, c k j := ⟨_, rfl⟩
  have hqK : ∀ k x, x ∈ Set.Icc 0 t1 → q k x + ∑ j, c k j ≤ K := by
    intro k x hx
    have h1 := hB k x hx
    rw [Real.norm_eq_abs] at h1
    have h2 : |B k| ≤ ∑ k, |B k| :=
      Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
    have h3 : ∑ j, c k j ≤ ∑ k, ∑ j, c k j :=
      Finset.single_le_sum (f := fun k => ∑ j, c k j)
        (fun k _ => Finset.sum_nonneg (fun j _ => hc k j)) (Finset.mem_univ k)
    rw [hK]
    linarith [le_abs_self (q k x), le_abs_self (B k)]
  by_contra hneg
  push Not at hneg
  obtain ⟨ε, hεdef⟩ : ∃ y : ℝ, y = -g i t1 / 2 * exp (-(K * t1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεdef]
    exact mul_pos (by linarith) (exp_pos _)
  have hεe : ε * exp (K * t1) = -g i t1 / 2 := by
    rw [hεdef, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hlin : ∀ s, HasDerivAt (fun x => K * x) K s := fun s => by
    simpa using (hasDerivAt_id s).const_mul K
  have hexpK : ∀ s, HasDerivAt (fun x => ε * exp (K * x)) (ε * (exp (K * s) * K)) s :=
    fun s => ((hlin s).exp).const_mul ε
  have hstart : ∀ k, 0 < g k 0 + ε * exp (K * 0) := fun k => by
    simp only [mul_zero, exp_zero, mul_one]
    linarith [h0 k]
  have hpos := first_exitN_upto (fun k s => g k s + ε * exp (K * s)) t1 ht1
    (fun k => (hgc k).add (by fun_prop)) hstart ?_ i
  · have h : 0 < g i t1 + ε * exp (K * t1) := hpos
    linarith
  intro τ hτ hτt hall k
  refine stays_pos_upto (fun s => g k s + ε * exp (K * s))
    (fun s => g' k s + ε * (exp (K * s) * K)) (q k) τ hτ
    (fun s hs => (hd k s hs).add (hexpK s)) (hq k) (fun s hs hsτ => ?_) (hstart k)
  have hqs := hqK k s ⟨hs, hsτ.trans hτt⟩
  have hg := hge k s hs
  have hsum : 0 ≤ ∑ j, c k j * (g j s + ε * exp (K * s)) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hc k j) (hall s hs hsτ j))
  have hsplit : ∑ j, c k j * (g j s + ε * exp (K * s))
      = ∑ j, c k j * g j s + (∑ j, c k j) * (ε * exp (K * s)) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hX : 0 ≤ ε * exp (K * s) * (K - (q k s + ∑ j, c k j)) :=
    mul_nonneg (mul_pos hε (exp_pos _)).le (by linarith)
  rw [hsplit] at hsum
  change q k s * (g k s + ε * exp (K * s)) ≤ g' k s + ε * (exp (K * s) * K)
  nlinarith

/-- **The cube is never left.** From any start in [0, 1]³, with rivals, rehearsal, the "we"
coupling and the shared hold all on (any strengths ≥ 0), every C, E and A stays in
[0, 1] for good. -/
theorem sr_walls (α β γ δ η lam κ ρ ω κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hω : 0 ≤ ω) (hκr : 0 ≤ κr) (hr : ∀ i j, 0 ≤ r i j)
    (hw : ∀ i j, 0 ≤ w i j) (hm : ∀ i j, 0 ≤ m i j)
    (hP : SRPath α β γ δ η lam κ ρ ω κr r w m C E A)
    (hC0 : ∀ i, 0 ≤ C i 0) (hC1 : ∀ i, C i 0 ≤ 1) (hE0 : ∀ i, 0 ≤ E i 0)
    (hE1 : ∀ i, E i 0 ≤ 1) (hA0 : ∀ i, 0 ≤ A i 0) (hA1 : ∀ i, A i 0 ≤ 1) :
    ∀ i t, 0 ≤ t →
      0 ≤ C i t ∧ C i t ≤ 1 ∧ 0 ≤ E i t ∧ E i t ≤ 1 ∧ 0 ≤ A i t ∧ A i t ≤ 1 := by
  have hCc : ∀ i, ContinuousOn (C i) (Set.Ici 0) :=
    fun i t ht => (hP i t ht).1.continuousAt.continuousWithinAt
  have hEc : ∀ i, ContinuousOn (E i) (Set.Ici 0) :=
    fun i t ht => (hP i t ht).2.1.continuousAt.continuousWithinAt
  have hAc : ∀ i, ContinuousOn (A i) (Set.Ici 0) :=
    fun i t ht => (hP i t ht).2.2.continuousAt.continuousWithinAt
  have hRc : ∀ i, ContinuousOn (fun s => ∑ j, r i j * C j s) (Set.Ici 0) := fun i =>
    continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul (hCc j))
  -- C ≥ 0
  have hCnn : ∀ i t, 0 ≤ t → 0 ≤ C i t := by
    refine lin_nonneg C
      (fun i t => srC α γ κ κr r m (fun j => C j t) (fun j => E j t) (fun j => A j t) i)
      (fun i s => α * A i s * (1 - C i s - κ * ∑ j, r i j * C j s) - γ * E i s
        - κr * ∑ j, m i j) (fun i j => κr * m i j) (fun i t ht => (hP i t ht).1)
      (fun i => ?_) (fun i j => mul_nonneg hκr (hm i j)) (fun i t _ => ?_) hC0
    · have := hAc i
      have := hCc i
      have := hEc i
      have := hRc i
      fun_prop
    · rw [srC_eq]
      have : ∑ j, κr * m i j * C j t = κr * ∑ j, m i j * C j t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [this]
      apply le_of_eq
      ring
  -- E ≥ 0
  have hEnn : ∀ i t, 0 ≤ t → 0 ≤ E i t := by
    refine lin_nonneg E
      (fun i t => Rivals.rivE β δ lam ρ (fun j => C j t) (fun j => E j t) (fun j => A j t) i)
      (fun i s => -(β * lam + ρ * C i s) + δ * (1 - A i s) * (1 - E i s)) (fun _ _ => 0)
      (fun i t ht => (hP i t ht).2.1) (fun i => ?_) (fun _ _ => le_rfl)
      (fun i t _ => ?_) hE0
    · have := hAc i
      have := hCc i
      have := hEc i
      fun_prop
    · rw [rivE_eq]
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      apply le_of_eq
      ring
  -- E ≤ 1
  have hE1t : ∀ i t, 0 ≤ t → 0 ≤ 1 - E i t := by
    refine lin_nonneg (fun i t => 1 - E i t)
      (fun i t => 0 - Rivals.rivE β δ lam ρ (fun j => C j t) (fun j => E j t)
        (fun j => A j t) i)
      (fun i s => -(δ * (1 - A i s) * E i s)) (fun _ _ => 0)
      (fun i t ht => (hasDerivAt_const t (1 : ℝ)).sub (hP i t ht).2.1) (fun i => ?_)
      (fun _ _ => le_rfl) (fun i t ht => ?_) (fun i => by linarith [hE1 i])
    · have := hAc i
      have := hEc i
      fun_prop
    · rw [rivE_eq]
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      have h1 : 0 ≤ (β * lam + ρ * C i t) * E i t :=
        mul_nonneg (by nlinarith [mul_nonneg hρ (hCnn i t ht)]) (hEnn i t ht)
      nlinarith
  -- A ≥ 0
  have hAnn : ∀ i t, 0 ≤ t → 0 ≤ A i t := by
    refine lin_nonneg A
      (fun i t => Rivals.rivA η ω w (fun j => C j t) (fun j => E j t) (fun j => A j t) i)
      (fun i _ => -(η + ω * ∑ j, w i j)) (fun i j => ω * w i j)
      (fun i t ht => (hP i t ht).2.2) (fun _ => continuousOn_const)
      (fun i j => mul_nonneg hω (hw i j)) (fun i t ht => ?_) hA0
    rw [rivA_eq]
    have hmx : max (E i t - C i t) 0 ≤ 1 :=
      max_le (by linarith [hE1t i t ht, hCnn i t ht]) zero_le_one
    have h1 : 0 ≤ η * (1 - max (E i t - C i t) 0) := mul_nonneg hη (by linarith)
    have : ∑ j, ω * w i j * A j t = ω * ∑ j, w i j * A j t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [this]
    linarith
  -- A ≤ 1
  have hA1t : ∀ i t, 0 ≤ t → 0 ≤ 1 - A i t := by
    refine lin_nonneg (fun i t => 1 - A i t)
      (fun i t => 0 - Rivals.rivA η ω w (fun j => C j t) (fun j => E j t)
        (fun j => A j t) i)
      (fun i _ => -(η + ω * ∑ j, w i j)) (fun i j => ω * w i j)
      (fun i t ht => (hasDerivAt_const t (1 : ℝ)).sub (hP i t ht).2.2)
      (fun _ => continuousOn_const) (fun i j => mul_nonneg hω (hw i j)) (fun i t ht => ?_)
      (fun i => by linarith [hA1 i])
    rw [rivA_eq]
    have h1 : 0 ≤ η * max (E i t - C i t) 0 := mul_nonneg hη (le_max_right _ _)
    have h2 : ∑ j, ω * w i j * (1 - A j t) = ω * (∑ j, w i j) - ω * ∑ j, w i j * A j t := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h2]
    nlinarith
  -- C ≤ 1
  have hC1t : ∀ i t, 0 ≤ t → 0 ≤ 1 - C i t := by
    refine lin_nonneg (fun i t => 1 - C i t)
      (fun i t => 0 - srC α γ κ κr r m (fun j => C j t) (fun j => E j t)
        (fun j => A j t) i)
      (fun i s => -(α * A i s * C i s) - κr * ∑ j, m i j) (fun i j => κr * m i j)
      (fun i t ht => (hasDerivAt_const t (1 : ℝ)).sub (hP i t ht).1) (fun i => ?_)
      (fun i j => mul_nonneg hκr (hm i j)) (fun i t ht => ?_) (fun i => by linarith [hC1 i])
    · have := hAc i
      have := hCc i
      fun_prop
    · rw [srC_eq]
      have hR : 0 ≤ ∑ j, r i j * C j t :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (hr i j) (hCnn j t ht))
      have h1 : 0 ≤ α * A i t * C i t * κ * ∑ j, r i j * C j t :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα (hAnn i t ht)) (hCnn i t ht)) hκ) hR
      have h2 : 0 ≤ γ * E i t * C i t :=
        mul_nonneg (mul_nonneg hγ (hEnn i t ht)) (hCnn i t ht)
      have h3 : ∑ j, κr * m i j * (1 - C j t)
          = κr * (∑ j, m i j) - κr * ∑ j, m i j * C j t := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [h3]
      nlinarith
  intro i t ht
  exact ⟨hCnn i t ht, by linarith [hC1t i t ht], hEnn i t ht, by linarith [hE1t i t ht],
    hAnn i t ht, by linarith [hA1t i t ht]⟩

/-! ## 5. Living, lost, revived -/

/-- A hold above 0 at some time stays above 0 from then on: rivals can crowd a self but
never drive it to 0 in finite time. -/
theorem sr_alive_after (α β γ δ η lam κ ρ ω κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hκr : 0 ≤ κr) (hm : ∀ i j, 0 ≤ m i j)
    (hP : SRPath α β γ δ η lam κ ρ ω κr r w m C E A)
    (hnn : ∀ i t, 0 ≤ t → 0 ≤ C i t) (i : Fin n) (s0 : ℝ) (hs0 : 0 ≤ s0)
    (hpos : 0 < C i s0) : ∀ t, s0 ≤ t → 0 < C i t := by
  have hc : ∀ k, ContinuousOn (fun u => C k (u + s0)) (Set.Ici 0) := fun k u hu =>
    ((hP k (u + s0) (by simp only [Set.mem_Ici] at hu; linarith)).1.comp_add_const u
      s0).continuousAt.continuousWithinAt
  have hEs : ContinuousOn (fun u => E i (u + s0)) (Set.Ici 0) := fun u hu =>
    ((hP i (u + s0) (by simp only [Set.mem_Ici] at hu; linarith)).2.1.comp_add_const u
      s0).continuousAt.continuousWithinAt
  have hAs : ContinuousOn (fun u => A i (u + s0)) (Set.Ici 0) := fun u hu =>
    ((hP i (u + s0) (by simp only [Set.mem_Ici] at hu; linarith)).2.2.comp_add_const u
      s0).continuousAt.continuousWithinAt
  have hR : ContinuousOn (fun u => ∑ j, r i j * C j (u + s0)) (Set.Ici 0) :=
    continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul (hc j))
  have hCi := hc i
  intro t ht
  have h := stays_pos_upto (fun u => C i (u + s0))
    (fun u => srC α γ κ κr r m (fun j => C j (u + s0)) (fun j => E j (u + s0))
      (fun j => A j (u + s0)) i)
    (fun u => α * A i (u + s0) * (1 - C i (u + s0) - κ * ∑ j, r i j * C j (u + s0))
      - γ * E i (u + s0) - κr * ∑ j, m i j)
    (t - s0) (by linarith)
    (fun u hu => (hP i (u + s0) (by linarith)).1.comp_add_const u s0)
    ((((continuousOn_const.mul hAs).mul ((continuousOn_const.sub hCi).sub
      (continuousOn_const.mul hR))).sub (continuousOn_const.mul hEs)).sub continuousOn_const)
    (fun u hu _ => ?_) (show 0 < C i (0 + s0) by rw [zero_add]; exact hpos)
  · have h' : 0 < C i (t - s0 + s0) := h
    rw [sub_add_cancel] at h'
    exact h'
  rw [srC_eq]
  have hnn' : 0 ≤ κr * ∑ j, m i j * C j (u + s0) :=
    mul_nonneg hκr (Finset.sum_nonneg (fun j _ => mul_nonneg (hm i j) (hnn j _ (by linarith))))
  nlinarith [hnn']

/-- A cell linked to one that is alive at every moment after the start is alive at every
moment after the start too, rivals or not. -/
theorem sr_link_pos (α β γ δ η lam κ ρ ω κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hκr : 0 < κr) (hm : ∀ i j, 0 ≤ m i j)
    (hP : SRPath α β γ δ η lam κ ρ ω κr r w m C E A)
    (hnn : ∀ i t, 0 ≤ t → 0 ≤ C i t) (i j : Fin n) (hmij : 0 < m i j)
    (hj : ∀ t, 0 < t → 0 < C j t) : ∀ t, 0 < t → 0 < C i t := by
  intro t ht
  by_contra hcon
  push Not at hcon
  have hzero : ∀ s, 0 ≤ s → s ≤ t → C i s = 0 := by
    intro s hs hst
    rcases (hnn i s hs).lt_or_eq with h | h
    · exact absurd (sr_alive_after α β γ δ η lam κ ρ ω κr r w m C E A hκr.le hm hP hnn i s hs
        h t hst) (not_lt.2 hcon)
    · exact h.symm
  have hs : 0 < t / 2 := by linarith
  have hev : C i =ᶠ[nhds (t / 2)] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hs (by linarith : t / 2 < t)] with x hx
    exact hzero x hx.1.le hx.2.le
  have hd0 : HasDerivAt (C i) 0 (t / 2) :=
    (hasDerivAt_const (t / 2) (0 : ℝ)).congr_of_eventuallyEq hev
  have heq := (hP i (t / 2) hs.le).1.unique hd0
  have hrev := link_revives α γ κ κr hκr r m hm (fun k => C k (t / 2)) (fun k => E k (t / 2))
    (fun k => A k (t / 2)) (fun k => hnn k (t / 2) hs.le) i j (hzero _ hs.le (by linarith))
    hmij (hj _ hs)
  linarith

/-- Along any chain of links to a cell alive at the start, every cell is alive at every
moment after the start. -/
theorem sr_reach_pos (α β γ δ η lam κ ρ ω κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hκr : 0 < κr) (hm : ∀ i j, 0 ≤ m i j)
    (hP : SRPath α β γ δ η lam κ ρ ω κr r w m C E A)
    (hnn : ∀ i t, 0 ≤ t → 0 ≤ C i t) (i j : Fin n)
    (hr : Relation.ReflTransGen (fun a b => 0 < m a b) i j) (hj : 0 < C j 0) :
    ∀ t, 0 < t → 0 < C i t := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact fun t ht =>
      sr_alive_after α β γ δ η lam κ ρ ω κr r w m C E A hκr.le hm hP hnn j 0 le_rfl hj t ht.le
  | head hac _ ih =>
    exact sr_link_pos α β γ δ η lam κ ρ ω κr r w m C E A hκr hm hP hnn _ _ hac ih

/-- A group whose holds all start at 0, with no links out of it (one-way links allowed),
keeps every hold at exactly 0 for good, rivals or not. -/
theorem sr_lost_group (α β γ δ η lam κ ρ ω κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκr : 0 ≤ κr)
    (hr : ∀ i j, 0 ≤ r i j) (hm : ∀ i j, 0 ≤ m i j)
    (hP : SRPath α β γ δ η lam κ ρ ω κr r w m C E A)
    (hwall : ∀ i t, 0 ≤ t → 0 ≤ C i t ∧ C i t ≤ 1 ∧ 0 ≤ E i t ∧ 0 ≤ A i t ∧ A i t ≤ 1)
    (S : Finset (Fin n)) (hcl : ∀ i ∈ S, ∀ j, j ∉ S → m i j = 0)
    (hlost : ∀ i ∈ S, C i 0 = 0) : ∀ i ∈ S, ∀ t, 0 ≤ t → C i t = 0 := by
  obtain ⟨K, hK⟩ : ∃ y : ℝ, y = α + κr * ∑ i, ∑ j, m i j := ⟨_, rfl⟩
  have hV : ∀ t, 0 ≤ t → HasDerivAt (fun t => ∑ i ∈ S, C i t)
      (∑ i ∈ S, srC α γ κ κr r m (fun j => C j t) (fun j => E j t) (fun j => A j t) i) t :=
    fun t ht => HasDerivAt.fun_sum (fun i _ => (hP i t ht).1)
  have hneg : ∀ t, 0 ≤ t → 0 ≤ -(∑ i ∈ S, C i t) := by
    intro t ht
    refine stays_nonneg (fun t => -(∑ i ∈ S, C i t))
      (fun t => -(∑ i ∈ S, srC α γ κ κr r m (fun j => C j t) (fun j => E j t)
        (fun j => A j t) i))
      (fun _ => K) (fun t ht => (hV t ht).neg) continuousOn_const (fun s hs => ?_) ?_ t ht
    · -- each rate is at most α C_i + κᵣ Σ_{j ∈ S} m i j C_j, and each C_j ≤ the total
      have hVnn : 0 ≤ ∑ i ∈ S, C i s := Finset.sum_nonneg (fun i _ => (hwall i s hs).1)
      have hle : ∀ i ∈ S, srC α γ κ κr r m (fun j => C j s) (fun j => E j s)
          (fun j => A j s) i ≤ α * C i s + κr * (∑ j, m i j) * ∑ k ∈ S, C k s := by
        intro i hi
        obtain ⟨hCi, _, hEi, hAi, hA1i⟩ := hwall i s hs
        rw [srC_eq]
        have hR : 0 ≤ ∑ j, r i j * C j s :=
          Finset.sum_nonneg (fun j _ => mul_nonneg (hr i j) (hwall j s hs).1)
        have hin : ∑ j, m i j * C j s ≤ (∑ j, m i j) * ∑ k ∈ S, C k s := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum (fun j _ => ?_)
          by_cases hj : j ∈ S
          · exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun k => C k s) (fun k _ => (hwall k s hs).1) hj)
              (hm i j)
          · rw [hcl i hi j hj, zero_mul, zero_mul]
        have h1 : C i s * (α * A i s * (1 - C i s - κ * ∑ j, r i j * C j s) - γ * E i s)
            ≤ α * C i s := by
          have : α * A i s * (1 - C i s - κ * ∑ j, r i j * C j s) - γ * E i s ≤ α := by
            have hx : 1 - C i s - κ * ∑ j, r i j * C j s ≤ 1 := by
              nlinarith [mul_nonneg hκ hR]
            nlinarith [mul_nonneg hα hAi, mul_nonneg hγ hEi,
              mul_le_mul_of_nonneg_left hx (mul_nonneg hα hAi), mul_nonneg hα (sub_nonneg.2 hA1i)]
          nlinarith [mul_le_mul_of_nonneg_left this hCi]
        have h2 : 0 ≤ κr * (∑ j, m i j) * C i s :=
          mul_nonneg (mul_nonneg hκr (Finset.sum_nonneg (fun j _ => hm i j))) hCi
        nlinarith [mul_le_mul_of_nonneg_left hin hκr]
      have hsum := Finset.sum_le_sum hle
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
      have hmS : ∑ i ∈ S, ∑ j, m i j ≤ ∑ i, ∑ j, m i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun i _ _ => Finset.sum_nonneg (fun j _ => hm i j))
      have h3 : κr * (∑ i ∈ S, ∑ j, m i j) * ∑ k ∈ S, C k s
          ≤ κr * (∑ i, ∑ j, m i j) * ∑ k ∈ S, C k s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmS hκr) hVnn
      change K * -(∑ i ∈ S, C i s) ≤ -(∑ i ∈ S, srC α γ κ κr r m (fun j => C j s)
        (fun j => E j s) (fun j => A j s) i)
      rw [hK]
      nlinarith
    · rw [Finset.sum_eq_zero hlost]
      norm_num
  intro i hi t ht
  have hsum0 : ∑ k ∈ S, C k t = 0 :=
    le_antisymm (by linarith [hneg t ht])
      (Finset.sum_nonneg (fun k _ => (hwall k t ht).1))
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => (hwall k t ht).1)).1 hsum0 i hi

/-! ## 6. Above δ/4 every outside word and wound fades -/

/-- **Theorem 3's first half with everything on.** For βλ > δ/4, with rivals, rehearsal,
the "we" coupling and the shared hold, every outside word and every wound fades at one
rate: E_i(t) and 1 − A_i(t) stay below M e^(−s t). -/
theorem sr_fade (α β γ δ η lam κ ρ ω κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hδ : 0 ≤ δ) (hη : 0 < η) (hρ : 0 ≤ ρ) (hω : 0 ≤ ω)
    (hw : ∀ i j, 0 ≤ w i j) (hq : δ / 4 < β * lam)
    (hP : SRPath α β γ δ η lam κ ρ ω κr r w m C E A)
    (hwall : ∀ i t, 0 ≤ t →
      0 ≤ C i t ∧ C i t ≤ 1 ∧ 0 ≤ E i t ∧ E i t ≤ 1 ∧ 0 ≤ A i t ∧ A i t ≤ 1) :
    ∃ s M : ℝ, 0 < s ∧ 0 ≤ M ∧ ∀ i t, 0 ≤ t →
      1 - A i t < M * exp (-s * t) ∧ E i t < M * exp (-s * t) := by
  -- the quarter box of Return.global_quarter: k with δ k < 4βλ − δ, x = ηk/(1 + k)
  have hD : 0 < 4 * (β * lam) - δ := by linarith
  have h2d : 0 < 2 * δ + 2 := by linarith
  obtain ⟨k, hkid, hk0⟩ : ∃ y : ℝ, (2 * δ + 2) * y = 4 * (β * lam) - δ ∧ 0 < y :=
    ⟨(4 * (β * lam) - δ) / (2 * δ + 2), mul_div_cancel₀ _ h2d.ne', div_pos hD h2d⟩
  have hδk : 0 ≤ δ * k := mul_nonneg hδ hk0.le
  have hR : 0 < β * lam - δ * (1 + k) / 4 := by nlinarith
  have h1k : 0 < 1 + k := by linarith
  obtain ⟨x, hxid, hx0⟩ : ∃ y : ℝ, (1 + k) * y = η * k ∧ 0 < y :=
    ⟨η * k / (1 + k), mul_div_cancel₀ _ h1k.ne', div_pos (mul_pos hη hk0) h1k⟩
  obtain ⟨s, hs⟩ : ∃ y : ℝ, y = min (x / 2) ((β * lam - δ * (1 + k) / 4) / 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact lt_min (by linarith) (by linarith)
  have hsx : s < x := by rw [hs]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsR : s < β * lam - δ * (1 + k) / 4 := by
    rw [hs]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨M, hM⟩ : ∃ y : ℝ, y = 2 + k := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hM]; linarith
  have hlin : ∀ t, HasDerivAt (fun x => -s * x) (-s) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (-s)
  have hexp : ∀ t, HasDerivAt (fun x => M * exp (-s * x)) (M * (exp (-s * t) * -s)) t :=
    fun t => ((hlin t).exp).const_mul M
  -- margins: X − (1 − A_i) and X − (1 + k) E_i, with X = M e^(−s t)
  let g : Fin n ⊕ Fin n → ℝ → ℝ :=
    Sum.elim (fun i t => M * exp (-s * t) - (1 - A i t))
      (fun i t => M * exp (-s * t) - (1 + k) * E i t)
  let g' : Fin n ⊕ Fin n → ℝ → ℝ :=
    Sum.elim (fun i t => M * (exp (-s * t) * -s) - (0 - Rivals.rivA η ω w (fun j => C j t)
        (fun j => E j t) (fun j => A j t) i))
      (fun i t => M * (exp (-s * t) * -s) - (1 + k) * Rivals.rivE β δ lam ρ (fun j => C j t)
        (fun j => E j t) (fun j => A j t) i)
  have hd : ∀ a t, 0 ≤ t → HasDerivAt (g a) (g' a t) t := by
    rintro (i | i) t ht
    · exact (hexp t).sub ((hasDerivAt_const t (1 : ℝ)).sub (hP i t ht).2.2)
    · exact (hexp t).sub ((hP i t ht).2.1.const_mul (1 + k))
  have h0 : ∀ a, 0 < g a 0 := by
    rintro (i | i)
    · change 0 < M * exp (-s * 0) - (1 - A i 0)
      simp only [mul_zero, exp_zero, mul_one]
      rw [hM]
      linarith [(hwall i 0 le_rfl).2.2.2.2.1]
    · change 0 < M * exp (-s * 0) - (1 + k) * E i 0
      simp only [mul_zero, exp_zero, mul_one]
      rw [hM]
      nlinarith [mul_nonneg h1k.le (sub_nonneg.2 (hwall i 0 le_rfl).2.2.2.1)]
  have hpush : ∀ t, 0 ≤ t → (∀ a, 0 ≤ g a t) → ∀ a, g a t = 0 → 0 < g' a t := by
    intro t ht hall a hz
    have hX : 0 < M * exp (-s * t) := mul_pos hMpos (exp_pos _)
    have hAle : ∀ j, 1 - A j t ≤ M * exp (-s * t) := fun j => by
      have := hall (Sum.inl j)
      simp only [g, Sum.elim_inl] at this
      linarith
    have hEle : ∀ j, (1 + k) * E j t ≤ M * exp (-s * t) := fun j => by
      have := hall (Sum.inr j)
      simp only [g, Sum.elim_inr] at this
      linarith
    rcases a with i | i
    · -- 1 − A_i is at the bound: wholeness returns faster, the coupling only helps
      simp only [g, Sum.elim_inl] at hz
      simp only [g', Sum.elim_inl]
      obtain ⟨hCi, _, hEi, _, _, _⟩ := hwall i t ht
      have hAt : A i t = 1 - M * exp (-s * t) := by linarith
      have hmx : max (E i t - C i t) 0 ≤ E i t := max_le (by linarith) hEi
      have hcoup : 0 ≤ ω * ∑ j, w i j * (A j t - A i t) :=
        mul_nonneg hω (Finset.sum_nonneg (fun j _ => mul_nonneg (hw i j)
          (by linarith [hAle j])))
      have h1 : η * (M * exp (-s * t) - E i t) ≤ Rivals.rivA η ω w (fun j => C j t)
          (fun j => E j t) (fun j => A j t) i := by
        simp only [Rivals.rivA]
        rw [hAt] at hcoup ⊢
        nlinarith [mul_le_mul_of_nonneg_left hmx hη.le]
      have h2 : η * k * (M * exp (-s * t)) ≤ (1 + k) * (η * (M * exp (-s * t) - E i t)) := by
        nlinarith [mul_nonneg hη.le (sub_nonneg.2 (hEle i))]
      have h3 : (1 + k) * s * (M * exp (-s * t)) < η * k * (M * exp (-s * t)) := by
        have hxX : (1 + k) * x * (M * exp (-s * t)) = η * k * (M * exp (-s * t)) := by
          rw [hxid]
        nlinarith [mul_pos (mul_pos h1k (sub_pos.2 hsx)) hX]
      have h1' := mul_le_mul_of_nonneg_left h1 h1k.le
      by_contra hneg
      push Not at hneg
      have h4 := mul_le_mul_of_nonneg_left hneg h1k.le
      nlinarith
    · -- (1 + k) E_i is at the bound: the outside word fades faster, rehearsal only helps
      simp only [g, Sum.elim_inr] at hz
      simp only [g', Sum.elim_inr]
      obtain ⟨hCi, _, hEi, hE1i, _, _⟩ := hwall i t ht
      have hEX : (1 + k) * E i t = M * exp (-s * t) := by linarith
      have hEpos : 0 < E i t := by
        by_contra h
        push Not at h
        nlinarith
      have hg1 : 1 - A i t ≤ (1 + k) * E i t := by linarith [hAle i]
      have hqd : (1 - A i t) * (1 - E i t) ≤ (1 + k) / 4 := by
        nlinarith [mul_le_mul_of_nonneg_right hg1 (sub_nonneg.2 hE1i),
          mul_nonneg h1k.le (sq_nonneg (2 * E i t - 1))]
      have hE' : Rivals.rivE β δ lam ρ (fun j => C j t) (fun j => E j t) (fun j => A j t) i
          ≤ -(β * lam - δ * (1 + k) / 4) * E i t := by
        simp only [Rivals.rivE, Rivals.rehE]
        nlinarith [mul_le_mul_of_nonneg_left hqd (mul_nonneg hδ hEi),
          mul_nonneg (mul_nonneg hρ hCi) hEi]
      have hsX : s * (M * exp (-s * t)) = s * ((1 + k) * E i t) := by rw [hEX]
      nlinarith [mul_le_mul_of_nonneg_left hE' h1k.le,
        mul_pos (mul_pos h1k hEpos) (sub_pos.2 hsR)]
  refine ⟨s, M, hs0, hMpos.le, fun i t ht => ?_⟩
  have hb := NetHome.barrierF g g' hd h0 hpush t ht
  have h1 : 0 < M * exp (-s * t) - (1 - A i t) := hb (Sum.inl i)
  have h2 : 0 < M * exp (-s * t) - (1 + k) * E i t := hb (Sum.inr i)
  have hEi := (hwall i t ht).2.2.1
  exact ⟨by linarith, by nlinarith [mul_nonneg hk0.le hEi]⟩

/-! ## 7. Two rivals never both come home -/

/-- Near C = 1 a rival's crowding beats the shared hold: if i and its rival j both hold
more than 1 − d, i's wholeness is at least a, and d is small enough, i's hold falls at rate
at least a α q / 8, with q = κ r i j. -/
theorem rival_rate (α γ κ κr : ℝ) (r m : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκr : 0 ≤ κr) (hr : ∀ i j, 0 ≤ r i j)
    (hm : ∀ i j, 0 ≤ m i j) (hC : ∀ k, 0 ≤ C k ∧ C k ≤ 1) (i j : Fin n) (hEi : 0 ≤ E i)
    (hq : 0 < κ * r i j) (a d : ℝ) (ha : 0 < a) (hAi : a ≤ A i) (hdh : d ≤ 1 / 2)
    (hdq : d * (1 + κ * r i j) ≤ κ * r i j / 2)
    (hdK : (κr * ∑ k, m i k) * d ≤ a * α * (κ * r i j) / 8)
    (hci : 1 - d < C i) (hcj : 1 - d < C j) :
    srC α γ κ κr r m C E A i ≤ -(a * α * (κ * r i j) / 8) := by
  rw [srC_eq]
  have hRj : r i j * C j ≤ ∑ k, r i k * C k :=
    Finset.single_le_sum (f := fun k => r i k * C k)
      (fun k _ => mul_nonneg (hr i k) (hC k).1) (Finset.mem_univ j)
  -- the crowding factor is at most −q/2
  have h1 : κ * r i j * (1 - d) ≤ κ * (r i j * C j) := by
    have := mul_le_mul_of_nonneg_left hcj.le (mul_nonneg hκ (hr i j))
    linarith
  have h2 : κ * (r i j * C j) ≤ κ * ∑ k, r i k * C k := mul_le_mul_of_nonneg_left hRj hκ
  have hX : 1 - C i - κ * ∑ k, r i k * C k ≤ -(κ * r i j / 2) := by nlinarith
  have hXn : 1 - C i - κ * ∑ k, r i k * C k ≤ 0 := by linarith
  -- times α A_i ≥ α a
  have hY : α * A i * (1 - C i - κ * ∑ k, r i k * C k) ≤ α * a * -(κ * r i j / 2) := by
    have e1 : α * A i * (1 - C i - κ * ∑ k, r i k * C k)
        ≤ α * a * (1 - C i - κ * ∑ k, r i k * C k) :=
      mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hAi hα.le) hXn
    have e2 : α * a * (1 - C i - κ * ∑ k, r i k * C k) ≤ α * a * -(κ * r i j / 2) :=
      mul_le_mul_of_nonneg_left hX (mul_pos hα ha).le
    linarith
  have hW : α * A i * (1 - C i - κ * ∑ k, r i k * C k) - γ * E i
      ≤ -(α * a * (κ * r i j) / 2) := by
    have := mul_nonneg hγ hEi
    linarith
  have hWn : -(α * a * (κ * r i j) / 2) ≤ 0 := by
    have := mul_pos (mul_pos hα ha) hq
    linarith
  -- times C_i ≥ 1/2
  have hC2 : 1 / 2 ≤ C i := by linarith
  have hZ : C i * (α * A i * (1 - C i - κ * ∑ k, r i k * C k) - γ * E i)
      ≤ 1 / 2 * -(α * a * (κ * r i j) / 2) := by
    calc C i * (α * A i * (1 - C i - κ * ∑ k, r i k * C k) - γ * E i)
        ≤ C i * -(α * a * (κ * r i j) / 2) := mul_le_mul_of_nonneg_left hW (hC i).1
      _ ≤ 1 / 2 * -(α * a * (κ * r i j) / 2) := mul_le_mul_of_nonpos_right hC2 hWn
  -- the shared hold gives at most κᵣ Σ m · d
  have hs : ∑ k, m i k * C k ≤ ∑ k, m i k :=
    Finset.sum_le_sum (fun k _ => by
      have := mul_le_mul_of_nonneg_left (hC k).2 (hm i k)
      linarith)
  have hsum0 : 0 ≤ ∑ k, m i k := Finset.sum_nonneg (fun k _ => hm i k)
  have hS1 : κr * ∑ k, m i k * C k ≤ κr * ∑ k, m i k := mul_le_mul_of_nonneg_left hs hκr
  have hS2 : κr * (∑ k, m i k) * (1 - d) ≤ κr * (∑ k, m i k) * C i :=
    mul_le_mul_of_nonneg_left hci.le (mul_nonneg hκr hsum0)
  have hS : κr * ∑ k, m i k * C k - κr * (∑ k, m i k) * C i ≤ (κr * ∑ k, m i k) * d := by
    linarith
  linarith

/-- **Two rivals never both come home.** If j is a rival of i (κ r i j > 0) and i's
wholeness stays at least a > 0 from some time on, then i and j cannot both end as close to
C = 1 as one likes, whatever the links: near C = 1 the rival's crowding beats everything
the shared hold can give, so i's hold would keep falling at a fixed rate. -/
theorem rivals_not_both_home (α β γ δ η lam κ ρ ω κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκr : 0 ≤ κr)
    (hr : ∀ i j, 0 ≤ r i j) (hm : ∀ i j, 0 ≤ m i j)
    (hP : SRPath α β γ δ η lam κ ρ ω κr r w m C E A)
    (hwall : ∀ i t, 0 ≤ t → 0 ≤ C i t ∧ C i t ≤ 1 ∧ 0 ≤ E i t ∧ A i t ≤ 1)
    (i j : Fin n) (hrij : 0 < κ * r i j) (a T0 : ℝ) (ha : 0 < a) (hT0 : 0 ≤ T0)
    (hA : ∀ t, T0 ≤ t → a ≤ A i t) :
    ¬ ∀ c, c < 1 → ∃ T, ∀ t, T ≤ t → c < C i t ∧ c < C j t := by
  intro hhome
  have hK0 : 0 ≤ κr * ∑ k, m i k := mul_nonneg hκr (Finset.sum_nonneg (fun k _ => hm i k))
  have hq1 : 0 < 1 + κ * r i j := by linarith
  have hε0 : 0 < a * α * (κ * r i j) / 8 := by
    have := mul_pos (mul_pos ha hα) hrij
    linarith
  obtain ⟨d, hd0, hdh, hdq, hdK⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧
      d * (1 + κ * r i j) ≤ κ * r i j / 2 ∧
      (κr * ∑ k, m i k) * d ≤ a * α * (κ * r i j) / 8 := by
    refine ⟨min (1 / 2) (min (κ * r i j / 2 / (1 + κ * r i j))
      (a * α * (κ * r i j) / 8 / (κr * ∑ k, m i k + 1))), ?_, min_le_left _ _, ?_, ?_⟩
    · exact lt_min (by norm_num) (lt_min (div_pos (by linarith) hq1)
        (div_pos hε0 (by linarith)))
    · have h := mul_le_mul_of_nonneg_right
        (le_trans (min_le_right _ _) (min_le_left _ _) :
          min (1 / 2) (min (κ * r i j / 2 / (1 + κ * r i j))
            (a * α * (κ * r i j) / 8 / (κr * ∑ k, m i k + 1)))
            ≤ κ * r i j / 2 / (1 + κ * r i j)) hq1.le
      rwa [div_mul_cancel₀ _ hq1.ne'] at h
    · have hp : 0 < κr * ∑ k, m i k + 1 := by linarith
      have hle : min (1 / 2) (min (κ * r i j / 2 / (1 + κ * r i j))
            (a * α * (κ * r i j) / 8 / (κr * ∑ k, m i k + 1)))
            ≤ a * α * (κ * r i j) / 8 / (κr * ∑ k, m i k + 1) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hdpos : 0 ≤ min (1 / 2) (min (κ * r i j / 2 / (1 + κ * r i j))
            (a * α * (κ * r i j) / 8 / (κr * ∑ k, m i k + 1))) :=
        le_min (by norm_num) (le_min (div_pos (by linarith) hq1).le (div_pos hε0 hp).le)
      have h := mul_le_mul_of_nonneg_right hle hp.le
      rw [div_mul_cancel₀ _ hp.ne'] at h
      nlinarith
  obtain ⟨T1, hT1⟩ := hhome (1 - d) (by linarith)
  obtain ⟨T, hT0', hT1', hTn⟩ : ∃ T, T0 ≤ T ∧ T1 ≤ T ∧ 0 ≤ T :=
    ⟨max T0 (max T1 0), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  -- from T on, i's hold falls at rate at least ε
  have hrate : ∀ t, T ≤ t →
      srC α γ κ κr r m (fun k => C k t) (fun k => E k t) (fun k => A k t) i
        ≤ -(a * α * (κ * r i j) / 8) := by
    intro t ht
    have htn : 0 ≤ t := le_trans hTn ht
    obtain ⟨hci, hcj⟩ := hT1 t (le_trans hT1' ht)
    exact rival_rate α γ κ κr r m (fun k => C k t) (fun k => E k t) (fun k => A k t) hα hγ hκ
      hκr hr hm (fun k => ⟨(hwall k t htn).1, (hwall k t htn).2.1⟩) i j (hwall i t htn).2.2.1
      hrij a d ha (hA t (le_trans hT0' ht)) hdh hdq hdK hci hcj
  -- so C_i + ε t cannot rise from T on, and C_i would fall below 0
  set ε := a * α * (κ * r i j) / 8 with hε
  have hder : ∀ x, T ≤ x → HasDerivAt (fun t => C i t + ε * t)
      (srC α γ κ κr r m (fun k => C k x) (fun k => E k x) (fun k => A k x) i + ε) x := by
    intro x hx
    have h := (hP i x (le_trans hTn hx)).1.add ((hasDerivAt_id' x).const_mul ε)
    rw [mul_one] at h
    exact h
  have hmono : AntitoneOn (fun t => C i t + ε * t) (Set.Ici T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (f' := fun t => srC α γ κ κr r m (fun k => C k t) (fun k => E k t)
        (fun k => A k t) i + ε) ?_ ?_ ?_
    · intro x hx
      exact (hder x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hder x (le_of_lt hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      linarith [hrate x (le_of_lt hx)]
  have h2ε : 0 < 2 / ε := div_pos (by norm_num) hε0
  have hL := hmono (show T ∈ Set.Ici T from le_refl T)
    (show T + 2 / ε ∈ Set.Ici T by simp only [Set.mem_Ici]; linarith) (by linarith)
  have h1 := (hwall i (T + 2 / ε) (by linarith)).1
  have h2 := (hwall i T hTn).2.1
  have h3 : ε * (T + 2 / ε) = ε * T + 2 := by field_simp
  simp only at hL
  linarith

/-- At any force: two rivals never both come home to Asis (holds near 1 and the first one's
wholeness near 1 too). -/
theorem rivals_never_both_asis (α β γ δ η lam κ ρ ω κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκr : 0 ≤ κr)
    (hr : ∀ i j, 0 ≤ r i j) (hm : ∀ i j, 0 ≤ m i j)
    (hP : SRPath α β γ δ η lam κ ρ ω κr r w m C E A)
    (hwall : ∀ i t, 0 ≤ t → 0 ≤ C i t ∧ C i t ≤ 1 ∧ 0 ≤ E i t ∧ A i t ≤ 1)
    (i j : Fin n) (hrij : 0 < κ * r i j) :
    ¬ ∀ c, c < 1 → ∃ T, ∀ t, T ≤ t → c < C i t ∧ c < C j t ∧ 1 - A i t < 1 - c := by
  intro hhome
  obtain ⟨T0, hT0⟩ := hhome (1 / 2) (by norm_num)
  refine rivals_not_both_home α β γ δ η lam κ ρ ω κr r w m C E A hα hγ hκ hκr hr hm hP hwall
    i j hrij (1 / 2) (max T0 0) (by norm_num) (le_max_right _ _)
    (fun t ht => by linarith [(hT0 t (le_trans (le_max_left _ _) ht)).2.2]) ?_
  intro c hc
  obtain ⟨T, hT⟩ := hhome c hc
  exact ⟨T, fun t ht => ⟨(hT t ht).1, (hT t ht).2.1⟩⟩

/-- Above δ/4, from any start in the cube: two rivals never both come home. -/
theorem rivals_not_both_home_above (α β γ δ η lam κ ρ ω κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hω : 0 ≤ ω) (hκr : 0 ≤ κr) (hq : δ / 4 < β * lam)
    (hr : ∀ i j, 0 ≤ r i j) (hw : ∀ i j, 0 ≤ w i j) (hm : ∀ i j, 0 ≤ m i j)
    (hP : SRPath α β γ δ η lam κ ρ ω κr r w m C E A)
    (hC0 : ∀ i, 0 ≤ C i 0) (hC1 : ∀ i, C i 0 ≤ 1) (hE0 : ∀ i, 0 ≤ E i 0)
    (hE1 : ∀ i, E i 0 ≤ 1) (hA0 : ∀ i, 0 ≤ A i 0) (hA1 : ∀ i, A i 0 ≤ 1)
    (i j : Fin n) (hrij : 0 < κ * r i j) :
    ¬ ∀ c, c < 1 → ∃ T, ∀ t, T ≤ t → c < C i t ∧ c < C j t := by
  have hL : 0 ≤ β * lam := by linarith
  have hwall := sr_walls α β γ δ η lam κ ρ ω κr r w m C E A hα.le hγ hη.le hL hκ hρ hω hκr hr
    hw hm hP hC0 hC1 hE0 hE1 hA0 hA1
  obtain ⟨s, M, hs, hM, hfade⟩ := sr_fade α β γ δ η lam κ ρ ω κr r w m C E A hδ hη hρ hω hw
    hq hP hwall
  obtain ⟨T, hT, hlate⟩ := eventually_below M s (1 / 2) hM hs (by norm_num)
  refine rivals_not_both_home α β γ δ η lam κ ρ ω κr r w m C E A hα hγ hκ hκr hr hm hP
    (fun k t ht => ⟨(hwall k t ht).1, (hwall k t ht).2.1, (hwall k t ht).2.2.1,
      (hwall k t ht).2.2.2.2.2⟩) i j hrij (1 / 2) T (by norm_num) hT (fun t ht => ?_)
  have h1 := (hfade i t (le_trans hT ht)).1
  have h2 := hlate t ht
  linarith

/-! ## 8. Groups free of rivals keep the three fates -/

section Free

open NetFates

variable (S : Finset (Fin n))

/-- The group's cells, numbered 0 … |S| − 1. -/
def emb : Fin S.card → Fin n := fun a => S.orderEmbOfFin rfl a

theorem emb_mem (a : Fin S.card) : emb S a ∈ S := Finset.orderEmbOfFin_mem S rfl a

theorem emb_inj : Function.Injective (emb S) := (S.orderEmbOfFin rfl).injective

theorem emb_surj (j : Fin n) (hj : j ∈ S) : ∃ a, emb S a = j := by
  have : j ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hj
  obtain ⟨a, ha⟩ := this
  exact ⟨a, ha⟩

/-- A sum over all cells of something that is 0 outside the group is a sum over the group. -/
theorem sum_emb (f : Fin n → ℝ) (hf : ∀ j, j ∉ S → f j = 0) :
    ∑ j, f j = ∑ a, f (emb S a) := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => hf j hj)]
  have himg : Finset.image (emb S) Finset.univ = S := Finset.image_orderEmbOfFin_univ S rfl
  calc ∑ j ∈ S, f j = ∑ j ∈ Finset.image (emb S) Finset.univ, f j := by rw [himg]
    _ = ∑ a, f (emb S a) := Finset.sum_image (fun a _ b _ h => emb_inj S h)

/-- **A group free of rivals is a `Confinite.lean` network.** If no cell of S has a rival
and no link leads out of S, then at ρ = 0 and ω = 0 the group's cells, renumbered, follow
`Confinite.lean`'s network equations exactly, whatever happens outside S. -/
theorem free_path (α β γ δ η lam κ κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hm : ∀ i j, 0 ≤ m i j)
    (hP : SRPath α β γ δ η lam κ 0 0 κr r w m C E A)
    (hS : ∀ i ∈ S, ∀ j, 0 < m i j → j ∈ S) (hfree : ∀ i ∈ S, ∀ j, r i j = 0) :
    NetPath α β γ δ η lam κr (fun a b => m (emb S a) (emb S b))
      (fun a => C (emb S a)) (fun a => E (emb S a)) (fun a => A (emb S a)) := by
  intro a t ht
  obtain ⟨h1, h2, h3⟩ := hP (emb S a) t ht
  obtain ⟨_, hE, hA⟩ := Rivals.together_off α β γ δ η lam r w (fun j => C j t)
    (fun j => E j t) (fun j => A j t) (emb S a)
  refine ⟨?_, ?_, ?_⟩
  · have heq : srC α γ κ κr r m (fun j => C j t) (fun j => E j t) (fun j => A j t) (emb S a)
        = netC α γ κr (fun a b => m (emb S a) (emb S b)) (fun b => C (emb S b) t)
          (fun b => E (emb S b) t) (fun b => A (emb S b) t) a := by
      rw [rivals_off α γ κ κr r m _ _ _ _ (hfree _ (emb_mem S a))]
      simp only [netC, restore]
      congr 2
      refine sum_emb S (fun j => m (emb S a) j * (C j t - C (emb S a) t)) (fun j hj => ?_)
      have hz : m (emb S a) j = 0 := by
        rcases (hm (emb S a) j).lt_or_eq with h | h
        · exact absurd (hS _ (emb_mem S a) j h) hj
        · exact h.symm
      simp only [hz, zero_mul]
    rw [← heq]
    exact h1
  · have he : exoE β δ lam (E (emb S a) t) (A (emb S a) t)
        = Rivals.rivE β δ lam 0 (fun j => C j t) (fun j => E j t) (fun j => A j t)
          (emb S a) := by
      rw [hE, exoE]
    rw [he]
    exact h2
  · have ha : exoA η (C (emb S a) t) (E (emb S a) t) (A (emb S a) t)
        = Rivals.rivA η 0 w (fun j => C j t) (fun j => E j t) (fun j => A j t) (emb S a) := by
      rw [hA, exoA]
    rw [ha]
    exact h3

theorem chain_to (m : Fin n → Fin n → ℝ) (a b : Fin S.card)
    (h : Chain (fun a b => m (emb S a) (emb S b)) a b) : Chain m (emb S a) (emb S b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih hbc

theorem chain_closed (m : Fin n → Fin n → ℝ) (hS : ∀ i ∈ S, ∀ j, 0 < m i j → j ∈ S)
    (i j : Fin n) (hi : i ∈ S) (h : Chain m i j) : j ∈ S := by
  induction h with
  | refl => exact hi
  | tail _ hbc ih => exact hS _ ih _ hbc

theorem chain_from (m : Fin n → Fin n → ℝ) (hS : ∀ i ∈ S, ∀ j, 0 < m i j → j ∈ S)
    (a : Fin S.card) (j : Fin n) (h : Chain m (emb S a) j) :
    ∃ b, emb S b = j ∧ Chain (fun a b => m (emb S a) (emb S b)) a b := by
  induction h with
  | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨b, hb, hch⟩ := ih
    have hy : y ∈ S := hS x (hb ▸ emb_mem S b) y hxy
    obtain ⟨b', hb'⟩ := emb_surj S y hy
    refine ⟨b', hb', Relation.ReflTransGen.tail hch ?_⟩
    change 0 < m (emb S b) (emb S b')
    rw [hb, hb']
    exact hxy

theorem reached_iff (m : Fin n → Fin n → ℝ) (hS : ∀ i ∈ S, ∀ j, 0 < m i j → j ∈ S)
    (C0 : Fin n → ℝ) (a : Fin S.card) :
    Reached (fun a b => m (emb S a) (emb S b)) (fun b => C0 (emb S b)) a
      ↔ Reached m C0 (emb S a) := by
  constructor
  · rintro ⟨b, hab, hb⟩
    exact ⟨emb S b, chain_to S m a b hab, hb⟩
  · rintro ⟨j, hj, hj0⟩
    obtain ⟨b, hb, hab⟩ := chain_from S m hS a j hj
    exact ⟨b, hab, show 0 < C0 (emb S b) by rw [hb]; exact hj0⟩

/-- The sub-network's fates read on the whole network. -/
theorem fates_back (m : Fin n → Fin n → ℝ) (hS : ∀ i ∈ S, ∀ j, 0 < m i j → j ∈ S)
    (C E A : Fin n → ℝ → ℝ) (a : Fin S.card)
    (h : (Lost (fun a b => m (emb S a) (emb S b)) (fun b => C (emb S b) 0) a ∧
        ∀ t, 0 ≤ t → C (emb S a) t = 0) ∨
      (Clear (fun a b => m (emb S a) (emb S b)) (fun b => C (emb S b) 0) a ∧
        ∀ c, c < 1 → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → c < C (emb S a) t ∧ C (emb S a) t ≤ 1 ∧
          1 - A (emb S a) t < 1 - c ∧ E (emb S a) t < 1 - c) ∨
      (Reached (fun a b => m (emb S a) (emb S b)) (fun b => C (emb S b) 0) a ∧
        (∃ b, Chain (fun a b => m (emb S a) (emb S b)) a b ∧
          Lost (fun a b => m (emb S a) (emb S b)) (fun b => C (emb S b) 0) b) ∧
        (∀ t, 0 < t → 0 < C (emb S a) t) ∧
        ∃ c T, c < 1 ∧ 0 ≤ T ∧ ∀ t, T ≤ t → C (emb S a) t ≤ c)) :
    (Lost m (fun j => C j 0) (emb S a) ∧ ∀ t, 0 ≤ t → C (emb S a) t = 0) ∨
    (Clear m (fun j => C j 0) (emb S a) ∧ ∀ c, c < 1 → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      c < C (emb S a) t ∧ C (emb S a) t ≤ 1 ∧ 1 - A (emb S a) t < 1 - c ∧
        E (emb S a) t < 1 - c) ∨
    (Reached m (fun j => C j 0) (emb S a) ∧
      (∃ j, Chain m (emb S a) j ∧ Lost m (fun j => C j 0) j) ∧
      (∀ t, 0 < t → 0 < C (emb S a) t) ∧
      ∃ c T, c < 1 ∧ 0 ≤ T ∧ ∀ t, T ≤ t → C (emb S a) t ≤ c) := by
  have hR := fun b => reached_iff S m hS (fun j => C j 0) b
  rcases h with ⟨hl, h⟩ | ⟨hc, h⟩ | ⟨hr, ⟨b, hab, hb⟩, h1, h2⟩
  · exact Or.inl ⟨fun hre => hl ((hR a).2 hre), h⟩
  · refine Or.inr (Or.inl ⟨fun j hj => ?_, h⟩)
    obtain ⟨b, hb, hab⟩ := chain_from S m hS a j hj
    rw [← hb]
    exact (hR b).1 (hc b hab)
  · exact Or.inr (Or.inr ⟨(hR a).1 hr, ⟨emb S b, chain_to S m a b hab,
      fun hre => hb ((hR b).2 hre)⟩, h1, h2⟩)

/-- **THE THREE FATES ABOVE λc for a group free of rivals**, inside a network where other
cells may have rivals: each of its cells is lost (hold 0 for good), clear (comes home),
or reached with a chain to a lost one (alive after the start, held below some c < 1). -/
theorem free_three_fates_above (α β γ δ η lam κ κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam)) (hκr : 0 < κr) (hm : ∀ i j, 0 ≤ m i j)
    (hP : SRPath α β γ δ η lam κ 0 0 κr r w m C E A)
    (hS : ∀ i ∈ S, ∀ j, 0 < m i j → j ∈ S) (hfree : ∀ i ∈ S, ∀ j, r i j = 0)
    (hC0 : ∀ i, 0 ≤ C i 0) (hC1 : ∀ i, C i 0 ≤ 1) (hE0 : ∀ i, 0 ≤ E i 0)
    (hE1 : ∀ i, E i 0 ≤ 1) (hA0 : ∀ i, 0 ≤ A i 0) (hA1 : ∀ i, A i 0 ≤ 1)
    (i : Fin n) (hi : i ∈ S) :
    (Lost m (fun j => C j 0) i ∧ ∀ t, 0 ≤ t → C i t = 0) ∨
    (Clear m (fun j => C j 0) i ∧ ∀ c, c < 1 → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c) ∨
    (Reached m (fun j => C j 0) i ∧ (∃ j, Chain m i j ∧ Lost m (fun j => C j 0) j) ∧
      (∀ t, 0 < t → 0 < C i t) ∧ ∃ c T, c < 1 ∧ 0 ≤ T ∧ ∀ t, T ≤ t → C i t ≤ c) := by
  obtain ⟨a, rfl⟩ := emb_surj S i hi
  exact fates_back S m hS C E A a (three_fates_above α β γ δ η lam κr _ _ _ _ hα hγ hδ hη hL
    hno hq hκr (fun _ _ => hm _ _) (free_path S α β γ δ η lam κ κr r w m C E A hm hP hS hfree)
    (fun _ => hC0 _) (fun _ => hC1 _) (fun _ => hE0 _) (fun _ => hE1 _) (fun _ => hA0 _)
    (fun _ => hA1 _) a)

/-- **THE THREE FATES AT EXACTLY λc (α > γ) for a group free of rivals.** -/
theorem free_three_fates_at_lc (α β γ δ η lam κ κr : ℝ) (r w m : Fin n → Fin n → ℝ)
    (C E A : Fin n → ℝ → ℝ) (hα : 0 < α) (hγ : 0 < γ) (hαγ : γ < α) (hδ : 0 < δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hlc : β * lam * (α + γ) ^ 2 = δ * α * γ)
    (hκr : 0 < κr) (hm : ∀ i j, 0 ≤ m i j)
    (hP : SRPath α β γ δ η lam κ 0 0 κr r w m C E A)
    (hS : ∀ i ∈ S, ∀ j, 0 < m i j → j ∈ S) (hfree : ∀ i ∈ S, ∀ j, r i j = 0)
    (hC0 : ∀ i, 0 ≤ C i 0) (hC1 : ∀ i, C i 0 ≤ 1) (hE0 : ∀ i, 0 ≤ E i 0)
    (hE1 : ∀ i, E i 0 ≤ 1) (hA0 : ∀ i, 0 ≤ A i 0) (hA1 : ∀ i, A i 0 ≤ 1)
    (i : Fin n) (hi : i ∈ S) :
    (Lost m (fun j => C j 0) i ∧ ∀ t, 0 ≤ t → C i t = 0) ∨
    (Clear m (fun j => C j 0) i ∧ ∀ c, c < 1 → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      c < C i t ∧ C i t ≤ 1 ∧ 1 - A i t < 1 - c ∧ E i t < 1 - c) ∨
    (Reached m (fun j => C j 0) i ∧ (∃ j, Chain m i j ∧ Lost m (fun j => C j 0) j) ∧
      (∀ t, 0 < t → 0 < C i t) ∧ ∃ c T, c < 1 ∧ 0 ≤ T ∧ ∀ t, T ≤ t → C i t ≤ c) := by
  obtain ⟨a, rfl⟩ := emb_surj S i hi
  exact fates_back S m hS C E A a (three_fates_at_lc α β γ δ η lam κr _ _ _ _ hα hγ hαγ hδ hη
    hL hlc hκr (fun _ _ => hm _ _) (free_path S α β γ δ η lam κ κr r w m C E A hm hP hS hfree)
    (fun _ => hC0 _) (fun _ => hC1 _) (fun _ => hE0 _) (fun _ => hE1 _) (fun _ => hA0 _)
    (fun _ => hA1 _) a)

end Free

end SharedRivals
