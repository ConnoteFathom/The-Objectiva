import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.Monoid
import Knot

/-!
# Step 4: what in the three outside mappings is exact

Step 4 of The Exonegalysis maps the theory onto three outside ideas: masked attention in
transformers, Friston's free energy, and Kolmogorov complexity. The paper calls each a proposed
correspondence. This file proves every part of them that is a precise mathematical statement,
and only those parts.

**I. Masked attention (all of it is exact).** Attention weights are a softmax of the scores
s j. The Exonegalytic mask withdraws exactly the positions told false and not told true
(`withdrawn_iff`), the set E ∖ C, never a knotted position (`knot_kept`): masking all of E would
mask all of C in an Eclipse (`mask_all_E_hits_C`). The mask enters the logits additively, as
−βλ, which is the same as multiplying the weights by e^(−βλ) and renormalizing (`log_mask`,
`renormalized`). The total weight left on the withdrawn positions is at most
e^(−βλ)·Σ_W e^(s j) / Σ_kept e^(s j) (`withdrawn_bound`, the paper's bound), so it vanishes as
βλ grows (`withdrawn_vanish`); a kept position never loses weight (`kept_gain`); and each head's
output tends to a convex combination of the kept values alone (`output_limit`,
`limit_convex`). Multiplying the logits by the mask instead does not withdraw: a withdrawn
position with a negative score gains weight (`multiply_fails`).

**II. Free energy (the two exact pieces).** For a Gaussian error with mean square m, the free
energy as a function of the precision Π is Π m/2 − (log Π)/2 plus constants. It is lowest
exactly at Π = 1/m (`precision_best`, `precision_unique`) and rises without bound as Π → 0
(`zero_precision_blows_up`): so withdrawal is not zeroing the gain on E. Reattribution: if
evidence for the reduced model (no self link) comes in at a constant rate r, the log odds of
the self link fall linearly (`odds_linear`) and its weight w(t) is held between
w(0)·e^(−rt) and (1 + e^(L₀))·w(0)·e^(−rt) (`weight_rate`), the same two-sided form in which
`Rates.lean` proves the outside word fades, with r = βλ. The reduced model is preferred exactly
when the self link buys less accuracy than it costs in complexity (`reduction_preferred_iff`).
The mapping of C, E, A onto cortical layers and neuromodulators is interpretation; nothing
here proves it.

**III. Description length (the finite part).** Kolmogorov complexity K is not computable and
Mathlib has no theory of it, so its chain rule is not proved here. What is proved is the exact
counting statement behind the paper's accounting, for any finite family of states (C, E): the
knot is read off C and E position by position (`knot_at_iff`), so adding it never adds a state
to tell apart (`knot_adds_nothing`); the states split as C first, then E given C
(`chain_count`), and there are never more than the C's times the E's (`subadditive`); when E
only repeats C, describing (C, E) costs exactly what C costs (`copy_free`); in an Eclipse, E is
C together with E ∖ C (`eclipse_split`), so what has to be told beyond C is exactly the
withdrawn part (`eclipse_count`); withdrawing every position leaves (C, ∅)
(`withdraw_reading`), which costs exactly what C costs (`asis_count`).
-/

open Filter Topology Finset Real

namespace Synthesis

/-! ## I. Masked attention -/

section Attention

variable {n : ℕ}

/-- The mask: e^(−b) on withdrawn positions (b = βλ), 1 elsewhere. -/
noncomputable def mask (W : Finset (Fin n)) (b : ℝ) (j : Fin n) : ℝ :=
  if j ∈ W then exp (-b) else 1

/-- The masked logit: the score plus log of the mask. -/
noncomputable def logit (s : Fin n → ℝ) (W : Finset (Fin n)) (b : ℝ) (j : Fin n) : ℝ :=
  s j + (if j ∈ W then -b else 0)

/-- Plain softmax weights. -/
noncomputable def soft (s : Fin n → ℝ) (j : Fin n) : ℝ := exp (s j) / ∑ k, exp (s k)

/-- Masked attention weights: softmax of the masked logits. -/
noncomputable def wt (s : Fin n → ℝ) (W : Finset (Fin n)) (b : ℝ) (j : Fin n) : ℝ :=
  exp (logit s W b j) / ∑ k, exp (logit s W b k)

/-- The withdrawn positions are exactly those read "told false, not told true". -/
theorem withdrawn_iff (C E : Finset (Fin n)) (j : Fin n) :
    j ∈ E \ C ↔ (Knot.Verdict.mk (decide (j ∈ C)) (decide (j ∈ E))) = ⟨false, true⟩ := by
  simp [Finset.mem_sdiff, and_comm]

/-- A knotted (or plainly told-true) position is never withdrawn. -/
theorem knot_kept (C E : Finset (Fin n)) (j : Fin n) (hj : j ∈ C) : j ∉ E \ C := by
  simp [hj]

/-- In an Eclipse (C ⊆ E), masking all of E would mask every position of C:
the set-difference error the paper warns about. -/
theorem mask_all_E_hits_C (C E : Finset (Fin n)) (h : C ⊆ E) (j : Fin n) (hj : j ∈ C) :
    j ∈ E := h hj

/-- The mask enters additively through its logarithm. -/
theorem log_mask (W : Finset (Fin n)) (b : ℝ) (j : Fin n) :
    log (mask W b j) = if j ∈ W then -b else 0 := by
  unfold mask; split_ifs <;> simp

private lemma exp_logit (s : Fin n → ℝ) (W : Finset (Fin n)) (b : ℝ) (j : Fin n) :
    exp (logit s W b j) = mask W b j * exp (s j) := by
  unfold logit mask; split_ifs
  · rw [exp_add, mul_comm]
  · simp

private lemma sum_pos_exp (s : Fin n → ℝ) (S : Finset (Fin n)) (h : S.Nonempty) :
    0 < ∑ k ∈ S, exp (s k) := Finset.sum_pos (fun _ _ => exp_pos _) h

/-- Adding log of the mask to the logits is the same as multiplying the plain weights by the
mask and renormalizing each row. -/
theorem renormalized (s : Fin n → ℝ) (W : Finset (Fin n)) (b : ℝ) (j : Fin n) :
    wt s W b j = mask W b j * soft s j / ∑ k, mask W b k * soft s k := by
  have hZ : (0 : ℝ) < ∑ k, exp (s k) :=
    sum_pos_exp s _ ⟨j, Finset.mem_univ _⟩
  unfold wt soft
  simp_rw [exp_logit, mul_div_assoc', ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ hZ.ne']

/-- The row's normalizer, split into withdrawn and kept positions. -/
private lemma normalizer (s : Fin n → ℝ) (W : Finset (Fin n)) (b : ℝ) :
    ∑ k, exp (logit s W b k) = exp (-b) * ∑ k ∈ W, exp (s k) + ∑ k ∈ Wᶜ, exp (s k) := by
  rw [← Finset.sum_add_sum_compl W, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k hk => by rw [exp_logit]; simp [mask, hk]
  · exact Finset.sum_congr rfl fun k hk => by
      rw [exp_logit]; simp [mask, Finset.mem_compl.mp hk]

private lemma wt_eq (s : Fin n → ℝ) (W : Finset (Fin n)) (b : ℝ) (j : Fin n) :
    wt s W b j = mask W b j * exp (s j) /
      (exp (-b) * ∑ k ∈ W, exp (s k) + ∑ k ∈ Wᶜ, exp (s k)) := by
  unfold wt; rw [exp_logit, normalizer]

/-- The paper's bound: if some position is kept, the total weight on the withdrawn positions
is at most e^(−b) times (their plain mass over the kept plain mass). -/
theorem withdrawn_bound (s : Fin n → ℝ) (W : Finset (Fin n)) (b : ℝ) (hK : Wᶜ.Nonempty) :
    ∑ j ∈ W, wt s W b j ≤ exp (-b) * (∑ j ∈ W, exp (s j)) / ∑ j ∈ Wᶜ, exp (s j) := by
  have hSK := sum_pos_exp s Wᶜ hK
  have hSW : 0 ≤ ∑ j ∈ W, exp (s j) := Finset.sum_nonneg fun _ _ => (exp_pos _).le
  have hsum : ∑ j ∈ W, wt s W b j =
      exp (-b) * (∑ j ∈ W, exp (s j)) /
        (exp (-b) * ∑ k ∈ W, exp (s k) + ∑ k ∈ Wᶜ, exp (s k)) := by
    calc ∑ j ∈ W, wt s W b j
        = ∑ j ∈ W, exp (-b) * exp (s j) /
            (exp (-b) * ∑ k ∈ W, exp (s k) + ∑ k ∈ Wᶜ, exp (s k)) :=
          Finset.sum_congr rfl fun j hj => by rw [wt_eq]; simp [mask, hj]
      _ = _ := by rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [hsum]
  apply div_le_div_of_nonneg_left (mul_nonneg (exp_pos _).le hSW) hSK
  linarith [mul_nonneg (exp_pos (-b)).le hSW]

/-- So the withdrawn positions lose all their weight as βλ grows. -/
theorem withdrawn_vanish (s : Fin n → ℝ) (W : Finset (Fin n)) (hK : Wᶜ.Nonempty) :
    Tendsto (fun b => ∑ j ∈ W, wt s W b j) atTop (𝓝 0) := by
  have hSK := sum_pos_exp s Wᶜ hK
  set c := (∑ j ∈ W, exp (s j)) / ∑ j ∈ Wᶜ, exp (s j)
  have hup : Tendsto (fun b : ℝ => exp (-b) * c) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.mul_const c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
  · intro b
    exact Finset.sum_nonneg fun j _ => by
      rw [wt_eq]
      apply div_nonneg (mul_nonneg (by unfold mask; positivity) (exp_pos _).le)
      have : 0 ≤ ∑ k ∈ W, exp (s k) := Finset.sum_nonneg fun _ _ => (exp_pos _).le
      positivity
  · intro b
    have := withdrawn_bound s W b hK
    simpa [c, mul_div_assoc] using this

/-- A kept position never loses weight to the mask (for b ≥ 0). -/
theorem kept_gain (s : Fin n → ℝ) (W : Finset (Fin n)) (b : ℝ) (hb : 0 ≤ b) (j : Fin n)
    (hj : j ∉ W) : soft s j ≤ wt s W b j := by
  have hK : Wᶜ.Nonempty := ⟨j, Finset.mem_compl.mpr hj⟩
  have hSK := sum_pos_exp s Wᶜ hK
  have hSW : 0 ≤ ∑ k ∈ W, exp (s k) := Finset.sum_nonneg fun _ _ => (exp_pos _).le
  rw [wt_eq, soft, ← Finset.sum_add_sum_compl W]
  simp only [mask, hj, ↓reduceIte, one_mul]
  apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
  have : exp (-b) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  nlinarith

/-- Where each weight goes as βλ grows: 0 on withdrawn positions, and the softmax over the
kept positions alone elsewhere. -/
noncomputable def lim (s : Fin n → ℝ) (W : Finset (Fin n)) (j : Fin n) : ℝ :=
  if j ∈ W then 0 else exp (s j) / ∑ k ∈ Wᶜ, exp (s k)

private lemma wt_tendsto (s : Fin n → ℝ) (W : Finset (Fin n)) (hK : Wᶜ.Nonempty) (j : Fin n) :
    Tendsto (fun b => wt s W b j) atTop (𝓝 (lim s W j)) := by
  have hSK := sum_pos_exp s Wᶜ hK
  have hden : Tendsto (fun b : ℝ => exp (-b) * ∑ k ∈ W, exp (s k) + ∑ k ∈ Wᶜ, exp (s k))
      atTop (𝓝 (0 * ∑ k ∈ W, exp (s k) + ∑ k ∈ Wᶜ, exp (s k))) :=
    (tendsto_exp_neg_atTop_nhds_zero.mul_const _).add_const _
  have hm : Tendsto (fun b => mask W b j * exp (s j)) atTop
      (𝓝 ((if j ∈ W then 0 else 1) * exp (s j))) := by
    unfold mask
    split_ifs
    · exact tendsto_exp_neg_atTop_nhds_zero.mul_const _
    · exact tendsto_const_nhds
  have := hm.div hden (by simp only [zero_mul, zero_add, ne_eq]; exact hSK.ne')
  simp_rw [wt_eq]
  convert this using 2
  unfold lim; split_ifs <;> simp

/-- Each head's output tends to a combination of the kept values alone. -/
theorem output_limit (s : Fin n → ℝ) (W : Finset (Fin n)) (hK : Wᶜ.Nonempty) (v : Fin n → ℝ) :
    Tendsto (fun b => ∑ j, wt s W b j * v j) atTop (𝓝 (∑ j, lim s W j * v j)) :=
  tendsto_finsetSum _ fun j _ => (wt_tendsto s W hK j).mul_const _

/-- ...and that combination is convex: weights at least 0, adding to 1, none on withdrawn
positions. -/
theorem limit_convex (s : Fin n → ℝ) (W : Finset (Fin n)) (hK : Wᶜ.Nonempty) :
    (∀ j, 0 ≤ lim s W j) ∧ (∀ j ∈ W, lim s W j = 0) ∧ ∑ j, lim s W j = 1 := by
  have hSK := sum_pos_exp s Wᶜ hK
  refine ⟨fun j => ?_, fun j hj => by simp [lim, hj], ?_⟩
  · unfold lim; split_ifs
    · exact le_refl _
    · exact div_nonneg (exp_pos _).le hSK.le
  · rw [← Finset.sum_add_sum_compl W]
    have h1 : ∑ j ∈ W, lim s W j = 0 := Finset.sum_eq_zero fun j hj => by simp [lim, hj]
    have h2 : ∑ j ∈ Wᶜ, lim s W j = ∑ j ∈ Wᶜ, exp (s j) / ∑ k ∈ Wᶜ, exp (s k) :=
      Finset.sum_congr rfl fun j hj => by simp [lim, Finset.mem_compl.mp hj]
    rw [h1, h2, ← Finset.sum_div, div_self hSK.ne', zero_add]

/-- Multiplying the logits by the mask does not withdraw: two keys with scores 0 and −1, the
second scaled by any factor M below 1; its weight goes up, not down. -/
theorem multiply_fails (M : ℝ) (hM1 : M < 1) :
    exp (-1) / (exp 0 + exp (-1)) < exp (M * -1) / (exp (M * 0) + exp (M * -1)) := by
  have ha := exp_pos (-1 : ℝ)
  have hlt : exp (-1) < exp (M * -1) := exp_lt_exp.mpr (by linarith)
  simp only [mul_zero, exp_zero]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Attention

/-! ## II. Free energy -/

section FreeEnergy

/-- Free energy of a Gaussian error with mean square m, as a function of the precision Π
(constants dropped). -/
noncomputable def gaussF (m p : ℝ) : ℝ := p * m / 2 - log p / 2

private lemma gaussF_gap (m p : ℝ) (hm : 0 < m) (hp : 0 < p) :
    gaussF m p - gaussF m (1 / m) = (p * m - 1 - log (p * m)) / 2 := by
  unfold gaussF
  rw [log_mul hp.ne' hm.ne', one_div, log_inv]
  field_simp
  ring

/-- The best precision is the inverse of the mean square error. -/
theorem precision_best (m p : ℝ) (hm : 0 < m) (hp : 0 < p) : gaussF m (1 / m) ≤ gaussF m p := by
  have := log_le_sub_one_of_pos (mul_pos hp hm)
  have := gaussF_gap m p hm hp
  linarith

/-- ...and the only one. -/
theorem precision_unique (m p : ℝ) (hm : 0 < m) (hp : 0 < p) (h : gaussF m p = gaussF m (1 / m)) :
    p = 1 / m := by
  by_contra hne
  have hx : p * m ≠ 1 := fun h1 => hne (by field_simp; linarith)
  have := log_lt_sub_one_of_pos (mul_pos hp hm) hx
  have := gaussF_gap m p hm hp
  linarith

/-- Driving the precision to 0 drives the free energy up without bound: withdrawal is not
zeroing the gain on E. -/
theorem zero_precision_blows_up (m : ℝ) (hm : 0 < m) :
    Tendsto (gaussF m) (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun p => -log p / 2) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).atTop_div_const two_pos
  apply tendsto_atTop_mono' _ _ hlog
  filter_upwards [self_mem_nhdsWithin] with p hp
  unfold gaussF
  have : 0 ≤ p * m / 2 := by have := mul_pos (Set.mem_Ioi.mp hp) hm; positivity
  linarith

/-- Posterior weight of the self link when its log odds start at L₀ and fall at rate r. -/
noncomputable def postW (L₀ r t : ℝ) : ℝ := 1 / (1 + exp (r * t - L₀))

/-- The log odds of the self link fall linearly in time. -/
theorem odds_linear (L₀ r t : ℝ) : log (postW L₀ r t / (1 - postW L₀ r t)) = L₀ - r * t := by
  have hx := exp_pos (r * t - L₀)
  have : postW L₀ r t / (1 - postW L₀ r t) = exp (L₀ - r * t) := by
    unfold postW
    rw [show L₀ - r * t = -(r * t - L₀) by ring, exp_neg]
    field_simp
    ring
  rw [this, log_exp]

/-- The weight fades at exactly rate r, held between w(0)e^(−rt) and (1 + e^(L₀))w(0)e^(−rt):
the same two-sided form as the outside word's fade in `Rates.lean`, with r = βλ. -/
theorem weight_rate (L₀ r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    postW L₀ r 0 * exp (-(r * t)) ≤ postW L₀ r t ∧
      postW L₀ r t ≤ (1 + exp L₀) * postW L₀ r 0 * exp (-(r * t)) := by
  have hL := exp_pos L₀
  have hrt : exp (-(r * t)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hrt0 := exp_pos (-(r * t))
  have hx : exp (r * t - L₀) = exp (r * t) * exp (-L₀) := by rw [← exp_add]; ring_nf
  have hinv : exp (r * t) * exp (-(r * t)) = 1 := by rw [← exp_add]; simp
  have hinvL : exp L₀ * exp (-L₀) = 1 := by rw [← exp_add]; simp
  have h0 : postW L₀ r 0 = exp L₀ / (1 + exp L₀) := by
    unfold postW
    simp only [mul_zero, zero_sub, exp_neg]
    field_simp
    ring
  have hpos1 : 0 < 1 + exp (r * t - L₀) := by positivity
  constructor
  · rw [h0]; unfold postW
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hpos1, hx]
    nlinarith [mul_pos hL hrt0, exp_pos (r * t), exp_pos (-L₀)]
  · rw [h0, mul_div_assoc', mul_div_cancel_left₀ _ (by positivity : (1 + exp L₀) ≠ 0)]
    unfold postW
    rw [div_le_iff₀ hpos1, hx]
    have : exp L₀ * exp (-(r * t)) * (exp (r * t) * exp (-L₀)) = 1 := by
      calc exp L₀ * exp (-(r * t)) * (exp (r * t) * exp (-L₀))
          = (exp L₀ * exp (-L₀)) * (exp (r * t) * exp (-(r * t))) := by ring
        _ = 1 := by rw [hinv, hinvL, one_mul]
    nlinarith [mul_pos hL hrt0]

/-- Bayesian model reduction: with free energy = complexity − accuracy, the reduced model (no
self link) has the lower free energy exactly when the self link buys less accuracy than it
costs in complexity. -/
theorem reduction_preferred_iff (accFull accRed cxFull cxRed : ℝ) :
    cxRed - accRed < cxFull - accFull ↔ accFull - accRed < cxFull - cxRed := by
  constructor <;> intro h <;> linarith

end FreeEnergy

/-! ## III. Description length, the finite part -/

section Counting

variable {ι : Type*} [DecidableEq ι]

/-- The verdict at one position, read off the two sets: told true if in C, told false if in E. -/
def reading (C E : Finset ι) (j : ι) : Knot.Verdict := ⟨decide (j ∈ C), decide (j ∈ E)⟩

/-- A position is a knot exactly when it is in both C and E: the knot is read off C and E. -/
theorem knot_at_iff (C E : Finset ι) (j : ι) : reading C E j = Knot.knot ↔ j ∈ C ∩ E := by
  simp [reading, Knot.knot, Finset.mem_inter]

/-- A state together with its knots (the positions where `reading` is the knot). -/
def withKnot (p : Finset ι × Finset ι) : Finset ι × Finset ι × Finset ι :=
  (p.1, p.2, p.1 ∩ p.2)

/-- Adding the knots never adds a state to tell apart: the knot carries no information of its
own beyond C and E. -/
theorem knot_adds_nothing (S : Finset (Finset ι × Finset ι)) :
    (S.image withKnot).card = S.card :=
  Finset.card_image_of_injective _ fun p q h => by
    simp only [withKnot, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1

/-- The counting chain rule: the states are C first, then E given C. -/
theorem chain_count (S : Finset (Finset ι × Finset ι)) :
    S.card = ∑ c ∈ S.image Prod.fst, (S.filter (fun p => p.1 = c)).card :=
  Finset.card_eq_sum_card_image _ _

/-- Never more states than the C's times the E's. -/
theorem subadditive (S : Finset (Finset ι × Finset ι)) :
    S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card
  intro p hp
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩

/-- A copy costs nothing: when E only repeats what C fixes, the states cost exactly what the
C's cost. -/
theorem copy_free (S : Finset (Finset ι × Finset ι))
    (h : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2) :
    (S.image Prod.fst).card = S.card :=
  Finset.card_image_of_injOn fun p hp q hq hpq => Prod.ext hpq (h p hp q hq hpq)

/-- In an Eclipse (C ⊆ E), E is C together with the withdrawn part E ∖ C. -/
theorem eclipse_split (C E : Finset ι) (h : C ⊆ E) : E = C ∪ (E \ C) :=
  (Finset.union_sdiff_of_subset h).symm

/-- So for Eclipse states, what has to be told beyond C is exactly E ∖ C: the pairs (C, E ∖ C)
tell the states apart, no more and no less. -/
theorem eclipse_count (S : Finset (Finset ι × Finset ι)) (h : ∀ p ∈ S, p.1 ⊆ p.2) :
    (S.image fun p => (p.1, p.2 \ p.1)).card = S.card :=
  Finset.card_image_of_injOn fun p hp q hq hpq => by
    simp only [Prod.mk.injEq] at hpq
    refine Prod.ext hpq.1 ?_
    rw [eclipse_split _ _ (h p hp), eclipse_split _ _ (h q hq), hpq.2, hpq.1]

/-- Withdrawing at every position leaves the state (C, ∅). -/
theorem withdraw_reading (C E : Finset ι) (j : ι) :
    Knot.withdraw (reading C E j) = reading C ∅ j := by
  simp [Knot.withdraw, reading]

/-- And (C, ∅) costs exactly what C costs. -/
theorem asis_count (T : Finset (Finset ι)) :
    (T.image fun c => (c, (∅ : Finset ι))).card = T.card :=
  Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1

end Counting

end Synthesis
