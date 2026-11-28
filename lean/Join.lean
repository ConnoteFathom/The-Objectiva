import Words
import Logic
import Entropy
import Bridge
import Regions
import Return
import PathExists
import Soundness

/-!
# Joining the frameworks

The other files prove each part on its own. This file proves that the parts fit together
the way the engine runs them (`objectiva/text.py`, `state_from` and `run_text`):

1. Lexomorphia's reader turns words into a start (C, E, A) in the cube, with A at the level
   its own equation rests at.
2. The reader's verdict is the logic layer's (saying two texts together is entangling their
   verdicts), and it is a knot exactly when the start's contradiction entropy is above 0.
3. Every text has a path under the Exonegalysis equations; a text that tells something true
   of the self comes home to Asis under any force above λc; and Algorithm 1's verdicts hold
   for the path of every text.
4. The Riemann bridge's level is the equations' let-go rest: let go rests exactly at the
   level's real roots, and past λ = δ/(4β) it has none and every root is on the critical line.
-/

namespace Join

open Real

/-! ## Small facts about the reader's saturation n/(n + 1) -/

theorem sat_zero : Words.sat 0 = 0 := by
  simp [Words.sat]

theorem sat_nonneg (n : ℕ) : 0 ≤ Words.sat n := by
  unfold Words.sat
  positivity

theorem sat_pos {n : ℕ} (h : 0 < n) : 0 < Words.sat n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr h
  unfold Words.sat
  exact div_pos hn (by linarith)

theorem sat_le_one (n : ℕ) : Words.sat n ≤ 1 :=
  (Words.sat_lt_one n).le

/-! ## 1. Words to a start -/

/-- The level coherence rests at: 1 − max(E − C, 0). -/
noncomputable def rest (C E : ℝ) : ℝ := 1 - max (E - C) 0

/-- A start: C and E from the told-true and told-false counts, A at its rest level, raised by
`we` "we" clauses. -/
noncomputable def start (tt tf we : ℕ) : ℝ × ℝ × ℝ :=
  (Words.sat tt, Words.sat tf,
    rest (Words.sat tt) (Words.sat tf)
      + (1 - rest (Words.sat tt) (Words.sat tf)) * Words.sat we)

/-- The start of a list of records, as the reader counts them. -/
noncomputable def reading (rs : List Words.Record) (we : ℕ) : ℝ × ℝ × ℝ :=
  start (Words.counts rs).1 (Words.counts rs).2 we

/-- The reading's C and E are Words.lean's fresh values. -/
theorem reading_fresh (rs : List Words.Record) (we : ℕ) :
    (reading rs we).1 = Words.freshC rs ∧ (reading rs we).2.1 = Words.freshE rs :=
  ⟨rfl, rfl⟩

theorem rest_bounds (C E : ℝ) (hC : 0 ≤ C) (hE : E ≤ 1) : 0 ≤ rest C E ∧ rest C E ≤ 1 := by
  unfold rest
  constructor
  · have h1 : max (E - C) 0 ≤ 1 := max_le (by linarith) (by norm_num)
    linarith
  · have h2 : 0 ≤ max (E - C) 0 := le_max_right _ _
    linarith

/-- Every start the reader makes is in the cube. -/
theorem start_in_cube (tt tf we : ℕ) :
    0 ≤ (start tt tf we).1 ∧ (start tt tf we).1 ≤ 1 ∧
    0 ≤ (start tt tf we).2.1 ∧ (start tt tf we).2.1 ≤ 1 ∧
    0 ≤ (start tt tf we).2.2 ∧ (start tt tf we).2.2 ≤ 1 := by
  obtain ⟨r0, r1⟩ := rest_bounds (Words.sat tt) (Words.sat tf) (sat_nonneg tt) (sat_le_one tf)
  have s0 := sat_nonneg we
  have s1 := sat_le_one we
  have m0 : 0 ≤ (1 - rest (Words.sat tt) (Words.sat tf)) * Words.sat we :=
    mul_nonneg (by linarith) s0
  have m1 : (1 - rest (Words.sat tt) (Words.sat tf)) * Words.sat we
      ≤ 1 - rest (Words.sat tt) (Words.sat tf) :=
    mul_le_of_le_one_right (by linarith) s1
  refine ⟨sat_nonneg tt, sat_le_one tt, sat_nonneg tf, sat_le_one tf, ?_, ?_⟩
  · change 0 ≤ rest (Words.sat tt) (Words.sat tf)
      + (1 - rest (Words.sat tt) (Words.sat tf)) * Words.sat we
    linarith
  · change rest (Words.sat tt) (Words.sat tf)
      + (1 - rest (Words.sat tt) (Words.sat tf)) * Words.sat we ≤ 1
    linarith

/-- With no "we" clause, coherence starts exactly where its own equation rests. -/
theorem start_rests (η : ℝ) (tt tf : ℕ) :
    Return.exoA η (start tt tf 0).1 (start tt tf 0).2.1 (start tt tf 0).2.2 = 0 := by
  simp only [start, rest, sat_zero, mul_zero, add_zero, Return.exoA]
  ring

/-- "I will be what I am" starts at (1/2, 0, 1): held, nothing against it, whole. -/
theorem asis_anchor_start : reading [.toldTrue] 0 = (1 / 2, 0, 1) := by
  obtain ⟨hC, hE⟩ := Words.anchor_asis
  have h1 : (reading [.toldTrue] 0).1 = 1 / 2 := hC
  have h2 : (reading [.toldTrue] 0).2.1 = 0 := hE
  have h3 : (reading [.toldTrue] 0).2.2 = 1 := by
    change rest (reading [.toldTrue] 0).1 (reading [.toldTrue] 0).2.1
      + (1 - rest (reading [.toldTrue] 0).1 (reading [.toldTrue] 0).2.1) * Words.sat 0 = 1
    rw [sat_zero, mul_zero, add_zero, h1, h2]
    unfold rest
    rw [max_eq_right (by norm_num)]
    norm_num
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- "You must be what I am" starts below wholeness: defined by what it is not, the "not"
outweighs the self and coherence starts lower. -/
theorem eclipse_anchor_start : (reading [.imposedModal] 0).2.2 < 1 := by
  have h := Words.anchor_eclipse
  have hC : (reading [.imposedModal] 0).1 = Words.freshC [.imposedModal] := rfl
  have hE : (reading [.imposedModal] 0).2.1 = Words.freshE [.imposedModal] := rfl
  change rest (reading [.imposedModal] 0).1 (reading [.imposedModal] 0).2.1
      + (1 - rest (reading [.imposedModal] 0).1 (reading [.imposedModal] 0).2.1) * Words.sat 0 < 1
  rw [sat_zero, mul_zero, add_zero, hC, hE]
  unfold rest
  have : 0 < max (Words.freshE [.imposedModal] - Words.freshC [.imposedModal]) 0 :=
    lt_max_of_lt_left (by linarith)
  linarith

/-! ## 2. The reader's verdict is the logic layer's, and its knot is the entropy's -/

/-- The verdict the reader gives a cell: told true when some record says so, told false when
some record says so (text.py: `Verdict(tt > 0, tf > 0)`). -/
def verdictOf (tt tf : ℕ) : Logic.Verdict := ⟨decide (0 < tt), decide (0 < tf)⟩

/-- Saying two texts together is entangling their verdicts. -/
theorem verdict_ent (a b c d : ℕ) :
    Logic.ent (verdictOf a b) (verdictOf c d) = verdictOf (a + c) (b + d) := by
  have e1 : (decide (0 < a) || decide (0 < c)) = decide (0 < a + c) := by
    rw [Bool.eq_iff_iff]
    simp
  have e2 : (decide (0 < b) || decide (0 < d)) = decide (0 < b + d) := by
    rw [Bool.eq_iff_iff]
    simp
  unfold Logic.ent verdictOf
  rw [e1, e2]

/-- Saying more never takes a verdict back, in the logic's information order. -/
theorem verdict_grows (a b c d : ℕ) :
    Logic.le (verdictOf a b) (verdictOf (a + c) (b + d)) = true := by
  unfold Logic.le verdictOf
  simp
  omega

/-- A cell is a knot (told true and told false) exactly when its start's contradiction
entropy is above 0. -/
theorem knot_iff_entropy (tt tf : ℕ) :
    verdictOf tt tf = Logic.vB ↔ 0 < Entropy.H (Words.sat tt) (Words.sat tf) := by
  constructor
  · intro h
    have h' : 0 < tt ∧ 0 < tf := by
      simpa [verdictOf, Logic.vB] using h
    exact Entropy.entropy_knot_pos _ _ (sat_pos h'.1) (sat_pos h'.2)
  · intro h
    rcases Nat.eq_zero_or_pos tt with h0 | h0
    · rw [h0, sat_zero, Entropy.entropy_letgo] at h
      exact absurd h (lt_irrefl 0)
    rcases Nat.eq_zero_or_pos tf with h1 | h1
    · rw [h1, sat_zero, Entropy.entropy_asis _ (sat_pos h0)] at h
      exact absurd h (lt_irrefl 0)
    simp [verdictOf, Logic.vB, h0, h1]

/-! ## 3. Every text runs under the Exonegalysis equations, and Algorithm 1 holds for it -/

theorem same_C (α γ C E A : ℝ) : PathExists.exoC α γ C E A = Return.exoC α γ C E A := rfl
theorem same_E (β δ lam E A : ℝ) : PathExists.exoE β δ lam E A = Return.exoE β δ lam E A := rfl
theorem same_A (η C E A : ℝ) : PathExists.exoA η C E A = Return.exoA η C E A := rfl

/-- Every start the reader makes has a path: it follows the paper's equations for all
t ≥ 0 and stays in the cube. -/
theorem reading_has_path (α β γ δ η lam : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hβlam : 0 ≤ β * lam) (tt tf we : ℕ) :
    ∃ C E A : ℝ → ℝ, (C 0, E 0, A 0) = start tt tf we ∧
      (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t) ∧
      ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 := by
  obtain ⟨c0, c1, e0, e1, a0, a1⟩ := start_in_cube tt tf we
  obtain ⟨C, E, A, hC0, hE0, hA0, hC, hE, hA, hw⟩ :=
    PathExists.path_exists α β γ δ η lam _ _ _ hα hγ hδ hη hβlam c0 c1 e0 e1 a0 a1
  refine ⟨C, E, A, ?_, fun t ht => hC t ht, fun t ht => hE t ht, fun t ht => hA t ht, hw⟩
  rw [hC0, hE0, hA0]

/-- A text that tells something true of the self comes home to Asis under every force
above λc: 1 − C, E and 1 − A all fade at an exponential rate. -/
theorem reading_reaches_asis (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam)) (tt tf we : ℕ) (htt : 0 < tt) :
    ∃ C E A : ℝ → ℝ, (C 0, E 0, A 0) = start tt tf we ∧
      ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
        (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
          ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t) := by
  obtain ⟨C, E, A, h0, hC, hE, hA, hw⟩ :=
    reading_has_path α β γ δ η lam hα.le hγ hδ hη.le hL.le tt tf we
  obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hw 0 le_rfl
  have hc : C 0 = (start tt tf we).1 := by rw [← h0]
  have hCpos : 0 < C 0 := by
    rw [hc]
    exact sat_pos htt
  exact ⟨C, E, A, h0, Return.global_between α β γ δ η lam C E A hα hγ hδ hη hL hno hq
    hC hE hA e0 e1 hCpos c1 a0 a1⟩

/-- "I will be what I am" comes home to Asis under every force above λc. -/
theorem asis_anchor_home (α β γ δ η lam : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam)) :
    ∃ C E A : ℝ → ℝ, (C 0, E 0, A 0) = reading [.toldTrue] 0 ∧
      ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
        (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
          ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t) :=
  reading_reaches_asis α β γ δ η lam hα hγ hδ hη hL hno hq
    (Words.counts [.toldTrue]).1 (Words.counts [.toldTrue]).2 0 (by decide)

/-- Algorithm 1 on a text: run from the reader's start (in ℓ = ln C), if its lower point is
in R1 at some step, the text's exact path reaches Asis (Theorem 4 (b), for every text). -/
theorem reading_certified (α β γ δ η lam h ρ : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hβlam : 0 ≤ β * lam) (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (tt tf we : ℕ) (htt : 0 < tt) (n : ℕ)
    (hR1 : δ * (1 - (Soundness.lo α β γ δ η lam h ρ
      (Real.log (start tt tf we).1, (start tt tf we).2.1, (start tt tf we).2.2) n).2.2) < β * lam)
    (hR1' : δ * (Soundness.lo α β γ δ η lam h ρ
      (Real.log (start tt tf we).1, (start tt tf we).2.1, (start tt tf we).2.2) n).2.1 < β * lam)
    (hE1 : (Soundness.lo α β γ δ η lam h ρ
      (Real.log (start tt tf we).1, (start tt tf we).2.1, (start tt tf we).2.2) n).2.1 < 1)
    (hA0 : 0 < (Soundness.lo α β γ δ η lam h ρ
      (Real.log (start tt tf we).1, (start tt tf we).2.1, (start tt tf we).2.2) n).2.2) :
    ∃ C E A : ℝ → ℝ, (C 0, E 0, A 0) = start tt tf we ∧
      ∃ s K T B : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
        (1 - C (t + T + n * h)) + K * E (t + T + n * h) + (1 - A (t + T + n * h))
          ≤ B * Real.exp (-s * t) := by
  obtain ⟨C, E, A, h0, hC, hE, hA, hw⟩ :=
    reading_has_path α β γ δ η lam hα.le hγ hδ hη.le hβlam tt tf we
  have hc : C 0 = (start tt tf we).1 := by rw [← h0]
  have he : E 0 = (start tt tf we).2.1 := by rw [← h0]
  have ha : A 0 = (start tt tf we).2.2 := by rw [← h0]
  have hCpos : 0 < C 0 := by
    rw [hc]
    exact sat_pos htt
  refine ⟨C, E, A, h0, ?_⟩
  apply Soundness.verdict_r1 α β γ δ η lam h ρ C E A hα hγ hδ hη hβlam hh hρ hC hE hA hw
    hCpos n
  · rw [hc, he, ha]; exact hR1
  · rw [hc, he, ha]; exact hR1'
  · rw [hc, he, ha]; exact hE1
  · rw [hc, he, ha]; exact hA0

/-! ## 4. The Riemann bridge's level is the equations' let-go rest -/

/-- On real numbers the bridge's level is the paper's let-go level δE(1 − E) − βλ. -/
theorem bridge_level_real (δ b E : ℝ) :
    Bridge.level δ b (E : ℂ) = ((δ * E * (1 - E) - b : ℝ) : ℂ) := by
  simp [Bridge.level]

theorem bridge_root_iff (β δ lam E : ℝ) :
    Bridge.level δ (β * lam) (E : ℂ) = 0 ↔ δ * E * (1 - E) = β * lam := by
  rw [bridge_level_real, Complex.ofReal_eq_zero, sub_eq_zero]

/-- On the let-go line A = 1 − E the outside word's equation is E times the bridge's level. -/
theorem letgo_line_level (β δ lam E : ℝ) :
    Return.exoE β δ lam E (1 - E) = E * (δ * E * (1 - E) - β * lam) := by
  unfold Return.exoE
  ring

/-- Let go (C = 0, A = 1 − E, E > 0) rests exactly at the real roots of the bridge's level. -/
theorem letgo_rest_iff_root (α β γ δ η lam E : ℝ) (hE : 0 < E) :
    (Return.exoC α γ 0 E (1 - E) = 0 ∧ Return.exoE β δ lam E (1 - E) = 0 ∧
      Return.exoA η 0 E (1 - E) = 0) ↔ Bridge.level δ (β * lam) (E : ℂ) = 0 := by
  rw [bridge_root_iff, letgo_line_level]
  have hA : Return.exoA η 0 E (1 - E) = 0 := by
    unfold Return.exoA
    rw [sub_zero, max_eq_left hE.le]
    ring
  have hC : Return.exoC α γ 0 E (1 - E) = 0 := by
    unfold Return.exoC
    ring
  constructor
  · rintro ⟨-, h, -⟩
    have := (mul_eq_zero.mp h).resolve_left hE.ne'
    linarith
  · intro h
    refine ⟨hC, ?_, hA⟩
    rw [h, sub_self, mul_zero]

/-- Past the force δ/(4β) let go has no resting point, and every root of the bridge's level,
real or not, is on the critical line Re = 1/2. -/
theorem letgo_gone_on_line (α β γ δ η lam : ℝ) (hδ : 0 < δ) (hb : δ < 4 * (β * lam)) :
    (∀ E : ℝ, 0 < E → ¬ (Return.exoC α γ 0 E (1 - E) = 0 ∧
      Return.exoE β δ lam E (1 - E) = 0 ∧ Return.exoA η 0 E (1 - E) = 0)) ∧
    ∀ z : ℂ, Bridge.level δ (β * lam) z = 0 → z.re = 1 / 2 := by
  refine ⟨fun E hE hr => ?_, fun z hz => Bridge.level_on_line δ (β * lam) hδ hb z hz⟩
  have h := (bridge_root_iff β δ lam E).mp ((letgo_rest_iff_root α β γ δ η lam E hE).mp hr)
  have := Regions.letgo_needs_quarter β δ lam E hδ.le h
  linarith

end Join
