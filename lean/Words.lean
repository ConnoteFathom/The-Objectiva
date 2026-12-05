import Mathlib

/-!
# Words to numbers (the Lexomorphia side)

How the engine turns what is said into a cell's starting numbers (text.py,
lexomorph.py). Each clause is read as one record:

  told true          → +1 told-true            ("I am kind", "I will be what I am")
  told false         → +1 told-false           ("I am not kind", "Man Subject")
  imposed            → +1 told-true, +1 told-false
  imposed with modal → +1 told-true, +2 told-false   ("You are what I say to be",
                                                     "You must be what I am")
  left behind        → +1 told-true, +2 told-false   ("I used to be kind")

A fresh cell's C is sat(told-true count) and E is sat(told-false count), with
sat n = n / (n + 1). A cell already held moves one record at a time by
step x n = x + (1 − x)/(n + 2), where n is the count before this record.

Proved here:
* the step rule and sat agree: n records from nothing give exactly n/(n + 1)
  (`step_sat`, `fresh_count`);
* the gap to 1 shrinks by a fixed share each record, from any start
  (`gap_step`, `gap_after`); a step never overshoots and never reaches 1
  (`step_bounds`, `never_whole`, `sat_lt_one`); more records always mean more
  (`sat_strictMono`);
* the order things are said in does not change the counts (`order_free`), and
  saying more never takes a record back (`counts_grow`);
* the three anchor sentences start where the owner placed them (`anchor_asis`,
  `anchor_eclipse`, `anchor_vanature`), and "I used to be" starts as an Eclipse
  (`left_behind_eclipse`); a claim told both true and false is a knot (`told_both_knot`);
* two "not"s cancel in the reader too, matching the logic (`not_not_cancels`, `one_not`).
-/

namespace Words

/-- Activation from a count: 0 ↦ 0, 1 ↦ 1/2, 2 ↦ 2/3, … -/
noncomputable def sat (n : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) + 1)

/-- One more record moves x toward 1 by the share 1/(n + 2). -/
noncomputable def step (x : ℝ) (n : ℕ) : ℝ := x + (1 - x) / ((n : ℝ) + 2)

/-- k records in a row, starting from x when a records were already counted. -/
noncomputable def after (x : ℝ) (a : ℕ) : ℕ → ℝ
  | 0 => x
  | k + 1 => step (after x a k) (a + k)

theorem step_sat (n : ℕ) : step (sat n) n = sat (n + 1) := by
  unfold step sat
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- From nothing, n told-true records give exactly n/(n + 1). -/
theorem fresh_count (n : ℕ) : after 0 0 n = sat n := by
  induction n with
  | zero => simp [after, sat]
  | succ k ih =>
    change step (after 0 0 k) (0 + k) = sat (k + 1)
    rw [ih, zero_add, step_sat]

/-- Each record shrinks the gap to 1 by the factor (n + 1)/(n + 2). -/
theorem gap_step (x : ℝ) (n : ℕ) :
    1 - step x n = (1 - x) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
  unfold step
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- After k records from count a, the gap is (1 − x)(a + 1)/(a + k + 1). -/
theorem gap_after (x : ℝ) (a k : ℕ) :
    1 - after x a k = (1 - x) * (((a : ℝ) + 1) / ((a : ℝ) + k + 1)) := by
  induction k with
  | zero =>
    have h : (a : ℝ) + 1 ≠ 0 := by positivity
    simp [after, h]
  | succ k ih =>
    change 1 - step (after x a k) (a + k) = _
    rw [gap_step, ih]
    have h1 : (a : ℝ) + k + 1 ≠ 0 := by positivity
    have h2 : (a : ℝ) + k + 2 ≠ 0 := by positivity
    have h3 : (a : ℝ) + (k + 1) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- A step never goes backward and never past 1. -/
theorem step_bounds (x : ℝ) (n : ℕ) (_h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ≤ step x n ∧ step x n ≤ 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold step
  constructor
  · have : 0 ≤ (1 - x) / ((n : ℝ) + 2) := div_nonneg (by linarith) (by linarith)
    linarith
  · have : (1 - x) / ((n : ℝ) + 2) ≤ 1 - x := div_le_self (by linarith) (by linarith)
    linarith

/-- A self not yet whole is never made whole by words alone. -/
theorem never_whole (x : ℝ) (n : ℕ) (h : x < 1) : step x n < 1 := by
  have hg := gap_step x n
  have hpos : 0 < (1 - x) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) :=
    mul_pos (by linarith) (by positivity)
  linarith

theorem sat_lt_one (n : ℕ) : sat n < 1 := by
  unfold sat
  rw [div_lt_one (by positivity)]
  linarith

/-- More records always mean a higher activation. -/
theorem sat_strictMono {m n : ℕ} (h : m < n) : sat m < sat n := by
  have hs : ∀ k : ℕ, sat k = 1 - 1 / ((k : ℝ) + 1) := by
    intro k
    unfold sat
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [eq_sub_iff_add_eq, ← add_div, div_self hk]
  rw [hs, hs]
  have hmn : (m : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right h 1
  have := one_div_lt_one_div_of_lt (by positivity) hmn
  linarith

/-- The kinds of record a clause can give. -/
inductive Record
  | toldTrue | toldFalse | imposed | imposedModal | leftBehind | none
  deriving DecidableEq

/-- Told-true records a clause adds. -/
def Record.tt : Record → ℕ
  | .toldTrue => 1 | .toldFalse => 0 | .imposed => 1 | .imposedModal => 1
  | .leftBehind => 1 | .none => 0

/-- Told-false records a clause adds. -/
def Record.tf : Record → ℕ
  | .toldTrue => 0 | .toldFalse => 1 | .imposed => 1 | .imposedModal => 2
  | .leftBehind => 2 | .none => 0

/-- (told-true, told-false) counts of a list of records. -/
def counts (rs : List Record) : ℕ × ℕ := ((rs.map Record.tt).sum, (rs.map Record.tf).sum)

/-- The order things are said in does not change the counts. -/
theorem order_free (rs ss : List Record) (h : rs.Perm ss) : counts rs = counts ss := by
  simp only [counts, (h.map Record.tt).sum_eq, (h.map Record.tf).sum_eq]

/-- Saying more never takes a record back. -/
theorem counts_grow (rs : List Record) (r : Record) :
    (counts rs).1 ≤ (counts (rs ++ [r])).1 ∧ (counts rs).2 ≤ (counts (rs ++ [r])).2 := by
  simp [counts]

/-- A fresh cell's C and E. -/
noncomputable def freshC (rs : List Record) : ℝ := sat (counts rs).1
noncomputable def freshE (rs : List Record) : ℝ := sat (counts rs).2

/-- "I will be what I am": held, with nothing against it (heads for Asis). -/
theorem anchor_asis : freshC [.toldTrue] = 1 / 2 ∧ freshE [.toldTrue] = 0 := by
  norm_num [freshC, freshE, counts, Record.tt, Record.tf, sat]

/-- "You are what I say to be" (the Eclipse anchor; "You must be what I am" reads the same):
the "not" outweighs the self from the start (Eclipse, E > C). -/
theorem anchor_eclipse : freshC [.imposedModal] < freshE [.imposedModal] := by
  norm_num [freshC, freshE, counts, Record.tt, Record.tf, sat]

/-- "Man Subject": no Candature at all (C = 0, the let-go face). -/
theorem anchor_vanature : freshC [.toldFalse] = 0 := by
  norm_num [freshC, counts, Record.tt, sat]

/-- "I used to be kind": still held, through a "not" that outweighs it (Eclipse). -/
theorem left_behind_eclipse :
    0 < freshC [.leftBehind] ∧ freshC [.leftBehind] < freshE [.leftBehind] := by
  norm_num [freshC, freshE, counts, Record.tt, Record.tf, sat]

/-- Told true and told false about the same word: both counts above 0 (the knot b). -/
theorem told_both_knot :
    0 < (counts [.toldTrue, .toldFalse]).1 ∧ 0 < (counts [.toldTrue, .toldFalse]).2 := by
  decide

/-- How a clause with k "not"s is read (owner's choice 2026-11-27): odd is told false,
even is told true. -/
def readNots (k : ℕ) : Record := if k % 2 = 1 then .toldFalse else .toldTrue

/-- Two "not"s cancel, as the logic's double "not" does (Knot.not_not). -/
theorem not_not_cancels (k : ℕ) : readNots (k + 2) = readNots k := by
  unfold readNots
  rw [Nat.add_mod_right]

/-- One "not" is told false; none is told true. -/
theorem one_not : readNots 1 = .toldFalse ∧ readNots 0 = .toldTrue := by
  decide

end Words
