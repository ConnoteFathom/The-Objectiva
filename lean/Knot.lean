/-!
# The Knot Principle and withdrawal

The four Belnap-Dunn verdicts as two records: told true, told false.
Same rules as `objectiva/logic.py`. Needs plain Lean only (no Mathlib).
-/

namespace Knot

-- A verdict: has it been told true? has it been told false?
structure Verdict where
  toldTrue  : Bool
  toldFalse : Bool
  deriving DecidableEq, Repr

-- Knot negation: "not" swaps the two records, it erases neither
def neg (v : Verdict) : Verdict := ⟨v.toldFalse, v.toldTrue⟩

-- The knot: told true and told false at once ("We're not")
def knot : Verdict := ⟨true, true⟩

-- Knot Principle: saying "not" to a knot leaves the knot
theorem knot_survives_not : neg knot = knot := rfl

-- Saying "not" twice brings back exactly what was there
theorem not_not (v : Verdict) : neg (neg v) = v := by
  cases v
  rfl

-- Withdrawal: drop the told-false record, keep the told-true one
def withdraw (v : Verdict) : Verdict := ⟨v.toldTrue, false⟩

-- Withdrawing a knot leaves plain "told true": the self holds (Asis)
theorem withdraw_knot : withdraw knot = ⟨true, false⟩ := rfl

-- Withdrawing twice changes nothing more
theorem withdraw_twice (v : Verdict) : withdraw (withdraw v) = withdraw v := rfl

end Knot
