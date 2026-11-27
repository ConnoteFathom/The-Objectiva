/-!
# The logic layer: four verdicts, entangling, the knot operator, Theorem 1

The paper's four verdicts as two records (told true, told false), with the
operators of Step 1 and Theorem 1 of Step 2. Same rules as `objectiva/logic.py`.
Needs plain Lean only (no Mathlib). Every proof checks all the cases.
-/

namespace Logic

structure Verdict where
  toldTrue  : Bool
  toldFalse : Bool
  deriving DecidableEq, Repr

def vN : Verdict := ⟨false, false⟩  -- neither
def vT : Verdict := ⟨true, false⟩   -- told true only
def vF : Verdict := ⟨false, true⟩   -- told false only
def vB : Verdict := ⟨true, true⟩    -- both: a knot

/-- Knot negation: swap the two records. -/
def neg (u : Verdict) : Verdict := ⟨u.toldFalse, u.toldTrue⟩
/-- And, Or: the usual four-valued rules. -/
def conj (u w : Verdict) : Verdict := ⟨u.toldTrue && w.toldTrue, u.toldFalse || w.toldFalse⟩
def disj (u w : Verdict) : Verdict := ⟨u.toldTrue || w.toldTrue, u.toldFalse && w.toldFalse⟩
/-- Entangling (also Ambiture): keep everything either side was told. -/
def ent (u w : Verdict) : Verdict := ⟨u.toldTrue || w.toldTrue, u.toldFalse || w.toldFalse⟩
/-- Withdrawal: drop the told-false record. -/
def withdraw (u : Verdict) : Verdict := ⟨u.toldTrue, false⟩
/-- Information order: `w` tells at least everything `u` tells. -/
def le (u w : Verdict) : Bool := (!u.toldTrue || w.toldTrue) && (!u.toldFalse || w.toldFalse)

/-! ## Entangling -/

theorem ent_comm (u w : Verdict) : ent u w = ent w u := by
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases w with ⟨_ | _, _ | _⟩ <;> decide

theorem ent_assoc (u w z : Verdict) : ent (ent u w) z = ent u (ent w z) := by
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases w with ⟨_ | _, _ | _⟩ <;>
    rcases z with ⟨_ | _, _ | _⟩ <;> decide

theorem ent_idem (u : Verdict) : ent u u = u := by
  rcases u with ⟨_ | _, _ | _⟩ <;> decide

theorem ent_neither (u : Verdict) : ent u vN = u := by
  rcases u with ⟨_ | _, _ | _⟩ <;> decide

/-- Entangling never loses anything already told. -/
theorem ent_grows (u w : Verdict) : le u (ent u w) = true := by
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases w with ⟨_ | _, _ | _⟩ <;> decide

/-- Entangling a claim with its own "not" makes a knot. -/
theorem knot_from_entangling : ent vT (neg vT) = vB := by decide

/-! ## Order -/

theorem neg_mono (u w : Verdict) (h : le u w = true) : le (neg u) (neg w) = true := by
  revert h
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases w with ⟨_ | _, _ | _⟩ <;> decide

theorem conj_mono (u u' w w' : Verdict) (h1 : le u u' = true) (h2 : le w w' = true) :
    le (conj u w) (conj u' w') = true := by
  revert h1 h2
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases u' with ⟨_ | _, _ | _⟩ <;>
    rcases w with ⟨_ | _, _ | _⟩ <;> rcases w' with ⟨_ | _, _ | _⟩ <;> decide

theorem disj_mono (u u' w w' : Verdict) (h1 : le u u' = true) (h2 : le w w' = true) :
    le (disj u w) (disj u' w') = true := by
  revert h1 h2
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases u' with ⟨_ | _, _ | _⟩ <;>
    rcases w with ⟨_ | _, _ | _⟩ <;> rcases w' with ⟨_ | _, _ | _⟩ <;> decide

/-- Withdrawal only ever takes away. -/
theorem withdraw_lowers (u : Verdict) : le (withdraw u) u = true := by
  rcases u with ⟨_ | _, _ | _⟩ <;> decide

/-! ## The knot operator K_B(S) = [S] ⊗ ~[B], one element at a time -/

def kop (inS inB : Bool) : Verdict :=
  ent (if inS then vT else vN) (if inB then neg vT else vN)

/-- Said and negated: knot. Only said: true. Only negated: false. Neither: neither. -/
theorem knot_regions :
    kop true true = vB ∧ kop true false = vT ∧ kop false true = vF ∧ kop false false = vN := by
  decide

/-! ## Theorem 1 -/

inductive Formula where
  | atom : Nat → Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula

def eval : Formula → (Nat → Verdict) → Verdict
  | .atom x, v => v x
  | .neg φ, v => neg (eval φ v)
  | .conj φ ψ, v => conj (eval φ v) (eval ψ v)
  | .disj φ ψ, v => disj (eval φ v) (eval ψ v)

/-- (a) No explosion: p and not-p can both hold without q holding. -/
theorem non_explosion : ∃ v : Nat → Verdict,
    (eval (.atom 0) v).toldTrue = true ∧ (eval (.neg (.atom 0)) v).toldTrue = true ∧
      (eval (.atom 1) v).toldTrue = false :=
  ⟨fun x => if x = 0 then vB else vN, by decide⟩

/-- (b) "x and not x" holds exactly when x is a knot. -/
theorem contradiction_is_knot (u : Verdict) : (conj u (neg u)).toldTrue = true ↔ u = vB := by
  rcases u with ⟨_ | _, _ | _⟩ <;> decide

/-- (d) Permanence: entangling with anything never takes back a verdict, for any formula. -/
theorem permanence (φ : Formula) (v w : Nat → Verdict) :
    le (eval φ v) (eval φ (fun x => ent (v x) (w x))) = true := by
  induction φ with
  | atom x => exact ent_grows (v x) (w x)
  | neg φ ih => exact neg_mono _ _ ih
  | conj φ ψ ih1 ih2 => exact conj_mono _ _ _ _ ih1 ih2
  | disj φ ψ ih1 ih2 => exact disj_mono _ _ _ _ ih1 ih2

end Logic
