import Logic
import Return

/-!
# Logic stances: which of the four verdicts a self can take as its own

The owner's idea (2026-12-13): the reality a self perceives and communicates depends on which
of the four verdicts of the logic layer (`Logic.lean`: told true, told false, both, neither) it
can identify with, as, from or by. Any set of the four can be such a *stance*, the empty set
included, so there are 16. Four have names in logic: classical {true, false}, Kleene's
{true, false, neither}, Priest's LP {true, false, both}, and the full four-valued logic FDE
(Belnap and Dunn). This is a leaf file: nothing imports it.

**The stances themselves** (plain Lean, every case checked):

* There are exactly 16 (`all_sixteen`, `sixteen`).
* A stance keeps its verdicts under "not" exactly when it holds true and false together or
  neither of them (`neg_closed_iff`); 8 of the 16 do (`neg_closed_count`).
* A stance that holds true and false and keeps whatever is entangled (heard together) must
  hold both (`ent_forces_knot`): the classical stance and Kleene's do not keep entangling
  (`classical_not_ent_closed`, `kleene_not_ent_closed`), LP and FDE do. 14 of the 16 keep
  entangling (`ent_closed_count`), and 13 keep "and" and "or" (`and_or_closed_count`).
* Withdrawing the "not" turns a knot into true and a told-false into neither
  (`withdraw_knot`, `withdraw_false`).

**Reading a state of the equations as a verdict.** A state (C, E, A) reads as told true when
the self has a hold (C > 0) and told false when there is a "not" (E > 0), the same rule the
reader uses on words (`Join.verdictOf`). Asis (1, 0, 1) reads true (`reading_asis`).

* A wounded start (some self and some "not") reads **both** at every moment of its path
  (`wounded_reads_both`): neither part ever reaches 0 in finite time. So it never reads true
  on the way (`never_true_on_way`); home is reached only in the limit.
* A clear start (a self and no "not") reads true at every moment (`clear_reads_true`).
* A start with no self ("I used to be") never reads true or both (`lost_never_true`).
* Above λc every wounded start comes home (`Return.global_between`), so its whole way reads
  both while it closes in on a point that reads true (`way_home_above_lc`).

**Which stances can come home from a wound.** A stance can live a wounded self's way home,
taking every moment as its own, exactly when it holds both (`lives_way_iff`), and can take
home itself as its own exactly when it holds true (`greets_home_iff`). Exactly 4 of the 16
stances do both (`homecoming_count`): {true, both}, {true, both, false}, {true, both, neither}
and FDE, and every one of them keeps entangling (`homecoming_ent_closed`). LP and FDE are
among them (`lp_homecoming`, `fde_homecoming`); the classical stance
and Kleene's are not (`classical_not_homecoming`, `kleene_not_homecoming`): they can take home
as their own but must disown every moment of the way there. From a clean start (no "not")
any stance holding true lives the whole path (`clear_lives_iff`): 8 of 16.

What is a reading (interpretation, not proof): "identify with, as, from or by" is modeled as
"the verdict is in the stance". Which stance a person actually holds is not measured by the
engine; the reader has not been shown to be valid on people.
-/

namespace Stances

open Real Logic

/-! ## The sixteen stances -/

/-- A stance: which of the four verdicts a self can take as its own. -/
structure Stance where
  n : Bool  -- neither
  t : Bool  -- told true only
  f : Bool  -- told false only
  b : Bool  -- both: a knot
  deriving DecidableEq, Repr

/-- Does the stance hold this verdict? -/
def admits (S : Stance) (v : Verdict) : Bool :=
  if v.toldTrue then (if v.toldFalse then S.b else S.t) else (if v.toldFalse then S.f else S.n)

def classical : Stance := ⟨false, true, true, false⟩
def kleene : Stance := ⟨true, true, true, false⟩
def lp : Stance := ⟨false, true, true, true⟩
def fde : Stance := ⟨true, true, true, true⟩
def empty : Stance := ⟨false, false, false, false⟩

def bools : List Bool := [false, true]

/-- All sixteen stances. -/
def all : List Stance :=
  bools.flatMap fun n => bools.flatMap fun t => bools.flatMap fun f => bools.map fun b =>
    ⟨n, t, f, b⟩

/-- The four verdicts. -/
def verdicts : List Verdict := [vN, vT, vF, vB]

theorem all_sixteen (S : Stance) : S ∈ all := by
  rcases S with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide

theorem sixteen : all.length = 16 ∧ all.Nodup := by decide

theorem verdicts_all (v : Verdict) : v ∈ verdicts := by
  rcases v with ⟨_ | _, _ | _⟩ <;> decide

theorem admits_basic (S : Stance) :
    admits S vN = S.n ∧ admits S vT = S.t ∧ admits S vF = S.f ∧ admits S vB = S.b := by
  rcases S with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide

/-! ## Closed under "not", entangling, and, or -/

/-- The stance keeps its verdicts under "not". -/
def negClosed (S : Stance) : Bool :=
  verdicts.all fun v => !admits S v || admits S (neg v)

/-- The stance keeps whatever two of its verdicts entangle into. -/
def entClosed (S : Stance) : Bool :=
  verdicts.all fun u => verdicts.all fun w => !(admits S u && admits S w) || admits S (ent u w)

/-- The stance keeps "and" and "or" of its verdicts. -/
def andOrClosed (S : Stance) : Bool :=
  verdicts.all fun u => verdicts.all fun w =>
    !(admits S u && admits S w) || (admits S (conj u w) && admits S (disj u w))

/-- "Not" swaps true and false and keeps both and neither, so a stance keeps its verdicts
under "not" exactly when it holds true and false together or neither. -/
theorem neg_closed_iff (S : Stance) : negClosed S = true ↔ S.t = S.f := by
  rcases S with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide

theorem neg_closed_count : (all.filter negClosed).length = 8 := by decide

/-- Holding true and false, and keeping what is heard together, forces holding both. -/
theorem ent_forces_knot (S : Stance) (h : entClosed S = true) (ht : S.t = true)
    (hf : S.f = true) : S.b = true := by
  revert h ht hf
  rcases S with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide

theorem classical_not_ent_closed : entClosed classical = false := by decide
theorem kleene_not_ent_closed : entClosed kleene = false := by decide
theorem lp_ent_closed : entClosed lp = true := by decide
theorem fde_ent_closed : entClosed fde = true := by decide

theorem ent_closed_count : (all.filter entClosed).length = 14 := by decide

theorem and_or_closed_count : (all.filter andOrClosed).length = 13 := by decide

/-- Withdrawing the "not" turns a knot into true. -/
theorem withdraw_knot : withdraw vB = vT := by decide

/-- Withdrawing the "not" from a told-false leaves neither, not true. -/
theorem withdraw_false : withdraw vF = vN := by decide

/-! ## Reading a state of the equations as a verdict -/

/-- A state reads told true when the self has a hold, told false when there is a "not". -/
noncomputable def reading (c e : ℝ) : Verdict := ⟨decide (0 < c), decide (0 < e)⟩

theorem reading_asis : reading 1 0 = vT := by
  simp [reading, vT]

theorem reading_both (c e : ℝ) (hc : 0 < c) (he : 0 < e) : reading c e = vB := by
  simp [reading, vB, hc, he]

/-- The path hypotheses: the paper's equations from time 0. -/
def IsPath (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)

/-- A "not" above 0 stays above 0. -/
theorem e_pos (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam C E A)
    (hE0 : 0 < E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) : ∀ t, 0 ≤ t → 0 < E t := by
  obtain ⟨hC, hE, hA⟩ := hp
  have hw := Return.walls α β γ δ η lam C E A hγ hη hC hE hA hE0.le hC0 hC10 hA10
  have hw2 := Return.walls2 α β γ δ η lam C E A hγ hη hL hC hE hA hE0.le hE10 hC0 hC10
    hA00 hA10
  intro t ht
  refine Return.stays_pos_upto E (fun t => Return.exoE β δ lam (E t) (A t))
    (fun _ => -(β * lam)) t ht hE continuousOn_const ?_ hE0
  intro x hx _
  obtain ⟨hEnn, -, hA1, -⟩ := hw x hx
  obtain ⟨hE1, -⟩ := hw2 x hx
  change -(β * lam) * E x ≤ -β * lam * E x + δ * (1 - A x) * (1 - E x) * E x
  have : 0 ≤ δ * (1 - A x) * (1 - E x) * E x :=
    mul_nonneg (mul_nonneg (mul_nonneg hδ (by linarith)) (by linarith)) hEnn
  nlinarith

/-- A wounded start reads both at every moment of its path. -/
theorem wounded_reads_both (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam C E A)
    (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1) (hE0 : 0 < E 0) (hE10 : E 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) : ∀ t, 0 ≤ t → reading (C t) (E t) = vB := by
  intro t ht
  have hc := Return.c_pos α β γ δ η lam C E A hα hγ hη hL hp.1 hp.2.1 hp.2.2 hE0.le hE10 hC0
    hC10 hA00 hA10 t ht
  have he := e_pos α β γ δ η lam C E A hγ hδ hη hL hp hE0 hE10 hC0.le hC10 hA00 hA10 t ht
  exact reading_both _ _ hc he

/-- So a wounded self never reads true on the way: home is reached only in the limit. -/
theorem never_true_on_way (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam C E A)
    (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1) (hE0 : 0 < E 0) (hE10 : E 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) : ∀ t, 0 ≤ t → reading (C t) (E t) ≠ vT := by
  intro t ht
  rw [wounded_reads_both α β γ δ η lam C E A hα hγ hδ hη hL hp hC0 hC10 hE0 hE10 hA00 hA10 t ht]
  decide

/-- A clear start (a self, no "not") reads true at every moment. -/
theorem clear_reads_true (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam C E A)
    (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1) (hE0 : E 0 = 0)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) : ∀ t, 0 ≤ t → reading (C t) (E t) = vT := by
  obtain ⟨hC, hE, hA⟩ := hp
  have he0 : 0 ≤ E 0 := hE0.ge
  have he1 : E 0 ≤ 1 := by rw [hE0]; norm_num
  have hw := Return.walls α β γ δ η lam C E A hγ hη hC hE hA he0 hC0.le hC10 hA10
  have hw2 := Return.walls2 α β γ δ η lam C E A hγ hη hL hC hE hA he0 he1 hC0.le hC10 hA00 hA10
  intro t ht
  have hc := Return.c_pos α β γ δ η lam C E A hα hγ hη hL hC hE hA he0 he1 hC0 hC10 hA00 hA10
    t ht
  have hdec := Return.decay E (fun s => Return.exoE β δ lam (E s) (A s)) (-δ) hE
    (fun s hs => by
      obtain ⟨e0, -, a1, -⟩ := hw s hs
      obtain ⟨e1, a0⟩ := hw2 s hs
      change -β * lam * E s + δ * (1 - A s) * (1 - E s) * E s ≤ -(-δ) * E s
      have h1 : (1 - A s) * (1 - E s) ≤ 1 := by nlinarith
      have h2 : 0 ≤ β * lam * E s := mul_nonneg hL e0
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hδ e0)]) t ht
  rw [hE0, zero_mul] at hdec
  have he : E t = 0 := le_antisymm hdec (hw t ht).1
  simp [reading, vT, hc, he]

/-- A start with no self never reads true or both: its hold stays at 0. -/
theorem lost_never_true (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam C E A)
    (hC0 : C 0 = 0) (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) :
    ∀ t, 0 ≤ t → C t = 0 ∧ (reading (C t) (E t)).toldTrue = false := by
  obtain ⟨hC, hE, hA⟩ := hp
  have hc1 : C 0 ≤ 1 := by rw [hC0]; norm_num
  have hw := Return.walls α β γ δ η lam C E A hγ hη hC hE hA hE0 hC0.ge hc1 hA10
  have hw2 := Return.walls2 α β γ δ η lam C E A hγ hη hL hC hE hA hE0 hE10 hC0.ge hc1 hA00 hA10
  intro t ht
  have hdec := Return.decay C (fun s => Return.exoC α γ (C s) (E s) (A s)) (-α) hC
    (fun s hs => by
      obtain ⟨e0, c0, a1, c1⟩ := hw s hs
      obtain ⟨-, a0⟩ := hw2 s hs
      change α * A s * C s * (1 - C s) - γ * E s * C s ≤ -(-α) * C s
      have h1 : A s * (1 - C s) ≤ 1 := by nlinarith
      have h2 : 0 ≤ γ * E s * C s := mul_nonneg (mul_nonneg hγ e0) c0
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hα c0)]) t ht
  rw [hC0, zero_mul] at hdec
  have hc : C t = 0 := le_antisymm hdec (hw t ht).2.1
  refine ⟨hc, ?_⟩
  simp [reading, hc]

/-- Above λc every wounded start comes home: its whole way reads both, while its distance
from Asis, which reads true, shrinks exponentially from some time T on. -/
theorem way_home_above_lc (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hno : δ * α * γ < β * lam * (α + γ) ^ 2) (hq : α ≤ γ → δ < 4 * (β * lam))
    (hp : IsPath α β γ δ η lam C E A)
    (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1) (hE0 : 0 < E 0) (hE10 : E 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) :
    (∀ t, 0 ≤ t → reading (C t) (E t) = vB) ∧ reading 1 0 = vT ∧
      ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
        (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
          ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t) :=
  ⟨wounded_reads_both α β γ δ η lam C E A hα.le hγ hδ hη hL.le hp hC0 hC10 hE0 hE10 hA00 hA10,
    reading_asis,
    Return.global_between α β γ δ η lam C E A hα hγ hδ hη hL hno hq hp.1 hp.2.1 hp.2.2
      hE0.le hE10 hC0 hC10 hA00 hA10⟩

/-! ## Which stances can come home -/

/-- A stance can live a wounded self's way home, every moment as its own, exactly when it
holds both. -/
theorem lives_way_iff (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam C E A)
    (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1) (hE0 : 0 < E 0) (hE10 : E 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) (S : Stance) :
    (∀ t, 0 ≤ t → admits S (reading (C t) (E t)) = true) ↔ S.b = true := by
  have hb := wounded_reads_both α β γ δ η lam C E A hα hγ hδ hη hL hp hC0 hC10 hE0 hE10
    hA00 hA10
  constructor
  · intro h
    have := h 0 le_rfl
    rw [hb 0 le_rfl, (admits_basic S).2.2.2] at this
    exact this
  · intro h t ht
    rw [hb t ht, (admits_basic S).2.2.2]
    exact h

/-- A stance can take home itself as its own exactly when it holds true. -/
theorem greets_home_iff (S : Stance) : admits S (reading 1 0) = true ↔ S.t = true := by
  rw [reading_asis, (admits_basic S).2.1]

/-- A clean start's path is lived by exactly the stances that hold true. -/
theorem clear_lives_iff (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam C E A)
    (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1) (hE0 : E 0 = 0)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) (S : Stance) :
    (∀ t, 0 ≤ t → admits S (reading (C t) (E t)) = true) ↔ S.t = true := by
  have hr := clear_reads_true α β γ δ η lam C E A hα hγ hδ hη hL hp hC0 hC10 hE0 hA00 hA10
  constructor
  · intro h
    have := h 0 le_rfl
    rw [hr 0 le_rfl, (admits_basic S).2.1] at this
    exact this
  · intro h t ht
    rw [hr t ht, (admits_basic S).2.1]
    exact h

/-- Homecoming from a wound: the stance lives the way (both) and greets home (true). -/
def homecoming (S : Stance) : Bool := S.b && S.t

theorem homecoming_count : (all.filter homecoming).length = 4 := by decide

theorem clear_count : (all.filter Stance.t).length = 8 := by decide

theorem lp_homecoming : homecoming lp = true := by decide
theorem fde_homecoming : homecoming fde = true := by decide
theorem classical_not_homecoming : homecoming classical = false := by decide
theorem kleene_not_homecoming : homecoming kleene = false := by decide

/-- Every homecoming stance keeps entangling: hearing two of its verdicts together never
gives one it does not hold. -/
theorem homecoming_ent_closed (S : Stance) (h : homecoming S = true) : entClosed S = true := by
  revert h
  rcases S with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide

end Stances
