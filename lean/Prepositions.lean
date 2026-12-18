import Stances
import Words

/-!
# With, as, from, by: four ways to take a verdict as one's own

The owner's idea (2026-12-13): the reality a self perceives depends on which of the four
verdicts (told true, told false, both, neither) it can identify **with**, **as**, **from** or
**by**. `Stances.lean` treated the four words as one relation. This file gives each its own
meaning in the model (Claude's reading, 2026-12-18) and proves what follows. This is a leaf
file: nothing imports it.

* **As**: what the self's own state reads as, `Stances.reading` (C > 0 told true, E > 0 told
  false). This is the relation `Stances.lean` studied.
* **From**: where the verdict comes from. The hold C is the part told by the self, the
  outside "not" E the part told by others: `fromSelf`, `fromOther`. Eclipse ("You are what I
  say to be") is identifying from the other.
* **With**: the verdict of a "we": everything the linked selves hold, heard together
  (`withV`, entangling over the group).
* **By**: the verdict reached by the reader's rule from the words said, `byWords` (the same
  rule as `Join.verdictOf`).

**From.** As is exactly from-self and from-other heard together (`as_from_both`); from-self is
the as-verdict with the "not" withdrawn (`from_self_withdraw`). On a wounded self's way home
from-self reads true at every moment and from-other reads false (`wounded_from`), so the
stances that can live the way from the self are exactly the 8 holding true, and from the
other the 8 holding false (`from_self_lives_iff`, `from_other_lives_iff`). At home (Asis)
from-self reads true and from-other reads neither (`from_asis`). So identifying from the self,
a stance comes home whole when it holds true: 8 stances, the classical one among them, which
could not come home *as* (`from_self_home_count`, `classical_from_self_not_as`); identifying
from the other it comes home only if it holds false and neither: 4 stances, Kleene's among
them, the classical one and LP not (`from_other_home_count`, `kleene_from_other`). At an
Eclipse (a self still held under a larger "not") from-other reads false while from-self still
reads true (`eclipse_from`): a self defined by what it is not. A lost self (C = 0 at the start)
reads neither from itself for good (`lost_from_self`).

**With.** Identifying with a group keeps everything any member holds (`with_member_le`); one
wounded member makes the whole group read both (`with_wounded`), and so do one member told
true and another told false (`with_true_false`). With oneself alone is as (`with_single`).
A stance can identify with every group made of verdicts it holds exactly when it keeps
entangling (`with_iff_ent_closed`, `ent_closed_with`): 14 of the 16; the classical stance
cannot, since a group of one clear self and one told-false self reads both
(`classical_not_with`). On paths: a group of selves, each on its own path, reads both at every
moment while any one of them starts wounded (`with_group_wounded`), so a stance lives such a
group's way exactly when it holds both (`with_group_lives_iff`).

**By.** At the start the words' verdict and the state's verdict agree (`by_is_as_at_start`,
using that the reader's record n/(n + 1) is above 0 exactly when n is). More words never take a
verdict back (`by_grows`); once the words are a knot, no further words untie it
(`by_knot_stays`, `by_never_true`): only withdrawing the "not" does (`by_withdraw`). Along the
path from the words, while the self is held, as and by agree at every moment (`by_agrees_on_way`):
they part only in the limit, where above λc the state comes home, reading true, while the
words still read both (`by_parts_at_home`).

**Apart.** At one wounded moment the four give: as both, from-self true, from-other false
(`wounded_moment_apart`), and by the words of that start both again.

What is a reading (interpretation, not proof): which English word goes with which relation.
The reader has not been shown to be valid on people, and the engine does not measure which
stance a person holds.
-/

namespace Prepositions

open Real Logic Stances

/-! ## From: the self's part and the others' part -/

/-- The part of a state told by the self: its hold. -/
noncomputable def fromSelf (c : ℝ) : Verdict := ⟨decide (0 < c), false⟩

/-- The part told by others: the outside "not". -/
noncomputable def fromOther (e : ℝ) : Verdict := ⟨false, decide (0 < e)⟩

/-- As is from-self and from-other heard together. -/
theorem as_from_both (c e : ℝ) : reading c e = ent (fromSelf c) (fromOther e) := by
  simp [reading, fromSelf, fromOther, ent]

/-- From-self is the as-verdict with the "not" withdrawn. -/
theorem from_self_withdraw (c e : ℝ) : fromSelf c = withdraw (reading c e) := by
  simp [reading, fromSelf, withdraw]

/-- The self alone never tells itself false; others alone never tell it true. -/
theorem from_sides (c e : ℝ) : (fromSelf c).toldFalse = false ∧ (fromOther e).toldTrue = false :=
  ⟨rfl, rfl⟩

/-- At Asis: from the self true, from others neither. -/
theorem from_asis : fromSelf 1 = vT ∧ fromOther 0 = vN := by
  simp [fromSelf, fromOther, vT, vN]

theorem reading_both_iff (c e : ℝ) : reading c e = vB ↔ 0 < c ∧ 0 < e := by
  simp [reading, vB]

/-- On a wounded self's way, from the self reads true and from others reads false at every
moment. -/
theorem wounded_from (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam C E A)
    (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1) (hE0 : 0 < E 0) (hE10 : E 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) :
    ∀ t, 0 ≤ t → fromSelf (C t) = vT ∧ fromOther (E t) = vF := by
  intro t ht
  have h := (reading_both_iff _ _).1
    (wounded_reads_both α β γ δ η lam C E A hα hγ hδ hη hL hp hC0 hC10 hE0 hE10 hA00 hA10 t ht)
  simp [fromSelf, fromOther, vT, vF, h.1, h.2]

/-- A stance lives the wounded way from the self exactly when it holds true. -/
theorem from_self_lives_iff (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam C E A)
    (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1) (hE0 : 0 < E 0) (hE10 : E 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) (S : Stance) :
    (∀ t, 0 ≤ t → admits S (fromSelf (C t)) = true) ↔ S.t = true := by
  have hw := wounded_from α β γ δ η lam C E A hα hγ hδ hη hL hp hC0 hC10 hE0 hE10 hA00 hA10
  constructor
  · intro h
    have := h 0 le_rfl
    rwa [(hw 0 le_rfl).1, (admits_basic S).2.1] at this
  · intro h t ht
    rw [(hw t ht).1, (admits_basic S).2.1]
    exact h

/-- A stance lives the wounded way from others exactly when it holds false. -/
theorem from_other_lives_iff (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam C E A)
    (hC0 : 0 < C 0) (hC10 : C 0 ≤ 1) (hE0 : 0 < E 0) (hE10 : E 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) (S : Stance) :
    (∀ t, 0 ≤ t → admits S (fromOther (E t)) = true) ↔ S.f = true := by
  have hw := wounded_from α β γ δ η lam C E A hα hγ hδ hη hL hp hC0 hC10 hE0 hE10 hA00 hA10
  constructor
  · intro h
    have := h 0 le_rfl
    rwa [(hw 0 le_rfl).2, (admits_basic S).2.2.1] at this
  · intro h t ht
    rw [(hw t ht).2, (admits_basic S).2.2.1]
    exact h

/-- Coming home from the self: live the way (true) and take home (true). -/
def fromSelfHome (S : Stance) : Bool := S.t

/-- Coming home from others: live the way (false) and take home, which others tell as
neither. -/
def fromOtherHome (S : Stance) : Bool := S.f && S.n

theorem from_self_home_count : (all.filter fromSelfHome).length = 8 := by decide

theorem from_other_home_count : (all.filter fromOtherHome).length = 4 := by decide

/-- The classical stance comes home from the self, though not as. -/
theorem classical_from_self_not_as :
    fromSelfHome classical = true ∧ homecoming classical = false := by
  decide

/-- Kleene's stance comes home from others; the classical one and LP do not. -/
theorem kleene_from_other :
    fromOtherHome kleene = true ∧ fromOtherHome classical = false ∧ fromOtherHome lp = false ∧
      fromOtherHome fde = true := by
  decide

/-- At an Eclipse (a self still held under a larger "not"), others tell it false while the
self still tells it true; as, it is a knot. -/
theorem eclipse_from (c e : ℝ) (hc : 0 < c) (hce : c ≤ e) :
    fromOther e = vF ∧ fromSelf c = vT ∧ reading c e = vB := by
  have he : 0 < e := lt_of_lt_of_le hc hce
  simp [fromOther, fromSelf, reading, vF, vT, vB, hc, he]

/-- A lost self reads neither from itself for good. -/
theorem lost_from_self (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam C E A)
    (hC0 : C 0 = 0) (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) :
    ∀ t, 0 ≤ t → fromSelf (C t) = vN := by
  intro t ht
  have h := (lost_never_true α β γ δ η lam C E A hα hγ hη hL hp hC0 hE0 hE10 hA00 hA10 t ht).1
  simp [fromSelf, vN, h]

/-! ## With: a group's verdicts heard together -/

/-- The verdict of a "we": every member's verdict, heard together. -/
def withV (l : List Verdict) : Verdict := l.foldr ent vN

theorem with_nil : withV [] = vN := rfl

theorem with_cons (v : Verdict) (l : List Verdict) : withV (v :: l) = ent v (withV l) := rfl

/-- With oneself alone is as. -/
theorem with_single (v : Verdict) : withV [v] = v := ent_neither v

theorem with_pair (u w : Verdict) : withV [u, w] = ent u w := by
  rw [with_cons, with_single]

theorem le_chain (u v w : Verdict) (h1 : le u v = true) (h2 : le v w = true) :
    le u w = true := by
  revert h1 h2
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _⟩ <;>
    rcases w with ⟨_ | _, _ | _⟩ <;> decide

/-- Nothing any member holds is lost in the group. -/
theorem with_member_le (l : List Verdict) (v : Verdict) (hv : v ∈ l) : le v (withV l) = true := by
  induction l with
  | nil => simp at hv
  | cons u l ih =>
    rw [with_cons]
    rcases List.mem_cons.1 hv with h | h
    · subst h
      exact ent_grows _ _
    · rw [ent_comm]
      exact le_chain _ _ _ (ih h) (ent_grows _ _)

theorem le_vB_eq (w : Verdict) (h : le vB w = true) : w = vB := by
  revert h
  rcases w with ⟨_ | _, _ | _⟩ <;> decide

/-- One wounded member makes the whole group read both. -/
theorem with_wounded (l : List Verdict) (h : vB ∈ l) : withV l = vB :=
  le_vB_eq _ (with_member_le l vB h)

/-- So do one member told true and another told false. -/
theorem with_true_false (l : List Verdict) (ht : vT ∈ l) (hf : vF ∈ l) : withV l = vB := by
  have h1 := with_member_le l vT ht
  have h2 := with_member_le l vF hf
  revert h1 h2
  rcases withV l with ⟨_ | _, _ | _⟩ <;> decide

/-- A stance can identify with every pair of its own verdicts exactly when it keeps
entangling. -/
theorem with_iff_ent_closed (S : Stance) :
    (∀ u w, admits S u = true → admits S w = true → admits S (withV [u, w]) = true) ↔
      entClosed S = true := by
  constructor
  · intro h
    simp only [with_pair] at h
    simp only [entClosed, List.all_eq_true]
    intro u _ w _
    cases hu : admits S u
    · simp
    · cases hw : admits S w
      · simp
      · simp [h u w hu hw]
  · intro hS u w hu hw
    rw [with_pair]
    revert hS hu hw
    rcases S with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> rcases u with ⟨_ | _, _ | _⟩ <;>
      rcases w with ⟨_ | _, _ | _⟩ <;> decide

/-- A stance that keeps entangling can identify with any group whose members it holds. -/
theorem ent_closed_with (S : Stance) (hS : entClosed S = true) :
    ∀ l : List Verdict, l ≠ [] → (∀ v ∈ l, admits S v = true) → admits S (withV l) = true := by
  have hpair := (with_iff_ent_closed S).2 hS
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons u l ih =>
    intro _ hall
    by_cases hl : l = []
    · subst hl
      rw [with_single]
      exact hall u (by simp)
    · have hu := hall u (by simp)
      have hrest := ih hl (fun v hv => hall v (List.mem_cons_of_mem _ hv))
      have := hpair u (withV l) hu hrest
      rwa [with_pair] at this

theorem with_count : (all.filter entClosed).length = 14 := ent_closed_count

/-- The classical stance holds told true and told false, yet cannot identify with a group of
one of each. -/
theorem classical_not_with :
    admits classical vT = true ∧ admits classical vF = true ∧
      admits classical (withV [vT, vF]) = false := by
  decide

/-- A group of selves, each on its own path: while any one starts wounded, the group reads
both at every moment. -/
theorem with_group_wounded {n : ℕ} (α β γ δ η lam : ℝ) (C E A : Fin n → ℝ → ℝ) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam)
    (i : Fin n) (hp : IsPath α β γ δ η lam (C i) (E i) (A i))
    (hC0 : 0 < C i 0) (hC10 : C i 0 ≤ 1) (hE0 : 0 < E i 0) (hE10 : E i 0 ≤ 1)
    (hA00 : 0 ≤ A i 0) (hA10 : A i 0 ≤ 1) :
    ∀ t, 0 ≤ t → withV ((List.finRange n).map fun j => reading (C j t) (E j t)) = vB := by
  intro t ht
  apply with_wounded
  rw [List.mem_map]
  exact ⟨i, List.mem_finRange i,
    wounded_reads_both α β γ δ η lam (C i) (E i) (A i) hα hγ hδ hη hL hp hC0 hC10 hE0 hE10
      hA00 hA10 t ht⟩

/-- So a stance lives such a group's way exactly when it holds both. -/
theorem with_group_lives_iff {n : ℕ} (α β γ δ η lam : ℝ) (C E A : Fin n → ℝ → ℝ) (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam)
    (i : Fin n) (hp : IsPath α β γ δ η lam (C i) (E i) (A i))
    (hC0 : 0 < C i 0) (hC10 : C i 0 ≤ 1) (hE0 : 0 < E i 0) (hE10 : E i 0 ≤ 1)
    (hA00 : 0 ≤ A i 0) (hA10 : A i 0 ≤ 1) (S : Stance) :
    (∀ t, 0 ≤ t → admits S (withV ((List.finRange n).map fun j => reading (C j t) (E j t)))
      = true) ↔ S.b = true := by
  have hw := with_group_wounded α β γ δ η lam C E A hα hγ hδ hη hL i hp hC0 hC10 hE0 hE10
    hA00 hA10
  constructor
  · intro h
    have := h 0 le_rfl
    rwa [hw 0 le_rfl, (admits_basic S).2.2.2] at this
  · intro h t ht
    rw [hw t ht, (admits_basic S).2.2.2]
    exact h

/-! ## By: the reader's rule on the words -/

/-- The words' verdict: told true if any record was told true, told false if any was told
false (the same rule as `Join.verdictOf`). -/
def byWords (tt tf : ℕ) : Verdict := ⟨decide (0 < tt), decide (0 < tf)⟩

theorem sat_pos_iff (n : ℕ) : 0 < Words.sat n ↔ 0 < n := by
  unfold Words.sat
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp at h
    · exact h0
  · intro h
    have : (0 : ℝ) < n := by exact_mod_cast h
    positivity

/-- At the start, by the words and as the state agree. -/
theorem by_is_as_at_start (tt tf : ℕ) :
    reading (Words.sat tt) (Words.sat tf) = byWords tt tf := by
  simp [reading, byWords, sat_pos_iff]

/-- More words never take a verdict back. -/
theorem by_grows (a b c d : ℕ) : le (byWords a b) (byWords (a + c) (b + d)) = true := by
  unfold le byWords
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> simp [ha, hb]

/-- Once the words are a knot, no further words untie it. -/
theorem by_knot_stays (a b c d : ℕ) (h : byWords a b = vB) : byWords (a + c) (b + d) = vB :=
  le_vB_eq _ (h ▸ by_grows a b c d)

theorem by_never_true (a b c d : ℕ) (h : byWords a b = vB) : byWords (a + c) (b + d) ≠ vT := by
  rw [by_knot_stays a b c d h]
  decide

/-- Only withdrawing the "not" does. -/
theorem by_withdraw (a b : ℕ) : withdraw (byWords a b) = byWords a 0 := by
  simp [withdraw, byWords]

theorem sat_le_one' (n : ℕ) : Words.sat n ≤ 1 := (Words.sat_lt_one n).le

theorem sat_zero' : Words.sat 0 = 0 := by simp [Words.sat]

/-- Along the path from the words, while the self is held, as and by agree at every moment. -/
theorem by_agrees_on_way (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam C E A)
    (tt tf : ℕ) (htt : 0 < tt) (hC0 : C 0 = Words.sat tt) (hE0 : E 0 = Words.sat tf)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) :
    ∀ t, 0 ≤ t → reading (C t) (E t) = byWords tt tf := by
  have hc0 : 0 < C 0 := by rw [hC0]; exact (sat_pos_iff tt).2 htt
  have hc1 : C 0 ≤ 1 := by rw [hC0]; exact sat_le_one' tt
  intro t ht
  rcases Nat.eq_zero_or_pos tf with h0 | h0
  · subst h0
    rw [clear_reads_true α β γ δ η lam C E A hα hγ hδ hη hL hp hc0 hc1 (by rw [hE0, sat_zero'])
      hA00 hA10 t ht]
    simp [byWords, vT, htt]
  · have he0 : 0 < E 0 := by rw [hE0]; exact (sat_pos_iff tf).2 h0
    have he1 : E 0 ≤ 1 := by rw [hE0]; exact sat_le_one' tf
    rw [wounded_reads_both α β γ δ η lam C E A hα hγ hδ hη hL hp hc0 hc1 he0 he1 hA00 hA10 t ht]
    simp [byWords, vB, htt, h0]

/-- They part only in the limit: above λc the state from wounded words comes home, which reads
true, while the words read both and no further words change that. -/
theorem by_parts_at_home (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hno : δ * α * γ < β * lam * (α + γ) ^ 2) (hq : α ≤ γ → δ < 4 * (β * lam))
    (hp : IsPath α β γ δ η lam C E A)
    (tt tf : ℕ) (htt : 0 < tt) (htf : 0 < tf) (hC0 : C 0 = Words.sat tt)
    (hE0 : E 0 = Words.sat tf) (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1) :
    (∀ c d, byWords (tt + c) (tf + d) = vB) ∧ reading 1 0 = vT ∧
      ∃ s K T : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
        (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T))
          ≤ ((1 - C T) + K * E T + (1 - A T)) * exp (-s * t) := by
  have hb : byWords tt tf = vB := by simp [byWords, vB, htt, htf]
  have hc0 : 0 < C 0 := by rw [hC0]; exact (sat_pos_iff tt).2 htt
  have hc1 : C 0 ≤ 1 := by rw [hC0]; exact sat_le_one' tt
  have he0 : 0 < E 0 := by rw [hE0]; exact (sat_pos_iff tf).2 htf
  have he1 : E 0 ≤ 1 := by rw [hE0]; exact sat_le_one' tf
  exact ⟨fun c d => by_knot_stays tt tf c d hb, reading_asis,
    (way_home_above_lc α β γ δ η lam C E A hα hγ hδ hη hL hno hq hp hc0 hc1 he0 he1 hA00
      hA10).2.2⟩

/-! ## The four apart -/

/-- At one wounded moment: as both, from the self true, from others false. -/
theorem wounded_moment_apart (c e : ℝ) (hc : 0 < c) (he : 0 < e) :
    reading c e = vB ∧ fromSelf c = vT ∧ fromOther e = vF := by
  simp [reading, fromSelf, fromOther, vB, vT, vF, hc, he]

end Prepositions
