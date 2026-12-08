import Mathlib
import Logic

/-!
# Objective judgment: how many independent links carry the same verdict

Zurek's quantum Darwinism counts a fact as objective when many separate pieces of the
world each hold a copy of it, so many observers can read it without asking one another.
Here the world is a Confinite network of respectives with shares `m i j` (the same `m` as
`Confinite.restore`), and each respective `i` holds a reading `r i` of a record about one
source `s`: one of the logic layer's four verdicts (Logic.lean).

A set `S` of respectives are independent witnesses about `s` when every member is not `s`,
is linked to `s` (`0 < m s i`: it read `s` directly) and passes the test `P` on its
reading, and no two members are linked to each other (neither could have copied the
other). For a verdict `v` the test is "carries v" (its reading tells at least what `v`
tells, so a knot carries both t and f) or, for a settled reading, "is exactly v". The
redundancy of `v` is the size of the largest such set; `v` is objective at threshold `k`
when some set of at least `k` witnesses carries it.

Belief and knowing (the owner's reading, 2026-12-08: "what I believe is a direct link to
the reality from which I am"): one link is a belief; the evidence available is the
largest set of independent links to `s` at all, and no verdict has more witnesses than
that (`redundancy_le_available`).

Proved here:
* objectivity is graded: 0 always holds, and a lower threshold holds whenever a higher
  one does (`objective_zero`, `objective_mono`); a part of a set of witnesses is a set of
  witnesses (`witnesses_sub`);
* `objective_iff`: `v` is objective at `k` exactly when `k` is at most its redundancy;
* witnesses never outnumber the source's own links (`witnesses_le_links`), so a source
  with no links has nothing objective about it (`isolated`), and no verdict outnumbers
  the evidence available (`witnesses_available`, `redundancy_le_available`);
* an echo counts once: inside a group where everyone is linked to everyone, at most one
  member is an independent witness (`echo_counts_once`);
* nothing erases an objective record: entangling any later readings into the witnesses'
  readings (a later "no", say) keeps every witness carrying `v`, so the redundancy never
  falls (`carries_ent`, `witnesses_ent`, `objective_survives`);
* robustness: losing any `d` respectives lowers the redundancy by at most `d`
  (`objective_robust`);
* a settled reading carries its verdict (`settled_carries`), a knot carries both t and f
  (`knot_carries_both`), and two different settled verdicts have disjoint witnesses, so
  their redundancies add to at most `n − 1`: with `2k > n − 1` at most one settled
  verdict is objective at `k` (`settled_unique`, `settled_one`).

In the engine this is `objectiva/objective.py` (`redundancy`, `available`, `knowing`, `judge`).
Needs Mathlib and `Logic.lean`.
-/

namespace Objective

open Finset Logic

variable {n : ℕ}

/-- `i` shares something with `j`. -/
def linked (m : Fin n → Fin n → ℝ) (i j : Fin n) : Prop := 0 < m i j

/-- A reading carries a verdict when it tells at least what the verdict tells. -/
def carries (r v : Verdict) : Prop := le v r = true

/-- `S` is a set of independent witnesses about `s` whose members pass the test `P`. -/
def WitnessesBy (m : Fin n → Fin n → ℝ) (s : Fin n) (P : Fin n → Prop) (S : Finset (Fin n)) :
    Prop :=
  (∀ i ∈ S, i ≠ s ∧ linked m s i ∧ P i) ∧ (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ linked m i j)

/-- Independent witnesses that carry `v`. -/
def Witnesses (m : Fin n → Fin n → ℝ) (s : Fin n) (r : Fin n → Verdict) (v : Verdict)
    (S : Finset (Fin n)) : Prop :=
  WitnessesBy m s (fun i => carries (r i) v) S

/-- Independent witnesses whose reading is exactly `v` (settled, not a knot). -/
def Settled (m : Fin n → Fin n → ℝ) (s : Fin n) (r : Fin n → Verdict) (v : Verdict)
    (S : Finset (Fin n)) : Prop :=
  WitnessesBy m s (fun i => r i = v) S

/-- `v` about `s` is objective at threshold `k`: at least `k` independent links carry it. -/
def ObjectiveAt (m : Fin n → Fin n → ℝ) (s : Fin n) (r : Fin n → Verdict) (v : Verdict)
    (k : ℕ) : Prop :=
  ∃ S, Witnesses m s r v S ∧ k ≤ S.card

open Classical in
/-- The redundancy of `v` about `s`: the most independent links that carry it. -/
noncomputable def redundancy (m : Fin n → Fin n → ℝ) (s : Fin n) (r : Fin n → Verdict)
    (v : Verdict) : ℕ :=
  ((univ : Finset (Finset (Fin n))).filter (Witnesses m s r v)).sup card

open Classical in
/-- The evidence available about `s`: the most independent links to `s`, whatever they read. -/
noncomputable def available (m : Fin n → Fin n → ℝ) (s : Fin n) : ℕ :=
  ((univ : Finset (Finset (Fin n))).filter (WitnessesBy m s (fun _ => True))).sup card

/-! ## Objectivity is graded -/

theorem witnesses_sub {m : Fin n → Fin n → ℝ} {s : Fin n} {P : Fin n → Prop}
    {S T : Finset (Fin n)} (h : WitnessesBy m s P S) (hT : T ⊆ S) : WitnessesBy m s P T :=
  ⟨fun i hi => h.1 i (hT hi), fun i hi j hj => h.2 i (hT hi) j (hT hj)⟩

theorem witnesses_empty (m : Fin n → Fin n → ℝ) (s : Fin n) (P : Fin n → Prop) :
    WitnessesBy m s P ∅ := by
  simp [WitnessesBy]

theorem objective_zero (m : Fin n → Fin n → ℝ) (s : Fin n) (r : Fin n → Verdict)
    (v : Verdict) : ObjectiveAt m s r v 0 :=
  ⟨∅, witnesses_empty m s _, Nat.zero_le _⟩

theorem objective_mono {m : Fin n → Fin n → ℝ} {s : Fin n} {r : Fin n → Verdict}
    {v : Verdict} {j k : ℕ} (h : ObjectiveAt m s r v k) (hj : j ≤ k) : ObjectiveAt m s r v j := by
  obtain ⟨S, hS, hk⟩ := h
  exact ⟨S, hS, hj.trans hk⟩

theorem objective_iff (m : Fin n → Fin n → ℝ) (s : Fin n) (r : Fin n → Verdict)
    (v : Verdict) (k : ℕ) : ObjectiveAt m s r v k ↔ k ≤ redundancy m s r v := by
  classical
  constructor
  · rintro ⟨S, hS, hk⟩
    refine hk.trans ?_
    unfold redundancy
    convert Finset.le_sup (f := card) (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩)
  · intro hk
    have hne : ((univ : Finset (Finset (Fin n))).filter (Witnesses m s r v)).Nonempty :=
      ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, witnesses_empty m s _⟩⟩
    unfold redundancy at hk
    obtain ⟨S, hS, hSup⟩ := Finset.exists_mem_eq_sup _ (by convert hne) card
    refine ⟨S, (Finset.mem_filter.1 (by convert hS)).2, ?_⟩
    rw [← hSup]
    convert hk

/-! ## Witnesses are bounded by the links and the evidence -/

theorem witnesses_le_links {m : Fin n → Fin n → ℝ} {s : Fin n} {P : Fin n → Prop}
    {S : Finset (Fin n)} (h : WitnessesBy m s P S) :
    S.card ≤ (univ.filter (fun j => 0 < m s j)).card := by
  classical
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (h.1 i hi).2.1

theorem isolated {m : Fin n → Fin n → ℝ} {s : Fin n} {r : Fin n → Verdict} {v : Verdict}
    {k : ℕ} (h0 : ∀ j, ¬ linked m s j) (h : ObjectiveAt m s r v k) : k = 0 := by
  obtain ⟨S, hS, hk⟩ := h
  have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => h0 i (hS.1 i hi).2.1
  subst hS0
  simpa using hk

theorem witnesses_available {m : Fin n → Fin n → ℝ} {s : Fin n} {P : Fin n → Prop}
    {S : Finset (Fin n)} (h : WitnessesBy m s P S) : WitnessesBy m s (fun _ => True) S :=
  ⟨fun i hi => ⟨(h.1 i hi).1, (h.1 i hi).2.1, trivial⟩, h.2⟩

theorem redundancy_le_available (m : Fin n → Fin n → ℝ) (s : Fin n) (r : Fin n → Verdict)
    (v : Verdict) : redundancy m s r v ≤ available m s := by
  classical
  unfold redundancy available
  apply Finset.sup_le
  intro S hS
  have hW : Witnesses m s r v S := (Finset.mem_filter.1 (by convert hS)).2
  convert Finset.le_sup (f := card)
    (Finset.mem_filter.2 ⟨Finset.mem_univ S, witnesses_available hW⟩)

/-! ## An echo counts once -/

theorem echo_counts_once {m : Fin n → Fin n → ℝ} {s : Fin n} {P : Fin n → Prop}
    {S T : Finset (Fin n)} (hT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → linked m i j)
    (h : WitnessesBy m s P S) (hST : S ⊆ T) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  exact h.2 a ha b hb hab (hT a (hST ha) b (hST hb) hab)

/-! ## Nothing erases an objective record -/

theorem carries_ent (u w v : Verdict) (h : carries u v) : carries (ent u w) v := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := w
  obtain ⟨e, f⟩ := v
  unfold carries at h ⊢
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem witnesses_ent {m : Fin n → Fin n → ℝ} {s : Fin n} {r : Fin n → Verdict}
    {v : Verdict} {S : Finset (Fin n)} (w : Fin n → Verdict) (h : Witnesses m s r v S) :
    Witnesses m s (fun i => ent (r i) (w i)) v S :=
  ⟨fun i hi => ⟨(h.1 i hi).1, (h.1 i hi).2.1, carries_ent _ _ _ (h.1 i hi).2.2⟩, h.2⟩

theorem objective_survives {m : Fin n → Fin n → ℝ} {s : Fin n} {r : Fin n → Verdict}
    {v : Verdict} {k : ℕ} (w : Fin n → Verdict) (h : ObjectiveAt m s r v k) :
    ObjectiveAt m s (fun i => ent (r i) (w i)) v k := by
  obtain ⟨S, hS, hk⟩ := h
  exact ⟨S, witnesses_ent w hS, hk⟩

/-! ## Losing witnesses -/

theorem objective_robust {m : Fin n → Fin n → ℝ} {s : Fin n} {r : Fin n → Verdict}
    {v : Verdict} {k : ℕ} (h : ObjectiveAt m s r v k) (D : Finset (Fin n)) :
    ∃ S, Witnesses m s r v S ∧ Disjoint S D ∧ k - D.card ≤ S.card := by
  classical
  obtain ⟨S, hS, hk⟩ := h
  refine ⟨S \ D, witnesses_sub hS Finset.sdiff_subset, Finset.sdiff_disjoint, ?_⟩
  have := Finset.card_le_card_sdiff_add_card (s := S) (t := D)
  omega

/-! ## Settled verdicts -/

theorem settled_carries {m : Fin n → Fin n → ℝ} {s : Fin n} {r : Fin n → Verdict}
    {v : Verdict} {S : Finset (Fin n)} (h : Settled m s r v S) : Witnesses m s r v S := by
  refine ⟨fun i hi => ⟨(h.1 i hi).1, (h.1 i hi).2.1, ?_⟩, h.2⟩
  change le v (r i) = true
  rw [(h.1 i hi).2.2]
  obtain ⟨a, b⟩ := v
  cases a <;> cases b <;> decide

theorem knot_carries_both : carries vB vT ∧ carries vB vF := by
  unfold carries
  decide

theorem settled_unique {m : Fin n → Fin n → ℝ} {s : Fin n} {r : Fin n → Verdict}
    {v w : Verdict} {S₁ S₂ : Finset (Fin n)} (h₁ : Settled m s r v S₁)
    (h₂ : Settled m s r w S₂) (hvw : v ≠ w) : S₁.card + S₂.card ≤ n - 1 := by
  classical
  have hd : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun i hi1 hi2 =>
    hvw ((h₁.1 i hi1).2.2.symm.trans (h₂.1 i hi2).2.2)
  have hsub : S₁ ∪ S₂ ⊆ univ.erase s := by
    intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · exact Finset.mem_erase.2 ⟨(h₁.1 i h).1, Finset.mem_univ _⟩
    · exact Finset.mem_erase.2 ⟨(h₂.1 i h).1, Finset.mem_univ _⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at this

theorem settled_one {m : Fin n → Fin n → ℝ} {s : Fin n} {r : Fin n → Verdict}
    {v w : Verdict} {S₁ S₂ : Finset (Fin n)} {k : ℕ} (hk : n - 1 < 2 * k)
    (h₁ : Settled m s r v S₁) (h₂ : Settled m s r w S₂) (hvw : v ≠ w)
    (hk₁ : k ≤ S₁.card) : S₂.card < k := by
  have := settled_unique h₁ h₂ hvw
  omega

end Objective
