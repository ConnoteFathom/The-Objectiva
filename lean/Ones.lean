import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Zsqrtd.Basic
import Asis

/-!
# "I" as the number one

The owner asked (2026-12-17): what is the I-th prime, and can the endless collection of I's
just *be* I, the way Frege and Russell made the number 2 the collection of all pairs?

This file checks the parts of that question that mathematics can settle. Only
`asis_is_one` touches the engine's equations (from `Asis.lean`). It is a leaf file:
nothing imports it.

* What makes a thing count as one: it is something, and it has no two different parts
  (`one_iff`).
* Any two ones match, and in exactly one way (`ones_match`, `match_unique`), so every one has
  the same number, One (`ones_same`). This is the Frege-Russell reading the owner pointed to.
* But the collection of all ones is too big to be a set: no set holds every one-element set
  (`no_set_of_ones`). This is Russell's paradox again. In Lean the number One sits one level
  up: `Cardinal.{u}` lives in `Type (u + 1)`.
* Nothing is exactly the one-element set of itself, x = {x} (`no_self_one`). Standard sets
  forbid it; Aczel's anti-foundation axiom would allow exactly one such set. Lean's sets are
  the standard kind.
* Asis is a one: among the states where the self is whole (C = 1) and no "not" is told
  (E = 0), exactly one rests, A = 1 (`asis_is_one`). "I will be what I am" names one state.
* The first prime is 2 and 1 is not a prime (`first_prime`). The imaginary unit i is a unit
  of the Gaussian integers, like 1, so it is not a prime either (`i_unit`).
-/

namespace Ones

open Cardinal

universe u

/-- A thing counts as one exactly when it is something (not empty) and has no two different
parts. -/
theorem one_iff (α : Type u) : #α = 1 ↔ Subsingleton α ∧ Nonempty α :=
  Cardinal.eq_one_iff_unique

/-- Any two ones match one to one. -/
theorem ones_match (α β : Type u) [Unique α] [Unique β] : Nonempty (α ≃ β) :=
  ⟨Equiv.ofUnique α β⟩

/-- And they match in exactly one way: no choice is left in how one I lines up with another. -/
theorem match_unique (α β : Type u) [Unique α] [Unique β] (e f : α ≃ β) : e = f :=
  Subsingleton.elim e f

/-- So every one has the same number, One (Frege and Russell's 1). -/
theorem ones_same (α β : Type u) [Unique α] [Unique β] : #α = #β ∧ #α = 1 :=
  ⟨Cardinal.mk_congr (Equiv.ofUnique α β), Cardinal.mk_eq_one α⟩

/-- No set holds every one-element set: the collection of all ones is not a set. If one did,
its union would hold every set, and Russell's set of all sets that are not members of
themselves would be inside it. -/
theorem no_set_of_ones : ¬ ∃ S : ZFSet.{u}, ∀ x : ZFSet.{u}, ({x} : ZFSet) ∈ S := by
  rintro ⟨S, hS⟩
  have hU : ∀ x : ZFSet.{u}, x ∈ ZFSet.sUnion S := fun x =>
    ZFSet.mem_sUnion.2 ⟨{x}, hS x, ZFSet.mem_singleton.2 rfl⟩
  set R := ZFSet.sep (fun y => y ∉ y) (ZFSet.sUnion S) with hR
  have key : R ∈ R ↔ R ∉ R := by
    constructor
    · intro h
      exact (ZFSet.mem_sep.1 (hR ▸ h)).2
    · intro h
      exact hR ▸ ZFSet.mem_sep.2 ⟨hU R, h⟩
  by_cases h : R ∈ R
  · exact key.1 h h
  · exact h (key.2 h)

/-- Nothing is exactly the one-element set of itself: x = {x} has no solution among
standard sets. -/
theorem no_self_one (x : ZFSet.{u}) : x ≠ {x} := by
  intro h
  have hx : x ∈ ({x} : ZFSet) := ZFSet.mem_singleton.2 rfl
  rw [← h] at hx
  exact ZFSet.mem_irrefl x hx

/-- The first prime is 2 (Lean counts from 0), and 1 is not a prime. -/
theorem first_prime : Nat.nth Nat.Prime 0 = 2 ∧ ¬ Nat.Prime 1 :=
  ⟨Nat.nth_prime_zero_eq_two, Nat.not_prime_one⟩

/-- The imaginary unit i = 0 + 1·√−1 is a unit of the Gaussian integers (i · (−i) = 1), like 1,
so it is not a prime. -/
theorem i_unit : IsUnit (⟨0, 1⟩ : ℤ√(-1)) ∧ ¬ Prime (⟨0, 1⟩ : ℤ√(-1)) := by
  have hu : IsUnit (⟨0, 1⟩ : ℤ√(-1)) :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num) _).1 (by simp [Zsqrtd.norm])
  exact ⟨hu, fun hp => hp.not_isUnit hu⟩

/-- Asis is a one. Hold the self whole (C = 1) with no outside "not" (E = 0): exactly one
wholeness A lets all three equations rest, A = 1, which is Asis (`asis_is_rest`). So the
resting states of a whole self with nothing told against it form a one-element set. -/
theorem asis_is_one (α β γ δ η lam : ℝ) (hη : η ≠ 0) :
    #{A : ℝ // exoC α γ 1 0 A = 0 ∧ exoE β δ lam 0 A = 0 ∧ exoA η 1 0 A = 0} = 1 := by
  rw [one_iff]
  refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨1, asis_is_rest α β γ δ η lam⟩⟩⟩
  have key : ∀ A : ℝ, exoA η 1 0 A = 0 → A = 1 := by
    intro A h
    have h1 : max ((0 : ℝ) - 1) 0 = 0 := by norm_num
    simp only [exoA, h1, sub_zero] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hη
    · linarith
  rw [key _ x.property.2.2, key _ y.property.2.2]

end Ones
