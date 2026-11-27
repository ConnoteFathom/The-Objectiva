import Mathlib

/-!
# Shared "not" lets go

An optional extension (owner's choice, 2026-10-27, off by default). In a Bath, when
two different speakers have both said a "not" about the same person and word ("I am
not kind" and "you are not kind"), that person lets go of the word at once: its hold
C drops to 0, so it ends Let go however firmly it was held. After that the count
starts afresh. In the engine this is `agreed` and `Bath.say` in bath.py and
`Lexomorph.release` in lexomorph.py.

Who has said the "not" is a list of speakers (in the order they said it).

Proved here:
* one speaker, however often they say it, never makes it let go (`one_voice_never`),
  so after a let go, one new "not" is not enough (`afresh`);
* two different speakers always do (`two_voices`), in either order (`order_free`),
  and more voices never undo it (`more_keeps`);
* letting go puts C at 0 and leaves E and A as they were (`release_letgo`), doing it
  twice is the same as once (`release_twice`), and from there the paper's equation
  keeps C at 0, so the word stays let go (`stays_let_go`).
-/

namespace SharedNot

variable {S : Type*}

/-- Two different speakers are among those who said the "not". -/
def agreed (l : List S) : Prop := ∃ x ∈ l, ∃ y ∈ l, x ≠ y

/-- One voice, said any number of times, never lets go. -/
theorem one_voice_never (l : List S) (a : S) (h : ∀ x ∈ l, x = a) : ¬ agreed l := by
  rintro ⟨x, hx, y, hy, hxy⟩
  exact hxy ((h x hx).trans (h y hy).symm)

/-- After a let go the count starts afresh, so one new "not" is not enough. -/
theorem afresh (a : S) : ¬ agreed [a] :=
  one_voice_never [a] a (fun x hx => List.mem_singleton.mp hx)

/-- Two different voices always let go. -/
theorem two_voices (l : List S) (a b : S) (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) :
    agreed l :=
  ⟨a, ha, b, hb, hab⟩

/-- The order the "not"s were said in does not matter. -/
theorem order_free (l m : List S) (p : l.Perm m) : agreed l ↔ agreed m := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, p.mem_iff.mp hx, y, p.mem_iff.mp hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, p.mem_iff.mpr hx, y, p.mem_iff.mpr hy, hxy⟩

/-- More voices never undo an agreement. -/
theorem more_keeps (l m : List S) (h : agreed l) : agreed (l ++ m) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨x, List.mem_append_left m hx, y, List.mem_append_left m hy, hxy⟩

/-- Letting go of a cell (C, E, A): its hold goes to 0. -/
def release (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (0, s.2.1, s.2.2)

/-- C becomes 0; E and A stay as they were. -/
theorem release_letgo (s : ℝ × ℝ × ℝ) : (release s).1 = 0 ∧ (release s).2 = s.2 :=
  ⟨rfl, rfl⟩

/-- Letting go twice is the same as once. -/
theorem release_twice (s : ℝ × ℝ × ℝ) : release (release s) = release s := rfl

/-- From there the paper's dC/dt = α A C (1 − C) − γ E C is 0, so C stays 0. -/
theorem stays_let_go (α γ E A : ℝ) : α * A * 0 * (1 - 0) - γ * E * 0 = 0 := by
  ring

end SharedNot
