import Mathlib

/-!
# Contradiction entropy

The engine's contradiction entropy (`contradiction_entropy` in dynamics.py) is the
Shannon entropy, in bits, of the told-true / told-false split q = C / (C + E):

  H(C, E) = binEntropy(q) / log 2.

It measures how open the knot is. This file proves:

* it is 0 at the two resolved ends, Asis (E = 0) and let go (C = 0),
  and 0 only there;
* it is above 0 whenever both C and E are above 0, so a lasting Eclipse
  (0 < C ≤ E) never closes its knot;
* it never goes above 1 bit, and is exactly 1 when C = E;
* swapping C and E does not change it.

Mathlib's `binEntropy` uses natural logs, so dividing by `log 2` gives bits.
-/

namespace Entropy

open Real

/-- Contradiction entropy in bits. -/
noncomputable def H (C E : ℝ) : ℝ := binEntropy (C / (C + E)) / log 2

/-- At Asis (nothing told false) the entropy is 0. -/
theorem entropy_asis (C : ℝ) (hC : 0 < C) : H C 0 = 0 := by
  unfold H
  rw [add_zero, div_self hC.ne', binEntropy_one, zero_div]

/-- At let go (nothing told true) the entropy is 0. -/
theorem entropy_letgo (E : ℝ) : H 0 E = 0 := by
  unfold H
  rw [zero_div, binEntropy_zero, zero_div]

/-- The entropy is 0 exactly at the two resolved ends. -/
theorem entropy_zero_iff (C E : ℝ) (hs : 0 < C + E) :
    H C E = 0 ↔ C = 0 ∨ E = 0 := by
  unfold H
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  rw [div_eq_zero_iff, or_iff_left hl.ne', binEntropy_eq_zero,
    div_eq_zero_iff, or_iff_left hs.ne', div_eq_one_iff_eq hs.ne']
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right; linarith
  · rintro (h | h)
    · exact Or.inl h
    · right; linarith

/-- While both C and E are above 0 the knot stays open: the entropy is above 0. -/
theorem entropy_knot_pos (C E : ℝ) (hC : 0 < C) (hE : 0 < E) : 0 < H C E := by
  unfold H
  have hs : 0 < C + E := by linarith
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  refine div_pos (binEntropy_pos (div_pos hC hs) ?_) hl
  rw [div_lt_one hs]
  linarith

/-- A lasting Eclipse (0 < C ≤ E) keeps its knot open. -/
theorem eclipse_entropy_pos (C E : ℝ) (hC : 0 < C) (hCE : C ≤ E) : 0 < H C E :=
  entropy_knot_pos C E hC (by linarith)

/-- The entropy is never more than 1 bit. -/
theorem entropy_le_one (C E : ℝ) : H C E ≤ 1 := by
  unfold H
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  rw [div_le_one hl]
  exact binEntropy_le_log_two

/-- When as much is told true as told false, the entropy is exactly 1 bit. -/
theorem entropy_even (C : ℝ) (hC : 0 < C) : H C C = 1 := by
  unfold H
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  rw [← two_mul, div_mul_cancel_right₀ hC.ne', binEntropy_two_inv, div_self hl.ne']

/-- Swapping told-true and told-false does not change the entropy. -/
theorem entropy_symm (C E : ℝ) (hs : C + E ≠ 0) : H E C = H C E := by
  unfold H
  have hq : E / (E + C) = 1 - C / (C + E) := by
    rw [eq_sub_iff_add_eq, add_comm E C, ← add_div, add_comm E C, div_self hs]
  rw [hq, binEntropy_one_sub]

end Entropy
