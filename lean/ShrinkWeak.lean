import Return
import Shrink

/-!
# Areas shrink at weak forces (app constants)

`Shrink.lean` proves that small areas shrink for forces from λc/10 to λc. Its Dulac weight and its
face weights (1, 2, 1) cannot reach down to λ = 0: there the lasting Eclipse rests at
(5/6, 5/6, 1), right on the kink E = C, and with weights (1, 2, 1) the E–A row is exactly 0 there.
This file does the same job for the weak forces 0 ≤ λ ≤ λc/10, with face weights (1, 2, 3/2)
and its own Dulac weight

  ψ = −3/2 A + 31/4 A² − 15 E − 3/4 EA + 17/2 E² − 57/4 C − 129/8 CA + 67/8 CE + 27/2 C²
      − 9/8 log C − 11/4 log E,

whose rate along the flow is the polynomial `psiDot`. At every point of the cube, each weighted
row plus `psiDot` is at most −1/1000, on both sides of the kink (`area_shrinks`).

The proof is the same as Shrink's: polynomial certificates on the boxes of a bisection of the
cube, checked by `linarith`, at λ = 0 and at λ = λc/10, and every row is a straight line in λ
(`Shrink.between`). The file is written by `tools/make_shrink_weak.py`.
-/

namespace ShrinkWeak

open Return

/-- ∂ψ/∂C without the log term. -/
noncomputable def psiC (C E A : ℝ) : ℝ := -57 / 4 - 129 / 8 * A + 67 / 8 * E + 27 * C
/-- ∂ψ/∂E without the log term. -/
noncomputable def psiE (C E A : ℝ) : ℝ := -15 - 3 / 4 * A + 17 * E + 67 / 8 * C
/-- ∂ψ/∂A. -/
noncomputable def psiA (C E A : ℝ) : ℝ := -3 / 2 + 31 / 2 * A - 3 / 4 * E - 129 / 8 * C

/-- How fast this file's Dulac weight ψ changes along the flow at the app's constants. -/
noncomputable def psiDot (lam C E A : ℝ) : ℝ :=
  psiC C E A * exoC 5 1 C E A + psiE C E A * exoE 1 7 lam E A + psiA C E A * exoA 1 C E A
    - 9 / 8 * (5 * A * (1 - C) - E) - 11 / 4 * (-lam + 7 * (1 - A) * (1 - E))

/-- First row of the second compound with face weights (1, 2, 3/2) (the C–E face). -/
noncomputable def row1 (lam C E A : ℝ) : ℝ :=
  (5 * A * (1 - 2 * C) - E) + (-lam + 7 * (1 - A) * (1 - 2 * E)) + 2 * (7 * (1 - E) * E)
    + 3 / 2 * (5 * C * (1 - C))

/-- Second row (the C–A face); s is the slope of the A equation's kink. -/
noncomputable def row2 (s C E A : ℝ) : ℝ := (5 * A * (1 - 2 * C) - E) - 1 + s / 2 + 3 / 4 * C

/-- Third row (the E–A face). -/
noncomputable def row3 (s lam E A : ℝ) : ℝ := (-lam + 7 * (1 - A) * (1 - 2 * E)) - 1 + 2 / 3 * s

/-- Shorthand for the certificates: a side of a box is at least 0. -/
private theorem d {a b : ℝ} (h : a ≤ b) : 0 ≤ b - a := sub_nonneg.2 h

/-- Shorthand for the certificates: a power of a nonnegative number. -/
private theorem p {a : ℝ} (h : 0 ≤ a) (n : ℕ) : 0 ≤ a ^ n := pow_nonneg h n

/-- Shorthand for the certificates: a product of nonnegative numbers. -/
private theorem m {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 1 at λ = Shrink.lamc / 10, on the side E ≤ C (34 boxes). -/
private theorem r1_hi_left (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : E ≤ C) :
    row1 (Shrink.lamc / 10) C E A + psiDot (Shrink.lamc / 10) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = 0 := max_eq_right (by linarith)
  simp only [row1, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, Shrink.lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (d hs)), (m (m (d he1) (d ha0)) (d hs)),
          (m (m (d he1) (p (d ha0) 2)) (d hs)), (m (d he0) (d ha1)), (m (d he0) (d he1)),
          (m (m (d he0) (d he1)) (d ha1)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (d hc1) (p (d ha0) 2)) (d hs)),
          (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
          (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
          (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d ha0) 2)),
          (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d hc1)) (d ha0)),
          (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
          (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
      · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)), (p (d ha0) 2), (p (d ha0) 3),
          (m (m (d he1) (d ha0)) (d hs)), (m (m (d he1) (p (d ha0) 2)) (d hs)), (d he0),
          (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (d hc1) (p (d ha0) 2)) (d hs)),
          (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
          (d hc0), (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
          (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
          (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
          (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
    · linarith [(d hs), (m (d ha1) (d hs)), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
        (m (d he1) (p (d ha1) 2)), (m (m (d he1) (d ha0)) (d hs)),
        (m (m (d he1) (d ha0)) (p (d ha1) 2)), (m (m (d he1) (p (d ha0) 2)) (d hs)),
        (m (m (d he0) (d ha1)) (d hs)), (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d ha0) 3)),
        (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1),
        (m (m (d hc1) (p (d ha0) 2)) (d hs)), (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)),
        (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
        (m (p (d hc1) 2) (d ha1)), (m (d hc0) (p (d ha1) 3)),
        (m (m (m (d hc0) (d ha0)) (d ha1)) (d hs)), (m (d hc0) (p (d ha0) 3)),
        (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
        (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (p (d he1) 2) (p (d ha0) 2)),
          (m (d he0) (d ha1)), (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)), (d hc1),
          (m (m (d hc1) (p (d he1) 2)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
          (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
          (m (d hc0) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (m (p (d hc0) 2) (d he0)) (d ha0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (d he1), (m (p (d he1) 2) (d ha0)),
            (m (p (d he1) 2) (p (d ha0) 2)), (m (m (d he0) (d he1)) (d ha1)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
            (m (d hc1) (d he1)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
            (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
            (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
            (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
            (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 3)]
        · rcases le_total E (1/4) with he1 | he0
          · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha0)), (m (d he1) (p (d ha0) 2)),
              (m (p (d he1) 2) (d ha0)), (m (p (d he1) 2) (p (d ha0) 2)), (m (d he0) (d ha1)),
              (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
              (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
              (p (d hc1) 2), (m (p (d hc1) 2) (d he0)), (m (d hc0) (d ha1)),
              (m (m (d hc0) (d ha0)) (d ha1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
              (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)),
                (m (p (d he1) 2) (p (d ha0) 2)), (m (m (d he0) (d he1)) (d ha1)),
                (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                (m (p (d he0) 2) (d ha0)), (p (d he0) 3), (m (d hc1) (p (d ha0) 2)),
                (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
                (m (m (d hc1) (p (d he1) 2)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                (m (d hc0) (d ha1)), (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(p (d ha1) 2), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
                  (m (p (d he1) 2) (p (d ha0) 2)), (m (p (d he1) 3) (d ha0)),
                  (m (m (d he0) (d he1)) (d ha1)), (m (d he0) (p (d he1) 2)),
                  (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
                  (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                  (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                  (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                  (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (p (d hc1) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (p (d hc0) 3)]
              · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                  (m (p (d he1) 2) (p (d ha0) 2)), (m (p (d he1) 3) (d ha0)),
                  (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                  (m (d hc1) (p (d he1) 2)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                  (m (m (d hc1) (d he0)) (p (d he1) 2)), (m (p (d hc1) 2) (d he1)), (p (d hc1) 3),
                  (p (d hc1) 4), (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d ha1)),
                  (m (m (d hc0) (d he1)) (d ha1)), (m (d hc0) (p (d he0) 3)),
                  (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0)),
                  (m (p (d hc0) 3) (d hc1))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(d hs), (d ha1), (m (d ha1) (d hs)), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)),
            (m (d he1) (d hs)), (p (d he1) 2), (m (p (d he1) 3) (d ha0)),
            (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
            (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2),
            (m (p (d hc1) 2) (d he0)), (m (d hc0) (d ha1)), (m (d hc0) (p (d he0) 2)),
            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
            (m (p (d hc0) 3) (d ha0))]
        · linarith [(d hs), (d ha1), (m (d ha1) (d hs)), (p (d ha1) 2),
            (m (m (d ha0) (d ha1)) (d hs)), (p (d he1) 2), (m (p (d he1) 2) (p (d ha1) 2)),
            (m (m (m (d he0) (d ha0)) (d ha1)) (d hs)), (p (d he0) 2), (p (d he0) 3),
            (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d ha1)) (d hs)), (m (d hc1) (p (d ha1) 2)),
            (m (m (d hc1) (p (d ha1) 2)) (d hs)), (m (d hc1) (p (d ha0) 2)),
            (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)),
            (m (m (m (d hc0) (d he0)) (d ha0)) (d hs)), (m (d hc0) (p (d he0) 2)),
            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
            (p (d hc0) 2), (m (p (d hc0) 2) (d ha0)), (m (p (d hc0) 2) (d he0)),
            (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(d hs), (m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
                  (p (d ha0) 2), (d he1), (p (d he1) 2), (m (m (d he0) (d ha1)) (d hs)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha0) 2)),
                  (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                  (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (p (d hc1) 2),
                  (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                  (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (m (d he1) (d ha1)) (d hs)),
                  (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d hs) 2)),
                  (m (m (m (d he0) (d he1)) (d ha1)) (d hs)), (m (p (d he0) 2) (p (d ha1) 2)),
                  (m (m (d hc1) (d ha1)) (d hs)), (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)),
                  (m (d hc1) (p (d he1) 2)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)),
                  (m (m (d hc1) (d he0)) (p (d he1) 2)), (m (p (d hc1) 2) (d hs)),
                  (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                  (m (m (p (d hc1) 2) (d he0)) (d he1)), (m (d hc0) (p (d ha1) 2)),
                  (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (p (d he1) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (m (p (d hc0) 2) (d he0)) (d ha1)),
                  (m (p (d hc0) 2) (p (d he0) 2))]
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (d ha0), (p (d ha0) 2),
                  (d he1), (p (d he1) 2), (m (m (d he0) (d ha1)) (d hs)),
                  (m (p (d he0) 2) (p (d ha0) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
                  (m (d hc1) (d hs)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                  (m (d hc1) (d he1)), (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)),
                  (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                  (m (p (d hc0) 2) (d he0))]
              · rcases le_total E (5/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                    (p (d he1) 2), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                    (m (p (d he0) 2) (p (d ha0) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
                    (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                    (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2),
                    (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d he0))]
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(m (d ha1) (d hs)), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                      (p (d he1) 2), (p (d he1) 3), (m (p (d he1) 3) (d ha1)),
                      (m (d he0) (p (d ha1) 3)), (m (d he0) (p (d ha0) 3)),
                      (m (d he0) (p (d he1) 3)), (m (p (d he0) 2) (p (d ha1) 2)),
                      (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (d hc1) (d ha0)),
                      (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (p (d ha0) 2)) (d ha1)),
                      (m (d hc1) (d he1)), (m (m (d hc1) (d he0)) (p (d he1) 2)), (p (d hc1) 2),
                      (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                      (m (p (d hc1) 3) (d he0)), (m (d hc0) (p (d ha1) 3)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (p (d he0) 3)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                      (m (d hc0) (p (d hc1) 3)), (m (p (d hc0) 2) (p (d ha1) 2)),
                      (m (m (p (d hc0) 2) (d he0)) (d ha1)), (m (p (d hc0) 3) (d he0)),
                      (p (d hc0) 4)]
                  · linarith [(m (d ha1) (p (d hs) 3)), (d ha0), (m (m (d ha0) (d ha1)) (d hs)),
                      (p (d ha0) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)),
                      (p (d he0) 2), (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)),
                      (d hc1), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he1)) (d ha1)), (p (d hc1) 2), (m (p (d hc1) 3) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                      (m (d hc0) (p (d hc1) 2)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d hs), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
                (m (m (d ha0) (d ha1)) (d hs)), (d he0), (m (d he0) (d ha1)), (p (d he0) 2),
                (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (p (d hc1) 2), (m (d hc0) (d ha1)),
                (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
            · linarith [(d hs), (m (d ha1) (d hs)), (p (d ha1) 2), (p (d ha1) 3),
                (m (m (d ha0) (d ha1)) (d hs)), (p (d ha0) 2), (p (d ha0) 3), (p (d he0) 2),
                (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                (m (d hc1) (d he1)), (p (d hc1) 2), (m (p (d hc1) 3) (d ha1)),
                (m (m (m (d hc0) (d he1)) (d ha1)) (d hs)), (m (d hc0) (d he0)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d he0))]
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (p (d he1) 2)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                (m (p (d hc1) 2) (d he1)), (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d ha1)),
                (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha0)),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · rcases le_total E (5/8) with he1 | he0
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d he1) 2)),
                      (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                      (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he0)) (d he1)), (m (p (d hc1) 2) (d ha0)),
                      (m (p (d hc1) 2) (p (d ha0) 2)), (m (p (d hc1) 2) (d he1)), (p (d hc1) 3),
                      (m (p (d hc1) 3) (d ha0)), (m (d hc0) (d ha1)),
                      (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                      (m (m (p (d hc0) 2) (d he1)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · rcases le_total C (13/16) with hc1 | hc0
                    · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                        (p (d he1) 2), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                        (m (p (d he0) 2) (p (d ha0) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
                        (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                        (p (d hc1) 2), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                        (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                        (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)),
                        (p (d ha0) 4), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)),
                        (m (m (d he1) (d ha0)) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)),
                        (p (d he1) 3), (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d ha0) 3)),
                        (m (p (d he0) 2) (p (d ha0) 2)), (m (d hc1) (p (d ha1) 2)),
                        (m (d hc1) (p (d ha1) 3)), (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)),
                        (m (d hc1) (p (d he1) 2)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                        (m (m (d hc1) (d he0)) (p (d he1) 2)), (p (d hc1) 2),
                        (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                        (p (d hc1) 3), (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d he0) 3)),
                        (m (m (d hc0) (d hc1)) (p (d he1) 2)), (m (p (d hc0) 2) (d ha1)),
                        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (m (p (d hc0) 2) (d he1)) (d
                          ha1)),
                        (m (p (d hc0) 2) (p (d he0) 2)), (p (d hc0) 3)]
                · rcases le_total A (7/8) with ha1 | ha0
                  · rcases le_total C (13/16) with hc1 | hc0
                    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)),
                        (p (d ha0) 4), (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (p (d he1) 4),
                        (m (d he0) (p (d ha1) 2)), (m (p (d he0) 2) (p (d ha1) 2)),
                        (m (p (d he0) 2) (p (d ha0) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                        (m (p (d he0) 3) (d he1)), (m (d hc1) (p (d ha0) 2)),
                        (m (d hc1) (p (d he1) 2)), (m (p (d hc1) 2) (d ha0)),
                        (m (p (d hc1) 2) (d he1)), (m (d hc0) (d ha1)),
                        (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                        (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                        (m (m (p (d hc0) 2) (d he1)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                        (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                    · linarith [(d ha1), (p (d ha1) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                        (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                        (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                        (m (d hc1) (p (d ha0) 2)), (m (p (d hc1) 2) (d ha0)),
                        (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                        (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1)
                          2)),
                        (p (d hc0) 2), (m (p (d hc0) 2) (d he0)),
                        (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                        (m (p (d hc0) 3) (d ha0))]
                  · rcases le_total C (13/16) with hc1 | hc0
                    · linarith [(p (d ha0) 2), (m (p (d he1) 2) (d ha1)),
                        (m (p (d he1) 2) (p (d ha1) 2)), (p (d he1) 3), (m (d he0) (p (d ha0) 2)),
                        (p (d he0) 2), (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d
                          ha0)),
                        (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d he1) 2)),
                        (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                        (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (m (p (d hc1) 2) (d he0)) (d
                          ha0)),
                        (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                        (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)),
                        (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)),
                        (p (d ha0) 3), (p (d ha0) 4), (m (p (d he1) 2) (d ha1)),
                        (m (p (d he1) 2) (p (d ha1) 2)), (m (d he0) (p (d ha0) 2)), (p (d he0) 2),
                        (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)),
                        (m (d hc1) (p (d ha0) 2)), (m (p (d hc1) 2) (d ha0)),
                        (m (p (d hc1) 2) (d he1)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (d he0)),
                        (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                        (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                        (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)),
                        (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
              · rcases le_total E (5/8) with he1 | he0
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (p (d he0) 2), (m (p (d he0) 2) (p (d ha1) 2)),
                      (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                      (m (p (d hc1) 2) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                      (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (d he0)),
                      (m (m (d hc0) (d he0)) (d ha0)), (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                      (m (p (d hc0) 3) (d ha0))]
                  · rcases le_total C (15/16) with hc1 | hc0
                    · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)),
                        (m (p (d he1) 2) (d ha1)), (p (d he0) 2), (m (p (d he0) 2) (p (d ha1) 2)),
                        (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d he1) 2)),
                        (m (m (d hc1) (p (d he1) 2)) (d ha0)), (p (d hc1) 2),
                        (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he1)), (m (d hc0) (d ha1)),
                        (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)),
                        (m (m (d hc0) (d he0)) (d ha0)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2),
                        (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)),
                        (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                    · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)),
                        (m (p (d he1) 2) (d ha1)), (d he0), (p (d he0) 2),
                        (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)),
                        (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he1)) (d ha0)),
                        (m (p (d hc1) 2) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                        (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (d he0)),
                        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                        (p (d hc0) 2), (m (p (d hc0) 2) (d he0)),
                        (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                        (m (p (d hc0) 3) (d ha0))]
                · linarith [(d ha1), (p (d ha1) 2), (m (p (d he1) 2) (d ha1)), (d he0),
                    (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                    (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)),
                    (m (d hc1) (p (d ha0) 2)), (m (p (d hc1) 2) (d ha0)), (d hc0),
                    (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d ha1)),
                    (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (d he0)),
                    (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2), (m (p (d hc0) 2) (d he0)),
                    (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
                (m (m (d ha0) (d ha1)) (d hs)), (d he0), (m (d he0) (d ha1)), (p (d he0) 2),
                (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (d hc0), (m (d hc0) (d ha1)),
                (m (m (d hc0) (d ha0)) (d hs)), (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d
                  he0)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (p (d hc0) 2) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(m (d ha1) (p (d hs) 3)), (p (d ha1) 3), (p (d ha1) 4), (p (d ha0) 3),
                  (m (p (d ha0) 3) (d ha1)), (d he0), (m (d he0) (d ha1)), (m (d he0) (p (d ha1)
                    2)),
                  (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                  (m (p (d he0) 3) (d ha1)), (m (p (d hc1) 2) (d ha0)),
                  (m (p (d hc1) 2) (p (d ha0) 2)), (p (d hc1) 3), (m (d hc0) (p (d ha1) 2)),
                  (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                  (m (p (d hc0) 3) (d ha0))]
              · linarith [(d ha1), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
                  (m (m (d ha0) (d ha1)) (d hs)), (d he0), (m (d he0) (d ha1)), (p (d he0) 2),
                  (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                  (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (d hc0), (m (d hc0) (d
                    ha1)),
                  (m (m (d hc0) (d ha0)) (d hs)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                  (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 2 at λ = Shrink.lamc / 10, on the side E ≤ C (5 boxes). -/
private theorem r2_hi_left (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : E ≤ C) :
    row2 0 C E A + psiDot (Shrink.lamc / 10) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = 0 := max_eq_right (by linarith)
  simp only [row2, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, Shrink.lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · linarith [(d hs), (p (d ha1) 4), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
      (m (p (d he1) 2) (p (d ha1) 2)), (m (m (p (d he1) 2) (d ha0)) (d hs)),
      (m (m (d he0) (d ha1)) (d hs)), (m (d he0) (p (d ha1) 3)), (m (d he0) (p (d ha0) 2)),
      (m (d he0) (p (d ha0) 3)), (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)),
      (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (m (d hc1) (d he1)) (d ha1)),
      (m (m (d hc1) (d he1)) (p (d ha1) 2)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)),
      (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
      (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 3)),
      (m (d hc0) (p (d ha0) 3)), (m (m (m (d hc0) (d he1)) (d ha1)) (d hs)),
      (m (m (d hc0) (d he1)) (p (d ha0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
      (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
      (m (m (d hc0) (d hc1)) (d he1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d he1) (d ha1)), (m (p (d he1) 2) (d ha0)),
        (m (p (d he1) 2) (p (d ha0) 2)), (m (m (d he0) (d he1)) (d ha1)),
        (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)),
        (m (m (d hc1) (d he1)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d ha0)),
        (m (p (d hc1) 2) (p (d ha0) 2)), (m (m (p (d hc1) 2) (d he0)) (d he1)),
        (m (p (d hc1) 3) (d ha1)), (m (p (d hc1) 3) (d he0)), (m (d hc0) (p (d ha1) 2)),
        (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (d hc0) (p (d hc1) 3)),
        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (m (p (d hc0) 2) (d he1)) (d ha1)),
        (m (p (d hc0) 2) (p (d he0) 2)), (m (p (d hc0) 3) (d ha0)), (m (p (d hc0) 3) (d he0)),
        (p (d hc0) 4)]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d hs), (d ha1), (m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
          (p (d he1) 2), (m (d he0) (p (d he1) 2)), (m (d he0) (p (d he1) 3)),
          (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (p (d he0) 4),
          (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2),
          (m (p (d hc1) 3) (d ha1)), (m (d hc0) (d ha1)), (m (m (m (d hc0) (d he1)) (d ha1)) (d
            hs)),
          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
          (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(d hs), (m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
            (m (d ha0) (p (d hs) 2)), (p (d ha0) 2), (p (d he1) 2),
            (m (m (m (d he0) (d ha0)) (d ha1)) (d hs)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
            (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
            (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2),
            (m (p (d hc1) 2) (d he0)), (m (m (m (d hc0) (d ha0)) (d ha1)) (d hs)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
            (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · linarith [(m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2), (p (d ha1) 3),
            (p (d ha0) 3), (m (p (d he1) 3) (d ha0)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0)
              3),
            (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
            (m (d hc1) (p (d he1) 2)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2),
            (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (d he0)),
            (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
            (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 3 at λ = Shrink.lamc / 10, on the side E ≤ C (14 boxes). -/
private theorem r3_hi_left (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : E ≤ C) :
    row3 0 (Shrink.lamc / 10) E A + psiDot (Shrink.lamc / 10) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = 0 := max_eq_right (by linarith)
  simp only [row3, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, Shrink.lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · linarith [(d hs), (p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
      (m (p (d he1) 2) (p (d ha1) 2)), (m (m (p (d he1) 2) (d ha0)) (d hs)),
      (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)),
      (m (p (d he0) 2) (p (d ha0) 2)), (m (p (d he0) 3) (d ha1)), (p (d he0) 4),
      (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
      (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
      (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 2)),
      (m (d hc0) (p (d ha0) 3)), (m (m (m (d hc0) (d he1)) (d ha1)) (d hs)),
      (m (d hc0) (p (d he1) 3)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (p (d he0) 3)),
      (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
      (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
      (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (p (d he1) 2) (p (d ha0) 2)),
          (m (d he0) (d ha1)), (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)), (d hc1),
          (m (m (d hc1) (p (d he1) 2)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
          (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
          (m (d hc0) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (m (p (d hc0) 2) (d he0)) (d ha0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha0)),
            (m (p (d he1) 2) (d ha0)), (m (p (d he1) 2) (p (d ha0) 2)),
            (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (p (d he1) 2)) (d ha1)), (d hc1),
            (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
            (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
            (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
            (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
            (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · rcases le_total E (1/4) with he1 | he0
          · linarith [(p (d ha1) 2), (m (d he1) (p (d ha0) 2)), (m (p (d he1) 2) (d ha0)),
              (m (p (d he1) 2) (p (d ha0) 2)), (m (d he0) (d ha1)), (m (m (d he0) (d ha0)) (d ha1)),
              (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
              (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
              (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he0)),
              (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
              (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (p (d hc1) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
              (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)),
                (m (p (d he1) 2) (p (d ha0) 2)), (m (m (d he0) (d he1)) (d ha1)),
                (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
                (m (m (d hc1) (p (d he1) 2)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
                (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)),
                (m (d hc0) (p (d he0) 2)), (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (p (d he1) 2) (p (d ha0) 2)),
                  (m (p (d he1) 3) (d ha0)), (m (m (d he0) (d he1)) (d ha1)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (d ha0)), (p (d he0) 3),
                  (d hc1), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                  (m (m (d hc1) (d he1)) (d ha0)), (p (d hc1) 2),
                  (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                  (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                  (m (p (d hc0) 3) (d ha0))]
              · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)),
                  (m (p (d he1) 2) (p (d ha1) 2)), (m (p (d he1) 3) (d ha0)),
                  (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                  (p (d he0) 3), (m (d hc1) (p (d he1) 2)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                  (m (m (d hc1) (d he0)) (p (d he1) 2)), (p (d hc1) 2), (m (p (d hc1) 2) (d he1)),
                  (m (m (p (d hc1) 2) (d he0)) (d he1)), (m (d hc0) (d ha1)),
                  (m (m (d hc0) (d ha0)) (d ha1)), (m (m (d hc0) (d he1)) (d ha1)),
                  (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                  (m (m (m (d hc0) (d hc1)) (d he0)) (d ha1)), (m (d hc0) (p (d hc1) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d he1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                  (m (p (d hc0) 2) (p (d he0) 2)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0)),
                  (m (p (d hc0) 3) (d he0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d hs), (d ha1), (m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
          (d he1), (p (d he1) 2), (m (d he0) (p (d he1) 2)), (m (p (d he0) 2) (p (d ha1) 2)),
          (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d he1)),
          (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2), (m (p (d hc1) 3) (d ha1)),
          (m (d hc0) (d ha1)), (m (m (m (d hc0) (d he1)) (d ha1)) (d hs)), (m (d hc0) (p (d he0)
            2)),
          (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(d hs), (m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
            (p (d ha1) 3), (m (d ha0) (p (d hs) 2)), (p (d ha0) 2), (p (d ha0) 3), (p (d he1) 2),
            (m (m (m (d he0) (d ha0)) (d ha1)) (d hs)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
            (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
            (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2),
            (m (p (d hc1) 2) (d he0)), (m (m (m (d hc0) (d ha0)) (d ha1)) (d hs)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
            (p (d hc0) 3)]
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha0) 2)),
                (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                (m (d hc1) (d he1)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)),
                (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha0) 2)),
                  (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                  (m (d hc1) (d he1)), (p (d hc1) 2), (m (d hc0) (d ha1)),
                  (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
              · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (m (p (d he1) 2) (d ha1)),
                  (p (d he0) 2), (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)),
                  (m (d hc1) (p (d he1) 2)), (m (m (d hc1) (p (d he1) 2)) (d ha0)), (p (d hc1) 2),
                  (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he1)), (m (d hc0) (d ha1)),
                  (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                  (p (d hc0) 2), (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)),
                  (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
                (m (m (d ha0) (d ha1)) (d hs)), (p (d he1) 2), (m (d he0) (d ha1)), (p (d he0) 2),
                (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2),
                (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d hs)),
                (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · linarith [(m (d ha1) (p (d hs) 3)), (p (d ha1) 2), (m (d he0) (p (d ha1) 2)),
                (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                (m (d hc1) (p (d he1) 3)), (m (d hc1) (p (d he0) 3)), (m (p (d hc1) 2) (d ha0)),
                (m (p (d hc1) 2) (p (d ha0) 2)), (m (p (d hc1) 2) (d he1)),
                (m (m (p (d hc1) 2) (d he1)) (d ha0)), (p (d hc1) 3), (m (p (d hc1) 3) (d hs)),
                (m (p (d hc1) 3) (d ha0)), (m (d hc0) (d ha1)), (m (m (d hc0) (d he0)) (d ha1)),
                (m (d hc0) (p (d he0) 2)), (m (p (d hc0) 2) (d ha1)),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d hs)),
                (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 1 at λ = Shrink.lamc / 10, on the side C ≤ E (39 boxes). -/
private theorem r1_hi_right (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : C ≤ E) :
    row1 (Shrink.lamc / 10) C E A + psiDot (Shrink.lamc / 10) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
  simp only [row1, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, Shrink.lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (m (d he1) (d ha1)) (d hs)),
          (m (p (d he1) 2) (p (d ha0) 2)), (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (m (d hc1) (d ha1)) (d hs)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
          (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
          (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
          (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d hc1)) (d ha0)),
          (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1))]
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (1/4) with he1 | he0
          · linarith [(m (d ha1) (d hs)), (p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d hs) 3)),
              (m (m (d ha0) (d ha1)) (d hs)), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 3),
              (p (d ha0) 4), (m (p (d he1) 2) (p (d ha0) 2)), (m (p (d he1) 3) (d ha0)),
              (m (d he0) (d hs)), (m (m (d he0) (d ha0)) (d hs)), (m (m (d he0) (d he1)) (d ha1)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
              (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (d hc0), (m (d hc0) (d ha0)),
              (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
              (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
              (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
          · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)),
              (m (d he0) (d ha0)), (m (m (d he0) (d he1)) (d ha1)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (d ha0)),
              (m (p (d he0) 2) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)),
              (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (d hc0), (m (d hc0) (d ha0)),
              (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
              (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
        · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (p (d he1) 2) (p (d ha0) 2)),
            (m (p (d he1) 3) (d ha0)), (m (m (d he0) (d ha0)) (d hs)),
            (m (m (d he0) (d he1)) (d ha1)), (m (d he0) (p (d he1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (d hc1), (m (m (d hc1) (d ha1)) (d hs)),
            (m (d hc1) (d ha0)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (m (d hc1) (d he0)),
            (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
            (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d hc1)) (d ha0)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
            (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
              (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (p (d he0) 2) (p (d ha0) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (d hc1),
              (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
              (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
              (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d he1) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
          · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (p (d he1) 2),
              (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)), (m (d he0) (d ha0)),
              (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
              (m (d hc1) (d ha0)), (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
              (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)),
              (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 3)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (d he1), (m (d he1) (d ha1)),
              (p (d he1) 2), (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
              (m (m (d hc1) (d he1)) (d ha1)), (p (d hc1) 2), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
              (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
              (m (p (d hc0) 2) (d he0))]
          · rcases le_total A (1/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (p (d hc1) 2), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (p (d hc1) 3) (d ha1)),
                (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d he0)),
                (p (d hc0) 3)]
            · linarith [(p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 3), (p (d ha0) 4),
                (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (m (p (d he1) 3) (d ha1)), (p (d he1) 4),
                (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (p (d he0) 3) (d he1)), (m (d hc1) (p (d ha0) 2)),
                (m (m (d hc1) (d he0)) (p (d ha0) 2)), (p (d hc1) 2),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (m (d hc0) (d he0)) (p (d ha1) 2)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d he1)),
                (m (d hc0) (p (d hc1) 3)), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (p (d hc0) 3) (d ha1)), (m (p (d hc0) 3) (d he0)), (p (d hc0) 4)]
      · rcases le_total C (1/4) with hc1 | hc0
        · linarith [(p (d ha0) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
            (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)), (m (d he0) (p (d ha0) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha0) 2)),
            (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
            (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)),
            (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)),
            (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
            (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
            (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (d ha1)), (p (d he1) 2),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha0) 2)),
              (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
              (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
              (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)),
              (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
              (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (m (p (d hc0) 2) (d ha1))]
          · linarith [(d ha0), (p (d ha0) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
              (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
              (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
              (m (d hc1) (d ha0)), (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
              (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d he0))]
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(m (d ha1) (p (d hs) 2)), (p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)),
        (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4), (d he1), (m (d he1) (d ha0)),
        (m (d he1) (p (d ha0) 2)), (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (d he1)),
        (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
        (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
        (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
        (m (m (p (d hc1) 2) (d ha1)) (d hs)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
        (m (m (d hc0) (p (d ha0) 2)) (d hs)), (m (m (d hc0) (d he1)) (p (d ha1) 2)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
        (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)), (m (d ha0) (p (d hs) 3)),
              (d he1), (m (d he1) (d ha1)), (p (d he1) 2), (m (m (d he0) (p (d ha0) 2)) (d hs)),
              (m (d he0) (p (d he1) 2)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d he1)),
              (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (p (d hc1) 2), (m (p (d hc1) 3) (d ha1)),
              (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
              (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (p (d he1) 2) (d ha1)), (p (d he1) 3),
              (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
              (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
              (m (d hc1) (p (d ha0) 3)), (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he1)),
              (p (d hc1) 3), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
              (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
              (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
              (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
              (m (p (d hc0) 3) (d ha0))]
        · linarith [(d ha1), (p (d ha1) 2), (m (p (d ha0) 2) (d hs)), (m (d he1) (d ha1)),
            (p (d he1) 2), (m (p (d he1) 2) (p (d ha1) 2)), (m (m (d he0) (d ha0)) (p (d hs) 2)),
            (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (p (d he1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
            (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (p (d hc1) 2) (d ha0)), (d hc0),
            (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)),
            (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
            (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha0)),
            (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (d he1), (m (d he1) (d ha1)),
                  (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d he1) 2)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                  (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                  (m (m (d hc1) (d he0)) (d ha0)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)),
                  (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                  (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
              · rcases le_total E (5/8) with he1 | he0
                · linarith [(p (d ha1) 2), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 2)),
                    (p (d ha0) 2), (m (p (d ha0) 2) (d hs)), (d he1), (p (d he1) 2),
                    (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                    (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                    (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                    (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (d hc0) (d ha1)),
                    (m (m (d hc0) (p (d ha1) 2)) (d hs)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                    (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                · rcases le_total A (5/8) with ha1 | ha0
                  · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 3)),
                      (m (p (d ha0) 2) (d hs)), (d he1), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                      (m (p (d he1) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                      (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (d hc0) (d ha1)),
                      (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (p (d ha0) 2) (d hs)),
                      (m (p (d ha0) 2) (p (d hs) 2)), (p (d ha0) 3), (m (d he1) (p (d ha1) 2)),
                      (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d he1) 2)),
                      (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (d hc1) (d ha0)) (d hs)),
                      (m (m (d hc1) (d ha0)) (p (d hs) 2)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he1)) (d hs)), (m (p (d hc1) 2) (d ha0)), (p (d hc1) 3),
                      (m (p (d hc1) 3) (d hs)), (m (d hc0) (p (d ha1) 2)),
                      (m (m (d hc0) (p (d ha1) 2)) (d hs)), (m (d hc0) (p (d he1) 2)), (p (d hc0)
                        2),
                      (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha1)) (d hs)),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d hs)), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(d ha0), (m (d ha0) (d hs)), (p (d ha0) 2), (m (p (d ha0) 2) (d hs)),
                  (d he1), (p (d he1) 2), (m (p (d he1) 2) (p (d ha1) 2)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1),
                  (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                  (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (m (m (d hc1) (d he0)) (d ha0)),
                  (m (m (d hc1) (d he0)) (d he1)), (m (p (d hc1) 2) (d he0)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                  (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                  (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · rcases le_total E (5/8) with he1 | he0
                · linarith [(p (d ha1) 2), (m (d ha0) (d hs)), (p (d ha0) 2),
                    (m (p (d ha0) 2) (d hs)), (d he1), (p (d he1) 2), (m (m (d he0) (d ha0)) (d
                      hs)),
                    (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                    (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                    (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                    (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (p (d hc1) 2),
                    (m (m (d hc0) (p (d ha0) 2)) (d hs)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                    (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(m (d ha0) (d hs)), (p (d ha0) 2), (m (p (d ha0) 2) (d hs)),
                      (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d he1) 2)),
                      (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)),
                      (m (d hc1) (d ha0)), (m (m (d hc1) (d ha0)) (d hs)), (m (d hc1) (p (d ha0)
                        2)),
                      (m (d hc1) (d he1)), (p (d hc1) 2), (m (p (d hc1) 2) (d hs)),
                      (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                      (m (p (d hc1) 3) (d ha1)), (m (p (d hc1) 3) (d he0)),
                      (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 3)),
                      (m (p (d hc0) 2) (p (d ha1) 2)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha1)),
                      (m (p (d hc0) 3) (d he0)), (p (d hc0) 4)]
                  · linarith [(d hs), (d ha0), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 3)),
                      (p (d ha0) 2), (m (p (d ha0) 2) (d hs)), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
                      (m (m (d he0) (d he1)) (d hs)), (m (p (d he0) 3) (d ha1)), (d hc1),
                      (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he1)) (d ha1)), (p (d hc1) 2), (m (p (d hc1) 3) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                      (m (d hc0) (p (d hc1) 2)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · rcases le_total C (5/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 3), (p (d ha0) 4),
                    (m (p (d he1) 2) (p (d ha1) 2)), (p (d he1) 3), (m (p (d he1) 3) (d ha1)),
                    (p (d he1) 4), (m (d he0) (p (d ha0) 2)), (m (p (d he0) 2) (d ha0)),
                    (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (p (d he0) 3) (d he1)),
                    (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (p (d ha0) 2)) (d ha1)),
                    (m (m (d hc1) (d he1)) (p (d ha1) 2)), (m (m (d hc1) (d he0)) (p (d ha0) 2)),
                    (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                    (m (p (d hc1) 2) (d he1)), (m (m (p (d hc1) 2) (d he1)) (d ha1)),
                    (m (m (p (d hc1) 2) (d he0)) (d he1)), (m (d hc0) (p (d ha1) 3)),
                    (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                    (m (m (d hc0) (p (d hc1) 2)) (d he1)), (m (p (d hc0) 2) (p (d ha1) 2)),
                    (m (p (d hc0) 2) (p (d he0) 2)), (m (p (d hc0) 3) (d he0))]
                · linarith [(p (d ha1) 3), (p (d ha0) 3), (d he0), (m (d he0) (d ha1)),
                    (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                    (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                    (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                    (m (d hc0) (p (d ha1) 2)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                    (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                    (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)),
                    (p (d hc0) 3)]
              · rcases le_total E (7/8) with he1 | he0
                · rcases le_total A (5/8) with ha1 | ha0
                  · linarith [(d ha1), (p (d ha1) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                      (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                      (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                      (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                      (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · rcases le_total C (11/16) with hc1 | hc0
                    · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                        (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)), (p (d he1) 3),
                        (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                        (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                        (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2),
                        (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (m (p (d hc1) 2) (d he1)) (d
                          ha1)),
                        (m (d hc0) (p (d ha1) 2)), (m (d hc0) (d he0)),
                        (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d
                          ha0)),
                        (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)),
                        (p (d hc0) 3)]
                    · linarith [(p (d ha1) 2), (p (d ha0) 2), (p (d he1) 2),
                        (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha0) 2)), (p (d he0) 2),
                        (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                        (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2),
                        (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                        (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                        (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he0),
                    (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)), (p (d he0) 2),
                    (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                    (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (d he0)),
                    (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                    (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                    (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(d ha0), (p (d ha0) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)),
                  (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                  (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
                  (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                  (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha1)),
                  (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d
                    ha0)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                  (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · rcases le_total E (7/8) with he1 | he0
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(p (d ha0) 2), (m (p (d he1) 2) (p (d ha1) 2)),
                      (m (p (d he1) 3) (d ha1)), (m (d he0) (p (d ha0) 2)),
                      (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                      (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                      (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                      (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                      (m (p (d hc1) 2) (d he1)), (m (m (p (d hc1) 2) (d he1)) (d ha1)),
                      (p (d hc1) 3), (m (d hc0) (p (d he0) 2)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (d hc0) (p (d hc1) 3)),
                      (m (p (d hc0) 2) (p (d ha1) 2)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                      (p (d hc0) 4)]
                  · linarith [(d ha0), (p (d ha0) 2), (m (p (d he1) 2) (d ha1)), (d he0),
                      (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                      (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
                      (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2),
                      (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (d hc0) (d he0)),
                      (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                      (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he0), (m (d he0) (d ha1)),
                    (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                    (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                    (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                    (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                    (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                    (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (d hs)), (m (p (d ha0) 2) (d hs)),
                (d he1), (p (d he1) 2), (m (m (d he0) (d ha0)) (p (d hs) 2)),
                (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (d hc0),
                (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)),
                (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha0)),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · linarith [(d hs), (p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 3)),
                (p (d ha0) 2), (p (d ha0) 3), (d he1), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                (m (m (p (d he0) 2) (d he1)) (d ha0)), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (d hc0) (d ha1)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 3)), (m (p (d ha0) 2) (d hs)),
                (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (m (d he0) (p (d ha1) 2)) (d hs)),
                (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (m (d hc1) (d ha0)) (d hs)), (m (d hc1) (p (d ha0) 2)), (d hc0),
                (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)),
                (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha0)),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(d hs), (p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d ha1) 3)),
                  (p (d ha0) 4), (m (d he0) (p (d ha1) 2)), (m (m (d he0) (p (d ha1) 2)) (d hs)),
                  (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)),
                  (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d ha0) 3)),
                  (m (m (d hc1) (d he1)) (p (d ha0) 2)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                  (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                  (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (d hc0) (d he0)),
                  (m (m (d hc0) (d he0)) (d ha1)), (m (m (m (d hc0) (d he0)) (d ha1)) (d hs)),
                  (m (d hc0) (p (d he0) 2)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                  (m (p (d hc0) 3) (d ha0))]
              · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 3)), (m (p (d ha0) 2) (d
                    hs)),
                  (m (m (d he1) (d ha1)) (p (d hs) 2)), (m (p (d he1) 2) (d ha1)), (d he0),
                  (m (m (d he0) (p (d ha1) 2)) (d hs)), (m (m (d he0) (d he1)) (d hs)),
                  (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)),
                  (m (m (d hc1) (d ha0)) (d hs)), (m (d hc1) (p (d ha0) 2)), (d hc0),
                  (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)), (m (d hc0) (d he0)),
                  (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                  (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 2 at λ = Shrink.lamc / 10, on the side C ≤ E (22 boxes). -/
private theorem r2_hi_right (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : C ≤ E) :
    row2 1 C E A + psiDot (Shrink.lamc / 10) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
  simp only [row2, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, Shrink.lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)),
        (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
        (m (p (d he0) 2) (p (d ha0) 2)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)), (d hc0),
        (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d ha0) 3)),
        (m (d hc0) (d he1)), (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
        (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
        (m (p (d hc0) 2) (p (d ha1) 2))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
              (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (p (d he0) 2) (p (d ha0) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (d hc1),
              (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
              (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
              (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d he1) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
          · rcases le_total A (1/4) with ha1 | ha0
            · rcases le_total C (1/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                    (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha0) 2)),
                    (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                    (d hc1), (m (m (d hc1) (d he1)) (d ha1)), (p (d hc1) 2),
                    (m (p (d hc1) 2) (d ha1)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                    (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                    (m (p (d hc0) 2) (d he0))]
                · rcases le_total A (1/8) with ha1 | ha0
                  · linarith [(p (d ha1) 3), (p (d ha1) 4), (p (d ha0) 3), (m (p (d ha0) 3) (d
                        ha1)),
                      (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                      (m (p (d he1) 2) (p (d ha1) 2)), (m (d he0) (p (d ha0) 2)),
                      (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                      (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha1)), (p (d hc1) 2),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d he1)),
                      (p (d hc1) 3), (m (p (d hc1) 3) (d ha1)), (m (p (d hc1) 3) (d he0)),
                      (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                      (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (d hc0) (p (d hc1) 3)),
                      (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (p (d he0) 2)), (p (d hc0) 3),
                      (m (p (d hc0) 3) (d he0)), (p (d hc0) 4)]
                  · linarith [(d ha0), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha0) 2)),
                      (m (d he0) (p (d he1) 2)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                      (m (m (d hc1) (d ha0)) (d ha1)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he1)) (d ha1)), (m (p (d hc1) 2) (d ha1)),
                      (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                      (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d he1) 2)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3)]
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                    (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha0) 2)),
                    (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                    (m (d hc1) (d ha0)), (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha1)),
                    (p (d hc1) 2), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                    (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                    (m (p (d hc0) 2) (d he0))]
                · rcases le_total A (1/8) with ha1 | ha0
                  · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha0) 2)),
                      (m (d he0) (p (d he1) 2)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he1)) (d ha1)), (m (m (p (d hc1) 2) (d he1)) (d ha1)),
                      (d hc0), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                      (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                      (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
                  · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
                      (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                      (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)), (m (d he0) (d ha0)),
                (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)),
                (m (m (d hc1) (d ha0)) (d ha1)), (m (d hc1) (d he1)),
                (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                (m (p (d hc1) 2) (d ha1)), (m (m (p (d hc1) 2) (d he1)) (d ha1)),
                (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (d hc0) (d hc1)) (d he1)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 3)]
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
              (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (p (d he0) 2) (p (d ha0) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
              (m (d hc1) (d ha0)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
              (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
              (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
              (m (p (d hc0) 2) (d he0))]
          · rcases le_total A (1/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (p (d he1) 2),
                (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)),
                (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (p (d he0) 4), (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he1)),
                (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (d hc0) (d ha1)),
                (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (3/8) with hc1 | hc0
              · linarith [(p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
                  (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
                  (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)),
                  (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (d hc1) (d ha0)), (m (d hc1) (d
                    he1)),
                  (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d he1)),
                  (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 3)),
                  (m (d hc0) (p (d he1) 3)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                  (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                  (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (p (d he1) 2),
                  (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
                  (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                  (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (p (d hc1)
                    2),
                  (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                  (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                  (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                  (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
      · linarith [(d ha0), (p (d ha0) 2), (d he1), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
          (m (p (d he1) 2) (p (d ha1) 2)), (m (d he0) (p (d ha0) 2)),
          (m (m (d he0) (d he1)) (d ha0)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
          (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
          (m (p (d hc1) 2) (d ha1)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d he1) 2)),
          (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
          (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
          (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
          (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 2), (m (p (d ha1) 2) (p (d hs) 2)), (p (d ha1) 3), (m (d ha0) (d hs)),
        (m (p (d ha0) 2) (d hs)), (p (d ha0) 3), (d he1), (m (m (d he0) (p (d ha0) 2)) (d hs)),
        (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
        (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (p (d ha0) 2)),
        (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
        (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
        (m (m (d hc0) (p (d ha0) 2)) (d hs)), (m (m (m (d hc0) (d he1)) (d ha0)) (d hs)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
        (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 2)),
              (m (d ha0) (p (d hs) 3)), (d he1), (m (d he1) (d ha1)),
              (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (p (d he1) 2)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
              (m (d hc1) (d he1)), (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
              (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
              (m (p (d hc0) 3) (d ha0))]
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
              (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha1) 2)),
              (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
              (m (p (d he0) 3) (d ha1)), (m (d hc1) (d he1)), (m (p (d hc1) 2) (d ha0)),
              (m (p (d hc1) 2) (d he1)), (m (d hc0) (d ha1)), (m (d hc0) (d he0)),
              (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
              (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
              (m (m (p (d hc0) 2) (d he0)) (d ha0)), (m (p (d hc0) 3) (d ha0))]
        · linarith [(d ha1), (p (d ha1) 2), (m (p (d ha0) 2) (d hs)), (m (d he1) (d ha1)),
            (p (d he1) 2), (m (p (d he1) 2) (p (d ha1) 2)), (m (m (d he0) (d ha0)) (p (d hs) 2)),
            (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (p (d he1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
            (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)),
            (m (p (d hc1) 2) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
            (m (m (d hc0) (p (d ha1) 2)) (d hs)), (m (m (d hc0) (d ha0)) (d ha1)),
            (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
            (p (d hc0) 2), (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 2)), (p (d ha0) 2),
              (m (p (d ha0) 2) (d hs)), (p (d ha0) 3), (d he1), (p (d he1) 2),
              (m (p (d he1) 2) (p (d ha1) 2)), (m (m (d he0) (p (d ha0) 2)) (d hs)),
              (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
              (m (m (m (d hc1) (d ha0)) (d ha1)) (d hs)), (m (d hc1) (p (d ha0) 2)),
              (m (d hc1) (d he1)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
              (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (p (d hc1) 2),
              (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (d hc0) (p (d he1) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
              (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (p (d he1) 2),
                (m (p (d he1) 2) (d ha1)), (m (p (d he1) 3) (d ha1)), (m (d he0) (p (d he1) 3)),
                (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (p (d he0) 4), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                (m (m (d hc1) (d he0)) (p (d ha0) 2)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d he1)),
                (m (m (d hc0) (d he0)) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha1)),
                (m (p (d hc0) 2) (p (d he0) 2)), (p (d hc0) 3)]
            · linarith [(d ha0), (p (d ha0) 2), (d he1), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (d ha0)),
                (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
                (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · linarith [(p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d ha1) 3)),
            (m (p (d ha0) 2) (d hs)), (p (d ha0) 4), (m (d he1) (p (d ha1) 3)),
            (m (m (d he1) (d ha0)) (d hs)), (m (d he1) (p (d ha0) 3)), (p (d he1) 2),
            (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)),
            (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d he1) 2)), (m (d hc0) (d ha1)),
            (m (d hc0) (p (d ha1) 2)), (m (m (m (d hc0) (d he1)) (d ha0)) (d hs)),
            (m (m (d hc0) (d he0)) (d ha1)), (m (m (m (d hc0) (d he0)) (d ha1)) (d hs)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
            (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 3 at λ = Shrink.lamc / 10, on the side C ≤ E (12 boxes). -/
private theorem r3_hi_right (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : C ≤ E) :
    row3 1 (Shrink.lamc / 10) E A + psiDot (Shrink.lamc / 10) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
  simp only [row3, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, Shrink.lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (m (d he1) (d ha0)),
        (m (p (d he1) 2) (p (d ha0) 2)), (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
        (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)), (d hc0),
        (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d ha0) 3)),
        (m (d hc0) (d he1)), (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
        (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
        (m (p (d hc0) 2) (p (d ha1) 2))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(p (d ha1) 3), (p (d ha0) 3), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
          (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 2) (p (d ha0) 2)),
          (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he0)) (p (d he1) 2)), (p (d hc1) 2),
          (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
          (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d he1)),
          (m (p (d hc1) 3) (d ha1)), (m (p (d hc1) 3) (d he0)), (m (d hc0) (p (d ha1) 2)),
          (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
          (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (p (d ha1) 2)),
          (m (m (p (d hc0) 2) (d he0)) (d ha1)), (m (p (d hc0) 2) (p (d he0) 2)),
          (m (p (d hc0) 3) (d ha1)), (m (p (d hc0) 3) (d he0))]
      · linarith [(d ha0), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)), (m (p (d he1) 2) (d ha1)),
          (m (p (d he1) 2) (p (d ha1) 2)), (m (d he0) (p (d ha0) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1),
          (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
          (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (p (d hc1) 2) (d ha1)),
          (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d he1) 2)),
          (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
          (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
          (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
          (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d ha1) 3)),
        (p (d ha0) 4), (d he1), (m (d he1) (d ha0)), (m (d he1) (p (d ha0) 2)),
        (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (d he1)),
        (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
        (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
        (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
        (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
        (m (m (d hc0) (p (d ha0) 2)) (d hs)), (m (m (d hc0) (d he1)) (p (d ha1) 2)),
        (m (m (m (d hc0) (d he1)) (d ha0)) (d hs)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(p (d ha1) 2), (m (d ha0) (p (d hs) 3)), (m (p (d ha0) 2) (d hs)), (p (d he1) 2),
          (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)),
          (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (m (d hc1) (d ha0)) (d hs)),
          (m (d hc1) (d he1)), (m (m (d hc1) (d he0)) (p (d he1) 2)), (m (p (d hc1) 2) (d he1)),
          (m (m (p (d hc1) 2) (d he1)) (d ha1)), (p (d hc1) 3), (m (d hc0) (d ha1)),
          (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
          (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (p (d he0) 3)),
          (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
          (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)), (m (p (d ha0) 2) (d hs)),
              (p (d ha0) 3), (d he1), (m (p (d he1) 2) (p (d ha1) 2)),
              (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
              (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha1)),
              (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
              (p (d hc1) 2), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
              (m (m (d hc0) (p (d ha1) 2)) (d hs)), (m (d hc0) (p (d he1) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (p (d he1) 3),
                (m (d he0) (p (d ha1) 2)), (m (p (d he0) 2) (d ha1)),
                (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (p (d hc1) 2),
                (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
            · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (p (d he1) 2),
                (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha1) 2)), (m (p (d he0) 2) (d ha1)),
                (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
                (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (m (d hc0) (d he0)) (d ha1)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 3)),
              (m (p (d ha0) 2) (d hs)), (p (d ha0) 3), (d he1), (m (d he1) (p (d hs) 2)),
              (m (m (d he1) (d ha1)) (p (d hs) 2)), (m (d he1) (d ha0)), (p (d he1) 2),
              (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (p (d he0) 2) (p (d ha1) 2)),
              (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha1) 3)), (m (d hc1) (p (d ha0) 2)),
              (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)),
              (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (d hc0) (d ha1)),
              (m (m (d hc0) (p (d ha0) 2)) (d hs)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
              (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
              (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 3)), (m (p (d ha0) 2) (d hs)),
                (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (m (d he0) (p (d ha1) 2)) (d hs)),
                (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (m (d hc1) (d ha0)) (d hs)), (m (d hc1) (p (d ha0) 2)), (m (p (d hc1) 2) (d
                  ha0)),
                (d hc0), (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)),
                (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
                  (m (p (d he1) 2) (d ha1)), (m (m (p (d he1) 2) (d ha0)) (d hs)), (p (d he1) 3),
                  (m (p (d he1) 3) (d ha1)), (m (d he0) (p (d ha1) 2)), (m (d he0) (p (d he1) 3)),
                  (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                  (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (d hc1) (p (d ha0) 2)),
                  (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)), (m (d hc1) (p (d he1) 2)),
                  (m (p (d hc1) 2) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                  (m (m (d hc0) (d he0)) (d ha1)), (m (m (m (d hc0) (d he0)) (d ha1)) (d hs)),
                  (m (d hc0) (p (d he0) 2)), (m (p (d hc0) 2) (d ha1)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                  (m (p (d hc0) 3) (d ha0))]
              · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 3)), (m (p (d ha0) 2) (d
                    hs)),
                  (m (m (d he1) (d ha1)) (p (d hs) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                  (m (m (d he0) (p (d ha1) 2)) (d hs)), (m (m (d he0) (d he1)) (d hs)),
                  (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)),
                  (m (m (d hc1) (d ha0)) (d hs)), (m (d hc1) (p (d ha0) 2)), (d hc0),
                  (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)),
                  (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                  (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 1 at λ = 0, on the side E ≤ C (31 boxes). -/
private theorem r1_lo_left (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : E ≤ C) :
    row1 (0) C E A + psiDot (0) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = 0 := max_eq_right (by linarith)
  simp only [row1, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm]
  rcases le_total C (1/2) with hc1 | hc0
  · linarith [(d hs), (p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
      (m (m (d he1) (p (d ha0) 2)) (d hs)), (m (p (d he1) 2) (p (d ha1) 2)),
      (m (m (p (d he1) 2) (d ha0)) (d hs)), (m (d he0) (p (d ha1) 3)), (m (d he0) (p (d ha0) 3)),
      (m (m (m (d he0) (d he1)) (d ha1)) (d hs)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
      (m (d he0) (p (d he1) 3)), (m (p (d he0) 3) (d ha1)), (p (d he0) 4),
      (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he1)) (p (d ha1) 2)),
      (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)),
      (m (m (d hc1) (d he0)) (p (d ha0) 2)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
      (m (p (d hc1) 2) (p (d ha1) 2)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 3)),
      (m (d hc0) (p (d ha0) 3)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
      (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (p (d ha1) 2))]
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (p (d he1) 2) (p (d ha0) 2)),
          (m (d he0) (d ha1)), (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)), (d hc1),
          (m (m (d hc1) (p (d he1) 2)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
          (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
          (m (d hc0) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (m (p (d hc0) 2) (d he0)) (d ha0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he1),
            (m (p (d he1) 2) (d ha0)), (m (p (d he1) 2) (p (d ha0) 2)),
            (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
            (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
            (m (m (d hc1) (p (d he1) 2)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
            (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
            (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
            (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d he0)),
            (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3)]
        · rcases le_total E (1/4) with he1 | he0
          · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha0)), (m (d he1) (p (d ha0) 2)),
              (m (p (d he1) 2) (d ha0)), (m (p (d he1) 2) (p (d ha0) 2)), (m (d he0) (d ha1)),
              (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
              (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
              (p (d hc1) 2), (m (p (d hc1) 2) (d he0)), (m (d hc0) (d ha1)),
              (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
              (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)),
                (m (p (d he1) 2) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (d ha0)), (p (d he0) 3),
                (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
                (m (m (d hc1) (p (d he1) 2)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                (m (d hc0) (d ha1)), (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (d he1), (m (d he1) (d ha1)),
                  (p (d he1) 2), (m (p (d he1) 2) (p (d ha0) 2)), (m (p (d he1) 3) (d ha0)),
                  (m (m (d he0) (d he1)) (d ha1)), (m (d he0) (p (d he1) 2)), (m (d hc1) (d ha0)),
                  (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
                  (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                  (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                  (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                  (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (p (d hc0) 3)]
              · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                  (m (p (d he1) 2) (p (d ha0) 2)), (m (p (d he1) 3) (d ha0)),
                  (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                  (m (d he0) (p (d he1) 3)), (p (d he0) 4), (m (d hc1) (d he1)),
                  (m (m (d hc1) (d he1)) (d ha0)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                  (p (d hc1) 2), (m (p (d hc1) 2) (d he1)), (m (d hc0) (d ha1)),
                  (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(d hs), (d ha1), (m (d ha1) (d hs)), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)),
            (p (d he1) 2), (m (p (d he1) 3) (d ha0)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0)
              3),
            (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (d he1)),
            (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
            (m (d hc0) (d ha1)), (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
            (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
        · linarith [(d hs), (d ha1), (m (d ha1) (d hs)), (p (d ha1) 2),
            (m (m (d ha0) (d ha1)) (d hs)), (p (d he1) 2), (m (p (d he1) 2) (p (d ha1) 2)),
            (m (m (m (d he0) (d ha0)) (d ha1)) (d hs)), (p (d he0) 2), (p (d he0) 3),
            (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d ha1)) (d hs)), (m (d hc1) (p (d ha1) 2)),
            (m (m (d hc1) (p (d ha1) 2)) (d hs)), (m (d hc1) (p (d ha0) 2)),
            (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)),
            (m (m (m (d hc0) (d he0)) (d ha0)) (d hs)), (m (d hc0) (p (d he0) 2)),
            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
            (p (d hc0) 2), (m (p (d hc0) 2) (d ha0)), (m (p (d hc0) 2) (d he0)),
            (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(d hs), (m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
                  (p (d ha0) 2), (d he1), (p (d he1) 2), (m (m (d he0) (d ha1)) (d hs)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha0) 2)),
                  (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                  (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (p (d hc1) 2),
                  (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                  (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · linarith [(m (d ha1) (d hs)), (p (d ha1) 2), (p (d ha1) 3),
                  (m (m (d he1) (d ha1)) (d hs)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                  (m (m (d he0) (d he1)) (d hs)), (m (m (m (d he0) (d he1)) (d ha1)) (d hs)),
                  (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                  (m (p (d he0) 2) (p (d ha1) 2)), (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)),
                  (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (m (m (d hc1) (d he0)) (p (d he1) 2)),
                  (m (p (d hc1) 2) (d hs)), (m (p (d hc1) 2) (d ha0)),
                  (m (m (p (d hc1) 2) (d he0)) (d he1)), (m (d hc0) (p (d ha1) 2)),
                  (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (p (d he1) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (p (d he0) 2)),
                  (p (d hc0) 3)]
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (d ha0), (p (d ha0) 2),
                  (d he1), (p (d he1) 2), (m (m (d he0) (d ha1)) (d hs)),
                  (m (p (d he0) 2) (p (d ha0) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
                  (m (d hc1) (d hs)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                  (m (d hc1) (d he1)), (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)),
                  (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                  (m (p (d hc0) 2) (d he0))]
              · rcases le_total E (5/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                    (p (d he1) 2), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                    (m (p (d he0) 2) (p (d ha0) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
                    (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                    (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2),
                    (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d he0))]
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(m (d ha1) (d hs)), (p (d ha1) 3), (p (d ha1) 4), (p (d ha0) 2),
                      (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)), (p (d he1) 2), (p (d he1) 3),
                      (m (p (d he1) 3) (d ha1)), (m (d he0) (p (d ha1) 3)),
                      (m (d he0) (p (d ha0) 3)), (m (d he0) (p (d he1) 3)),
                      (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (p (d he0) 4),
                      (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                      (m (m (d hc1) (p (d ha0) 2)) (d ha1)), (m (d hc1) (d he1)), (p (d hc1) 2),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 3)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                      (m (m (d hc0) (d hc1)) (p (d he1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                      (m (m (d hc0) (p (d hc1) 2)) (d he1)), (m (d hc0) (p (d hc1) 3)),
                      (m (p (d hc0) 2) (p (d ha1) 2)), (m (m (p (d hc0) 2) (d he0)) (d ha1)),
                      (m (p (d hc0) 2) (p (d he0) 2)), (m (p (d hc0) 3) (d he0)), (p (d hc0) 4)]
                  · linarith [(m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (d ha0),
                      (m (m (d ha0) (d ha1)) (d hs)), (p (d ha0) 2), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                      (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                      (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he1)) (d ha1)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                      (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d he0) 2)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                      (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d hs), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
                (m (m (d ha0) (d ha1)) (d hs)), (d he0), (m (d he0) (d ha1)), (p (d he0) 2),
                (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (p (d hc1) 2), (m (d hc0) (d ha1)),
                (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
            · linarith [(d hs), (m (d ha1) (d hs)), (p (d ha1) 2), (p (d ha1) 3),
                (m (m (d ha0) (d ha1)) (d hs)), (p (d ha0) 2), (p (d ha0) 3), (p (d he0) 2),
                (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                (m (d hc1) (d he1)), (p (d hc1) 2), (m (p (d hc1) 3) (d ha1)),
                (m (m (m (d hc0) (d he1)) (d ha1)) (d hs)), (m (d hc0) (d he0)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d he0))]
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (p (d he1) 2)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                (m (p (d hc1) 2) (d he1)), (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d ha1)),
                (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha0)),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · rcases le_total E (5/8) with he1 | he0
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(p (d ha1) 2), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
                      (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                      (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)),
                      (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (p (d hc1) 3), (m (d hc0) (d ha1)),
                      (m (m (d hc0) (p (d he1) 2)) (d ha1)), (p (d hc0) 2),
                      (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                      (m (m (p (d hc0) 2) (d he1)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · rcases le_total C (13/16) with hc1 | hc0
                    · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                        (p (d he1) 2), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                        (m (p (d he0) 2) (p (d ha0) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
                        (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                        (p (d hc1) 2), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                        (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                        (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                    · linarith [(p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                        (m (p (d he1) 2) (d ha1)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                        (m (p (d he0) 2) (p (d ha0) 2)), (m (d hc1) (p (d ha0) 2)),
                        (m (d hc1) (d he1)), (m (d hc1) (p (d he1) 2)),
                        (m (m (d hc1) (p (d he1) 2)) (d ha0)), (p (d hc1) 2),
                        (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he1)),
                        (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                        (m (d hc0) (p (d he0) 2)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                        (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                        (m (p (d hc0) 3) (d ha0))]
                · rcases le_total A (7/8) with ha1 | ha0
                  · rcases le_total C (13/16) with hc1 | hc0
                    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)),
                        (p (d ha0) 4), (m (p (d he1) 2) (d ha1)), (p (d he1) 3),
                        (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d ha1) 2)),
                        (m (d he0) (p (d he1) 3)), (m (p (d he0) 2) (p (d ha1) 2)),
                        (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (d hc1) (p (d ha0) 2)),
                        (m (d hc1) (p (d he1) 2)), (m (p (d hc1) 2) (d ha0)),
                        (m (p (d hc1) 2) (d he1)), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                        (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                        (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                        (m (m (p (d hc0) 2) (d he1)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                        (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                    · linarith [(d ha1), (p (d ha1) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                        (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                        (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                        (m (d hc1) (p (d ha0) 2)), (m (p (d hc1) 2) (d ha0)),
                        (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                        (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1)
                          2)),
                        (p (d hc0) 2), (m (p (d hc0) 2) (d he0)),
                        (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                        (m (p (d hc0) 3) (d ha0))]
                  · rcases le_total C (13/16) with hc1 | hc0
                    · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (p (d he1) 2),
                        (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)), (p (d he1) 3),
                        (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d ha0) 2)), (p (d he0) 3),
                        (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                        (m (d hc1) (p (d he1) 2)), (p (d hc1) 2),
                        (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (m (p (d hc1) 2) (d he0)) (d
                          ha0)),
                        (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                        (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                    · linarith [(p (d ha1) 2), (m (p (d he1) 2) (d ha1)), (p (d he1) 4),
                        (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                        (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                        (m (p (d he0) 3) (d he1)), (m (d hc1) (p (d ha0) 2)),
                        (m (d hc1) (p (d he1) 2)), (m (p (d hc1) 2) (d ha0)),
                        (m (p (d hc1) 2) (d he1)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (d he0)),
                        (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                        (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                        (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)),
                        (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
              · linarith [(p (d ha1) 2), (m (d he1) (d ha1)), (m (p (d he1) 2) (d ha1)),
                  (p (d he1) 4), (p (d he0) 2), (m (p (d he0) 2) (d ha0)),
                  (m (p (d he0) 2) (p (d ha0) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                  (m (p (d he0) 3) (d he1)), (m (d hc1) (p (d he1) 3)), (p (d hc1) 3),
                  (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d ha1)),
                  (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (d he0)),
                  (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (m (d hc0) (p (d he0) 2)) (d he1)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                  (p (d hc0) 2), (m (p (d hc0) 2) (d ha0)), (m (p (d hc0) 2) (d he0)),
                  (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
                (m (m (d ha0) (d ha1)) (d hs)), (d he0), (m (d he0) (d ha1)), (p (d he0) 2),
                (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (d hc0), (m (d hc0) (d ha1)),
                (m (m (d hc0) (d ha0)) (d hs)), (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d
                  he0)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (p (d hc0) 2) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(m (d ha1) (p (d hs) 3)), (p (d ha1) 2), (d he0), (m (d he0) (d ha1)),
                      (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                      (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                      (m (d hc1) (p (d ha0) 2)), (m (p (d hc1) 2) (d ha0)),
                      (m (p (d hc1) 3) (d ha1)), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                      (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · linarith [(m (d ha1) (p (d hs) 3)), (p (d ha1) 2), (p (d ha0) 2), (d he0),
                      (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)), (p (d he0) 2),
                      (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                      (m (p (d hc1) 2) (d ha0)), (p (d hc1) 3), (m (p (d hc1) 3) (d ha1)),
                      (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3)]
                · linarith [(m (d ha1) (p (d hs) 3)), (p (d ha1) 2), (m (m (d ha0) (d ha1)) (d hs)),
                    (p (d ha0) 2), (d he0), (m (d he0) (d ha1)), (p (d he0) 2),
                    (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                    (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                    (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                    (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                    (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                    (m (p (d hc0) 3) (d ha0))]
              · linarith [(d ha1), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
                  (m (m (d ha0) (d ha1)) (d hs)), (d he0), (m (d he0) (d ha1)), (p (d he0) 2),
                  (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                  (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (d hc0), (m (d hc0) (d
                    ha1)),
                  (m (m (d hc0) (d ha0)) (d hs)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                  (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 2 at λ = 0, on the side E ≤ C (5 boxes). -/
private theorem r2_lo_left (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : E ≤ C) :
    row2 0 C E A + psiDot (0) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = 0 := max_eq_right (by linarith)
  simp only [row2, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm]
  rcases le_total C (1/2) with hc1 | hc0
  · linarith [(d hs), (p (d ha1) 4), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
      (m (p (d he1) 2) (p (d ha1) 2)), (m (m (p (d he1) 2) (d ha0)) (d hs)),
      (m (d he0) (p (d ha1) 3)), (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d ha0) 3)),
      (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)), (m (p (d he0) 3) (d ha1)),
      (p (d he0) 4), (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he1)) (p (d ha1) 2)),
      (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
      (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d ha1)),
      (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 3)),
      (m (m (m (d hc0) (d he1)) (d ha1)) (d hs)), (m (m (d hc0) (d he1)) (p (d ha0) 2)),
      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
      (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d he1) (d ha1)), (m (p (d he1) 2) (d ha0)),
        (m (p (d he1) 2) (p (d ha0) 2)), (m (m (d he0) (d he1)) (d ha1)),
        (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)),
        (m (m (d hc1) (d he1)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d ha0)),
        (m (m (p (d hc1) 2) (d he0)) (d he1)), (m (p (d hc1) 3) (d ha1)), (m (p (d hc1) 3) (d he0)),
        (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d ha0)) (p (d ha1) 2)),
        (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (d hc0) (p (d hc1) 3)),
        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (m (p (d hc0) 2) (d he1)) (d ha1)),
        (m (p (d hc0) 2) (p (d he0) 2)), (m (p (d hc0) 3) (d ha0)), (m (p (d hc0) 3) (d he0)),
        (p (d hc0) 4)]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d hs), (d ha1), (m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
          (p (d he1) 2), (m (d he0) (p (d he1) 2)), (m (d he0) (p (d he1) 3)),
          (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (p (d he0) 4),
          (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2),
          (m (p (d hc1) 3) (d ha1)), (m (d hc0) (d ha1)), (m (m (m (d hc0) (d he1)) (d ha1)) (d
            hs)),
          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
          (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(d hs), (m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
            (m (d ha0) (p (d hs) 2)), (p (d ha0) 2), (p (d he1) 2),
            (m (m (m (d he0) (d ha0)) (d ha1)) (d hs)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
            (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
            (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2),
            (m (p (d hc1) 2) (d he0)), (m (m (m (d hc0) (d ha0)) (d ha1)) (d hs)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
            (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · linarith [(m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2), (p (d ha1) 3),
            (p (d ha0) 3), (m (p (d he1) 3) (d ha0)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0)
              3),
            (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
            (m (d hc1) (p (d he1) 2)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2),
            (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (d he0)),
            (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
            (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 3 at λ = 0, on the side E ≤ C (15 boxes). -/
private theorem r3_lo_left (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : E ≤ C) :
    row3 0 (0) E A + psiDot (0) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = 0 := max_eq_right (by linarith)
  simp only [row3, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm]
  rcases le_total C (1/2) with hc1 | hc0
  · linarith [(d hs), (p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
      (m (p (d he1) 2) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
      (m (p (d he0) 2) (p (d ha0) 2)), (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
      (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
      (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
      (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d ha0) 3)),
      (m (m (m (d hc0) (d he1)) (d ha1)) (d hs)), (m (d hc0) (p (d he1) 2)),
      (m (d hc0) (p (d he1) 3)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (p (d he0) 3)),
      (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
      (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
      (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (p (d he1) 2) (p (d ha0) 2)),
          (m (d he0) (d ha1)), (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)), (d hc1),
          (m (m (d hc1) (p (d he1) 2)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
          (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
          (m (d hc0) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (m (p (d hc0) 2) (d he0)) (d ha0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha0)),
            (m (p (d he1) 2) (d ha0)), (m (p (d he1) 2) (p (d ha0) 2)),
            (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (p (d he1) 2)) (d ha1)), (d hc1),
            (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
            (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
            (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
            (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
            (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · rcases le_total E (1/4) with he1 | he0
          · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (p (d ha0) 2)), (m (p (d he1) 2) (d ha0)),
              (m (p (d he1) 2) (p (d ha0) 2)), (m (d he0) (d ha1)), (m (m (d he0) (d ha0)) (d ha1)),
              (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
              (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
              (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he0)),
              (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (p (d hc1) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
              (m (m (p (d hc0) 2) (d he0)) (d ha0)), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)),
                (m (p (d he1) 2) (p (d ha0) 2)), (m (m (d he0) (d he1)) (d ha1)),
                (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
                (m (m (d hc1) (p (d he1) 2)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
                (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)),
                (m (d hc0) (p (d he0) 2)), (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)),
                  (m (p (d he1) 2) (p (d ha0) 2)), (m (m (d he0) (d he1)) (d ha1)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (d ha0)), (d hc1),
                  (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                  (m (m (d hc1) (d he1)) (d ha0)), (p (d hc1) 2),
                  (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                  (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                  (m (p (d hc0) 3) (d ha0))]
              · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)),
                  (m (p (d he1) 2) (p (d ha0) 2)), (m (p (d he1) 3) (d ha0)),
                  (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                  (p (d he0) 3), (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
                  (m (d hc1) (p (d he1) 2)), (m (m (d hc1) (p (d he1) 2)) (d ha0)), (p (d hc1) 2),
                  (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)),
                  (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d hs), (d ha1), (m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
          (p (d he1) 2), (m (d he0) (p (d he1) 2)), (m (d he0) (p (d he1) 3)),
          (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (p (d he0) 4),
          (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2),
          (m (p (d hc1) 3) (d ha1)), (m (d hc0) (d ha1)), (m (m (m (d hc0) (d he1)) (d ha1)) (d
            hs)),
          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
          (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(d hs), (m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
            (p (d ha1) 3), (m (d ha0) (p (d hs) 2)), (p (d ha0) 2), (p (d ha0) 3), (p (d he1) 2),
            (m (m (m (d he0) (d ha0)) (d ha1)) (d hs)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
            (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
            (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2),
            (m (p (d hc1) 2) (d he0)), (m (m (m (d hc0) (d ha0)) (d ha1)) (d hs)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
            (p (d hc0) 3)]
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha0) 2)),
                (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                (m (d hc1) (d he1)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)),
                (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha0) 2)),
                  (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                  (m (d hc1) (d he1)), (p (d hc1) 2), (m (d hc0) (d ha1)),
                  (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
              · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (m (p (d he1) 2) (d ha1)),
                  (p (d he0) 2), (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)),
                  (m (d hc1) (p (d he1) 2)), (m (m (d hc1) (p (d he1) 2)) (d ha0)), (p (d hc1) 2),
                  (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he1)), (m (d hc0) (d ha1)),
                  (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                  (p (d hc0) 2), (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)),
                  (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
                (m (m (d ha0) (d ha1)) (d hs)), (p (d he1) 2), (m (d he0) (d ha1)), (p (d he0) 2),
                (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2),
                (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d hs)),
                (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(d hs), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2), (p (d ha1) 3),
                  (p (d ha0) 3), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)), (p (d he0) 2),
                  (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                  (m (p (d he0) 3) (d ha1)), (m (d hc1) (d hs)), (m (d hc1) (d ha0)),
                  (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2), (m (d hc0) (d ha1)), (m (d hc0) (d
                    he0)),
                  (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                  (m (p (d hc0) 3) (d ha0))]
              · linarith [(d ha1), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
                  (m (m (d ha0) (d ha1)) (d hs)), (p (d he1) 2), (m (d he0) (d ha1)), (p (d he0) 2),
                  (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                  (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d ha1)) (d hs)),
                  (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (d hc0) (d ha1)),
                  (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                  (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 1 at λ = 0, on the side C ≤ E (41 boxes). -/
private theorem r1_lo_right (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : C ≤ E) :
    row1 (0) C E A + psiDot (0) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
  simp only [row1, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d hs) 2)), (m (d ha0) (p (d ha1) 3)),
        (p (d ha0) 4), (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (p (d ha0) 2)),
        (m (m (d he0) (d he1)) (d ha1)), (m (m (m (d he0) (d he1)) (d ha0)) (d ha1)),
        (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha0) 2)),
        (m (m (d hc1) (d ha1)) (d hs)), (m (m (d hc1) (d ha0)) (p (d hs) 2)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
        (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d ha0) 3)),
        (m (d hc0) (d he1)), (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
        (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
        (m (m (d hc0) (d hc1)) (d he1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
        (m (p (d hc0) 2) (p (d ha1) 2))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
              (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (p (d he0) 2) (p (d ha0) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (d hc1),
              (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
              (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
              (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d he1) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
          · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (p (d he1) 2),
              (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)), (m (d he0) (d ha0)),
              (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
              (d hc1), (m (d hc1) (d ha0)), (m (m (d hc1) (d ha0)) (d ha1)),
              (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
              (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (d he1), (m (d he1) (d ha1)),
              (p (d he1) 2), (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
              (m (m (d hc1) (d he1)) (d ha1)), (p (d hc1) 2), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
              (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
              (m (p (d hc0) 2) (d he0))]
          · rcases le_total A (1/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (p (d hc1) 2), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (p (d hc1) 3) (d ha1)),
                (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d he0)),
                (p (d hc0) 3)]
            · linarith [(p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 3), (p (d ha0) 4),
                (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (m (p (d he1) 3) (d ha1)),
                (m (d he0) (p (d ha1) 2)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                (m (m (d hc1) (p (d he1) 2)) (d ha1)), (p (d hc1) 2),
                (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (d hc0) (d hc1)) (p (d he1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (m (d hc0) (p (d hc1) 2)) (d he1)), (m (d hc0) (p (d hc1) 3)),
                (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (p (d he0) 2)),
                (m (p (d hc0) 3) (d ha1)), (m (p (d hc0) 3) (d he0)), (p (d hc0) 4)]
      · rcases le_total C (1/4) with hc1 | hc0
        · linarith [(p (d ha0) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
            (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)), (m (d he0) (p (d ha0) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha0) 2)),
            (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha1)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
            (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
            (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)),
            (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
            (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
            (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(d ha0), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha0) 2)),
              (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
              (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
              (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)),
              (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1))]
          · linarith [(d ha0), (p (d ha0) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
              (p (d he1) 3), (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
              (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (d hc1),
              (m (d hc1) (d ha0)), (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
              (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(m (d ha1) (p (d hs) 2)), (p (d ha1) 2), (m (p (d ha1) 2) (p (d hs) 2)),
        (p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4), (d he1),
        (m (d he1) (p (d ha0) 2)), (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (d he1)),
        (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
        (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
        (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
        (m (m (p (d hc1) 2) (d ha1)) (d hs)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
        (m (m (d hc0) (p (d ha0) 2)) (d hs)), (m (m (d hc0) (d he1)) (p (d ha1) 2)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
        (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)), (m (d ha0) (p (d hs) 3)),
              (d he1), (m (d he1) (d ha1)), (p (d he1) 2), (m (m (d he0) (p (d ha0) 2)) (d hs)),
              (m (d he0) (p (d he1) 2)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d he1)),
              (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (p (d hc1) 2), (m (p (d hc1) 3) (d ha1)),
              (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
              (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · linarith [(p (d ha1) 2), (m (p (d he1) 2) (d ha1)), (p (d he1) 3),
              (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
              (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
              (m (p (d hc1) 2) (d he1)), (p (d hc1) 3), (m (p (d hc1) 3) (d ha0)),
              (m (p (d hc1) 3) (d he1)), (m (d hc0) (d ha1)), (m (m (d hc0) (d he0)) (d ha1)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
              (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
              (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
              (m (p (d hc0) 3) (d ha0)), (m (p (d hc0) 3) (d he1))]
        · linarith [(d ha1), (p (d ha1) 2), (m (p (d ha0) 2) (d hs)), (m (d he1) (d ha1)),
            (p (d he1) 2), (m (p (d he1) 2) (p (d ha1) 2)), (m (m (d he0) (d ha0)) (p (d hs) 2)),
            (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (p (d he1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
            (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (p (d hc1) 2) (d ha0)), (d hc0),
            (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)),
            (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
            (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha0)),
            (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (d he1), (m (d he1) (d ha1)),
                  (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d he1) 2)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                  (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                  (m (m (d hc1) (d he0)) (d ha0)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)),
                  (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                  (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
              · rcases le_total E (5/8) with he1 | he0
                · linarith [(p (d ha1) 2), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 2)),
                    (m (p (d ha0) 2) (d hs)), (d he1), (p (d he1) 2),
                    (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                    (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                    (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                    (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (p (d hc1) 2), (m (d hc0) (d ha1)),
                    (m (m (d hc0) (p (d ha1) 2)) (d hs)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                    (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                · rcases le_total A (5/8) with ha1 | ha0
                  · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 3)),
                      (m (p (d ha0) 2) (d hs)), (d he1), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                      (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                      (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (p (d hc1) 2),
                      (m (d hc0) (d ha1)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · linarith [(p (d ha1) 2), (m (d ha0) (p (d hs) 3)),
                      (m (p (d ha0) 2) (p (d hs) 2)), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d he1) 2)),
                      (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (p (d ha1) 3)),
                      (m (m (d hc1) (d ha0)) (d hs)), (m (m (d hc1) (p (d ha0) 2)) (d hs)),
                      (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)), (m (p (d hc1) 2) (d hs)),
                      (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (p (d ha0) 2)), (p (d hc1) 3),
                      (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (p (d ha1) 2)) (d hs)),
                      (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d hc1) 3)),
                      (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha1)) (d hs)),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (p (d hc0) 3),
                      (m (p (d hc0) 3) (d ha0)), (p (d hc0) 4)]
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(d ha0), (m (d ha0) (d hs)), (p (d ha0) 2), (m (p (d ha0) 2) (d hs)),
                  (d he1), (p (d he1) 2), (m (p (d he1) 2) (p (d ha1) 2)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1),
                  (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                  (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (m (m (d hc1) (d he0)) (d ha0)),
                  (m (m (d hc1) (d he0)) (d he1)), (m (p (d hc1) 2) (d ha1)),
                  (m (p (d hc1) 2) (d he0)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
              · rcases le_total E (5/8) with he1 | he0
                · linarith [(p (d ha1) 2), (m (d ha0) (d hs)), (p (d ha0) 2),
                    (m (p (d ha0) 2) (d hs)), (d he1), (p (d he1) 2), (m (m (d he0) (d ha0)) (d
                      hs)),
                    (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                    (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                    (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                    (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (p (d hc1) 2),
                    (m (m (d hc0) (p (d ha0) 2)) (d hs)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                    (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                · rcases le_total A (7/8) with ha1 | ha0
                  · rcases le_total C (11/16) with hc1 | hc0
                    · linarith [(d ha0), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 3)), (p (d ha0)
                          2),
                        (m (p (d ha0) 2) (d hs)), (d he1), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                        (m (p (d he1) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                        (d hc1), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d
                          he1)),
                        (p (d hc1) 2), (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0)
                          2)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                        (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                    · linarith [(p (d ha1) 3), (m (d ha0) (d hs)), (p (d ha0) 2),
                        (m (p (d ha0) 2) (d hs)), (p (d ha0) 3), (d he1), (p (d he1) 2),
                        (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
                        (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                        (m (d hc1) (d ha0)), (m (m (d hc1) (d ha0)) (d hs)),
                        (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                        (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
                        (p (d hc1) 2), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                        (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                        (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                  · linarith [(d ha0), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 3)), (p (d ha0) 2),
                      (m (p (d ha0) 2) (d hs)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                      (m (p (d he1) 2) (p (d ha1) 2)), (m (m (d he0) (d he1)) (d hs)),
                      (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                      (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he1)) (d ha1)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                      (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d he1) 2)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                      (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · rcases le_total C (5/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · rcases le_total A (5/8) with ha1 | ha0
                  · linarith [(p (d ha1) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (p (d he1)
                        3),
                      (m (d he0) (p (d ha1) 2)), (m (p (d he0) 2) (d ha1)),
                      (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                      (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                      (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                      (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                      (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                      (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                      (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha0) 2)),
                      (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                      (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                      (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha1)),
                      (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d he0))]
                · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he0),
                    (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)), (p (d he0) 2),
                    (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                    (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                    (p (d hc1) 2), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                    (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                    (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)),
                    (p (d hc0) 3)]
              · rcases le_total E (7/8) with he1 | he0
                · rcases le_total A (5/8) with ha1 | ha0
                  · linarith [(d ha1), (p (d ha1) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                      (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                      (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                      (m (d hc1) (p (d ha1) 2)), (p (d hc1) 2), (m (p (d hc1) 2) (d he1)),
                      (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (p (d hc1) 3) (d ha1)),
                      (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                      (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · rcases le_total C (11/16) with hc1 | hc0
                    · linarith [(p (d ha1) 3), (p (d ha1) 4), (p (d ha0) 3),
                        (m (p (d ha0) 3) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
                        (m (p (d he1) 3) (d ha1)), (p (d he1) 4), (m (d he0) (p (d ha0) 2)),
                        (p (d he0) 2), (m (p (d he0) 2) (d ha0)), (p (d he0) 3),
                        (m (p (d he0) 3) (d ha1)), (m (p (d he0) 3) (d he1)),
                        (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d he1) 2)),
                        (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                        (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he1)),
                        (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (p (d hc1) 3) (d ha1)),
                        (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (p (d hc0) 2) (d ha1)),
                        (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)),
                        (p (d ha0) 4), (m (p (d he1) 2) (d ha1)), (p (d he1) 4),
                        (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                        (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                        (m (p (d he0) 3) (d he1)), (m (d hc1) (p (d ha0) 2)),
                        (m (d hc1) (p (d he1) 2)), (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)),
                        (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                        (m (m (d hc0) (d he0)) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                        (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                        (m (m (p (d hc0) 2) (d he1)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                        (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
                    (d he0), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)), (p (d he0) 2),
                    (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                    (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (m (p (d hc1) 2) (d ha0)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                    (m (d hc0) (p (d ha1) 2)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                    (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                    (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                    (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(d ha0), (p (d ha0) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                  (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                  (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
                  (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                  (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha1)),
                  (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                  (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d
                    ha0)),
                  (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · rcases le_total E (7/8) with he1 | he0
                · rcases le_total A (7/8) with ha1 | ha0
                  · rcases le_total C (11/16) with hc1 | hc0
                    · linarith [(d ha0), (p (d ha0) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                        (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                        (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                        (d hc1), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d
                          he1)),
                        (p (d hc1) 2), (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0)
                          2)),
                        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                        (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                    · linarith [(p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3),
                        (m (p (d ha0) 3) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
                        (m (p (d he1) 3) (d ha1)), (m (d he0) (p (d ha0) 2)), (p (d he0) 2),
                        (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                        (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d he1) 2)),
                        (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                        (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he1)),
                        (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (p (d hc1) 3) (d ha1)),
                        (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (p (d hc0) 2) (d ha1)),
                        (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                  · linarith [(d ha0), (p (d ha0) 2), (m (p (d he1) 2) (d ha1)),
                      (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                      (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
                      (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                      (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (d hc0) (d he0)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                      (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he0),
                    (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)), (p (d he0) 2),
                    (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                    (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                    (p (d hc1) 2), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d he0)),
                    (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                    (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (d hs)), (m (p (d ha0) 2) (d hs)),
                (d he1), (p (d he1) 2), (m (m (d he0) (d ha0)) (p (d hs) 2)),
                (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (d hc0),
                (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)),
                (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha0)),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · linarith [(d hs), (p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 3)),
                (p (d ha0) 2), (p (d ha0) 3), (d he1), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                (m (m (p (d he0) 2) (d he1)) (d ha0)), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (d hc0) (d ha1)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 3)), (m (p (d ha0) 2) (d hs)),
                (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (m (d he0) (p (d ha1) 2)) (d hs)),
                (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (m (d hc1) (d ha0)) (d hs)), (m (d hc1) (p (d ha0) 2)), (d hc0),
                (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)),
                (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha0)),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(p (d ha1) 2), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 3)),
                      (p (d ha0) 2), (p (d he1) 2), (m (d he0) (p (d ha1) 2)), (p (d he0) 2),
                      (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                      (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 3) (d ha1)), (m (d hc0) (d ha1)),
                      (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                      (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · linarith [(d hs), (p (d ha1) 2), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 3)),
                      (p (d ha0) 2), (p (d he1) 3), (m (d he0) (p (d ha1) 2)), (p (d he0) 2),
                      (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                      (m (p (d hc1) 2) (d ha0)), (p (d hc1) 3), (m (p (d hc1) 3) (d ha1)),
                      (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3)]
                · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he0),
                    (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)), (p (d he0) 2),
                    (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)),
                    (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (d he0)),
                    (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                    (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                    (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
              · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 3)), (m (p (d ha0) 2) (d
                    hs)),
                  (m (m (d he1) (d ha1)) (p (d hs) 2)), (m (p (d he1) 2) (d ha1)), (d he0),
                  (m (m (d he0) (p (d ha1) 2)) (d hs)), (m (m (d he0) (d he1)) (d hs)),
                  (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)),
                  (m (m (d hc1) (d ha0)) (d hs)), (m (d hc1) (p (d ha0) 2)), (d hc0),
                  (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)), (m (d hc0) (d he0)),
                  (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                  (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 2 at λ = 0, on the side C ≤ E (22 boxes). -/
private theorem r2_lo_right (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : C ≤ E) :
    row2 1 C E A + psiDot (0) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
  simp only [row2, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)),
        (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
        (m (p (d he0) 2) (p (d ha0) 2)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)), (d hc0),
        (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d ha0) 3)),
        (m (d hc0) (d he1)), (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
        (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
        (m (p (d hc0) 2) (p (d ha1) 2))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
              (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (p (d he0) 2) (p (d ha0) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (d hc1),
              (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
              (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
              (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d he1) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
          · rcases le_total A (1/4) with ha1 | ha0
            · rcases le_total C (1/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                    (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha0) 2)),
                    (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                    (d hc1), (m (m (d hc1) (d he1)) (d ha1)), (p (d hc1) 2),
                    (m (p (d hc1) 2) (d ha1)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                    (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                    (m (p (d hc0) 2) (d he0))]
                · rcases le_total A (1/8) with ha1 | ha0
                  · linarith [(p (d ha1) 3), (p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3),
                      (m (p (d ha0) 3) (d ha1)), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
                      (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
                      (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he1)) (d ha1)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (p (d hc1) 3),
                      (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                      (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                      (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
                  · linarith [(d ha0), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha0) 2)),
                      (m (d he0) (p (d he1) 2)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                      (m (m (d hc1) (d ha0)) (d ha1)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he1)) (d ha1)), (m (p (d hc1) 2) (d ha1)),
                      (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                      (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d he1) 2)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                      (p (d hc0) 3)]
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                    (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha0) 2)),
                    (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                    (m (d hc1) (d ha0)), (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha1)),
                    (p (d hc1) 2), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                    (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                    (m (p (d hc0) 2) (d he0))]
                · rcases le_total A (1/8) with ha1 | ha0
                  · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha0) 2)),
                      (m (d he0) (p (d he1) 2)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he1)) (d ha1)), (m (m (p (d hc1) 2) (d he1)) (d ha1)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                      (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                      (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
                  · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                      (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
                      (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                      (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                      (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)), (m (d he0) (d ha0)),
                (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)),
                (m (m (d hc1) (d ha0)) (d ha1)), (m (d hc1) (d he1)),
                (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                (m (p (d hc1) 2) (d ha1)), (m (m (p (d hc1) 2) (d he1)) (d ha1)),
                (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (d hc0) (d hc1)) (d he1)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 3)]
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
              (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (p (d he0) 2) (p (d ha0) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
              (m (d hc1) (d ha0)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
              (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
              (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
              (m (p (d hc0) 2) (d he0))]
          · rcases le_total A (1/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (p (d he1) 2),
                (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)),
                (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (p (d he0) 4),
                (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he1)), (m (p (d hc1) 3) (d ha0)),
                (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (m (p (d hc0) 2) (d he1)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (3/8) with hc1 | hc0
              · linarith [(p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
                  (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
                  (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)),
                  (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (d hc1) (d ha0)), (m (d hc1) (d
                    he1)),
                  (m (m (d hc1) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                  (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 3)),
                  (m (d hc0) (p (d he1) 3)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                  (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                  (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (p (d he1) 2),
                  (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
                  (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)), (p (d he0) 3),
                  (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (d hc1) (p (d ha0) 2)),
                  (m (d hc1) (d he1)), (p (d hc1) 2), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                  (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                  (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                  (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (p (d hc0) 3)]
      · linarith [(d ha0), (p (d ha0) 2), (d he1), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
          (m (p (d he1) 2) (p (d ha1) 2)), (m (d he0) (p (d ha0) 2)),
          (m (m (d he0) (d he1)) (d ha0)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
          (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
          (m (p (d hc1) 2) (d ha1)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d he1) 2)),
          (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
          (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
          (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
          (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 2), (m (p (d ha1) 2) (p (d hs) 2)), (p (d ha1) 3), (m (d ha0) (d hs)),
        (m (p (d ha0) 2) (d hs)), (p (d ha0) 3), (d he1), (m (m (d he0) (p (d ha0) 2)) (d hs)),
        (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
        (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (p (d ha0) 2)),
        (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
        (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
        (m (m (d hc0) (p (d ha0) 2)) (d hs)), (m (m (m (d hc0) (d he1)) (d ha0)) (d hs)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
        (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 2)),
              (m (d ha0) (p (d hs) 3)), (d he1), (m (d he1) (d ha1)),
              (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (p (d he1) 2)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
              (m (d hc1) (d he1)), (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
              (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
              (m (p (d hc0) 3) (d ha0))]
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
              (m (d he0) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)), (m (d he0) (p (d he1) 3)),
              (m (p (d he0) 2) (d ha1)), (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3),
              (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (d hc1) (p (d ha0) 3)),
              (m (d hc1) (p (d he1) 2)), (m (p (d hc1) 2) (d he1)), (m (d hc0) (d ha1)),
              (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d ha0)) (p (d ha1) 2)),
              (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
              (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
              (m (m (p (d hc0) 2) (d he0)) (d ha0)), (m (p (d hc0) 3) (d ha0))]
        · linarith [(d ha1), (p (d ha1) 2), (m (p (d ha0) 2) (d hs)), (m (d he1) (d ha1)),
            (p (d he1) 2), (m (p (d he1) 2) (p (d ha1) 2)), (m (m (d he0) (d ha0)) (p (d hs) 2)),
            (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (p (d he1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
            (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)),
            (m (p (d hc1) 2) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
            (m (m (d hc0) (p (d ha1) 2)) (d hs)), (m (m (d hc0) (d ha0)) (d ha1)),
            (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
            (p (d hc0) 2), (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 2)), (p (d ha0) 2),
              (p (d ha0) 3), (d he1), (m (m (d he0) (p (d ha0) 2)) (d hs)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
              (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
              (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
              (p (d hc1) 2), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
              (m (m (d hc0) (p (d ha1) 2)) (d hs)), (m (d hc0) (p (d he1) 2)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (p (d hc0) 2), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 4), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)), (p (d he1) 2),
                (m (p (d he1) 2) (d ha1)), (m (p (d he1) 3) (d ha1)), (m (d he0) (p (d he1) 3)),
                (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (p (d he0) 4), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                (m (m (d hc1) (d he0)) (p (d ha0) 2)), (m (p (d hc1) 2) (d ha0)),
                (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                (m (m (p (d hc1) 2) (d he0)) (d he1)), (m (p (d hc1) 3) (d ha1)),
                (m (p (d hc1) 3) (d he0)), (m (m (d hc0) (d he0)) (p (d ha1) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                (m (p (d hc0) 2) (p (d ha1) 2)), (m (p (d hc0) 2) (d he0)),
                (m (m (p (d hc0) 2) (d he0)) (d ha1)), (m (p (d hc0) 2) (p (d he0) 2)),
                (p (d hc0) 3), (m (p (d hc0) 3) (d he0))]
            · linarith [(d ha0), (p (d ha0) 2), (d he1), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (d ha0)),
                (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (d hc1),
                (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · linarith [(p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (m (p (d ha0) 2) (d hs)),
            (p (d ha0) 4), (m (d he1) (p (d ha1) 3)), (m (m (d he1) (d ha0)) (d hs)),
            (m (d he1) (p (d ha0) 3)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
            (m (p (d he1) 2) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
            (m (m (p (d he0) 2) (d ha1)) (d hs)), (m (p (d he0) 3) (d ha1)),
            (m (d hc1) (p (d ha0) 2)), (m (d hc0) (p (d hs) 2)), (m (d hc0) (d ha1)),
            (m (m (d hc0) (d ha1)) (p (d hs) 2)), (m (d hc0) (p (d ha1) 2)),
            (m (m (d hc0) (d he0)) (d ha1)), (m (m (m (d hc0) (d he0)) (d ha1)) (d hs)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
            (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 3 at λ = 0, on the side C ≤ E (15 boxes). -/
private theorem r3_lo_right (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : C ≤ E) :
    row3 1 (0) E A + psiDot (0) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
  simp only [row3, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (m (p (d he1) 2) (p (d ha0) 2)),
        (d he0), (m (d he0) (d ha1)), (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
        (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)), (d hc0),
        (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d ha0) 3)),
        (m (d hc0) (d he1)), (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
        (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(p (d ha1) 3), (p (d ha0) 3), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
          (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 2) (p (d ha0) 2)),
          (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he0)) (p (d he1) 2)), (p (d hc1) 2),
          (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
          (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d he1)),
          (m (p (d hc1) 3) (d ha1)), (m (p (d hc1) 3) (d he0)), (m (d hc0) (p (d ha1) 2)),
          (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
          (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (p (d ha1) 2)),
          (m (m (p (d hc0) 2) (d he0)) (d ha1)), (m (p (d hc0) 2) (p (d he0) 2)),
          (m (p (d hc0) 3) (d ha1)), (m (p (d hc0) 3) (d he0))]
      · linarith [(d ha0), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)), (m (p (d he1) 2) (d ha1)),
          (m (p (d he1) 2) (p (d ha1) 2)), (m (d he0) (p (d ha0) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1),
          (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
          (m (m (d hc1) (d he0)) (d he1)), (m (p (d hc1) 2) (d ha1)), (m (d hc0) (p (d ha0) 2)),
          (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
          (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
          (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
          (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 2), (m (p (d ha1) 2) (p (d hs) 2)), (p (d ha1) 3), (m (d ha0) (d hs)),
        (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4), (d he1), (m (d he1) (p (d ha0) 2)),
        (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (d he1)),
        (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
        (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
        (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
        (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
        (m (m (d hc0) (p (d ha0) 2)) (d hs)), (m (m (d hc0) (d he1)) (p (d ha1) 2)),
        (m (m (m (d hc0) (d he1)) (d ha0)) (d hs)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(p (d ha1) 2), (m (d ha0) (p (d hs) 3)), (m (p (d ha0) 2) (d hs)), (p (d he1) 2),
          (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)),
          (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (m (d hc1) (d ha0)) (d hs)),
          (m (d hc1) (d he1)), (m (m (d hc1) (d he0)) (p (d he1) 2)), (m (p (d hc1) 2) (d he1)),
          (m (m (p (d hc1) 2) (d he1)) (d ha1)), (p (d hc1) 3), (m (d hc0) (d ha1)),
          (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
          (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (p (d he0) 3)),
          (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
          (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 2)),
              (m (p (d ha0) 2) (d hs)), (p (d ha0) 3), (d he1), (m (p (d he1) 2) (p (d ha1) 2)),
              (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
              (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)),
              (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
              (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
              (m (m (d hc0) (p (d ha1) 2)) (d hs)), (m (d hc0) (p (d he1) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                (m (d he0) (p (d ha1) 2)), (m (p (d he0) 2) (d ha1)),
                (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
            · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (p (d he1) 2),
                (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha1) 2)),
                (m (m (d he0) (d he1)) (d ha0)), (m (p (d he0) 2) (d ha1)),
                (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he0)) (d he1)),
                (p (d hc1) 2), (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 3)),
              (m (p (d ha0) 2) (d hs)), (p (d ha0) 3), (d he1), (m (d he1) (p (d hs) 2)),
              (m (m (d he1) (d ha1)) (p (d hs) 2)), (m (d he1) (d ha0)), (p (d he1) 2),
              (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (p (d he0) 2) (p (d ha1) 2)),
              (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha1) 3)), (m (d hc1) (p (d ha0) 2)),
              (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)),
              (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (d hc0) (d ha1)),
              (m (m (d hc0) (p (d ha0) 2)) (d hs)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
              (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
              (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 3)), (m (p (d ha0) 2) (d hs)),
                (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (m (d he0) (p (d ha1) 2)) (d hs)),
                (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (m (d hc1) (d ha0)) (d hs)), (m (d hc1) (p (d ha0) 2)), (m (p (d hc1) 2) (d
                  ha0)),
                (d hc0), (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)),
                (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (p (d ha1) 3) (d hs)),
                    (m (p (d ha0) 3) (d hs)), (m (d he1) (p (d ha1) 2)),
                    (m (m (d he1) (d ha0)) (d hs)), (p (d he1) 2), (m (p (d he1) 2) (p (d ha1) 2)),
                    (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 3)),
                    (m (m (d hc1) (d he1)) (d ha0)), (m (m (d hc1) (p (d he1) 2)) (d ha1)),
                    (m (m (m (d hc1) (d he0)) (d he1)) (d ha0)), (m (p (d hc1) 2) (d ha0)),
                    (m (p (d hc1) 2) (p (d ha0) 2)), (m (m (p (d hc1) 2) (d he1)) (d ha1)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (p (d hc1) 3), (m (p (d hc1) 3) (d ha1)),
                    (m (p (d hc1) 3) (d he0)), (m (d hc0) (p (d ha1) 2)),
                    (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (d hc0) (p (d hc1) 3)), (m (p (d hc0) 2) (d ha1)),
                    (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (m (p (d hc0) 2) (d he0)) (d ha1)),
                    (m (p (d hc0) 3) (d he0)), (p (d hc0) 4)]
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(d ha1), (p (d ha1) 2), (p (d he1) 2), (m (d he0) (d ha1)),
                      (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                      (m (p (d he0) 2) (p (d ha1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                      (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                      (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                      (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · rcases le_total C (13/16) with hc1 | hc0
                    · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (d he1) (d ha0)), (p (d he1) 2),
                        (m (d he0) (p (d ha1) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                        (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)),
                        (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                        (p (d hc1) 2), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                        (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d
                          ha1)),
                        (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                    · linarith [(p (d ha1) 2), (m (p (d he1) 2) (p (d ha0) 2)),
                        (m (p (d he1) 3) (d ha0)), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
                        (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                        (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he1)) (d ha0)),
                        (m (d hc1) (p (d he1) 2)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                        (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he1)),
                        (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d ha1)),
                        (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                        (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                        (m (p (d hc0) 3) (d ha0))]
              · linarith [(d hs), (d ha1), (p (d ha1) 2), (m (d ha0) (d hs)),
                  (m (d ha0) (p (d hs) 3)), (m (p (d ha0) 2) (d hs)), (p (d he1) 2),
                  (m (m (d he0) (p (d ha1) 2)) (d hs)), (m (m (d he0) (d he1)) (d hs)),
                  (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)),
                  (m (m (d hc1) (d ha0)) (d hs)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                  (m (d hc0) (d ha1)), (m (m (d hc0) (p (d ha1) 2)) (d hs)),
                  (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                  (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]

/-- **Areas shrink at weak forces.** At the app's constants, for every force from 0 to λc/10
and every point of the cube, each row of the second compound with face weights (1, 2, 3/2) plus
this file's Dulac rate is at most −1/1000, on both sides of the kink E = C. -/
theorem area_shrinks (lam C E A : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ Shrink.lamc / 10)
    (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1) (ha0 : 0 ≤ A) (ha1 : A ≤ 1) :
    (E ≤ C → row1 lam C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row2 0 C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row3 0 lam E A + psiDot lam C E A ≤ -1 / 1000) ∧
    (C ≤ E → row1 lam C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row2 1 C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row3 1 lam E A + psiDot lam C E A ≤ -1 / 1000) := by
  have hLH : (0 : ℝ) < Shrink.lamc / 10 := by unfold Shrink.lamc; norm_num
  refine ⟨fun hs => ⟨?_, ?_, ?_⟩, fun hs => ⟨?_, ?_, ?_⟩⟩
  · have key : (Shrink.lamc / 10 - 0) * (row1 lam C E A + psiDot lam C E A + 1 / 1000)
        = (Shrink.lamc / 10 - lam) * (row1 0 C E A + psiDot 0 C E A + 1 / 1000)
          + (lam - 0) * (row1 (Shrink.lamc / 10) C E A + psiDot (Shrink.lamc / 10) C E A + 1 /
                1000) := by
      simp only [row1, psiDot, exoE]
      ring
    have h := Shrink.between (row1 lam C E A + psiDot lam C E A) (row1 0 C E A + psiDot 0 C E A)
      (row1 (Shrink.lamc / 10) C E A + psiDot (Shrink.lamc / 10) C E A) lam 0 (Shrink.lamc / 10) (1
            / 1000) hLH hl0 hl1 key
      (by linarith [r1_lo_left C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [r1_hi_left C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith
  · have key : (Shrink.lamc / 10 - 0) * (row2 0 C E A + psiDot lam C E A + 1 / 1000)
        = (Shrink.lamc / 10 - lam) * (row2 0 C E A + psiDot 0 C E A + 1 / 1000)
          + (lam - 0) * (row2 0 C E A + psiDot (Shrink.lamc / 10) C E A + 1 / 1000) := by
      simp only [row2, psiDot, exoE]
      ring
    have h := Shrink.between (row2 0 C E A + psiDot lam C E A) (row2 0 C E A + psiDot 0 C E A)
      (row2 0 C E A + psiDot (Shrink.lamc / 10) C E A) lam 0 (Shrink.lamc / 10) (1 / 1000) hLH hl0
            hl1 key
      (by linarith [r2_lo_left C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [r2_hi_left C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith
  · have key : (Shrink.lamc / 10 - 0) * (row3 0 lam E A + psiDot lam C E A + 1 / 1000)
        = (Shrink.lamc / 10 - lam) * (row3 0 0 E A + psiDot 0 C E A + 1 / 1000)
          + (lam - 0) * (row3 0 (Shrink.lamc / 10) E A + psiDot (Shrink.lamc / 10) C E A + 1 /
                1000) := by
      simp only [row3, psiDot, exoE]
      ring
    have h := Shrink.between (row3 0 lam E A + psiDot lam C E A) (row3 0 0 E A + psiDot 0 C E A)
      (row3 0 (Shrink.lamc / 10) E A + psiDot (Shrink.lamc / 10) C E A) lam 0 (Shrink.lamc / 10) (1
            / 1000) hLH hl0 hl1 key
      (by linarith [r3_lo_left C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [r3_hi_left C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith
  · have key : (Shrink.lamc / 10 - 0) * (row1 lam C E A + psiDot lam C E A + 1 / 1000)
        = (Shrink.lamc / 10 - lam) * (row1 0 C E A + psiDot 0 C E A + 1 / 1000)
          + (lam - 0) * (row1 (Shrink.lamc / 10) C E A + psiDot (Shrink.lamc / 10) C E A + 1 /
                1000) := by
      simp only [row1, psiDot, exoE]
      ring
    have h := Shrink.between (row1 lam C E A + psiDot lam C E A) (row1 0 C E A + psiDot 0 C E A)
      (row1 (Shrink.lamc / 10) C E A + psiDot (Shrink.lamc / 10) C E A) lam 0 (Shrink.lamc / 10) (1
            / 1000) hLH hl0 hl1 key
      (by linarith [r1_lo_right C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [r1_hi_right C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith
  · have key : (Shrink.lamc / 10 - 0) * (row2 1 C E A + psiDot lam C E A + 1 / 1000)
        = (Shrink.lamc / 10 - lam) * (row2 1 C E A + psiDot 0 C E A + 1 / 1000)
          + (lam - 0) * (row2 1 C E A + psiDot (Shrink.lamc / 10) C E A + 1 / 1000) := by
      simp only [row2, psiDot, exoE]
      ring
    have h := Shrink.between (row2 1 C E A + psiDot lam C E A) (row2 1 C E A + psiDot 0 C E A)
      (row2 1 C E A + psiDot (Shrink.lamc / 10) C E A) lam 0 (Shrink.lamc / 10) (1 / 1000) hLH hl0
            hl1 key
      (by linarith [r2_lo_right C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [r2_hi_right C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith
  · have key : (Shrink.lamc / 10 - 0) * (row3 1 lam E A + psiDot lam C E A + 1 / 1000)
        = (Shrink.lamc / 10 - lam) * (row3 1 0 E A + psiDot 0 C E A + 1 / 1000)
          + (lam - 0) * (row3 1 (Shrink.lamc / 10) E A + psiDot (Shrink.lamc / 10) C E A + 1 /
                1000) := by
      simp only [row3, psiDot, exoE]
      ring
    have h := Shrink.between (row3 1 lam E A + psiDot lam C E A) (row3 1 0 E A + psiDot 0 C E A)
      (row3 1 (Shrink.lamc / 10) E A + psiDot (Shrink.lamc / 10) C E A) lam 0 (Shrink.lamc / 10) (1
            / 1000) hLH hl0 hl1 key
      (by linarith [r3_lo_right C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [r3_hi_right C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith

end ShrinkWeak
