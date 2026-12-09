import Return

/-!
# Areas shrink below λc (app constants)

A first step toward ruling out loops below λc. It is not yet the no-loops theorem.

Bendixson's test says a flow in the plane has no loops when it shrinks every small area.
In three dimensions the matching quantity is the *second compound* of the Jacobian: how fast
the flow stretches or shrinks a small parallelogram carried along with it (Muldowney 1990,
Li and Muldowney 1996). If it shrinks every parallelogram along a loop, the loop is
orbitally stable; for a cooperative system like ours (`Return.order_kept`), a stable loop
is impossible. This file proves the first half of that argument as an inequality: at the app's
constants (α 5, β 1, γ 1, δ 7, η 1, so λc = 35/36), for every force from λc/10 to λc, at every
point of the cube, each row of the second compound, weighted (1, 2, 1) and with the Dulac
weight `ψ` added, is at most −1/1000.

`ψ` is a quadratic in C, E and A plus −47/32 log C − 5/4 log E. Along the flow, log C moves at
rate 5A(1 − C) − E and log E at rate −λ + 7(1 − A)(1 − E) (`log_c_rate`, `log_e_rate`), so
`psiDot` is a polynomial. The three rows carry s, the slope of the A equation's kink:
s = 0 where E ≤ C and s = 1 where C ≤ E. On the line E = C both hold.

The proof cuts the cube into boxes and gives a polynomial certificate on each (products of the
box's sides, found by a linear program and checked by `linarith`). Each case is proved at
λ = λc/10 and at λ = λc, and every row is a straight line in λ, so it holds in between
(`between`).

What is not proved here: that this shrinking rules out loops (that step needs the flow's
linearization along a loop, which is not yet in Lean), and anything below λc/10 or at other
constants.
-/

namespace Shrink

open Return

/-- λc at the app's constants: δαγ / (β(α + γ)²) = 35/36. -/
noncomputable def lamc : ℝ := 35 / 36

/-- ∂ψ/∂C without the log term. -/
noncomputable def psiC (C E A : ℝ) : ℝ := -141 / 32 - 829 / 32 * A + 17 / 4 * E + 251 / 8 * C
/-- ∂ψ/∂E without the log term. -/
noncomputable def psiE (C E A : ℝ) : ℝ := -33 / 2 + 79 / 16 * A + 301 / 16 * E + 17 / 4 * C
/-- ∂ψ/∂A. -/
noncomputable def psiA (C E A : ℝ) : ℝ := -255 / 32 + 321 / 16 * A + 79 / 16 * E - 829 / 32 * C

/-- How fast the Dulac weight ψ changes along the flow at the app's constants. -/
noncomputable def psiDot (lam C E A : ℝ) : ℝ :=
  psiC C E A * exoC 5 1 C E A + psiE C E A * exoE 1 7 lam E A + psiA C E A * exoA 1 C E A
    - 47 / 32 * (5 * A * (1 - C) - E) - 5 / 4 * (-lam + 7 * (1 - A) * (1 - E))

/-- First row of the weighted second compound (the C–E face). -/
noncomputable def row1 (lam C E A : ℝ) : ℝ :=
  (5 * A * (1 - 2 * C) - E) + (-lam + 7 * (1 - A) * (1 - 2 * E)) + 2 * (7 * (1 - E) * E)
    + 5 * C * (1 - C)

/-- Second row (the C–A face); s is the slope of the A equation's kink. -/
noncomputable def row2 (s C E A : ℝ) : ℝ := (5 * A * (1 - 2 * C) - E) - 1 + s / 2 + C / 2

/-- Third row (the E–A face). -/
noncomputable def row3 (s lam E A : ℝ) : ℝ := (-lam + 7 * (1 - A) * (1 - 2 * E)) - 1 + s

/-- log C moves at rate 5A(1 − C) − E: the C equation divided by C. -/
theorem log_c_rate (C E A : ℝ) : exoC 5 1 C E A = C * (5 * A * (1 - C) - E) := by
  unfold exoC
  ring

/-- log E moves at rate −λ + 7(1 − A)(1 − E): the E equation divided by E. -/
theorem log_e_rate (lam E A : ℝ) : exoE 1 7 lam E A = E * (-lam + 7 * (1 - A) * (1 - E)) := by
  unfold exoE
  ring

/-- Shorthand for the certificates: a side of a box is at least 0. -/
private theorem d {a b : ℝ} (h : a ≤ b) : 0 ≤ b - a := sub_nonneg.2 h

/-- Shorthand for the certificates: a power of a nonnegative number. -/
private theorem p {a : ℝ} (h : 0 ≤ a) (n : ℕ) : 0 ≤ a ^ n := pow_nonneg h n

/-- Shorthand for the certificates: a product of nonnegative numbers. -/
private theorem m {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb

/-- A quantity that is a straight line in λ and at most −ε at both ends is at most −ε in
between. -/
theorem between (x a b l L H ε : ℝ) (hLH : L < H) (hl0 : L ≤ l) (hl1 : l ≤ H)
    (key : (H - L) * (x + ε) = (H - l) * (a + ε) + (l - L) * (b + ε))
    (ha : a ≤ -ε) (hb : b ≤ -ε) : x ≤ -ε := by
  have h1 : (H - l) * (a + ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h2 : (l - L) * (b + ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h3 : (H - L) * (x + ε) ≤ 0 := by linarith
  by_contra h
  have : 0 < (H - L) * (x + ε) := mul_pos (by linarith) (by linarith)
  linarith

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 1 at λ = lamc, on the side E ≤ C (27 boxes). -/
private theorem r1_hi_left (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : E ≤ C) :
    row1 (lamc) C E A + psiDot (lamc) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = 0 := max_eq_right (by linarith)
  simp only [row1, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (d hs)), (m (d he0) (d hs)),
          (m (d he0) (d ha1)), (m (m (d he0) (d ha1)) (d hs)), (m (d he0) (p (d ha1) 2)),
          (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)),
          (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
          (m (p (d hc1) 2) (d he0)), (m (p (d hc1) 3) (d ha1)), (d hc0), (m (d hc0) (p (d ha1) 2)),
          (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (1/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d ha1) 3)),
                (p (d ha0) 3), (p (d ha0) 4), (m (m (d he1) (d ha0)) (d hs)), (d he0),
                (m (d he0) (p (d ha1) 2)), (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)),
                (m (m (p (d hc1) 2) (d ha0)) (d hs)), (m (p (d hc1) 2) (d he0)), (d hc0),
                (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
                (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
            · linarith [(d hs), (d ha0), (m (d ha0) (d hs)), (p (d ha0) 2),
                (m (m (d he1) (d ha0)) (d hs)), (m (d he0) (p (d ha0) 2)),
                (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (d hc1) (d ha0)) (d hs)),
                (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (m (p (d hc1) 2) (d ha0)) (d hs)),
                (d hc0), (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
                (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
          · linarith [(d hs), (p (d ha1) 2), (p (d ha0) 2), (m (d he1) (d hs)), (m (d he1) (d ha1)),
              (m (m (d he1) (d ha0)) (d hs)), (m (d he0) (d ha0)), (m (d he0) (p (d ha0) 2)),
              (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (m (d hc1) (d ha0)) (d hs)), (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)),
              (m (m (p (d hc1) 2) (d ha0)) (d hs)), (d hc0), (m (d hc0) (d ha0)),
              (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
              (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
              (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
        · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he1),
            (m (m (d he1) (d ha0)) (d hs)), (p (d he1) 2), (m (m (p (d he1) 2) (d ha0)) (d ha1)),
            (m (p (d he1) 3) (d ha0)), (m (m (d he0) (d ha1)) (d hs)), (m (d he0) (p (d ha0) 2)),
            (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (d hc1),
            (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
            (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
            (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d hc1)) (d ha0)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
            (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d hs), (d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)), (m (d he1) (d ha1)),
          (m (m (d he1) (d ha0)) (d hs)), (p (d he1) 2), (m (m (d he0) (d ha1)) (d hs)),
          (m (m (d he0) (d ha0)) (p (d hs) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
          (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
          (m (p (d hc1) 2) (d he0)), (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d ha1) 2)),
          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
          (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
      · linarith [(m (d ha1) (d hs)), (p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d hs) 2)),
          (m (m (d ha0) (d ha1)) (p (d hs) 2)), (p (d ha0) 2), (p (d ha0) 3), (m (d he1) (d hs)),
          (m (d he1) (p (d ha1) 2)), (m (m (p (d he1) 2) (d ha0)) (d hs)),
          (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (p (d he0) 3),
          (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
          (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (m (p (d hc1) 2) (d ha0)) (d hs)),
          (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d ha0) 2)),
          (m (m (d hc0) (d he1)) (p (d ha0) 2)), (m (d hc0) (p (d he0) 2)),
          (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
          (m (m (d hc0) (d hc1)) (d he1)), (m (d hc0) (p (d hc1) 2)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d he0))]
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
          (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (d he1)),
          (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
          (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (p (d he0) 2)),
          (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (p (d hc0) 2),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (m (p (d hc0) 2) (d he0)) (d ha0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (1/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (d he1), (m (d he1) (d ha0)),
              (m (p (d he1) 2) (d ha0)), (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (d ha1)),
              (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
              (m (m (d hc1) (d he1)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
              (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (p (d hc1) 2),
              (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
              (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2), (m (p (d he1) 2) (d
                  ha0)),
                (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d ha1) 2)),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
                (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (p (d hc1) 2) (d ha0)),
                (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
            · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (p (d he1) 2),
                (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d ha0) 2)),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (d ha0)), (p (d he0) 3),
                (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
                (m (m (d hc1) (p (d he0) 2)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1))]
        · rcases le_total E (1/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (p (d he1) 3) (d ha0)),
                (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)), (m (d he0) (d he1)),
                (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                (m (d he0) (p (d he1) 2)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                (m (m (d hc1) (p (d he1) 2)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
                (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d ha0)),
                (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he1),
                  (m (d he1) (d ha0)), (p (d he1) 2), (m (p (d he1) 2) (d ha0)),
                  (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d ha1) 2)),
                  (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                  (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                  (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2), (m (d hc0) (d ha1)),
                  (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                  (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d
                    ha0)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3)]
              · linarith [(d ha1), (p (d ha1) 2), (d he1), (p (d he1) 2), (m (p (d he1) 2) (d ha0)),
                  (m (p (d he1) 3) (d ha0)), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
                  (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                  (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
                  (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2), (m (d hc0) (d ha1)),
                  (m (m (d hc0) (d ha0)) (d ha1)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                  (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
                (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d ha1) 2)),
                (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                (m (d he0) (p (d he1) 2)), (p (d he0) 3), (m (d hc1) (p (d ha0) 2)),
                (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                (d hc0), (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                (p (d hc0) 2), (m (p (d hc0) 2) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · rcases le_total E (3/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
                    (m (d he1) (d ha1)), (m (m (d he1) (d ha0)) (d ha1)), (p (d he1) 2),
                    (m (p (d he1) 2) (d ha0)), (m (d he0) (p (d ha1) 3)), (m (d he0) (p (d ha0) 3)),
                    (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                    (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he0)) (d he1)),
                    (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (p (d hc1) 2),
                    (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he0)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                    (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                    (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (p (d hc0) 3)]
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                      (p (d he1) 3), (m (d he0) (p (d ha0) 2)), (m (p (d he0) 2) (d ha0)),
                      (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                      (p (d hc1) 2), (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (d hc0) (d ha1)),
                      (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                      (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                      (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · linarith [(m (d he1) (p (d ha1) 2)), (p (d he1) 3), (m (d he0) (p (d ha0) 2)),
                      (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                      (m (p (d he0) 2) (d ha0)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                      (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d he1) 2)),
                      (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                      (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he1)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                      (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                      (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
              · linarith [(p (d ha1) 2), (m (d he1) (d ha1)), (m (p (d he1) 2) (d ha1)),
                  (m (m (p (d he1) 2) (d ha0)) (d ha1)), (m (p (d he1) 3) (d ha0)), (p (d he1) 4),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha0)),
                  (m (p (d he0) 3) (d he1)), (m (p (d hc1) 2) (p (d he1) 2)), (p (d hc1) 3),
                  (m (p (d hc1) 3) (d he1)), (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d ha1)),
                  (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                  (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (m (m (p (d hc0) 2) (d he0)) (d ha0)), (m (m (p (d hc0) 2) (d he0)) (d he1)),
                  (p (d hc0) 3), (m (p (d hc0) 3) (d ha0)), (m (p (d hc0) 3) (d he1))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (m (d ha1) (d hs)), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)),
          (p (d he1) 2), (m (p (d he1) 3) (d ha0)), (p (d he0) 2),
          (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
          (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (d hc0), (m (d hc0) (d ha1)),
          (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
                (m (p (d ha1) 2) (d hs)), (p (d ha1) 3), (m (m (d ha0) (d ha1)) (p (d hs) 2)),
                (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4), (p (d he1) 3), (m (p (d he1) 3) (d ha0)),
                (m (m (d he0) (d ha1)) (d hs)), (p (d he0) 2), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d he1) 2)),
                (m (m (d hc1) (d he0)) (p (d ha0) 2)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (d hc0) (p (d hc1) 3)),
                (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (p (d hc0) 4)]
            · linarith [(m (p (d ha1) 2) (d hs)), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                (p (d he1) 3), (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d ha0) 2)),
                (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (d hc1) (p (d he1) 2)),
                (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d hs)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha1))]
          · linarith [(d hs), (m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
              (p (d ha1) 3), (p (d ha0) 3), (m (d he1) (p (d ha0) 2)), (d he0), (p (d he0) 2),
              (m (p (d he0) 2) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
              (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
              (p (d hc1) 2), (m (d hc0) (d ha1)), (m (d hc0) (d he0)),
              (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
              (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 2),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (p (d ha0) 2)), (m (p (d hc1) 2) (d ha0)),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (d he0), (m (d he0) (d ha0)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 2),
                  (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)),
                  (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                  (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                  (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                  (m (p (d hc0) 3) (d ha0))]
              · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)),
                  (d he0), (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                  (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)),
                  (m (d hc1) (p (d ha0) 2)), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0),
                  (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                  (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                  (m (p (d hc0) 3) (d ha0))]
          · linarith [(d ha1), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2), (m (d he1) (p (d ha1) 2)),
              (m (d he1) (p (d ha0) 2)), (d he0), (m (m (d he0) (d he1)) (p (d ha0) 2)),
              (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)),
              (m (d hc1) (p (d ha0) 2)), (d hc0), (m (d hc0) (d ha1)), (m (d hc0) (d he0)),
              (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
              (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 2 at λ = lamc, on the side E ≤ C (7 boxes). -/
private theorem r2_hi_left (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : E ≤ C) :
    row2 0 C E A + psiDot (lamc) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = 0 := max_eq_right (by linarith)
  simp only [row2, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · linarith [(d hs), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
      (m (d he1) (p (d ha1) 2)), (m (m (p (d he1) 2) (d ha0)) (d hs)),
      (m (m (d he0) (d ha1)) (d hs)), (m (m (d he0) (p (d ha1) 2)) (d hs)),
      (m (d he0) (p (d ha1) 3)), (m (d he0) (p (d ha0) 3)),
      (m (m (m (d he0) (d he1)) (d ha1)) (d hs)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
      (m (m (d he0) (p (d he1) 2)) (d hs)), (m (p (d he0) 3) (d ha1)), (p (d he0) 4),
      (m (m (d hc1) (d ha0)) (p (d ha1) 2)), (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)),
      (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (m (m (d hc1) (d he0)) (p (d ha0) 2)),
      (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (p (d he1) 2)),
      (m (p (d hc1) 2) (d ha1)), (m (m (p (d hc1) 2) (d ha0)) (d hs)),
      (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 3)),
      (m (d hc0) (p (d ha0) 3)), (m (d hc0) (p (d he0) 3)),
      (m (m (m (d hc0) (d hc1)) (d ha1)) (d hs)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
      (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
          (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (d he1)),
          (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
          (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (p (d he0) 2)),
          (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
          (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he1),
            (m (d he1) (d ha1)), (m (p (d he1) 2) (d ha0)), (m (d he0) (p (d ha0) 2)),
            (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
            (m (d hc1) (d he1)), (m (m (d hc1) (d he0)) (d he1)),
            (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
            (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
            (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · linarith [(p (d ha1) 2), (m (d he1) (d ha1)), (m (p (d he1) 3) (d ha0)),
            (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (d ha1)),
            (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
            (m (p (d he0) 3) (d ha0)), (m (d hc1) (p (d ha1) 3)), (m (d hc1) (p (d ha0) 2)),
            (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
            (m (m (d hc1) (d he0)) (p (d he1) 2)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
            (m (p (d hc1) 2) (d he1)), (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (d hc0) (d ha1)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (d hc0) (p (d he0) 3)), (m (p (d hc0) 2) (d ha1)),
            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
            (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d hs), (d ha1), (m (d ha1) (d hs)), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)),
          (p (d he1) 2), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
          (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (m (d hc0) (d ha1)),
          (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(m (d ha1) (d hs)), (p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d hs) 2)),
            (p (d ha0) 2), (p (d ha0) 3), (m (m (d he0) (d ha1)) (d hs)), (m (d he0) (d ha0)),
            (p (d he0) 2), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)),
            (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
            (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2), (m (d hc0) (d he0)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · linarith [(m (d ha1) (d hs)), (p (d ha1) 2), (m (p (d ha1) 2) (d hs)), (p (d ha1) 3),
            (p (d ha0) 3), (m (m (d he0) (d ha1)) (d hs)), (m (d he0) (d ha0)),
            (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
            (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)),
            (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2),
            (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
            (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 3 at λ = lamc, on the side E ≤ C (24 boxes). -/
private theorem r3_hi_left (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : E ≤ C) :
    row3 0 (lamc) E A + psiDot (lamc) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = 0 := max_eq_right (by linarith)
  simp only [row3, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · linarith [(d hs), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
      (m (m (p (d he1) 2) (d ha0)) (d hs)), (m (p (d he1) 3) (d ha0)),
      (m (m (d he0) (d ha1)) (d hs)), (m (m (d he0) (p (d ha1) 2)) (d hs)),
      (m (d he0) (p (d ha1) 3)), (m (d he0) (p (d ha0) 3)),
      (m (m (m (d he0) (d he1)) (d ha1)) (d hs)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
      (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)), (m (p (d he0) 3) (d ha1)),
      (p (d he0) 4), (m (m (d hc1) (p (d ha0) 2)) (d ha1)),
      (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (m (m (d hc1) (d he1)) (d ha0)) (d ha1)),
      (m (m (d hc1) (d he0)) (p (d ha0) 2)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
      (m (m (d hc1) (d he0)) (p (d he1) 2)), (m (p (d hc1) 2) (d he0)),
      (m (m (d hc0) (p (d ha1) 2)) (d hs)), (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 3)),
      (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
      (m (m (d hc0) (d hc1)) (p (d he1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
      (m (p (d hc0) 2) (p (d ha1) 2)), (m (p (d hc0) 2) (p (d he0) 2))]
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
          (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (d hc1), (m (d hc1) (d he1)),
          (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
          (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
          (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he1),
            (m (p (d he1) 2) (d ha0)), (m (d he0) (p (d ha1) 2)), (m (d he0) (p (d ha0) 2)),
            (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
            (m (d hc1) (d he1)), (m (m (d hc1) (d he0)) (d he1)),
            (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
            (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
            (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · rcases le_total E (1/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
                (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                (m (d hc1) (d he1)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
                (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (d he0)),
                (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (p (d he1) 2) (d ha0)),
                  (m (p (d he1) 3) (d ha0)), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
                  (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                  (m (d he0) (p (d he1) 2)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                  (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)), (p (d hc1) 2),
                  (m (d hc0) (d ha1)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                  (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                  (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d
                    ha0)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · rcases le_total E (1/8) with he1 | he0
                · linarith [(p (d ha1) 2), (m (d he1) (p (d ha0) 2)), (m (p (d he1) 2) (d ha0)),
                    (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (d ha1)),
                    (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                    (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
                    (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
                    (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he0)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (p (d hc1) 3), (m (p (d hc1) 3) (d ha1)),
                    (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d ha1)),
                    (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d hc1) 3)),
                    (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 3) (d ha0)), (p (d hc0) 4)]
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(d ha1), (p (d ha1) 2), (m (p (d he1) 2) (d ha0)),
                      (m (p (d he1) 3) (d ha0)), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
                      (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                      (m (d he0) (p (d he1) 2)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                      (m (m (d hc1) (d he1)) (d ha0)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                      (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)),
                      (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                      (m (p (d hc0) 3) (d ha0))]
                  · rcases le_total C (15/16) with hc1 | hc0
                    · linarith [(d ha1), (p (d ha1) 2), (d he1), (p (d he1) 2),
                        (m (p (d he1) 2) (d ha0)), (m (p (d he1) 3) (d ha0)), (m (d he0) (d ha1)),
                        (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                        (p (d he0) 3), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                        (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)), (p (d hc1) 2),
                        (m (d hc0) (d ha1)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                        (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                        (m (p (d hc0) 3) (d ha0))]
                    · rcases le_total E (3/16) with he1 | he0
                      · rcases le_total A (15/16) with ha1 | ha0
                        · linarith [(d ha1), (p (d ha1) 2), (p (d he1) 2), (m (p (d he1) 2) (d
                              ha0)),
                            (m (p (d he1) 3) (d ha0)), (m (d he0) (d ha1)),
                            (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                            (p (d he0) 3), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                            (m (m (d hc1) (d he1)) (d ha0)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                            (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)),
                            (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                            (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                            (m (p (d hc0) 3) (d ha0))]
                        · rcases le_total C (31/32) with hc1 | hc0
                          · linarith [(d ha1), (p (d ha1) 2), (d he1), (p (d he1) 2),
                              (m (p (d he1) 2) (d ha0)), (m (p (d he1) 3) (d ha0)),
                              (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
                              (m (m (d he0) (d he1)) (p (d ha1) 2)), (p (d he0) 3),
                              (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                              (m (m (d hc1) (d he1)) (d ha0)), (p (d hc1) 2),
                              (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)),
                              (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                              (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (m (p (d hc0) 2) (d he0)),
                              (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                              (m (p (d hc0) 3) (d ha0))]
                          · linarith [(d ha1), (p (d ha1) 2), (p (d he1) 2),
                              (m (p (d he1) 2) (d ha0)), (m (p (d he1) 3) (d ha0)),
                              (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
                              (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                              (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha0)),
                              (m (d hc1) (p (d he1) 2)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                              (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he1)),
                              (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d ha1)),
                              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                              (p (d hc0) 2), (m (p (d hc0) 2) (d he0)),
                              (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                              (m (p (d hc0) 3) (d ha0))]
                      · rcases le_total A (15/16) with ha1 | ha0
                        · linarith [(d ha1), (p (d ha1) 2), (p (d he1) 2), (m (p (d he1) 2) (d
                              ha0)),
                            (m (p (d he1) 3) (d ha0)), (m (d he0) (d ha1)),
                            (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                            (p (d he0) 2), (p (d he0) 3), (m (d hc1) (p (d ha0) 2)),
                            (m (m (d hc1) (d he1)) (d ha0)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                            (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)),
                            (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                            (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                            (m (p (d hc0) 3) (d ha0))]
                        · rcases le_total C (31/32) with hc1 | hc0
                          · linarith [(d ha1), (p (d ha1) 2), (p (d he1) 3),
                              (m (p (d he1) 3) (d ha0)), (p (d he1) 4), (m (d he0) (d ha1)),
                              (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (d ha1)),
                              (m (m (d he0) (d he1)) (p (d ha1) 2)), (p (d he0) 3),
                              (m (p (d he0) 3) (d he1)), (m (d hc1) (p (d he1) 2)),
                              (m (m (d hc1) (p (d he1) 2)) (d ha0)), (p (d hc1) 2),
                              (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he1)),
                              (m (m (p (d hc1) 2) (d he0)) (d he1)), (m (d hc0) (d ha1)),
                              (m (m (d hc0) (d ha0)) (d ha1)), (m (m (d hc0) (d he1)) (d ha1)),
                              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                              (m (d hc0) (p (d hc1) 2)), (m (m (p (d hc0) 2) (d he0)) (d ha0)),
                              (m (p (d hc0) 2) (p (d he0) 2)), (p (d hc0) 3),
                              (m (p (d hc0) 3) (d ha0))]
                          · rcases le_total E (7/32) with he1 | he0
                            · linarith [(d ha1), (p (d ha1) 2), (m (p (d he1) 3) (d ha0)),
                                (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
                                (m (m (d he0) (d he1)) (p (d ha1) 2)), (p (d he0) 2),
                                (m (p (d he0) 2) (d ha0)), (p (d he0) 3), (m (d hc1) (p (d he1) 2)),
                                (m (m (d hc1) (p (d he1) 2)) (d ha0)), (m (d hc1) (p (d he1) 3)),
                                (m (p (d hc1) 2) (d he1)), (m (d hc0) (d ha1)),
                                (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)),
                                (m (m (d hc0) (d he0)) (d ha0)), (m (d hc0) (p (d he0) 2)),
                                (m (m (d hc0) (p (d he0) 2)) (d he1)),
                                (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2),
                                (m (p (d hc0) 2) (d ha0)), (m (p (d hc0) 2) (d he0)),
                                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                                (m (p (d hc0) 3) (d ha0))]
                            · linarith [(d ha1), (p (d ha1) 2), (m (p (d he1) 2) (d ha0)), (d he0),
                                (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
                                (m (m (d he0) (d he1)) (p (d ha1) 2)),
                                (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 2),
                                (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he1)) (d ha0)),
                                (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
                                (m (p (d hc1) 2) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                                (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)),
                                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                                (p (d hc0) 2), (m (p (d hc0) 2) (d he0)),
                                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                                (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d he0) (p (d ha1) 2)), (m (d he0) (p (d ha0)
                  2)),
                (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3),
                (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (p (d hc1) 2),
                (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (d he1) (d ha1)),
                  (m (p (d he1) 3) (d ha0)), (m (d he0) (d ha0)), (m (d he0) (p (d ha0) 2)),
                  (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                  (p (d he0) 2), (p (d he0) 3), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                  (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (p (d hc1) 2),
                  (m (d hc0) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                  (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d
                    ha0)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · rcases le_total E (3/8) with he1 | he0
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(d ha1), (p (d ha1) 2), (m (p (d he1) 2) (d ha0)),
                      (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d ha1) 2)),
                      (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                      (m (p (d he0) 2) (d ha0)), (p (d he0) 3), (m (d hc1) (p (d ha0) 2)),
                      (m (d hc1) (d he1)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                      (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (p (d hc1) 2),
                      (m (p (d hc1) 2) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (d he0)),
                      (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                      (m (p (d hc0) 3) (d ha0))]
                  · rcases le_total C (15/16) with hc1 | hc0
                    · linarith [(d ha1), (p (d ha1) 2), (m (p (d he1) 2) (d ha0)),
                        (m (p (d he1) 3) (d ha0)), (d he0), (m (d he0) (p (d ha1) 2)),
                        (m (m (d he0) (d he1)) (p (d ha1) 2)), (p (d he0) 2),
                        (m (p (d he0) 2) (d ha0)), (p (d he0) 3), (m (d hc1) (d ha0)),
                        (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (p (d hc1) 2),
                        (m (d hc0) (d ha1)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                        (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                        (m (p (d hc0) 3) (d ha0))]
                    · linarith [(d ha1), (p (d ha1) 2), (d he0), (m (d he0) (p (d ha1) 2)),
                        (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                        (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 2),
                        (m (p (d he0) 2) (d ha0)), (p (d hc1) 3), (p (d hc1) 4), (m (d hc0) (d
                          ha1)),
                        (m (m (d hc0) (d ha0)) (d ha1)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                        (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha0)),
                        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                        (p (d hc0) 2), (m (p (d hc0) 2) (d ha0)), (m (p (d hc0) 2) (d he0)),
                        (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                        (m (p (d hc0) 3) (d ha0)), (m (p (d hc0) 3) (d hc1))]
                · linarith [(d ha1), (p (d ha1) 2), (d he0), (m (d he0) (d ha0)),
                    (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                    (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 2), (m (p (d he0) 2) (d ha0)),
                    (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (p (d hc1) 2),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (p (d hc1) 3), (m (d hc0) (d ha1)),
                    (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                    (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                    (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (m (d ha1) (d hs)), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)),
          (p (d he1) 2), (m (p (d he1) 3) (d ha0)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
          (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (m (d hc0) (d ha1)),
          (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(m (d ha1) (d hs)), (p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d hs) 2)),
            (p (d ha0) 2), (p (d ha0) 3), (m (p (d he1) 3) (d ha0)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 2),
            (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
            (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
            (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2), (m (d hc0) (d he0)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · linarith [(m (d ha1) (p (d hs) 3)), (p (d ha1) 2), (m (p (d ha1) 2) (d hs)), (p (d ha1)
              3),
            (m (m (d ha0) (p (d ha1) 2)) (d hs)), (m (d he1) (p (d ha1) 2)),
            (m (m (d he0) (p (d ha1) 2)) (d hs)), (m (d he0) (p (d ha0) 3)),
            (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
            (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)),
            (m (d hc1) (p (d ha1) 3)), (m (d hc1) (p (d ha0) 3)),
            (m (m (d hc1) (d he0)) (p (d ha0) 2)), (m (p (d hc1) 2) (d ha0)),
            (m (p (d hc1) 2) (p (d ha0) 2)), (p (d hc1) 3), (m (d hc0) (d ha1)),
            (m (m (m (d hc0) (d he1)) (d ha1)) (d hs)), (m (d hc0) (d he0)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
            (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 1 at λ = lamc, on the side C ≤ E (32 boxes). -/
private theorem r1_hi_right (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : C ≤ E) :
    row1 (lamc) C E A + psiDot (lamc) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
  simp only [row1, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(p (d hs) 3), (p (d ha1) 2), (m (d ha0) (p (d hs) 3)), (d he1),
          (m (m (d he1) (d ha1)) (d hs)), (m (d he0) (p (d ha1) 2)), (m (d he0) (d he1)),
          (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
          (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (m (m (p (d hc1) 2) (d ha1)) (d hs)),
          (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
          (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
          (m (m (d hc0) (d hc1)) (d he1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
          (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d hc1)) (d ha1)), (p (d hc0) 3)]
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (1/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 3),
                (p (d ha0) 4), (m (m (d he1) (d ha1)) (d hs)), (m (d he0) (p (d ha1) 2)),
                (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (d hc1) (d ha1)) (d hs)),
                (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
                (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)), (d hc0),
                (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
                (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
            · rcases le_total C (1/8) with hc1 | hc0
              · rcases le_total E (1/8) with he1 | he0
                · linarith [(p (d ha1) 3), (p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3),
                    (m (p (d ha0) 3) (d ha1)), (m (m (d he1) (d ha1)) (d hs)), (m (d he1) (d ha0)),
                    (m (m (d he1) (d ha0)) (d ha1)), (m (p (d he1) 2) (d ha0)),
                    (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (d ha1)),
                    (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                    (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
                    (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (d hc0), (m (d hc0) (d ha0)),
                    (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
                    (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                    (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                    (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha0)), (m (p (d he1) 3) (d ha0)),
                      (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (d ha1)),
                      (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                      (m (p (d he0) 2) (d ha0)), (m (p (d he0) 3) (d ha0)),
                      (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (m (p (d hc1) 2) (d he1)) (d ha1)),
                      (d hc0), (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
                      (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
                      (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                      (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
                  · linarith [(d ha0), (p (d ha0) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha0)),
                      (m (m (p (d he1) 2) (d ha0)) (d ha1)), (m (p (d he1) 3) (d ha0)),
                      (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha0)),
                      (p (d he0) 3), (m (m (d hc1) (p (d he0) 2)) (d ha0)), (d hc0),
                      (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
                      (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
                      (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                      (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
              · linarith [(d ha0), (p (d ha0) 2), (d he1), (m (p (d he1) 2) (d ha0)),
                  (m (p (d he1) 3) (d ha0)), (m (m (d he0) (d ha0)) (d hs)),
                  (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                  (m (d he0) (p (d he1) 2)), (m (p (d he0) 2) (d ha0)), (p (d he0) 3),
                  (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
                  (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (d hc0), (m (d hc0) (d ha0)),
                  (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
                  (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                  (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (m (d he1) (d ha1)),
                (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)), (m (p (d he1) 3) (d ha0)),
                (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (p (d ha0) 2)),
                (m (p (d he0) 3) (d ha0)), (m (m (d hc1) (d he1)) (d ha1)),
                (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (m (p (d hc1) 2) (d he1)) (d ha1)),
                (d hc0), (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
                (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
            · rcases le_total C (1/8) with hc1 | hc0
              · rcases le_total E (3/8) with he1 | he0
                · linarith [(p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
                    (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (m (d he0) (d ha0)),
                    (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha0)),
                    (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                    (m (m (d hc1) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha0)),
                    (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (d hc1)),
                    (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                    (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
                · linarith [(d ha0), (p (d ha0) 2), (d he0), (m (d he0) (d ha0)),
                    (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                    (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 2), (m (p (d he0) 2) (d ha0)),
                    (m (m (d hc1) (d he0)) (d ha0)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
                    (m (p (d hc1) 2) (d he0)), (d hc0), (m (d hc0) (d ha0)),
                    (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
                    (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                    (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
              · linarith [(d ha0), (p (d ha0) 2), (p (d he1) 2),
                  (m (m (p (d he1) 2) (d ha0)) (d ha1)), (m (p (d he1) 3) (d ha0)),
                  (m (d he0) (d ha0)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                  (m (p (d he0) 2) (d ha0)), (p (d he0) 3), (d hc0), (m (d hc0) (d ha0)),
                  (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)), (m (m (d hc0) (d he1)) (d ha0)),
                  (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                  (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
        · linarith [(p (d ha1) 3), (m (d ha0) (p (d hs) 3)), (p (d ha0) 2), (p (d ha0) 3), (d he1),
            (m (m (p (d he1) 2) (d ha0)) (d ha1)), (m (p (d he1) 3) (d ha0)),
            (m (d he0) (p (d ha1) 2)), (m (d he0) (p (d ha1) 3)), (m (m (d he0) (d ha0)) (d hs)),
            (m (d he0) (p (d ha0) 3)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
            (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
            (m (m (d hc1) (d ha1)) (d hs)), (m (d hc1) (d ha0)),
            (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
            (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d ha0)) (d hs)), (m (d hc0) (p (d he1) 2)),
            (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
            (m (m (d hc0) (d hc1)) (d he1)), (m (d hc0) (p (d hc1) 2)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (1/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)),
                (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
                (p (d he0) 3), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (p (d hc1) 3) (d ha1)),
                (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (d he1)),
                (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
                (m (m (d hc0) (d hc1)) (d he1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
            · linarith [(p (d ha1) 3), (p (d ha0) 3), (m (d he1) (d ha1)), (m (d he1) (p (d ha1)
                  2)),
                (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (p (d he1) 3) (d ha0)),
                (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha0)),
                (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                (m (d hc1) (p (d he0) 3)), (m (p (d hc1) 2) (d ha1)),
                (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d he1) 2)),
                (m (m (d hc0) (d he0)) (p (d he1) 2)), (m (m (d hc0) (d hc1)) (d ha0)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1))]
          · rcases le_total A (1/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1)
                  2)),
                (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (p (d he0) 2),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
            · linarith [(p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)), (d
                  he0),
                (m (d he0) (d ha0)), (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (d hc1),
                (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                (m (p (d hc1) 2) (d ha1)), (m (m (p (d hc1) 2) (d he1)) (d ha1)),
                (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1))]
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (1/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)),
                (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
                (p (d he0) 3), (m (m (d hc1) (d he0)) (d ha0)),
                (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                (d hc0), (m (d hc0) (d ha1)), (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
            · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
                (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                (m (p (d he1) 2) (d ha1)), (m (p (d he1) 3) (d ha0)),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                (m (d he0) (p (d he1) 3)), (p (d he0) 3), (p (d he0) 4), (m (d hc1) (p (d ha0) 2)),
                (m (m (d hc1) (d he0)) (p (d ha0) 2)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                (m (p (d hc1) 3) (d he0)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                (m (m (d hc0) (d he0)) (p (d ha1) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0)),
                (m (p (d hc0) 3) (d he0))]
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
              (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)),
              (m (m (p (d he1) 2) (d ha0)) (d ha1)), (m (d he0) (p (d ha0) 2)),
              (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (p (d he0) 3),
              (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d ha0) 3)),
              (m (m (d hc1) (d he0)) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
              (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d ha0)) (p (d ha1) 2)),
              (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
              (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha0) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1)
                  2),
                (m (d he0) (d ha0)), (m (d he0) (p (d ha0) 2)), (p (d he0) 2),
                (m (p (d he0) 2) (d ha0)), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                (m (d hc1) (p (d he0) 2)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
                (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
            · linarith [(d ha0), (p (d ha0) 2), (d he0), (m (d he0) (d ha0)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 2),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)),
                (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d he0)), (d hc0),
                (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
                (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
          · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)),
              (d he0), (m (d he0) (d ha0)), (m (m (d he0) (d ha0)) (d ha1)),
              (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 3) (d ha1)),
              (m (d hc1) (d ha1)), (m (d hc1) (d he0)), (m (m (d hc1) (d he0)) (d ha0)),
              (m (p (d hc1) 2) (d he0)), (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)),
              (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (d hc1)),
              (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
                (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (p (d he1) 3) (d ha0)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)),
                (m (p (d he0) 2) (d ha0)), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                (p (d he0) 4), (m (d hc1) (d ha0)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                (m (d hc0) (p (d he1) 3)), (m (d hc0) (p (d he0) 3)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (d hc0) (p (d hc1) 3)),
                (m (p (d hc0) 2) (p (d ha1) 2)), (m (p (d hc0) 3) (d ha1)), (p (d hc0) 4)]
            · linarith [(d ha0), (p (d ha0) 2), (p (d he1) 2), (m (d he0) (d ha0)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 2),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1),
                (m (d hc1) (d ha0)), (m (d hc1) (d he0)), (m (m (d hc1) (d he0)) (d ha0)),
                (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (d hc1)),
                (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
          · linarith [(p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (d he0), (m (d he0) (d ha0)),
              (m (m (d he0) (d ha0)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
              (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
              (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
              (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
              (m (p (d hc0) 2) (d he0))]
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(p (d hs) 2), (d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)), (d he1),
          (m (m (d he1) (d ha1)) (d hs)), (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d hs) 2)),
          (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (d ha1)),
          (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
          (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (d hc0),
          (m (d hc0) (d ha1)), (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
          (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
      · linarith [(p (d hs) 2), (p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)), (p (d ha0) 2),
          (p (d ha0) 3), (d he1), (m (d he1) (d ha0)), (m (m (p (d he1) 2) (d ha0)) (d ha1)),
          (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d ha0)) (d hs)),
          (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (p (d ha0) 2)),
          (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (m (m (p (d hc1) 2) (d ha1)) (d hs)),
          (m (d hc0) (d ha1)), (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
          (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(p (d ha1) 2), (m (d ha0) (p (d hs) 3)), (m (d he1) (d ha1)),
          (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
          (m (m (p (d he1) 2) (d ha0)) (d ha1)), (m (p (d he1) 3) (d ha0)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)), (p (d he0) 3),
          (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (d hc0), (m (d hc0) (d ha1)),
          (m (m (d hc0) (d ha1)) (d hs)), (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d he0)) (d
            ha1)),
          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d hs) 2), (p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d hs) 2)),
                (m (d ha0) (p (d hs) 3)), (m (p (d ha0) 2) (d hs)), (p (d ha0) 3),
                (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 3) (d ha0)),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 3)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (d hc1) (p (d ha0) 2)),
                (m (d hc1) (p (d ha0) 3)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
                (m (p (d hc1) 3) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · linarith [(d hs), (p (d hs) 2), (p (d ha1) 2), (m (d ha0) (d hs)),
                (m (d ha0) (p (d hs) 2)), (p (d ha0) 2), (p (d he1) 2),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1),
                (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (p (d hc1) 2), (m (p (d hc1) 2) (d
                  he0)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (d he0),
                (m (d he0) (d ha0)), (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (d he0)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)),
                (m (p (d he1) 2) (d ha1)), (d he0), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1),
                (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)),
                (p (d hc1) 2), (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · linarith [(p (d hs) 2), (p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)),
            (m (d ha0) (p (d hs) 2)), (p (d ha0) 2), (p (d ha0) 3), (p (d he1) 2),
            (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)),
            (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (d hc0),
            (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
            (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 2 at λ = lamc, on the side C ≤ E (20 boxes). -/
private theorem r2_hi_right (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : C ≤ E) :
    row2 1 C E A + psiDot (lamc) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
  simp only [row2, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)), (d he1),
          (m (d he0) (p (d ha1) 2)), (m (d he0) (p (d ha0) 2)), (m (d he0) (d he1)),
          (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
          (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
          (m (p (d hc1) 2) (d he0)), (m (p (d hc1) 3) (d ha1)), (d hc0), (m (d hc0) (p (d ha1) 2)),
          (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
          (m (m (d hc0) (d hc1)) (d he1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
          (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
      · linarith [(p (d hs) 3), (p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d hs) 3)),
          (p (d ha0) 2), (p (d ha0) 3), (m (p (d he1) 3) (d ha0)), (m (m (d he0) (d ha0)) (d hs)),
          (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (d ha1)),
          (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (p (d he0) 2) (d ha0)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
          (m (m (p (d hc1) 2) (d ha1)) (d hs)), (d hc0), (m (d hc0) (p (d ha1) 2)),
          (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
          (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
          (m (m (d hc0) (d hc1)) (d he1)), (m (d hc0) (p (d hc1) 2)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 3), (p (d ha0) 4),
              (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
              (m (p (d he1) 2) (d ha1)), (m (m (p (d he1) 2) (d ha0)) (d ha1)),
              (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3),
              (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
              (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
              (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 3)), (m (m (d hc0) (d he1)) (d ha0)),
              (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (m (p (d hc0) 2) (d ha1))]
          · rcases le_total A (1/4) with ha1 | ha0
            · rcases le_total C (1/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 3), (p (d ha1) 4), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
                    (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)),
                    (m (m (d he1) (d ha0)) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                    (m (m (p (d he1) 2) (d ha0)) (d ha1)), (m (d he0) (p (d ha0) 2)),
                    (m (d he0) (p (d ha0) 3)), (m (d he0) (p (d he1) 2)),
                    (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
                    (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (p (d hc1) 3), (m (d hc0) (p (d ha1) 2)),
                    (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
                    (m (m (d hc0) (d hc1)) (d he1)), (m (p (d hc0) 2) (d ha1)),
                    (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                    (m (p (d hc0) 3) (d ha0))]
                · rcases le_total A (1/8) with ha1 | ha0
                  · rcases le_total C (1/16) with hc1 | hc0
                    · rcases le_total E (15/16) with he1 | he0
                      · linarith [(p (d ha1) 3), (p (d ha1) 4), (p (d ha0) 3),
                          (m (p (d ha0) 3) (d ha1)), (m (d he1) (p (d ha1) 3)),
                          (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (m (d he0) (p (d ha0) 2)),
                          (m (m (d he0) (p (d ha0) 2)) (d ha1)), (p (d he0) 2),
                          (m (p (d he0) 2) (d ha0)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
                          (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (d hc0), (m (d hc0) (d ha1)),
                          (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he1)) (d ha0)),
                          (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                          (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                          (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                          (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
                      · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)),
                          (m (p (d he1) 2) (d ha1)), (d he0), (m (d he0) (d ha0)),
                          (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (p (d he0) 3),
                          (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                          (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                          (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                          (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
                    · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3),
                        (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                        (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha0)),
                        (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                        (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)), (d hc0),
                        (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                        (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0)
                          2)),
                        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                        (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
                  · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha0) 2)), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)), (p (d he0) 2),
                      (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                      (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                      (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (p (d hc1) 3) (d ha1)),
                      (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3)]
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                    (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                    (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                    (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                    (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he1)) (d ha0)),
                    (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                    (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
                · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                    (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                    (m (d he0) (d ha0)), (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                    (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
                    (m (m (d hc1) (d he0)) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0),
                    (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                    (m (p (d hc0) 2) (d he0))]
            · linarith [(p (d ha0) 2), (m (p (d he1) 2) (p (d ha1) 2)), (p (d he1) 3),
                (m (p (d he1) 3) (d ha1)), (m (d he0) (d ha0)), (m (p (d he0) 2) (d ha0)),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                (m (m (m (d hc1) (d he0)) (d ha0)) (d ha1)),
                (m (m (m (d hc1) (d he0)) (d he1)) (d ha0)), (m (p (d hc1) 2) (d he0)),
                (m (p (d hc1) 3) (d he0)), (m (d hc0) (p (d ha0) 2)),
                (m (m (d hc0) (d he1)) (p (d ha1) 2)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                (m (d hc0) (p (d he1) 3)), (m (d hc0) (p (d he0) 3)),
                (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d he1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (d hc0) (p (d hc1) 3)),
                (m (p (d hc0) 2) (p (d ha1) 2)), (m (p (d hc0) 2) (p (d he0) 2)),
                (m (p (d hc0) 3) (d he0)), (p (d hc0) 4)]
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (d he1), (m (d he1) (d ha1)),
              (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (m (d he0) (d he1)) (p (d ha1) 2)),
              (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)), (p (d hc1) 2),
              (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
              (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
              (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (1/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1)
                  2),
                (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha0) 2)), (p (d he0) 2),
                (m (p (d he0) 2) (d ha0)), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
                (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (p (d hc0) 2), (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
            · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (m (d he1) (p (d ha1) 2)),
                (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (m (d he0) (p (d ha0) 2)),
                (p (d he0) 2), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (p (d hc0) 2) (d ha1)),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (1/4) with hc1 | hc0
        · linarith [(p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
            (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)), (m (d he0) (p (d ha0) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (d ha0)),
            (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d he0)),
            (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)),
            (m (d hc0) (d he1)), (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
            (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
            (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
        · linarith [(p (d ha0) 2), (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
            (p (d he1) 3), (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d he1) 3)),
            (m (p (d he0) 2) (d ha0)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
            (m (m (p (d he0) 2) (d he1)) (d ha0)), (m (p (d he0) 3) (d ha1)), (p (d he0) 4),
            (m (d hc1) (d ha0)), (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
            (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (p (d hc1) 2) (d ha1)),
            (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 3)),
            (m (d hc0) (p (d he1) 3)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (d ha0)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
            (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 3)]
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (m (d ha0) (d ha1)) (p (d hs) 2)),
        (m (d ha0) (p (d ha1) 3)), (m (p (d ha0) 2) (d hs)), (p (d ha0) 4), (d he1),
        (m (d he1) (d ha0)), (m (d he0) (p (d ha1) 2)), (m (m (d he0) (p (d ha0) 2)) (d hs)),
        (m (d he0) (d he1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
        (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (p (d ha0) 2)),
        (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (d ha1)),
        (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (p (d ha0) 2)) (d hs)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d hs) 2)), (m (d ha0) (p (d hs) 3)),
          (m (d ha0) (p (d ha1) 3)), (p (d ha0) 3), (p (d ha0) 4), (m (d he1) (p (d ha1) 2)),
          (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (m (p (d he1) 2) (d ha0)) (d ha1)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)), (p (d he0) 3),
          (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (d hc0), (m (d hc0) (d ha1)),
          (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
          (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(m (d ha0) (d hs)), (p (d ha0) 2), (m (p (d ha0) 2) (d hs)),
            (m (m (p (d ha0) 2) (d ha1)) (d hs)), (p (d ha0) 3), (m (d he1) (p (d ha1) 3)),
            (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)), (p (d he1) 3),
            (m (m (m (d he0) (d he1)) (d ha0)) (d hs)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
            (m (d he0) (p (d he1) 3)), (m (m (p (d he0) 2) (d he1)) (d ha0)),
            (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (d hc1) (p (d ha0) 2)),
            (m (m (d hc1) (p (d ha0) 2)) (d ha1)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)),
            (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
            (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d ha1) 3)),
            (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
            (m (m (p (d hc0) 2) (d ha1)) (d hs)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · linarith [(p (d ha1) 2), (m (d ha0) (d hs)), (p (d ha0) 2), (d he1),
            (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (m (d he0) (d he1)) (p (d ha0) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
            (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
            (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (d hc0), (m (d hc0) (d ha1)),
            (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
            (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
            (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 3 at λ = lamc, on the side C ≤ E (9 boxes). -/
private theorem r3_hi_right (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : C ≤ E) :
    row3 1 (lamc) E A + psiDot (lamc) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
  simp only [row3, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)), (d he1),
          (m (m (d he1) (d ha1)) (d hs)), (m (d he0) (p (d ha1) 2)), (m (d he0) (d he1)),
          (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
          (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (m (m (p (d hc1) 2) (d ha1)) (d hs)),
          (m (p (d hc1) 2) (d he0)), (d hc0), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
          (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
          (p (d hc0) 3)]
      · linarith [(p (d ha1) 2), (m (d ha0) (p (d hs) 3)), (p (d ha0) 2), (m (p (d he1) 3) (d ha0)),
          (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d ha0)) (d hs)), (m (m (d he0) (d he1)) (d
            ha1)),
          (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (p (d he0) 2) (d ha0)), (p (d he0) 3), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
          (m (p (d hc1) 2) (d he0)), (d hc0), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d ha0) 2)),
          (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)),
          (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
          (m (m (d hc0) (d hc1)) (d he1)), (m (d hc0) (p (d hc1) 2)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (1/4) with hc1 | hc0
        · linarith [(p (d ha1) 4), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
            (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)),
            (m (m (p (d he1) 2) (d ha0)) (d ha1)), (m (p (d he1) 3) (d ha0)),
            (m (d he0) (p (d ha0) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
            (m (d he0) (p (d he1) 3)), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
            (p (d he0) 4), (m (m (d hc1) (p (d ha0) 2)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
            (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (p (d hc1) 2) (d he0)),
            (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
            (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 3)), (m (d hc0) (p (d he1) 3)),
            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (p (d he0) 3)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
            (m (p (d hc0) 2) (p (d ha1) 2))]
        · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 3),
            (p (d ha0) 4), (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
            (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
            (m (d he0) (p (d he1) 3)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (p (d he0) 4),
            (m (d hc1) (p (d ha0) 2)), (m (p (d hc1) 2) (d he0)),
            (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
            (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
            (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
            (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
      · linarith [(p (d ha0) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 2) (d ha0)),
          (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1),
          (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
          (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (p (d hc1) 2) (d ha1)),
          (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 2)),
          (m (d hc0) (p (d ha0) 3)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (d ha0)),
          (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
          (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d hs) 2), (p (d ha1) 2), (p (d ha1) 3), (m (m (d ha0) (d ha1)) (p (d hs) 2)),
        (m (d ha0) (p (d ha1) 3)), (m (p (d ha0) 2) (d hs)), (p (d ha0) 4), (d he1),
        (m (d he1) (d ha0)), (m (m (d he0) (p (d ha0) 2)) (d hs)),
        (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
        (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
        (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (d ha1)),
        (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (p (d ha0) 2)) (d hs)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(p (d ha1) 2), (m (d ha0) (p (d hs) 2)), (p (d ha0) 2), (d he1),
          (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
          (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
          (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (d hc0), (m (d hc0) (d ha1)),
          (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
          (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
          (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(m (d ha0) (d hs)), (m (d ha0) (p (d hs) 2)),
            (m (m (d ha0) (d ha1)) (p (d hs) 2)), (m (p (d ha0) 2) (d hs)),
            (m (m (p (d ha0) 2) (d ha1)) (d hs)), (p (d ha0) 3), (m (d he1) (p (d ha1) 3)),
            (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (m (p (d he1) 3) (d ha0)),
            (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (d he0) (p (d he1) 3)),
            (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0)
              2)),
            (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (m (d hc1) (d he0)) (p (d ha0) 2)),
            (p (d hc1) 2), (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
            (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d he1) 3)),
            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (p (d he0) 3)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
            (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · linarith [(p (d hs) 2), (p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)),
            (m (d ha0) (p (d hs) 2)), (p (d ha0) 2), (p (d ha0) 3), (p (d he1) 2),
            (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)),
            (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (d hc0),
            (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
            (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 1 at λ = lamc / 10, on the side E ≤ C (28 boxes). -/
private theorem r1_lo_left (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : E ≤ C) :
    row1 (lamc / 10) C E A + psiDot (lamc / 10) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = 0 := max_eq_right (by linarith)
  simp only [row1, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (d hs)), (m (m (d he1) (d ha0)) (d hs)),
          (m (d he0) (d ha1)), (m (m (d he0) (d ha1)) (d hs)), (m (d he0) (p (d ha1) 2)),
          (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)),
          (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
          (m (p (d hc1) 2) (d he0)), (m (p (d hc1) 3) (d ha1)), (d hc0), (m (d hc0) (p (d ha1) 2)),
          (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (1/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (m (d ha0) (d hs)), (p (d ha0) 2),
                (m (m (d he1) (d ha0)) (d hs)), (d he0), (m (d he0) (p (d ha1) 2)),
                (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)),
                (m (m (p (d hc1) 2) (d ha0)) (d hs)), (m (p (d hc1) 2) (d he0)), (d hc0),
                (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
                (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
            · linarith [(d hs), (d ha0), (m (d ha0) (d hs)), (p (d ha0) 2),
                (m (m (d he1) (d ha0)) (d hs)), (m (d he0) (p (d ha0) 2)),
                (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (d hc1) (d ha0)) (d hs)),
                (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (m (p (d hc1) 2) (d ha0)) (d hs)),
                (d hc0), (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
                (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
          · linarith [(d hs), (p (d ha1) 2), (p (d ha0) 2), (m (m (d he1) (d ha1)) (p (d hs) 2)),
              (m (m (d he1) (d ha0)) (d hs)), (m (m (d he0) (d ha1)) (d hs)),
              (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (d hc1) (d ha0)) (d hs)),
              (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (m (p (d hc1) 2) (d ha0)) (d hs)),
              (d hc0), (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
              (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
              (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
        · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (m (d he1) (d ha0)) (d hs)),
            (m (p (d he1) 3) (d ha0)), (m (m (d he0) (d ha1)) (d hs)), (m (d he0) (p (d ha1) 2)),
            (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
            (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (d hc1),
            (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (d hc1) (d he0)),
            (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
            (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d hc1)) (d ha0)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
            (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
    · linarith [(d hs), (m (p (d ha1) 2) (d hs)), (p (d ha1) 3),
        (m (m (d ha0) (d ha1)) (p (d hs) 2)), (m (m (d ha0) (p (d ha1) 2)) (d hs)),
        (m (d ha0) (p (d ha1) 3)), (m (p (d ha0) 3) (d hs)), (p (d ha0) 4),
        (m (d he1) (p (d ha1) 2)), (m (m (d he1) (d ha0)) (d hs)),
        (m (m (d he0) (p (d ha1) 2)) (d hs)), (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d ha0) 3)),
        (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d ha0)) (d ha1)),
        (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (m (m (d hc1) (d he1)) (d ha0)) (d ha1)),
        (m (p (d hc1) 2) (d ha1)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
        (m (m (d hc0) (d ha1)) (d hs)), (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 3)),
        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
        (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
          (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (d he1)),
          (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
          (p (d hc1) 2), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
          (m (d hc0) (p (d he0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (p (d hc0) 2),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (m (p (d hc0) 2) (d he0)) (d ha0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (1/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he1),
              (m (d he1) (d ha0)), (m (p (d he1) 2) (d ha0)), (m (d he0) (p (d ha1) 2)),
              (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
              (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he0)) (d he1)),
              (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (p (d hc1) 2),
              (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
              (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (d he1), (m (d he1) (d ha1)), (m (p (d he1) 3) (d ha0)),
                (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (d ha1)),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)), (p (d he0) 3),
                (d hc1), (m (d hc1) (d ha0)), (m (d hc1) (d he1)), (m (m (d hc1) (d he0)) (d ha0)),
                (m (m (d hc1) (d he0)) (d he1)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                (p (d hc1) 2), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
            · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
                (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d ha0) 2)),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (m (m (d hc1) (d he0)) (d ha0)),
                (m (m (d hc1) (d he0)) (d he1)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                (p (d hc1) 2), (m (p (d hc1) 2) (d he0)), (m (m (d hc0) (d hc1)) (d ha0)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1))]
        · rcases le_total E (1/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d he1) (p (d ha0) 2)),
              (m (p (d he1) 2) (d ha0)), (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (d ha1)),
              (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (d hc1) (p (d ha1) 3)), (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)),
              (m (m (d hc1) (d he1)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
              (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (p (d ha0) 2)),
              (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
              (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d he1)),
              (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
              (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)),
                (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d ha0) 2)),
                (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3),
                (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
                (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0),
                (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
                  (d he1), (m (d he1) (d ha1)), (p (d he1) 2), (m (p (d he1) 3) (d ha0)),
                  (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                  (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                  (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)),
                  (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d he1)),
                  (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d ha0)),
                  (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                  (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
              · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                  (m (m (p (d he1) 2) (d ha0)) (d ha1)), (m (p (d he1) 3) (d ha0)),
                  (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3), (m (d hc1) (p (d ha0) 2)),
                  (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
                  (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                  (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d hs), (d ha1), (m (d ha1) (d hs)), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)),
          (p (d he1) 2), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
          (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (m (d hc0) (d ha1)),
          (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d hs), (m (d ha1) (d hs)), (p (d ha1) 2), (p (d ha1) 3),
                (m (p (d he1) 2) (d ha0)), (m (p (d he1) 2) (p (d ha0) 2)), (p (d he1) 3),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 3)),
                (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (d hc1) (p (d ha0) 3)),
                (m (d hc1) (p (d he1) 2)), (m (m (d hc1) (d he0)) (p (d he1) 2)),
                (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (p (d ha0) 2)),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (p (d hc1) 3) (d ha1)),
                (m (p (d hc1) 3) (d he0)), (m (d hc0) (p (d ha1) 2)),
                (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (d hc0) (p (d hc1) 3)),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (m (p (d hc0) 2) (d he0)) (d ha1)),
                (m (p (d hc0) 3) (d ha1)), (m (p (d hc0) 3) (d he0)), (p (d hc0) 4)]
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (d ha0), (p (d ha0) 2),
                  (d he1), (p (d he1) 2), (m (m (d he0) (d ha1)) (d hs)),
                  (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1),
                  (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                  (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                  (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                  (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · rcases le_total E (5/8) with he1 | he0
                · linarith [(p (d ha1) 3), (p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3),
                    (m (p (d ha0) 3) (d ha1)), (d he1), (m (d he1) (d ha1)),
                    (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                    (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                    (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                    (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2),
                    (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                    (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
                · linarith [(m (p (d ha1) 2) (d hs)), (m (p (d ha1) 3) (d hs)), (p (d ha0) 2),
                    (p (d ha0) 3), (m (p (d ha0) 3) (d hs)), (p (d he1) 3),
                    (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (p (d he0) 2) (p (d ha1) 2)),
                    (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                    (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (p (d ha0) 2)) (d ha1)),
                    (m (d hc1) (p (d he1) 2)), (m (m (d hc1) (d he0)) (p (d ha0) 2)), (p (d hc1) 2),
                    (m (p (d hc1) 2) (d hs)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 3)),
                    (m (m (d hc0) (d he1)) (p (d ha0) 2)), (m (m (d hc0) (d he0)) (p (d ha1) 2)),
                    (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (p (d ha1) 2)),
                    (m (p (d hc0) 2) (d he0))]
          · linarith [(d hs), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2), (p (d ha1) 3),
              (m (d ha0) (p (d ha1) 3)), (p (d ha0) 3), (p (d ha0) 4), (d he0), (m (d he0) (d ha1)),
              (m (m (d he0) (d ha0)) (d ha1)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
              (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
              (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
              (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (m (p (d hc0) 2) (d he0))]
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 2),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (p (d ha0) 2)), (m (p (d hc1) 2) (d ha0)),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · rcases le_total E (5/8) with he1 | he0
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (d he1) (d ha1)),
                      (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                      (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                      (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                      (m (d hc1) (d he1)), (m (d hc1) (p (d he1) 2)),
                      (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                      (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (m (d he1) (p (d ha1)
                        2)),
                      (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (m (p (d he1) 3) (d ha0)),
                      (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                      (p (d he0) 3), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                      (m (d hc1) (p (d he1) 2)), (m (m (d hc1) (d he0)) (d ha0)),
                      (m (m (d hc1) (p (d he0) 2)) (d ha0)), (p (d hc1) 2),
                      (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he1)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d he1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d he1)),
                      (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (p (d he0) 2)), (p (d hc0) 3),
                      (m (p (d hc0) 3) (d he0))]
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (p (d he1)
                        2),
                      (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                      (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                      (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)),
                      (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                      (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)),
                      (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d he1) 2)),
                      (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                      (m (m (p (d hc1) 2) (d he1)) (d ha1)), (m (d hc0) (d ha1)),
                      (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                      (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
              · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                  (m (p (d he1) 2) (d ha1)), (p (d he0) 2), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
                  (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                  (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                  (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)),
                  (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
                  (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2), (m (d he1) (p (d ha0) 2)),
                (d he0), (m (d he0) (d ha1)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (p (d ha0) 2)), (d hc0), (m (d hc0) (d ha1)),
                (m (m (d hc0) (d ha0)) (d hs)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d
                  ha1)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · linarith [(m (d ha1) (p (d hs) 3)), (p (d ha1) 2), (m (p (d ha1) 2) (d hs)),
                (p (d ha1) 3), (p (d ha0) 3), (d he0), (m (d he0) (d ha1)),
                (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 3)), (m (p (d hc1) 3) (d ha0)),
                (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (d hc0) (d he0)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 2 at λ = lamc / 10, on the side E ≤ C (6 boxes). -/
private theorem r2_lo_left (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : E ≤ C) :
    row2 0 C E A + psiDot (lamc / 10) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = 0 := max_eq_right (by linarith)
  simp only [row2, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · linarith [(d hs), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
      (m (d he1) (p (d ha1) 2)), (m (m (p (d he1) 2) (d ha0)) (d hs)),
      (m (m (d he0) (p (d ha1) 2)) (d hs)), (m (d he0) (p (d ha1) 3)), (m (d he0) (p (d ha0) 3)),
      (m (m (m (d he0) (d he1)) (d ha1)) (d hs)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
      (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
      (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
      (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (m (d hc1) (d he0)) (p (d ha0) 2)),
      (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (p (d he1) 2)),
      (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 3)),
      (m (d hc0) (p (d ha0) 3)), (m (m (m (d hc0) (d he1)) (d ha1)) (d hs)),
      (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
      (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
      (m (m (d hc0) (d hc1)) (p (d he1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
      (m (p (d hc0) 2) (p (d he0) 2))]
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
          (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (d he1)),
          (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
          (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (p (d he0) 2)),
          (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (m (p (d hc0) 2) (d he0)) (d ha0)), (m (p (d hc0) 3) (d ha0))]
      · linarith [(p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4), (m (p (d he1) 2) (d
            ha0)),
          (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (d ha1)),
          (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)), (m (m (d hc1) (p (d he1) 2)) (d ha0)),
          (m (m (d hc1) (d he0)) (d he1)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
          (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d he1)) (d ha1)),
          (m (m (p (d hc1) 2) (d he0)) (d he1)), (p (d hc1) 3), (m (p (d hc1) 3) (d he0)),
          (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d ha0)) (p (d ha1) 2)),
          (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
          (m (m (d hc0) (p (d hc1) 2)) (d he1)), (m (d hc0) (p (d hc1) 3)),
          (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
          (m (p (d hc0) 2) (p (d he0) 2)), (m (p (d hc0) 3) (d he0)), (p (d hc0) 4)]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d hs), (d ha1), (m (d ha1) (d hs)), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)),
          (d he1), (m (m (d he0) (d ha1)) (d hs)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
          (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d he1)),
          (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (m (d hc0) (d ha1)), (m (d hc0) (p (d he0)
            2)),
          (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(d hs), (m (d ha1) (d hs)), (p (d ha1) 2), (p (d ha1) 3),
            (m (d ha0) (p (d hs) 2)), (p (d ha0) 2), (p (d ha0) 3), (m (d he0) (d hs)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
            (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
            (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)),
            (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
            (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · linarith [(m (d ha1) (d hs)), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2),
            (m (p (d ha1) 2) (d hs)), (p (d ha1) 3), (p (d ha0) 3),
            (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
            (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
            (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)), (m (d hc1) (p (d he1) 2)), (p (d hc1) 2),
            (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
            (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 3 at λ = lamc / 10, on the side E ≤ C (13 boxes). -/
private theorem r3_lo_left (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : E ≤ C) :
    row3 0 (lamc / 10) E A + psiDot (lamc / 10) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = 0 := max_eq_right (by linarith)
  simp only [row3, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · linarith [(d hs), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 3), (p (d ha0) 4),
      (m (m (p (d he1) 2) (d ha0)) (d hs)), (m (p (d he1) 3) (d ha0)), (m (d he0) (d hs)),
      (m (m (d he0) (p (d ha1) 2)) (d hs)), (m (d he0) (p (d ha1) 3)), (m (d he0) (p (d ha0) 3)),
      (m (m (m (d he0) (d he1)) (d ha1)) (d hs)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
      (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)), (m (p (d he0) 3) (d ha1)),
      (p (d he0) 4), (m (m (m (d hc1) (d he1)) (d ha0)) (d hs)),
      (m (m (m (d hc1) (d he1)) (d ha0)) (d ha1)), (m (m (d hc1) (d he0)) (p (d ha0) 2)),
      (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (p (d he1) 2)),
      (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 3)),
      (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
      (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (p (d ha1) 2))]
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
          (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
          (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (d hc1), (m (d hc1) (d he1)),
          (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
          (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
          (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he1),
            (m (d he1) (d ha0)), (m (p (d he1) 2) (d ha0)), (m (d he0) (p (d ha1) 2)),
            (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
            (m (d hc1) (d he1)), (m (m (d hc1) (d he0)) (d he1)),
            (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
            (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
            (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · rcases le_total E (1/4) with he1 | he0
          · linarith [(p (d ha1) 2), (m (p (d he1) 2) (p (d ha0) 2)), (m (d he0) (d ha1)),
              (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (d ha1)),
              (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (m (d hc1) (d he1)) (d ha0)), (m (m (d hc1) (d he1)) (p (d ha0) 2)),
              (m (m (d hc1) (d he0)) (d he1)), (m (p (d hc1) 2) (d ha0)),
              (m (p (d hc1) 2) (p (d ha0) 2)), (m (p (d hc1) 2) (d he0)),
              (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (m (d hc0) (d he0)) (d ha1)),
              (m (m (m (d hc0) (d he0)) (d ha0)) (d ha1)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (m (m (d hc0) (p (d hc1) 2)) (d he1)), (m (d hc0) (p (d hc1) 3)),
              (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
              (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d he0)), (p (d hc0) 4)]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d he0) (d ha1)), (m (d he0) (p (d ha1) 2)),
                (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                (m (d hc1) (d he1)), (m (m (d hc1) (d he0)) (d he1)),
                (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (p (d hc1) 2),
                (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                (m (d hc0) (d ha1)), (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (p (d he1) 3) (d ha0)),
                  (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (d ha1)),
                  (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                  (m (p (d he0) 2) (d ha0)), (p (d he0) 3), (m (d hc1) (d ha0)),
                  (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                  (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (p (d hc1) 2), (m (d hc0) (d ha1)),
                  (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d
                    ha0)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                  (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (m (p (d he1) 3) (d ha0)),
                  (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (d ha1)),
                  (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                  (m (p (d he0) 2) (d ha0)), (p (d he0) 3), (m (d hc1) (d he1)),
                  (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (p (d hc1) 2),
                  (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                  (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d hs), (d ha1), (m (d ha1) (d hs)), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)),
          (d he1), (m (m (d he0) (d ha1)) (d hs)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
          (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d he1)),
          (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (m (d hc0) (d ha1)), (m (d hc0) (p (d he0)
            2)),
          (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · linarith [(d hs), (m (d ha1) (d hs)), (p (d ha1) 2), (p (d ha1) 3),
            (m (d ha0) (p (d hs) 2)), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 3), (p (d ha0) 4),
            (m (m (d he0) (d ha1)) (d hs)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
            (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
            (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha1)) (d hs)), (p (d hc1) 2),
            (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (d hc0) (p (d ha1) 2)),
            (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
            (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
            (m (p (d hc0) 2) (d he0))]
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
                (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                (m (d hc1) (d he1)), (m (p (d hc1) 2) (d ha0)),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · linarith [(p (d ha1) 2), (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d he1) 2)),
                (m (p (d hc1) 2) (p (d ha0) 2)), (m (p (d hc1) 2) (d he1)), (p (d hc1) 3),
                (m (p (d hc1) 3) (d ha0)), (m (p (d hc1) 3) (d he0)), (m (d hc0) (d ha1)),
                (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (d hc0) (p (d hc1) 3)), (m (p (d hc0) 2) (d ha1)),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (m (p (d hc0) 2) (d he1)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d hc1)) (d ha1)),
                (m (p (d hc0) 3) (d ha0)), (m (p (d hc0) 3) (d he0)), (p (d hc0) 4)]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (m (d ha1) (p (d hs) 3)), (p (d ha1) 2), (m (d he1) (p (d ha0) 2)),
                (d he0), (m (d he0) (d ha1)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (p (d he1) 2)), (d hc0),
                (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d hs)), (m (d hc0) (d he0)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · linarith [(p (d ha1) 2), (m (p (d ha1) 2) (d hs)), (m (d he0) (d hs)),
                (m (d he0) (d ha1)), (m (p (d he0) 2) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d
                  hs)),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (m (d hc1) (p (d he1) 2)) (d ha0)), (m (p (d hc1) 2) (d ha0)),
                (m (p (d hc1) 2) (p (d ha0) 2)), (m (m (p (d hc1) 2) (d he1)) (d ha0)),
                (p (d hc1) 3), (m (p (d hc1) 3) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (d he0)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (m (m (p (d hc0) 2) (d he0)) (d ha0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 1 at λ = lamc / 10, on the side C ≤ E (76 boxes). -/
private theorem r1_lo_right (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : C ≤ E) :
    row1 (lamc / 10) C E A + psiDot (lamc / 10) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
  simp only [row1, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (m (d he1) (d ha1)) (d hs)),
          (m (d he1) (d ha0)), (m (d he0) (p (d ha1) 2)), (m (d he0) (d he1)),
          (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
          (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (m (m (p (d hc1) 2) (d ha1)) (d hs)),
          (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (d ha1)),
          (m (d hc0) (p (d ha1) 2)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
          (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
          (p (d hc0) 3)]
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (1/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (m (d he1) (d ha1)) (d hs)), (d he0),
                (m (d he0) (p (d ha1) 2)), (m (d he0) (d he1)), (m (m (d he0) (d he1)) (d ha1)),
                (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (d hc1) (d ha1)) (d hs)),
                (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
                (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)), (d hc0),
                (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
                (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
            · linarith [(p (d ha0) 2), (m (m (d he1) (d ha1)) (d hs)), (m (p (d he1) 2) (d ha0)),
                (m (p (d he1) 3) (d ha0)), (m (d he0) (p (d ha1) 2)),
                (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                (m (d he0) (p (d he1) 2)), (p (d he0) 3), (m (m (d hc1) (d ha1)) (d hs)),
                (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
                (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)), (d hc0),
                (m (d hc0) (d ha0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)),
                (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
              (m (d he1) (d ha1)), (m (d he0) (d ha0)), (m (d he0) (p (d ha0) 2)),
              (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (p (d he0) 2) (d ha0)), (m (m (d hc1) (d he0)) (d ha0)),
              (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (d hc0), (m (d hc0) (d ha0)),
              (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (d hc1)),
              (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (d hc0) (d hc1)) (d he1)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
              (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
        · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he0) (p (d ha1) 2)),
            (m (m (d he0) (d ha0)) (d hs)), (m (m (d he0) (d he1)) (d ha1)),
            (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
            (m (m (d hc1) (d ha1)) (d hs)), (m (d hc1) (d ha0)),
            (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (m (d hc1) (d he0)),
            (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
            (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d ha0)) (d hs)), (m (d hc0) (d he1)),
            (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d hc1)) (d ha0)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
            (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 3),
              (p (d ha0) 4), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
              (m (m (p (d he1) 2) (d ha0)) (d ha1)), (m (d he0) (p (d he1) 2)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3), (m (m (d hc1) (d he0)) (d ha0)),
              (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (p (d hc1) 2) (d ha1)),
              (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
              (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (d he1)),
              (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
          · rcases le_total A (1/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1)
                  2)),
                (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (p (d he0) 2),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (d ha0)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
            · linarith [(p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
                (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)),
                (m (p (d he1) 2) (p (d ha1) 2)), (p (d he1) 3), (p (d he0) 2),
                (m (p (d he0) 2) (d ha0)), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (m (d hc1) (d he0)) (d ha0)),
                (p (d hc1) 2), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 3)),
                (m (d hc0) (p (d ha0) 3)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                (m (d hc0) (p (d he1) 3)), (m (d hc0) (p (d he0) 2)), (m (d hc0) (p (d he0) 3)),
                (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (p (d ha1) 2)), (m (m (p (d hc0) 2) (d he1)) (d ha1))]
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (1/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)),
                (m (d he1) (p (d ha1) 2)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
                (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                (m (m (d hc1) (d he0)) (d ha0)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0),
                (m (d hc0) (d ha1)), (m (d hc0) (p (d he1) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
            · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
                (d he1), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                (m (d hc1) (p (d ha0) 3)), (m (p (d hc1) 2) (d ha0)),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (p (d hc1) 3), (m (d hc0) (p (d ha1) 2)),
                (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (d hc0) (d he1)),
                (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
                (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d he1)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (d hc0) (p (d hc1) 3)),
                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (m (p (d hc0) 2) (d hc1)) (d ha1)), (p (d hc0) 4)]
          · rcases le_total A (1/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)),
                (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (p (d he0) 2),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (m (m (d hc1) (d he1)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                (d hc0), (m (d hc0) (d ha1)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (p (d hc0) 2), (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (3/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
                    (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)),
                    (m (m (p (d he1) 2) (d ha0)) (d ha1)), (p (d he1) 3), (m (p (d he1) 3) (d ha0)),
                    (p (d he0) 2), (m (p (d he0) 2) (d ha0)), (p (d he0) 3),
                    (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                    (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                    (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                    (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (p (d hc0) 3)]
                · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                    (m (d he1) (p (d ha1) 2)), (d he0), (m (d he0) (d ha0)),
                    (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                    (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                    (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                    (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                    (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · rcases le_total E (7/8) with he1 | he0
                · rcases le_total A (3/8) with ha1 | ha0
                  · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1)
                        2)),
                      (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (p (d he0) 2),
                      (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                      (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                      (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3)]
                  · linarith [(p (d ha1) 2), (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)),
                      (p (d he1) 3), (m (d he0) (p (d ha0) 2)),
                      (m (m (d he0) (d he1)) (p (d ha1) 2)), (p (d he0) 2),
                      (m (p (d he0) 2) (d ha0)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                      (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                      (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he0)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (p (d hc1) 3),
                      (m (p (d hc1) 3) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                      (m (d hc0) (p (d he1) 2)), (m (p (d hc0) 2) (d ha1)),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                    (m (d he1) (p (d ha1) 2)), (d he0), (m (d he0) (d ha0)),
                    (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                    (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                    (p (d hc1) 2), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                    (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                    (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                    (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)),
                    (p (d hc0) 3)]
      · rcases le_total C (1/4) with hc1 | hc0
        · linarith [(p (d ha0) 2), (m (p (d he1) 2) (p (d ha1) 2)), (m (p (d he1) 3) (d ha1)),
            (m (d he0) (d ha0)), (m (d he0) (p (d ha0) 2)), (m (d he0) (p (d he1) 3)),
            (m (p (d he0) 2) (d ha0)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
            (m (m (p (d he0) 2) (d he1)) (d ha0)), (m (p (d he0) 3) (d ha1)), (p (d he0) 4),
            (m (d hc1) (p (d ha1) 2)), (m (m (d hc1) (d he0)) (d ha0)), (m (d hc1) (p (d he0) 2)),
            (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (m (d hc1) (p (d he0) 2)) (d he1)),
            (m (d hc0) (p (d ha0) 2)), (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
            (m (d hc0) (p (d he1) 3)), (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
            (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · rcases le_total C (3/8) with hc1 | hc0
              · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                  (m (d he0) (d ha0)), (m (d he0) (p (d he1) 2)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
                  (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                  (m (m (d hc1) (d ha0)) (d ha1)), (m (d hc1) (d he0)),
                  (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d he0)),
                  (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d
                    ha0)),
                  (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                  (m (p (d hc0) 2) (d ha1))]
              · rcases le_total E (5/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                    (p (d he1) 2), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                    (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                    (d hc1), (m (d hc1) (d ha0)), (m (m (d hc1) (d he0)) (d ha0)),
                    (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                    (m (d hc0) (p (d ha1) 2)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                    (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
                · rcases le_total A (5/8) with ha1 | ha0
                  · linarith [(p (d ha1) 3), (p (d ha0) 3), (d he1), (m (d he1) (d ha1)),
                      (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                      (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
                      (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (d ha0)),
                      (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (p (d ha0) 2)) (d ha1)),
                      (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                      (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                      (m (d hc0) (p (d ha1) 3)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                      (m (d hc0) (p (d hc1) 3)), (m (p (d hc0) 2) (d ha1)),
                      (m (p (d hc0) 2) (p (d ha1) 2)), (p (d hc0) 4)]
                  · linarith [(d ha0), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                      (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                      (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                      (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                      (p (d hc1) 2), (m (m (p (d hc1) 2) (d he1)) (d ha1)),
                      (m (p (d hc1) 2) (d he0)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1))]
            · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (d ha1)), (p (d he1) 2),
                (m (d he0) (d ha0)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1),
                (m (d hc1) (d ha0)), (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d he0)),
                (m (d hc0) (p (d ha1) 2)), (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (d hc1)),
                (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · rcases le_total C (3/8) with hc1 | hc0
              · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha0) 2)),
                  (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (m (d he0) (d ha0)),
                  (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                  (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                  (m (m (d hc1) (d ha0)) (d ha1)), (m (d hc1) (d he0)),
                  (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d ha1)),
                  (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d he1) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d
                    ha0)),
                  (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
              · rcases le_total E (7/8) with he1 | he0
                · rcases le_total A (5/8) with ha1 | ha0
                  · rcases le_total C (7/16) with hc1 | hc0
                    · linarith [(p (d ha1) 3), (p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3),
                        (m (p (d ha0) 3) (d ha1)), (m (d he1) (p (d ha1) 2)),
                        (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (m (d he0) (p (d ha0) 2)),
                        (p (d he0) 2), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                        (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                        (m (m (d hc1) (d ha0)) (d ha1)), (m (d hc1) (d he0)),
                        (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)),
                        (p (d hc1) 2), (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0)
                          2)),
                        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
                    · rcases le_total E (13/16) with he1 | he0
                      · rcases le_total A (9/16) with ha1 | ha0
                        · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3),
                            (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                            (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                            (p (d he0) 2), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                            (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                            (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                            (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he0)),
                            (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he1)) (d ha1)),
                            (m (d hc0) (p (d he1) 2)), (m (p (d hc0) 2) (d ha1)),
                            (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                            (m (m (p (d hc0) 2) (d he1)) (d ha1)),
                            (m (m (p (d hc0) 2) (d he0)) (d he1)), (p (d hc0) 3),
                            (m (p (d hc0) 3) (d ha0))]
                        · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                            (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                            (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                            (p (d he0) 2), (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (d hc1),
                            (m (d hc1) (d ha0)), (m (d hc1) (d he0)),
                            (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (p (d he0) 2)) (d ha0)),
                            (p (d hc1) 2), (m (m (p (d hc1) 2) (d he1)) (d ha1)),
                            (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
                            (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d hc1)) (d ha0)),
                            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                            (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
                      · linarith [(p (d ha1) 4), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)), (d he0),
                          (m (d he0) (d ha0)), (m (m (d he0) (d ha0)) (d ha1)),
                          (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                          (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                          (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                          (m (m (d hc1) (p (d ha0) 2)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                          (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha1)),
                          (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                          (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d ha1) 3)),
                          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1))]
                  · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)), (p (d he0) 2),
                      (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                      (m (m (d hc1) (d ha0)) (d ha1)), (m (d hc1) (d he0)),
                      (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                      (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                      (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1))]
                · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (m (d he1) (p (d ha1) 2)),
                    (m (d he1) (p (d ha0) 2)), (d he0), (m (m (d he0) (d ha0)) (d ha1)),
                    (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                    (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                    (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                    (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                    (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
            · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d
                  ha1)),
                (d he0), (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                (m (d hc1) (d he0)), (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d he0)),
                (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1))]
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d hs) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (m (p (d ha0) 2) (d hs)),
        (p (d ha0) 4), (d he1), (m (d he1) (d ha0)), (m (m (d he0) (d ha0)) (d hs)),
        (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (d he1)),
        (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
        (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d ha0) 3)),
        (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (m (p (d hc1) 2) (d ha1)) (d hs)),
        (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d ha0)) (p (d ha1) 2)),
        (m (m (d hc0) (p (d ha0) 2)) (d hs)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
        (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
        (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)), (m (d ha0) (p (d hs) 3)),
              (d he1), (m (d he1) (d ha1)), (p (d he1) 2), (m (d he0) (p (d he1) 2)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
              (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (d hc0), (m (d hc0) (d ha1)),
              (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
              (m (p (d hc0) 3) (d ha0))]
          · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
              (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (p (d he0) 2),
              (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
              (m (m (d hc1) (d he1)) (d ha1)), (d hc0), (m (d hc0) (d ha1)),
              (m (m (d hc0) (d ha0)) (d ha1)), (m (m (d hc0) (d he0)) (d ha1)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
              (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
              (m (m (p (d hc0) 2) (d he0)) (d ha0)), (m (p (d hc0) 3) (d ha0))]
        · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
            (m (m (d he0) (d ha0)) (p (d hs) 2)), (m (d he0) (p (d he1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
            (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d ha0)) (d hs)),
            (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)),
            (m (p (d hc1) 2) (d ha0)), (d hc0), (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d
              ha1)),
            (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
            (p (d hc0) 2), (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · rcases le_total C (5/8) with hc1 | hc0
              · rcases le_total E (5/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)),
                    (m (d ha0) (p (d hs) 2)), (m (d ha0) (p (d hs) 3)), (p (d ha0) 3), (d he1),
                    (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                    (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
                    (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)),
                    (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                    (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                    (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                · rcases le_total A (5/8) with ha1 | ha0
                  · rcases le_total C (9/16) with hc1 | hc0
                    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)),
                        (p (d ha0) 4), (d he1), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)),
                        (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                        (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
                        (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (p (d ha0) 3)),
                        (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                        (p (d hc1) 3), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                        (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (d hc0) (d he1)),
                        (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d he1)),
                        (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                        (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                    · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)),
                        (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                        (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
                        (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                        (m (m (d hc1) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                        (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                        (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0)
                          2)),
                        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                        (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                  · rcases le_total C (9/16) with hc1 | hc0
                    · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he1),
                        (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                        (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                        (m (d he0) (p (d he1) 2)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                        (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                        (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (d he1)),
                        (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                        (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1))]
                    · rcases le_total E (11/16) with he1 | he0
                      · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                          (d he1), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                          (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                          (m (d he0) (p (d he1) 2)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                          (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                          (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                          (m (d hc0) (d ha1)), (m (d hc0) (p (d he1) 2)),
                          (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                          (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                      · rcases le_total A (11/16) with ha1 | ha0
                        · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                            (d he1), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                            (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                            (m (d he0) (p (d he1) 2)), (m (p (d he0) 3) (d ha1)),
                            (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)),
                            (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he0)),
                            (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                            (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                            (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                            (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                        · linarith [(p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                            (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                            (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 3),
                            (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                            (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)),
                            (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                            (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                            (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                            (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                            (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · rcases le_total E (5/8) with he1 | he0
                · linarith [(p (d hs) 2), (p (d ha1) 2), (m (d ha0) (d hs)),
                    (m (d ha0) (p (d hs) 2)), (p (d ha0) 2), (d he1), (p (d he1) 2),
                    (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
                    (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                    (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (d hc0), (m (d hc0) (d ha1)),
                    (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                    (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                    (p (d hc0) 3)]
                · rcases le_total A (5/8) with ha1 | ha0
                  · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 2)),
                      (m (d ha0) (p (d hs) 3)), (d he1), (m (d he1) (d ha1)),
                      (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                      (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (d hc0),
                      (m (d hc0) (d ha1)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (d he1),
                      (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                      (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                      (m (d hc1) (p (d ha1) 3)), (m (m (d hc1) (d ha0)) (p (d hs) 2)),
                      (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)),
                      (m (m (p (d hc1) 2) (d ha0)) (d hs)), (m (p (d hc1) 3) (d hs)),
                      (m (p (d hc1) 3) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                      (m (d hc0) (p (d he1) 2)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                      (m (m (p (d hc0) 2) (d ha1)) (d hs)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d hs)), (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(d ha0), (m (d ha0) (d hs)), (p (d ha0) 2), (d he1), (p (d he1) 2),
                  (m (p (d he1) 2) (d ha1)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                  (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1),
                  (m (d hc1) (d hs)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                  (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (m (m (d hc1) (d he0)) (d ha0)),
                  (p (d hc1) 2), (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)),
                  (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
              · linarith [(m (d ha0) (d hs)), (p (d ha0) 2), (m (p (d ha0) 2) (d hs)), (p (d ha0)
                    3),
                  (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                  (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                  (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (d hc1) (d ha0)) (d hs)),
                  (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (p (d ha0) 2)) (d ha1)),
                  (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)),
                  (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2), (m (p (d hc1) 2) (d hs)),
                  (m (m (p (d hc1) 2) (d ha1)) (d hs)), (m (p (d hc1) 2) (d ha0)),
                  (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                  (m (d hc0) (p (d ha1) 3)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                  (m (p (d hc0) 2) (p (d ha1) 2)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · rcases le_total C (5/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · rcases le_total A (5/8) with ha1 | ha0
                  · rcases le_total C (9/16) with hc1 | hc0
                    · rcases le_total E (13/16) with he1 | he0
                      · rcases le_total A (9/16) with ha1 | ha0
                        · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)),
                            (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                            (p (d he0) 2), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                            (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                            (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                            (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (p (d hc1) 3) (d ha1)),
                            (m (d hc0) (d ha1)), (m (d hc0) (p (d he1) 2)),
                            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                            (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                            (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                        · rcases le_total C (17/32) with hc1 | hc0
                          · rcases le_total E (25/32) with he1 | he0
                            · linarith [(p (d ha1) 3), (p (d ha0) 3), (m (d he1) (d ha1)),
                                (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                                (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                                (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                                (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)),
                                (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                                (m (d hc0) (p (d ha1) 2)), (m (d hc0) (d he1)),
                                (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                                (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                                (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
                            · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                                (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                                (m (d he0) (d ha0)), (m (d he0) (p (d ha0) 2)), (p (d he0) 2),
                                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                                (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                                (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)),
                                (p (d hc1) 2), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                                (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                                (m (d hc0) (p (d ha1) 2)), (m (d hc0) (d he1)),
                                (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                                (p (d hc0) 3)]
                          · rcases le_total E (25/32) with he1 | he0
                            · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)),
                                (p (d ha0) 4), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)),
                                (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                                (m (m (p (d he1) 2) (d ha0)) (d ha1)), (m (d he0) (p (d he1) 2)),
                                (m (m (d he0) (p (d he1) 2)) (d ha1)), (p (d he0) 3),
                                (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)),
                                (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (p (d hc1) 2) (d ha0)),
                                (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                                (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                                (m (d hc0) (p (d he1) 2)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                                (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                            · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)),
                                (p (d ha0) 4), (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)),
                                (m (m (p (d he1) 2) (d ha0)) (d ha1)), (m (d he0) (p (d ha0) 2)),
                                (p (d he0) 2), (m (p (d he0) 2) (d ha0)), (p (d he0) 3),
                                (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                                (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d ha0)),
                                (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                                (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                                (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d he0)) (p (d ha1) 2)),
                                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                      · rcases le_total A (9/16) with ha1 | ha0
                        · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)),
                            (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)), (d he0),
                            (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (p (d he0) 3),
                            (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                            (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                            (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (p (d hc1) 3) (d ha1)),
                            (m (d hc0) (d ha1)), (m (d hc0) (p (d he0) 2)),
                            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                            (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                            (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                        · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                            (m (d he1) (p (d ha1) 2)), (d he0), (m (d he0) (d ha0)),
                            (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                            (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                            (m (d hc1) (d ha0)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                            (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he0)),
                            (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d he0) 2)),
                            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (p (d hc0) 2) (d ha1)),
                            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                            (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                    · rcases le_total E (13/16) with he1 | he0
                      · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)),
                          (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                          (p (d he1) 3), (p (d he0) 2), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
                          (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
                          (d hc0), (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d ha1)),
                          (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
                          (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                          (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                          (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                      · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (p (d ha1) 2)),
                          (m (p (d he1) 2) (d ha1)), (d he0), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                          (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (p (d he0) 3),
                          (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                          (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                          (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                          (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                  · rcases le_total C (9/16) with hc1 | hc0
                    · rcases le_total E (13/16) with he1 | he0
                      · rcases le_total A (11/16) with ha1 | ha0
                        · rcases le_total C (17/32) with hc1 | hc0
                          · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)),
                              (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)),
                              (p (d he0) 2), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                              (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                              (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he0)),
                              (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                              (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d he1) 2)),
                              (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                              (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                              (p (d hc0) 3)]
                          · linarith [(p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3),
                              (m (p (d ha0) 3) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
                              (p (d he1) 3), (m (p (d he1) 3) (d ha1)), (m (d he0) (p (d ha0) 2)),
                              (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                              (m (p (d he0) 2) (d ha0)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                              (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                              (m (m (d hc1) (d he0)) (d ha0)), (m (d hc1) (p (d he0) 2)),
                              (p (d hc1) 2), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                              (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
                              (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                              (m (m (p (d hc0) 2) (d he1)) (d ha1)), (p (d hc0) 3)]
                        · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (p (d he1)
                              2),
                            (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)), (p (d he0) 2),
                            (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                            (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                            (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he0)),
                            (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                            (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                            (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                            (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                            (p (d hc0) 3)]
                      · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)),
                          (m (p (d he1) 2) (d ha1)), (d he0), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                          (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (p (d he0) 3),
                          (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                          (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                          (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                          (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                          (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                          (p (d hc0) 3)]
                    · rcases le_total E (13/16) with he1 | he0
                      · rcases le_total A (11/16) with ha1 | ha0
                        · rcases le_total C (19/32) with hc1 | hc0
                          · rcases le_total E (25/32) with he1 | he0
                            · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                                (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                                (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha0)),
                                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                                (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                                (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                                (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                                (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                                (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                                (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                            · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he0),
                                (m (d he0) (d ha0)), (m (m (d he0) (d ha0)) (d ha1)),
                                (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                                (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                                (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)),
                                (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                                (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (p (d hc1) 3) (d ha1)),
                                (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
                                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                                (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                          · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3),
                              (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                              (p (d he1) 3), (m (d he0) (p (d ha0) 2)),
                              (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (p (d he0) 3),
                              (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                              (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                              (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                              (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                              (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                              (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                              (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                        · linarith [(p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                            (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)),
                            (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (p (d he0) 3),
                            (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                            (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)),
                            (m (m (d hc1) (p (d he0) 2)) (d ha0)), (p (d hc1) 2),
                            (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he0)),
                            (m (m (p (d hc1) 2) (d he0)) (d ha0)), (p (d hc1) 3),
                            (m (d hc0) (p (d he1) 2)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                            (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                      · linarith [(p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3),
                          (m (p (d ha0) 3) (d ha1)), (d he0), (m (d he0) (d ha0)),
                          (m (m (d he0) (d ha0)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                          (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (p (d he0) 3),
                          (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                          (m (m (d hc1) (p (d ha0) 2)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                          (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                          (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                          (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d ha1) 3)),
                          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                          (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                · rcases le_total A (5/8) with ha1 | ha0
                  · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                      (m (d he1) (p (d ha1) 2)), (m (d he1) (p (d ha0) 2)), (d he0),
                      (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                      (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                      (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                      (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                      (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                      (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (d he1) (p (d ha0) 2)), (d he0),
                      (m (d he0) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                      (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                      (m (d hc1) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                      (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                      (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                      (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
              · rcases le_total E (7/8) with he1 | he0
                · rcases le_total A (5/8) with ha1 | ha0
                  · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1)
                        2)),
                      (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (p (d he0) 2),
                      (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                      (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · rcases le_total C (11/16) with hc1 | hc0
                    · linarith [(p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
                        (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (p (d ha1) 2)),
                        (m (p (d he1) 3) (d ha1)), (p (d he1) 4), (p (d he0) 2),
                        (m (p (d he0) 2) (d ha0)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
                        (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (p (d he0) 3) (d he1)),
                        (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d ha0) 3)),
                        (m (m (d hc1) (d he0)) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                        (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                        (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                        (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                        (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                    · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                        (m (p (d he1) 2) (d ha1)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                        (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                        (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                        (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                        (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                        (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (d he1) (p (d ha0) 2)), (d he0),
                    (m (d he0) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                    (m (p (d he0) 2) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                    (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                    (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                    (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                    (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                    (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha0) 2)),
                  (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)),
                  (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                  (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0)
                    2)),
                  (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (d he0)) (d he1)), (p (d hc1) 2),
                  (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                  (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                  (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 3)]
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
                    (m (d he1) (p (d ha0) 2)), (m (p (d he1) 2) (p (d ha1) 2)),
                    (m (p (d he1) 3) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2),
                    (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                    (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                    (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (p (d hc1) 3) (d ha1)),
                    (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (p (d ha1) 2)),
                    (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha1))]
                · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (m (d he1) (p (d ha0) 2)),
                    (d he0), (m (d he0) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                    (p (d he0) 2), (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)),
                    (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2),
                    (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                    (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                    (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)),
                    (p (d hc0) 3)]
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 3)),
              (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4), (d he1), (m (d he1) (p (d ha1) 2)),
              (m (d he1) (p (d ha0) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
              (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (m (p (d he0) 2) (d he1)) (d ha0)), (m (p (d he0) 3) (d ha1)),
              (m (d hc1) (p (d ha1) 3)), (m (d hc1) (p (d ha0) 3)),
              (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (d hc0) (d ha1)),
              (m (m (d hc0) (d ha0)) (d ha1)), (m (m (d hc0) (d he0)) (d ha1)),
              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
              (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
              (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)), (m (d ha0) (p (d hs) 3)),
                (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (p (d he0) 2),
                (m (p (d he0) 2) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d ha0)) (d hs)), (m (d hc1) (p (d ha0)
                  2)),
                (d hc0), (m (d hc0) (d ha1)), (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d hs) 3)),
                (p (d ha0) 3), (m (d he1) (p (d ha1) 3)), (m (m (d he1) (d ha0)) (d hs)),
                (m (d he1) (p (d ha0) 3)), (p (d he1) 3), (m (p (d he1) 3) (d ha0)),
                (m (p (d he0) 2) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                (m (m (d hc1) (d ha0)) (d hs)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d ha0)
                  3)),
                (m (m (d hc1) (p (d he1) 2)) (d ha0)), (m (p (d hc1) 3) (d ha0)),
                (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (p (d ha1) 2)),
                (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)), (p (d hc0) 2),
                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 2 at λ = lamc / 10, on the side C ≤ E (47 boxes). -/
private theorem r2_lo_right (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : C ≤ E) :
    row2 1 C E A + psiDot (lamc / 10) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
  simp only [row2, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4), (d he1),
        (m (d he1) (d ha1)), (m (m (d he1) (p (d ha1) 2)) (d hs)), (m (d he0) (p (d ha1) 3)),
        (m (d he0) (p (d ha0) 3)), (m (m (d he0) (d he1)) (d ha1)),
        (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
        (m (m (d hc1) (d ha0)) (p (d hs) 2)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)),
        (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (p (d hc1) 3) (d ha1)), (m (d hc0) (p (d ha1) 2)),
        (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 3)), (m (d hc0) (d he1)),
        (m (m (d hc0) (d he1)) (p (d ha0) 2)), (m (d hc0) (p (d he1) 2)),
        (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (1/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (d he1), (m (d he1) (d ha1)),
              (m (d he1) (p (d ha1) 2)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
              (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
              (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (m (d hc1) (d he0)) (d ha0)),
              (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
              (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)), (m (m (d hc0) (d he1)) (d ha0)),
              (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (m (p (d hc0) 2) (d ha1))]
          · rcases le_total A (1/4) with ha1 | ha0
            · rcases le_total C (1/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                    (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                    (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)), (p (d he0) 3),
                    (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
                    (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                    (m (m (d hc0) (d he1)) (d ha0)), (m (d hc0) (p (d he1) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1))]
                · rcases le_total A (1/8) with ha1 | ha0
                  · rcases le_total C (1/16) with hc1 | hc0
                    · rcases le_total E (15/16) with he1 | he0
                      · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                          (d he1), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                          (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                          (m (d he0) (p (d he1) 2)), (m (p (d he0) 3) (d ha1)),
                          (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                          (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                          (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                          (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                          (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
                      · rcases le_total A (1/16) with ha1 | ha0
                        · rcases le_total C (1/32) with hc1 | hc0
                          · rcases le_total E (31/32) with he1 | he0
                            · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                                (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                                (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 3),
                                (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                                (p (d hc1) 2), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                                (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                                (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                                (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                                (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                                (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
                            · linarith [(p (d ha1) 3), (p (d ha0) 3), (m (d he1) (p (d ha1) 2)),
                                (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)),
                                (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                                (p (d he0) 2), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                                (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he1)) (d ha1)),
                                (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                                (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
                                (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                                (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                                (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
                          · linarith [(p (d ha1) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)),
                              (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (p (d he1) 3),
                              (m (p (d he1) 3) (d ha0)), (p (d he0) 2), (m (p (d he0) 2) (d ha0)),
                              (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                              (m (m (d hc1) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                              (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                              (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                              (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                              (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
                        · rcases le_total C (1/32) with hc1 | hc0
                          · rcases le_total E (31/32) with he1 | he0
                            · linarith [(p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                                (m (p (d he1) 2) (d ha1)), (m (d he0) (p (d ha0) 2)), (p (d he0) 2),
                                (m (p (d he0) 2) (d ha0)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
                                (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                                (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)),
                                (p (d hc1) 2), (m (p (d hc1) 2) (d ha0)),
                                (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                                (m (m (d hc0) (d he1)) (d ha1)), (m (d hc0) (p (d he1) 2)),
                                (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (p (d hc0) 2) (d ha1)),
                                (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                            · linarith [(p (d ha0) 2), (m (d he1) (p (d ha1) 2)),
                                (m (p (d he1) 2) (d ha1)), (d he0), (m (d he0) (d ha0)),
                                (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (p (d he0) 3),
                                (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                                (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                                (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                                (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                                (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                                (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                                (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                                (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
                          · rcases le_total E (31/32) with he1 | he0
                            · linarith [(p (d ha1) 2), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                                (m (p (d he1) 2) (d ha1)), (m (m (p (d he1) 2) (d ha0)) (d ha1)),
                                (m (d he0) (p (d ha0) 2)), (p (d he0) 2), (p (d he0) 3),
                                (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                                (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                                (m (p (d hc1) 2) (d ha0)), (m (p (d hc1) 2) (d he0)),
                                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                                (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                                (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                            · linarith [(p (d ha1) 2), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)),
                                (m (p (d he1) 2) (d ha1)), (d he0), (m (d he0) (d ha0)),
                                (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (p (d he0) 3),
                                (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                                (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                                (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he0) 2)),
                                (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                                (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                                (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                    · rcases le_total E (15/16) with he1 | he0
                      · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (d ha1)),
                          (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                          (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 3),
                          (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
                          (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                          (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                          (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
                      · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)),
                          (p (d ha0) 3), (p (d ha0) 4), (m (d he1) (p (d ha1) 2)),
                          (m (p (d he1) 2) (d ha1)), (m (m (p (d he1) 2) (d ha0)) (d ha1)),
                          (p (d he1) 3), (p (d he0) 2), (m (p (d he0) 2) (d ha0)), (p (d he0) 3),
                          (m (p (d he0) 3) (d ha1)), (d hc0), (m (d hc0) (d ha1)),
                          (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d he1)) (d ha0)),
                          (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                          (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                          (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                          (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
                  · rcases le_total C (1/16) with hc1 | hc0
                    · rcases le_total E (15/16) with he1 | he0
                      · linarith [(p (d ha0) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)),
                          (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)),
                          (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 3),
                          (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                          (m (m (d hc1) (d ha0)) (d ha1)), (m (d hc1) (d he0)),
                          (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d ha1)),
                          (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                          (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                          (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                          (p (d hc0) 3)]
                      · rcases le_total A (3/16) with ha1 | ha0
                        · linarith [(p (d ha0) 2), (m (p (d he1) 2) (p (d ha1) 2)), (p (d he1) 3),
                            (m (p (d he1) 3) (d ha1)), (p (d he1) 4), (m (d he0) (d ha0)),
                            (p (d he0) 2), (m (p (d he0) 2) (d ha0)),
                            (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                            (m (p (d he0) 3) (d ha1)), (m (p (d he0) 3) (d he1)),
                            (m (d hc1) (d ha0)), (m (m (d hc1) (d he0)) (d ha0)),
                            (m (d hc1) (p (d he0) 2)), (m (m (d hc1) (p (d he0) 2)) (d he1)),
                            (p (d hc1) 2), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                            (m (p (d hc1) 2) (d he0)), (p (d hc1) 3), (m (p (d hc1) 3) (d ha1)),
                            (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (p (d he1) 3)),
                            (m (d hc0) (p (d hc1) 3)), (m (p (d hc0) 2) (p (d ha1) 2)),
                            (m (m (p (d hc0) 2) (d he1)) (d ha1)), (m (p (d hc0) 3) (d ha1)),
                            (p (d hc0) 4)]
                        · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (p (d he1)
                              2),
                            (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)), (p (d he0) 2),
                            (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                            (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                            (m (d hc1) (d he0)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                            (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                            (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                            (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                            (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                            (p (d hc0) 3)]
                    · rcases le_total E (15/16) with he1 | he0
                      · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (m (d he1) (d ha1)),
                          (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                          (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                          (m (d he0) (p (d he1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                          (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                          (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                          (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                          (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                          (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
                          (m (m (d hc0) (p (d he1) 2)) (d ha1)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                          (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
                      · rcases le_total A (3/16) with ha1 | ha0
                        · linarith [(p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3),
                            (m (p (d ha0) 3) (d ha1)), (m (p (d he1) 2) (d ha1)),
                            (m (p (d he1) 2) (p (d ha1) 2)), (p (d he1) 3),
                            (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                            (p (d he0) 2), (m (p (d he0) 2) (d ha0)), (p (d he0) 3),
                            (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                            (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d ha0)),
                            (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                            (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                            (m (m (d hc0) (p (d he1) 2)) (d ha1)), (p (d hc0) 2),
                            (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
                            (m (p (d hc0) 2) (d he0)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                        · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (p (d he1)
                              2),
                            (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)), (p (d he0) 2),
                            (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                            (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                            (m (d hc1) (d he0)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                            (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                            (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                            (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                            (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                            (p (d hc0) 3)]
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                    (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                    (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                    (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                    (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                    (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                    (m (p (d hc0) 2) (d he0))]
                · rcases le_total A (1/8) with ha1 | ha0
                  · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1)
                        2)),
                      (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (p (d he0) 2),
                      (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d he1)) (d ha1)),
                      (m (m (p (d hc1) 2) (d he1)) (d ha1)), (d hc0), (m (d hc0) (d ha1)),
                      (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                      (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0))]
                  · rcases le_total C (3/16) with hc1 | hc0
                    · rcases le_total E (15/16) with he1 | he0
                      · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                          (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                          (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                          (m (d he0) (p (d he1) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                          (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                          (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                          (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                          (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                          (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                      · linarith [(p (d ha1) 3), (p (d ha0) 3), (m (d he1) (p (d ha1) 2)),
                          (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)),
                          (m (d he0) (p (d ha0) 2)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                          (p (d he0) 2), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                          (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                          (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                          (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                          (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                    · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3),
                        (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                        (p (d he1) 3), (m (p (d he1) 3) (d ha0)), (p (d he0) 2),
                        (m (p (d he0) 2) (d ha0)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
                        (p (d he0) 3), (m (m (d hc1) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d
                          ha1)),
                        (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                        (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                        (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
            · rcases le_total C (1/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(d ha0), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                    (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                    (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                    (d hc1), (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d ha1)),
                    (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d ha0) 2)),
                    (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
                    (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
                · linarith [(d ha0), (p (d ha0) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                    (p (d he1) 3), (m (d he0) (d ha0)), (m (m (d he0) (d ha0)) (d ha1)),
                    (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (p (d he0) 3),
                    (m (p (d he0) 3) (d ha1)), (d hc1), (m (m (d hc1) (d ha0)) (d ha1)),
                    (m (d hc1) (d he0)), (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d ha1)),
                    (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha0) 2)), (m (d hc0) (p (d he1) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
                    (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha0) 2), (d he1), (m (d he1) (d ha1)),
                    (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                    (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)), (p (d he0) 3),
                    (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (m (d hc1) (d he0)) (d ha0)),
                    (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
                    (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
                    (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1))]
                · rcases le_total A (3/8) with ha1 | ha0
                  · linarith [(p (d ha0) 2), (m (p (d he1) 2) (d ha1)),
                      (m (p (d he1) 2) (p (d ha1) 2)), (p (d he1) 3), (m (d he0) (d ha0)),
                      (p (d he0) 2), (m (p (d he0) 2) (d ha0)),
                      (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                      (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d ha0)),
                      (m (p (d hc1) 2) (d he0)), (p (d hc1) 3),
                      (m (m (d hc0) (p (d he1) 2)) (d ha1)), (m (d hc0) (p (d he1) 3)),
                      (m (d hc0) (p (d he0) 2)), (m (d hc0) (p (d he0) 3)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                      (m (d hc0) (p (d hc1) 3)), (m (p (d hc0) 2) (p (d ha1) 2)),
                      (m (m (p (d hc0) 2) (d he1)) (d ha1)), (p (d hc0) 3), (p (d hc0) 4)]
                  · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)), (p (d he0) 2),
                      (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)), (m (d hc1) (d he0)),
                      (m (m (d hc1) (d he0)) (d ha0)), (m (p (d hc1) 2) (d he0)),
                      (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (d ha0)),
                      (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                      (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1))]
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (d he1), (m (d he1) (d ha1)),
              (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (m (d he0) (d he1)) (p (d ha1) 2)),
              (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
              (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
              (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
              (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0))]
          · rcases le_total A (1/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1)
                  2),
                (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (m (p (d he1) 3) (d ha0)),
                (m (d he0) (p (d he1) 3)), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (m (d hc1) (d he1)) (d ha1)),
                (m (m (p (d hc1) 2) (d he1)) (d ha1)), (d hc0), (m (d hc0) (d ha1)),
                (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d he0)),
                (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (3/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3), (d he1),
                    (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                    (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                    (m (d he0) (p (d he1) 2)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                    (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)),
                    (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                    (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                    (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                    (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                · rcases le_total A (3/8) with ha1 | ha0
                  · linarith [(p (d ha1) 3), (p (d ha0) 3), (m (d he1) (p (d ha1) 2)), (p (d he1)
                        2),
                      (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (m (p (d he1) 3) (d ha0)),
                      (p (d he0) 2), (m (p (d he0) 2) (d ha0)),
                      (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                      (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)),
                      (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (p (d hc1) 2) (d ha0)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                      (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
                      (m (d hc0) (p (d he0) 2)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · linarith [(d ha0), (p (d ha0) 2), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                      (m (p (d he1) 2) (d ha1)), (m (d he0) (d ha0)), (p (d he0) 2),
                      (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                      (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2), (m (p (d hc1) 2) (d he0)),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                      (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                      (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                      (p (d hc0) 3)]
              · linarith [(p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
                  (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)),
                  (m (m (p (d he1) 2) (d ha0)) (d ha1)), (p (d he1) 3), (m (p (d he1) 3) (d ha0)),
                  (m (d he0) (p (d he1) 3)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (p (d he0)
                    4),
                  (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d ha0) 3)),
                  (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (p (d hc1) 2) (d ha0)),
                  (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                  (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d ha0)) (p (d ha1) 2)),
                  (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                  (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (1/4) with hc1 | hc0
        · linarith [(d ha0), (p (d ha0) 2), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
            (m (d he0) (d ha0)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
            (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d he0)),
            (m (d hc1) (p (d he0) 2)), (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (d hc0) (d ha0)),
            (m (d hc0) (p (d ha0) 2)), (m (d hc0) (d he1)), (m (m (d hc0) (d he1)) (d ha0)),
            (m (d hc0) (p (d he1) 2)), (m (d hc0) (d hc1)), (m (m (d hc0) (d hc1)) (d ha0)),
            (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
            (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
            (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha0) 2), (d he1), (m (d he1) (d ha1)), (p (d he1) 2),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
              (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
              (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
              (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
              (m (d hc0) (d he1)), (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
              (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1))]
          · linarith [(p (d ha0) 2), (m (d he1) (p (d ha1) 3)), (m (d he1) (p (d ha0) 2)),
              (m (d he1) (p (d ha0) 3)), (m (p (d he1) 2) (d ha1)), (m (p (d he1) 2) (p (d ha1) 2)),
              (p (d he1) 3), (m (m (d he0) (d he1)) (p (d ha0) 2)),
              (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
              (m (d hc1) (d ha0)), (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
              (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (p (d hc1) 2) (d ha1)),
              (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d he1) 3)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (p (d he0) 3)),
              (m (m (d hc0) (d hc1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (d hc1)) (p (d he1) 2)),
              (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (m (p (d hc0) 2) (p (d he0) 2)), (m (p (d hc0) 3) (d ha1))]
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (m (d ha0) (d ha1)) (p (d hs) 2)),
        (m (d ha0) (p (d ha1) 3)), (m (p (d ha0) 2) (d hs)), (p (d ha0) 4), (d he1),
        (m (d he0) (p (d ha1) 2)), (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (d he1)),
        (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
        (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (p (d ha0) 2)),
        (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (d ha1)),
        (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (p (d ha0) 2)) (d hs)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)), (m (d ha0) (p (d hs) 3)),
              (d he1), (m (d he1) (d ha1)), (m (d he0) (p (d he1) 2)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
              (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (d hc0), (m (d hc0) (d ha1)),
              (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
              (m (p (d hc0) 3) (d ha0))]
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 3), (m (d he1) (d ha1)),
              (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (p (d he0) 2),
              (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
              (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he1)) (d ha1)),
              (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
              (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)),
              (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
              (m (p (d hc0) 3) (d ha0))]
        · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha1)), (p (d he1) 2),
            (m (m (d he0) (d ha0)) (p (d hs) 2)), (m (d he0) (p (d he1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)),
            (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d ha0)) (d hs)),
            (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)),
            (m (p (d hc1) 2) (d ha0)), (d hc0), (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d
              he0)),
            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (d hc1)) (p (d ha1) 2)), (p (d hc0) 2),
            (m (p (d hc0) 2) (d ha0)), (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 3), (p (d ha1) 4), (m (d ha0) (d hs)), (p (d ha0) 3),
              (m (p (d ha0) 3) (d ha1)), (d he1), (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)),
              (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (d hc1) (d ha0)) (d hs)),
              (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
              (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (p (d hc1) 2),
              (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
              (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(p (d ha1) 3), (p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3),
                  (m (p (d ha0) 3) (d ha1)), (m (d he1) (p (d ha0) 2)), (p (d he1) 2),
                  (m (p (d he1) 2) (d ha1)), (p (d he1) 3), (m (p (d he1) 3) (d ha0)),
                  (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                  (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                  (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d ha0)) (d ha1)),
                  (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (p (d hc1) 3) (d ha1)),
                  (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (p (d hc0) 2) (d ha1)),
                  (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
              · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                  (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                  (m (m (d he0) (d he1)) (p (d ha0) 2)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                  (p (d he0) 3), (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (p (d hc1)
                    2),
                  (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)), (m (d hc0) (d he0)),
                  (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                  (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                  (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
            · linarith [(p (d ha0) 2), (d he1), (m (d he1) (p (d ha0) 2)), (p (d he1) 2),
                (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d ha0)),
                (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                (m (p (d hc1) 2) (d he0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
                (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                (m (d hc0) (p (d hc1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · linarith [(p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (m (p (d ha0) 2) (d hs)),
            (p (d ha0) 4), (m (d he1) (p (d ha1) 2)), (m (d he1) (p (d ha1) 3)),
            (m (m (d he1) (d ha0)) (d hs)), (m (d he1) (p (d ha0) 3)), (p (d he1) 2),
            (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)),
            (m (d hc1) (p (d ha0) 2)), (m (d hc1) (p (d ha0) 3)), (m (p (d hc1) 2) (d ha0)),
            (m (d hc0) (p (d hs) 2)), (m (d hc0) (d ha1)), (m (m (d hc0) (d ha1)) (p (d hs) 2)),
            (m (m (d hc0) (d ha0)) (p (d ha1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
            (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1)),
            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
            (m (p (d hc0) 3) (d ha0))]

set_option maxHeartbeats 4000000 in
-- linarith checks many degree-4 certificates here; the default limit is too low.
/-- Row 3 at λ = lamc / 10, on the side C ≤ E (21 boxes). -/
private theorem r3_lo_right (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) (hs : C ≤ E) :
    row3 1 (lamc / 10) E A + psiDot (lamc / 10) C E A ≤ -1 / 1000 := by
  have hm : max (E - C) 0 = E - C := max_eq_left (by linarith)
  simp only [row3, psiDot, psiC, psiE, psiA, exoC, exoE, exoA, hm, lamc]
  rcases le_total C (1/2) with hc1 | hc0
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 3), (m (d ha0) (p (d hs) 2)), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 3),
        (p (d ha0) 4), (d he1), (m (m (d he1) (p (d ha1) 2)) (d hs)), (m (d he1) (d ha0)),
        (m (d he0) (p (d ha1) 2)), (m (d he0) (p (d ha1) 3)), (m (d he0) (p (d ha0) 3)),
        (m (m (d he0) (d he1)) (d ha1)), (m (m (d he0) (d he1)) (p (d ha1) 2)),
        (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
        (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)),
        (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)), (m (d hc0) (p (d ha1) 3)),
        (m (d hc0) (p (d ha0) 3)), (m (d hc0) (d he1)), (m (m (d hc0) (d he1)) (p (d ha0) 2)),
        (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2), (m (p (d hc0) 2) (d ha1))]
    · rcases le_total A (1/2) with ha1 | ha0
      · rcases le_total C (1/4) with hc1 | hc0
        · linarith [(p (d ha1) 3), (p (d ha0) 3), (m (d he1) (p (d ha1) 2)),
            (m (d he1) (p (d ha1) 3)), (m (d he1) (p (d ha0) 3)), (p (d he1) 2),
            (m (p (d he1) 2) (d ha1)), (m (m (p (d he1) 2) (d ha0)) (d ha1)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)), (p (d he0) 4),
            (m (d hc1) (d ha0)), (m (m (d hc1) (p (d ha0) 2)) (d ha1)),
            (m (m (d hc1) (d he0)) (d ha0)), (m (m (d hc1) (p (d he0) 2)) (d ha0)), (p (d hc1) 2),
            (m (p (d hc1) 2) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 2)),
            (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 3)), (m (d hc0) (p (d he1) 2)),
            (m (d hc0) (p (d he1) 3)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
            (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
            (m (p (d hc0) 2) (d ha1))]
        · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
            (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
            (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (d he0) (p (d he1) 2)),
            (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)),
            (m (p (d he0) 3) (d ha1)), (p (d he0) 4), (m (d hc1) (p (d ha0) 3)),
            (m (p (d hc1) 2) (d ha0)), (m (m (p (d hc1) 2) (d he0)) (d ha0)),
            (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d ha0)) (p (d ha1) 2)),
            (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he1) 2)) (d ha0)),
            (m (m (d hc0) (d he0)) (d ha1)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
            (m (m (d hc0) (d hc1)) (p (d he1) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
            (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)),
            (m (m (p (d hc0) 2) (d he0)) (d ha1)), (m (p (d hc0) 2) (p (d he0) 2)),
            (m (p (d hc0) 3) (d ha0))]
      · linarith [(p (d ha1) 4), (p (d ha0) 2), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
          (m (d he1) (p (d ha1) 3)), (m (d he1) (p (d ha0) 2)), (m (d he1) (p (d ha0) 3)),
          (m (p (d he1) 2) (d ha1)), (m (p (d he1) 3) (d ha0)),
          (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
          (m (d he0) (p (d he1) 3)), (m (p (d he0) 3) (d ha1)), (p (d he0) 4),
          (m (m (d hc1) (d ha0)) (d ha1)), (m (m (d hc1) (d he0)) (d ha0)),
          (m (m (d hc1) (p (d he0) 2)) (d ha0)), (m (p (d hc1) 2) (d ha1)),
          (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d ha1) 3)), (m (d hc0) (p (d ha0) 2)),
          (m (d hc0) (p (d ha0) 3)), (m (m (d hc0) (p (d he1) 2)) (d ha1)),
          (m (d hc0) (p (d he1) 3)), (m (d hc0) (p (d he0) 3)), (m (m (d hc0) (d hc1)) (d ha0)),
          (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (d hc1)) (d he1)),
          (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (d hc0) (p (d hc1) 2)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0))]
  · rcases le_total E (1/2) with he1 | he0
    · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (m (d ha0) (d ha1)) (p (d hs) 2)),
        (m (d ha0) (p (d ha1) 3)), (m (p (d ha0) 2) (d hs)), (p (d ha0) 4), (d he1),
        (m (d he1) (d ha0)), (m (m (d he0) (p (d ha0) 2)) (d hs)), (m (d he0) (d he1)),
        (m (m (d he0) (d he1)) (p (d ha1) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
        (m (d hc1) (p (d ha0) 2)), (m (m (m (d hc1) (d he1)) (d ha1)) (d hs)),
        (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (m (d hc1) (d he0)) (d he1)),
        (m (m (m (d hc1) (d he0)) (d he1)) (d ha1)), (m (p (d hc1) 2) (d he0)), (m (d hc0) (d ha1)),
        (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (p (d ha0) 2)) (d hs)),
        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
        (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (m (p (d hc0) 3) (d ha0))]
    · rcases le_total A (1/2) with ha1 | ha0
      · linarith [(p (d ha1) 2), (m (d ha0) (p (d hs) 2)), (m (d ha0) (p (d hs) 3)),
          (m (d he1) (d ha1)), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
          (m (m (p (d he1) 2) (d ha0)) (d ha1)), (m (d he0) (p (d he1) 2)),
          (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d he0) (p (d he1) 3)),
          (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
          (p (d he0) 4), (d hc0), (m (d hc0) (d ha1)), (m (m (d hc0) (d he0)) (d ha1)),
          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
          (m (p (d hc0) 3) (d ha0))]
      · rcases le_total C (3/4) with hc1 | hc0
        · rcases le_total E (3/4) with he1 | he0
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (m (d ha0) (d hs)), (d he1), (m (d he1) (p (d ha1) 2)),
                (p (d he1) 2), (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (d he0) (p (d he1) 2)),
                (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)),
                (m (d hc1) (d ha0)), (m (m (d hc1) (d ha0)) (d hs)), (m (d hc1) (p (d ha0) 2)),
                (m (d hc1) (d he1)), (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)),
                (m (p (d hc1) 2) (d hs)), (m (d hc0) (d ha1)), (m (d hc0) (p (d ha1) 2)),
                (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                (m (p (d hc0) 2) (d ha1)), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)), (p (d ha0) 2),
                (p (d ha0) 3), (d he1), (m (d he1) (p (d ha1) 2)), (p (d he1) 2),
                (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (m (d he0) (p (d he1) 2)) (d ha1)),
                (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)), (m (d hc1) (p (d ha0) 2)),
                (m (d hc1) (d he1)), (m (m (d hc1) (d he1)) (d ha1)),
                (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (p (d hc1) 2), (m (p (d hc1) 2) (d
                  he0)),
                (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (d hc0) (p (d hc1) 2)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d ha1) 3)), (p (d ha0) 4),
                (m (d he1) (p (d ha1) 2)), (m (p (d he1) 2) (d ha1)), (p (d he1) 3),
                (m (p (d he1) 3) (d ha1)), (m (d he0) (p (d he1) 3)), (m (p (d he0) 2) (d ha1)),
                (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3), (m (p (d he0) 3) (d ha1)),
                (p (d he0) 4), (m (d hc1) (p (d he1) 2)), (m (p (d hc1) 2) (d ha0)),
                (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (p (d hc1) 3) (d he0)),
                (m (d hc0) (p (d he1) 3)), (m (m (d hc0) (d he0)) (d ha1)),
                (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (p (d he0) 3)),
                (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d he1)),
                (m (d hc0) (p (d hc1) 3)), (m (p (d hc0) 2) (d ha1)),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (p (d hc0) 3), (m (p (d hc0) 3) (d he0)),
                (p (d hc0) 4)]
            · rcases le_total C (5/8) with hc1 | hc0
              · linarith [(d ha0), (p (d ha0) 2), (d he1), (m (d he1) (p (d ha0) 2)), (p (d he1) 2),
                  (m (p (d he1) 2) (d ha1)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                  (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)), (d hc1), (m (d hc1) (d
                    ha0)),
                  (m (d hc1) (p (d ha0) 2)), (m (m (d hc1) (d he0)) (d ha0)), (p (d hc1) 2),
                  (m (p (d hc1) 2) (d he0)), (m (d hc0) (p (d he1) 2)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                  (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)), (m (m (d hc0) (p (d hc1) 2)) (d
                    ha0)),
                  (m (p (d hc0) 2) (d ha1)), (p (d hc0) 3)]
              · linarith [(p (d ha1) 4), (p (d ha0) 3), (m (p (d ha0) 3) (d ha1)),
                  (m (d he1) (p (d ha0) 2)), (p (d he1) 2), (p (d he1) 3), (m (p (d he1) 3) (d
                    ha1)),
                  (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (m (d he0) (p (d he1) 2)) (d ha0)),
                  (m (p (d he0) 2) (p (d ha1) 2)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                  (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                  (m (m (d hc1) (d he0)) (p (d ha0) 2)), (p (d hc1) 2),
                  (m (m (p (d hc1) 2) (d ha0)) (d ha1)), (m (p (d hc1) 2) (d he0)),
                  (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (p (d ha1) 2)),
                  (m (d hc0) (p (d he1) 3)), (m (m (d hc0) (d he0)) (p (d ha1) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (d hc0) (p (d he0) 3)),
                  (m (m (d hc0) (d hc1)) (p (d ha0) 2)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
                  (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
        · rcases le_total E (3/4) with he1 | he0
          · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (d hs)), (m (d ha0) (p (d ha1) 3)),
              (p (d ha0) 3), (p (d ha0) 4), (d he1), (m (d he1) (d ha0)), (m (d he1) (p (d ha0) 2)),
              (p (d he1) 2), (m (m (d he0) (d he1)) (p (d ha0) 2)),
              (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (p (d he0) 3) (d ha1)),
              (m (d hc1) (p (d ha1) 3)), (m (d hc1) (p (d ha0) 3)), (m (d hc1) (d he1)),
              (m (m (m (d hc1) (d he0)) (d ha0)) (d hs)), (m (d hc0) (d ha1)),
              (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
              (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (m (d hc0) (p (d hc1) 2)) (d ha0)),
              (p (d hc0) 2), (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
              (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
          · rcases le_total A (3/4) with ha1 | ha0
            · linarith [(d ha1), (p (d ha1) 2), (m (d ha0) (p (d hs) 2)), (m (d ha0) (p (d hs) 3)),
                (m (d he1) (p (d ha1) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)), (p (d he0) 2),
                (m (p (d he0) 2) (d ha1)), (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                (m (p (d he0) 3) (d ha1)), (m (m (d hc1) (d ha0)) (d hs)), (m (d hc1) (p (d ha0)
                  2)),
                (d hc0), (m (d hc0) (d ha1)), (m (m (d hc0) (d ha0)) (d ha1)), (m (d hc0) (d he0)),
                (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                (m (p (d hc0) 3) (d ha0))]
            · rcases le_total C (7/8) with hc1 | hc0
              · rcases le_total E (7/8) with he1 | he0
                · linarith [(p (d ha1) 2), (p (d ha1) 3), (m (d ha0) (p (d hs) 3)),
                    (m (d he1) (p (d hs) 2)), (m (m (d he1) (d ha0)) (d hs)),
                    (m (d he1) (p (d ha0) 2)), (p (d he1) 2), (m (p (d he1) 2) (d ha1)),
                    (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                    (m (m (d he0) (p (d he1) 2)) (d ha1)), (m (d hc1) (p (d ha0) 3)),
                    (m (d hc1) (d he1)), (m (p (d hc1) 2) (d hs)), (m (p (d hc1) 2) (d ha0)),
                    (m (p (d hc1) 2) (p (d ha0) 2)), (p (d hc1) 3), (m (d hc0) (d ha1)),
                    (m (d hc0) (p (d ha1) 2)), (m (m (d hc0) (d ha0)) (p (d ha1) 2)),
                    (m (d hc0) (p (d he1) 2)), (m (m (d hc0) (d he0)) (d ha1)),
                    (m (m (d hc0) (p (d he0) 2)) (d ha1)), (m (p (d hc0) 2) (d ha1)),
                    (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                · rcases le_total A (7/8) with ha1 | ha0
                  · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (p (d ha0) 2)), (p (d he1) 2),
                      (m (d he0) (d ha1)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                      (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                      (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (p (d hc1) 2),
                      (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                      (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                      (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                      (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                      (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                      (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                  · rcases le_total C (13/16) with hc1 | hc0
                    · linarith [(p (d ha1) 2), (p (d ha1) 3), (p (d ha0) 2), (p (d ha0) 3),
                        (m (d he1) (d ha0)), (m (d he1) (p (d ha0) 2)), (p (d he1) 2),
                        (m (d he0) (p (d ha1) 2)), (m (m (d he0) (d he1)) (p (d ha0) 2)),
                        (m (p (d he0) 2) (d ha1)), (m (p (d he0) 3) (d ha1)), (m (d hc1) (d ha0)),
                        (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)), (p (d hc1) 2),
                        (m (d hc0) (d ha1)), (m (m (d hc0) (d he0)) (d ha1)),
                        (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                        (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                        (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                        (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (m (p (d hc0) 2) (d ha1)),
                        (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                    · rcases le_total E (15/16) with he1 | he0
                      · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha0)),
                          (m (d he1) (p (d ha0) 2)), (p (d he1) 2), (m (d he0) (d ha1)),
                          (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (p (d he0) 2) (d ha1)),
                          (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (m (d hc1) (d he1)),
                          (p (d hc1) 2), (m (m (p (d hc1) 2) (d he0)) (d ha0)), (m (d hc0) (d ha1)),
                          (m (m (d hc0) (d ha0)) (d ha1)), (m (m (d hc0) (d he0)) (d ha1)),
                          (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                          (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                          (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                          (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                          (p (d hc0) 3)]
                      · rcases le_total A (15/16) with ha1 | ha0
                        · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (p (d ha0) 2)), (d he0),
                            (m (d he0) (d ha1)), (p (d he0) 2), (m (p (d he0) 2) (d ha1)),
                            (m (m (p (d he0) 2) (d ha0)) (d ha1)), (p (d he0) 3),
                            (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                            (m (m (p (d hc1) 2) (d he0)) (d ha0)), (d hc0), (m (d hc0) (d ha1)),
                            (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                            (m (d hc0) (p (d he0) 2)), (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                            (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                            (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                            (p (d hc0) 3), (m (p (d hc0) 3) (d ha0))]
                        · rcases le_total C (27/32) with hc1 | hc0
                          · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha0)),
                              (m (d he1) (p (d ha0) 2)), (p (d he1) 2), (m (d he0) (d ha1)),
                              (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (p (d he0) 2) (d ha1)),
                              (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)),
                              (m (d hc1) (d he1)), (p (d hc1) 2), (m (d hc0) (d ha1)),
                              (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                              (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                              (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                              (m (p (d hc0) 2) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3)]
                          · linarith [(d ha1), (p (d ha1) 2), (m (d he1) (d ha0)),
                              (m (d he1) (p (d ha0) 2)), (p (d he1) 2), (m (d he0) (d ha1)),
                              (m (m (d he0) (d he1)) (p (d ha0) 2)), (m (p (d he0) 2) (d ha1)),
                              (m (p (d he0) 3) (d ha1)), (m (d hc1) (p (d ha0) 2)), (d hc0),
                              (m (d hc0) (d ha1)), (m (d hc0) (d he0)),
                              (m (m (d hc0) (d he0)) (d ha1)), (m (d hc0) (p (d he0) 2)),
                              (m (m (d hc0) (p (d he0) 2)) (d ha1)),
                              (m (m (d hc0) (d hc1)) (p (d ha0) 2)),
                              (m (m (m (d hc0) (d hc1)) (d he1)) (d ha0)),
                              (m (m (d hc0) (p (d hc1) 2)) (d ha0)), (p (d hc0) 2),
                              (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)),
                              (p (d hc0) 3)]
              · linarith [(d ha1), (p (d ha1) 2), (d he1), (m (d he1) (p (d ha1) 2)),
                  (m (d he1) (p (d ha0) 2)), (p (d he1) 2), (m (p (d he0) 2) (d ha1)),
                  (m (m (p (d he0) 2) (d ha0)) (d ha1)), (m (p (d he0) 3) (d ha1)),
                  (m (d hc1) (p (d ha0) 2)), (d hc0), (m (d hc0) (d ha1)),
                  (m (m (d hc0) (d ha1)) (d hs)), (m (m (d hc0) (d ha0)) (d ha1)),
                  (m (d hc0) (d he0)), (m (m (d hc0) (d he0)) (d ha1)),
                  (m (m (m (d hc0) (d he0)) (d ha1)) (d hs)), (m (d hc0) (p (d he0) 2)),
                  (m (m (d hc0) (p (d he0) 2)) (d ha1)), (p (d hc0) 2),
                  (m (m (p (d hc0) 2) (d ha0)) (d ha1)), (m (p (d hc0) 2) (d he0)), (p (d hc0) 3),
                  (m (p (d hc0) 3) (d ha0))]

/-- **Areas shrink.** At the app's constants, for every force from λc/10 to λc and every point
of the cube, each row of the weighted second compound plus the Dulac rate is at most −1/1000,
on both sides of the kink E = C. -/
theorem area_shrinks (lam C E A : ℝ) (hl0 : lamc / 10 ≤ lam) (hl1 : lam ≤ lamc)
    (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1) (ha0 : 0 ≤ A) (ha1 : A ≤ 1) :
    (E ≤ C → row1 lam C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row2 0 C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row3 0 lam E A + psiDot lam C E A ≤ -1 / 1000) ∧
    (C ≤ E → row1 lam C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row2 1 C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row3 1 lam E A + psiDot lam C E A ≤ -1 / 1000) := by
  have hLH : lamc / 10 < lamc := by unfold lamc; norm_num
  refine ⟨fun hs => ⟨?_, ?_, ?_⟩, fun hs => ⟨?_, ?_, ?_⟩⟩
  · have key : (lamc - lamc / 10) * (row1 lam C E A + psiDot lam C E A + 1 / 1000)
        = (lamc - lam) * (row1 (lamc / 10) C E A + psiDot (lamc / 10) C E A + 1 / 1000)
          + (lam - lamc / 10) * (row1 lamc C E A + psiDot lamc C E A + 1 / 1000) := by
      simp only [row1, psiDot, exoE]
      ring
    have h := between (row1 lam C E A + psiDot lam C E A) (row1 (lamc / 10) C E A + psiDot (lamc /
          10) C E A)
      (row1 lamc C E A + psiDot lamc C E A) lam (lamc / 10) lamc (1 / 1000) hLH hl0 hl1 key
      (by linarith [r1_lo_left C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [r1_hi_left C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith
  · have key : (lamc - lamc / 10) * (row2 0 C E A + psiDot lam C E A + 1 / 1000)
        = (lamc - lam) * (row2 0 C E A + psiDot (lamc / 10) C E A + 1 / 1000)
          + (lam - lamc / 10) * (row2 0 C E A + psiDot lamc C E A + 1 / 1000) := by
      simp only [row2, psiDot, exoE]
      ring
    have h := between (row2 0 C E A + psiDot lam C E A) (row2 0 C E A + psiDot (lamc / 10) C E A)
      (row2 0 C E A + psiDot lamc C E A) lam (lamc / 10) lamc (1 / 1000) hLH hl0 hl1 key
      (by linarith [r2_lo_left C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [r2_hi_left C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith
  · have key : (lamc - lamc / 10) * (row3 0 lam E A + psiDot lam C E A + 1 / 1000)
        = (lamc - lam) * (row3 0 (lamc / 10) E A + psiDot (lamc / 10) C E A + 1 / 1000)
          + (lam - lamc / 10) * (row3 0 lamc E A + psiDot lamc C E A + 1 / 1000) := by
      simp only [row3, psiDot, exoE]
      ring
    have h := between (row3 0 lam E A + psiDot lam C E A) (row3 0 (lamc / 10) E A + psiDot (lamc /
          10) C E A)
      (row3 0 lamc E A + psiDot lamc C E A) lam (lamc / 10) lamc (1 / 1000) hLH hl0 hl1 key
      (by linarith [r3_lo_left C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [r3_hi_left C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith
  · have key : (lamc - lamc / 10) * (row1 lam C E A + psiDot lam C E A + 1 / 1000)
        = (lamc - lam) * (row1 (lamc / 10) C E A + psiDot (lamc / 10) C E A + 1 / 1000)
          + (lam - lamc / 10) * (row1 lamc C E A + psiDot lamc C E A + 1 / 1000) := by
      simp only [row1, psiDot, exoE]
      ring
    have h := between (row1 lam C E A + psiDot lam C E A) (row1 (lamc / 10) C E A + psiDot (lamc /
          10) C E A)
      (row1 lamc C E A + psiDot lamc C E A) lam (lamc / 10) lamc (1 / 1000) hLH hl0 hl1 key
      (by linarith [r1_lo_right C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [r1_hi_right C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith
  · have key : (lamc - lamc / 10) * (row2 1 C E A + psiDot lam C E A + 1 / 1000)
        = (lamc - lam) * (row2 1 C E A + psiDot (lamc / 10) C E A + 1 / 1000)
          + (lam - lamc / 10) * (row2 1 C E A + psiDot lamc C E A + 1 / 1000) := by
      simp only [row2, psiDot, exoE]
      ring
    have h := between (row2 1 C E A + psiDot lam C E A) (row2 1 C E A + psiDot (lamc / 10) C E A)
      (row2 1 C E A + psiDot lamc C E A) lam (lamc / 10) lamc (1 / 1000) hLH hl0 hl1 key
      (by linarith [r2_lo_right C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [r2_hi_right C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith
  · have key : (lamc - lamc / 10) * (row3 1 lam E A + psiDot lam C E A + 1 / 1000)
        = (lamc - lam) * (row3 1 (lamc / 10) E A + psiDot (lamc / 10) C E A + 1 / 1000)
          + (lam - lamc / 10) * (row3 1 lamc E A + psiDot lamc C E A + 1 / 1000) := by
      simp only [row3, psiDot, exoE]
      ring
    have h := between (row3 1 lam E A + psiDot lam C E A) (row3 1 (lamc / 10) E A + psiDot (lamc /
          10) C E A)
      (row3 1 lamc E A + psiDot lamc C E A) lam (lamc / 10) lamc (1 / 1000) hLH hl0 hl1 key
      (by linarith [r3_lo_right C E A hc0 hc1 he0 he1 ha0 ha1 hs])
      (by linarith [r3_hi_right C E A hc0 hc1 he0 he1 ha0 ha1 hs])
    linarith

end Shrink
