import Return
import Cycles
import PathExists
import Heading
import Wedge
import Faces
import NoLoop
import ShrinkWeak

/-!
# No loops at weak forces (app constants)

`NoLoop.lean` rules out loops for forces from λc/10 to λc. This file does the same for the weak
forces 0 < λ ≤ λc/10 (`no_loop_weak`), so together they cover every force above 0 up to λc.

The argument is NoLoop's, word for word, with two numbers changed. Down near λ = 0 the lasting
Eclipse rests right on the kink E = C, at (5/6, 5/6, 1), and there NoLoop's face weights
(1, ½, 1) leave the E–A face with no room to shrink. So the faces here are weighted
(1, ½, ⅔) instead, and the Dulac weight ψ is `ShrinkWeak`'s:

  ψ = −3/2 A + 31/4 A² − 15 E − 3/4 EA + 17/2 E² − 57/4 C − 129/8 CA + 67/8 CE + 27/2 C²
      − 9/8 log C − 11/4 log E.

With them every row shrinks at rate at least 1/1000 for every force from 0 to λc/10
(`ShrinkWeak.area_shrinks`), and the rest goes through as before:

* the loop p, the same loop a short time h later (p + u), and the path q from the larger of the
  two in Kamke's order, so d = q − p lies in the order cone (`Return.order_kept`);
* the largest weighted face of u ∧ d is never thin (`Heading.wedge_ge`, `face_low`);
* it shrinks at rate at least 1/2000 away from the kink (`wpush1`, `wpush2`, `wpush3`,
  `push_good`) and grows at most at a fixed rate near it (`push_bad`); the loop spends so little
  time near the kink that the faces still shrink over each period (`Wedge.rate_budget`);
* so d and q − (p + u) both become small, but u, their difference, never does.

The theorem asks that C stays above 0 on the loop: on C = 0 there are no loops anyway
(`Cycles.letgo_face_no_loop`).
-/

namespace NoLoopWeak

open Return Faces Heading Real Set ShrinkWeak

/-- Shared hypotheses of the three pushes, unpacked: the parts of the Jacobian at q that the
rows use have the signs the rows assume. -/
private theorem q_signs (C E : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1) :
    j23 E ≤ 0 ∧ 0 ≤ j13 C := by
  unfold j23 j13
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 he1) he0, mul_nonneg hc0 (sub_nonneg.2 hc1)]

/-- The remainder, weighted by W > 0 and k ≤ 1, times the largest face. -/
private theorem rem_bound (W k X B v : ℝ) (hW : 0 < W) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hX : |X| ≤ B) : |W * k * X| * |v| ≤ B * W * |v| := by
  rw [abs_mul, abs_mul, abs_of_pos hW, abs_of_nonneg hk0]
  have hB : 0 ≤ B := (abs_nonneg _).trans hX
  have hkX : k * |X| ≤ 1 * B := mul_le_mul hk1 hX (abs_nonneg X) zero_le_one
  have : W * k * |X| ≤ B * W := by
    have := mul_le_mul_of_nonneg_left hkX hW.le
    linarith
  exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

/-- **The C–E face pushed** (weights 1, ½, ⅔). If W w₁ is the largest of W w₁, W w₂/2,
W w₃·⅔, it moves at most at rate row₁(q) + g, up to the remainder. -/
theorem wpush1 (lam s W g U D c e a uc ue ua dc de da : ℝ) (hW : 0 < W) (hp : cube c e a)
    (hu : cube (c + uc) (e + ue) (a + ua)) (hd : cube (c + dc) (e + de) (a + da))
    (hsp : side s c e) (hsu : side s (c + uc) (e + ue)) (hsd : side s (c + dc) (e + de))
    (hucU : |uc| ≤ U) (hueU : |ue| ≤ U) (huaU : |ua| ≤ U)
    (hdcD : |dc| ≤ D) (hdeD : |de| ≤ D) (hdaD : |da| ≤ D)
    (h2 : |W * face2 uc ua dc da / 2| ≤ |W * face1 uc ue dc de|)
    (h3 : |W * face3 ue ua de da * (2 / 3)| ≤ |W * face1 uc ue dc de|) :
    W * face1 uc ue dc de * (W * (g * face1 uc ue dc de + rate1 lam c e a uc ue ua dc de da)) ≤
      (row1 lam (c + dc) (e + de) (a + da) + g) * (W * face1 uc ue dc de) ^ 2
        + 250 * (U + D) * U * D * W * |W * face1 uc ue dc de| := by
  obtain ⟨R, -, -⟩ := face_rates lam s c e a uc ue ua dc de da U D hp hu hd hsp hsu hsd
    hucU hueU huaU hdcD hdeD hdaD
  obtain ⟨-, -, -, -, -, -⟩ := hp
  obtain ⟨hdc0, hdc1, hde0, hde1, -, -⟩ := hd
  obtain ⟨s23, s13⟩ := q_signs (c + dc) (e + de) hdc0 hdc1 hde0 hde1
  have key := push_core (W * face1 uc ue dc de) (W * face2 uc ua dc da / 2)
    (W * face3 ue ua de da * (2 / 3)) g (j11 (c + dc) (e + de) (a + da) + j22 lam (e + de) (a + da))
    (2 * j23 (e + de)) (-(3 / 2 * j13 (c + dc)))
    (W * 1 * (rate1 lam c e a uc ue ua dc de da - ((j11 (c + dc) (e + de) (a + da) + j22 lam
      (e + de) (a + da)) * face1 uc ue dc de + j23 (e + de) * face2 uc ua dc da
      - j13 (c + dc) * face3 ue ua de da))) h2 h3
  rw [abs_of_nonpos (by linarith), abs_neg, abs_of_nonneg (by linarith)] at key
  have hrb := rem_bound W 1 _ _ (W * face1 uc ue dc de) hW zero_le_one le_rfl R
  have hrow : row1 lam (c + dc) (e + de) (a + da) = j11 (c + dc) (e + de) (a + da)
      + j22 lam (e + de) (a + da) + -(2 * j23 (e + de)) + 3 / 2 * j13 (c + dc) := by
    unfold row1 j11 j22 j23 j13
    ring
  rw [hrow]
  have e : W * face1 uc ue dc de * (W * (g * face1 uc ue dc de + rate1 lam c e a uc ue ua dc de da))
      = W * face1 uc ue dc de * (g * (W * face1 uc ue dc de) + (j11 (c + dc) (e + de) (a + da)
        + j22 lam (e + de) (a + da)) * (W * face1 uc ue dc de) + 2 * j23 (e + de) *
        (W * face2 uc ua dc da / 2) + -(3 / 2 * j13 (c + dc)) * (W * face3 ue ua de da * (2 / 3))
        + W * 1 * (rate1 lam c e a uc ue ua dc de da - ((j11 (c + dc) (e + de) (a + da)
        + j22 lam (e + de) (a + da)) * face1 uc ue dc de + j23 (e + de) * face2 uc ua dc da
        - j13 (c + dc) * face3 ue ua de da))) := by ring
  rw [e]
  linarith

/-- **The C–A face pushed** (weights 1, ½, ⅔). If W w₂/2 is the largest weighted face, it moves
at most at rate row₂(q) + g, up to the remainder. -/
theorem wpush2 (lam s W g U D c e a uc ue ua dc de da : ℝ) (hW : 0 < W) (hp : cube c e a)
    (hu : cube (c + uc) (e + ue) (a + ua)) (hd : cube (c + dc) (e + de) (a + da))
    (hsp : side s c e) (hsu : side s (c + uc) (e + ue)) (hsd : side s (c + dc) (e + de))
    (hucU : |uc| ≤ U) (hueU : |ue| ≤ U) (huaU : |ua| ≤ U)
    (hdcD : |dc| ≤ D) (hdeD : |de| ≤ D) (hdaD : |da| ≤ D)
    (h1 : |W * face1 uc ue dc de| ≤ |W * face2 uc ua dc da / 2|)
    (h3 : |W * face3 ue ua de da * (2 / 3)| ≤ |W * face2 uc ua dc da / 2|) :
    W * face2 uc ua dc da / 2 * (W * (g * face2 uc ua dc da + rate2 c e a uc ue ua dc de da) / 2)
      ≤ (row2 s (c + dc) (e + de) (a + da) + g) * (W * face2 uc ua dc da / 2) ^ 2
        + 250 * (U + D) * U * D * W * |W * face2 uc ua dc da / 2| := by
  obtain ⟨-, R, -⟩ := face_rates lam s c e a uc ue ua dc de da U D hp hu hd hsp hsu hsd
    hucU hueU huaU hdcD hdeD hdaD
  obtain ⟨hdc0, -, -, -, -, -⟩ := hd
  have hs0 : 0 ≤ s := by rcases hsp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have key := push_core (W * face2 uc ua dc da / 2) (W * face1 uc ue dc de)
    (W * face3 ue ua de da * (2 / 3)) g (j11 (c + dc) (e + de) (a + da) - 1) (-s / 2)
    (-(3 / 4 * (c + dc)))
    (W * (1 / 2) * (rate2 c e a uc ue ua dc de da - (-s * face1 uc ue dc de
      + (j11 (c + dc) (e + de) (a + da) - 1) * face2 uc ua dc da - (c + dc) * face3 ue ua de da)))
    h1 h3
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at key
  have hrb := rem_bound W (1 / 2) _ _ (W * face2 uc ua dc da / 2) hW (by norm_num) (by norm_num) R
  have hrow : row2 s (c + dc) (e + de) (a + da) = j11 (c + dc) (e + de) (a + da) - 1
      + -(-s / 2) + -(-(3 / 4 * (c + dc))) := by
    unfold row2 j11
    ring
  rw [hrow]
  have e : W * face2 uc ua dc da / 2 * (W * (g * face2 uc ua dc da
      + rate2 c e a uc ue ua dc de da) / 2) = W * face2 uc ua dc da / 2 *
      (g * (W * face2 uc ua dc da / 2) + (j11 (c + dc) (e + de) (a + da) - 1) *
        (W * face2 uc ua dc da / 2) + -s / 2 * (W * face1 uc ue dc de)
        + -(3 / 4 * (c + dc)) * (W * face3 ue ua de da * (2 / 3))
        + W * (1 / 2) * (rate2 c e a uc ue ua dc de da - (-s * face1 uc ue dc de
        + (j11 (c + dc) (e + de) (a + da) - 1) * face2 uc ua dc da
        - (c + dc) * face3 ue ua de da))) := by ring
  rw [e]
  linarith

/-- **The E–A face pushed** (weights 1, ½, ⅔). If W w₃·⅔ is the largest weighted face, it moves
at most at rate row₃(q) + g, up to the remainder. -/
theorem wpush3 (lam s W g U D c e a uc ue ua dc de da : ℝ) (hW : 0 < W) (hp : cube c e a)
    (hu : cube (c + uc) (e + ue) (a + ua)) (hd : cube (c + dc) (e + de) (a + da))
    (hsp : side s c e) (hsu : side s (c + uc) (e + ue)) (hsd : side s (c + dc) (e + de))
    (hucU : |uc| ≤ U) (hueU : |ue| ≤ U) (huaU : |ua| ≤ U)
    (hdcD : |dc| ≤ D) (hdeD : |de| ≤ D) (hdaD : |da| ≤ D)
    (h1 : |W * face1 uc ue dc de| ≤ |W * face3 ue ua de da * (2 / 3)|)
    (h2 : |W * face2 uc ua dc da / 2| ≤ |W * face3 ue ua de da * (2 / 3)|) :
    W * face3 ue ua de da * (2 / 3) *
        (W * (g * face3 ue ua de da + rate3 lam c e a uc ue ua dc de da) * (2 / 3)) ≤
      (row3 s lam (e + de) (a + da) + g) * (W * face3 ue ua de da * (2 / 3)) ^ 2
        + 250 * (U + D) * U * D * W * |W * face3 ue ua de da * (2 / 3)| := by
  obtain ⟨-, -, R⟩ := face_rates lam s c e a uc ue ua dc de da U D hp hu hd hsp hsu hsd
    hucU hueU huaU hdcD hdeD hdaD
  have hs0 : 0 ≤ s := by rcases hsp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have key := push_core (W * face3 ue ua de da * (2 / 3)) (W * face1 uc ue dc de)
    (W * face2 uc ua dc da / 2) g (j22 lam (e + de) (a + da) - 1) (-(2 / 3 * s)) 0
    (W * (2 / 3) * (rate3 lam c e a uc ue ua dc de da - (-s * face1 uc ue dc de
      + (j22 lam (e + de) (a + da) - 1) * face3 ue ua de da))) h1 h2
  rw [abs_of_nonpos (by linarith), abs_zero] at key
  have hrb := rem_bound W (2 / 3) _ _ (W * face3 ue ua de da * (2 / 3)) hW (by norm_num)
    (by norm_num) R
  have hrow : row3 s lam (e + de) (a + da) =
      j22 lam (e + de) (a + da) - 1 + -(-(2 / 3 * s)) + 0 := by
    unfold row3 j22
    ring
  rw [hrow]
  have e : W * face3 ue ua de da * (2 / 3) * (W * (g * face3 ue ua de da
      + rate3 lam c e a uc ue ua dc de da) * (2 / 3)) = W * face3 ue ua de da * (2 / 3) *
      (g * (W * face3 ue ua de da * (2 / 3)) + (j22 lam (e + de) (a + da) - 1) *
        (W * face3 ue ua de da * (2 / 3))
        + -(2 / 3 * s) * (W * face1 uc ue dc de) + 0 * (W * face2 uc ua dc da / 2)
        + W * (2 / 3) * (rate3 lam c e a uc ue ua dc de da - (-s * face1 uc ue dc de
        + (j22 lam (e + de) (a + da) - 1) * face3 ue ua de da))) := by ring
  rw [e]
  linarith

/-- **Rows shrink at q** (weak forces). With this file's Dulac rate as the weight's rate, every
row is at most −1/1000 (`ShrinkWeak.area_shrinks`, on q's side of the kink). -/
theorem wrows_shrink (lam s C E A : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ Shrink.lamc / 10)
    (hq : cube C E A) (hs : side s C E) :
    row1 lam C E A + psiDot lam C E A ≤ -1 / 1000 ∧ row2 s C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row3 s lam E A + psiDot lam C E A ≤ -1 / 1000 := by
  obtain ⟨hc0, hc1, he0, he1, ha0, ha1⟩ := hq
  have h := area_shrinks lam C E A hl0 hl1 hc0 hc1 he0 he1 ha0 ha1
  rcases hs with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · exact h.1 hs
  · exact h.2 hs

/-- The quadratic part of the Dulac weight ψ (its gradient is `psiC`, `psiE`, `psiA`). -/
noncomputable def psiQ (C E A : ℝ) : ℝ :=
  -57 / 4 * C - 15 * E - 3 / 2 * A + 27 / 2 * C ^ 2 + 17 / 2 * E ^ 2
    + 31 / 4 * A ^ 2 + 67 / 8 * C * E - 129 / 8 * C * A - 3 / 4 * E * A

/-- The Dulac weight ψ = quadratic − 9/8 log C − 11/4 log E. -/
noncomputable def psi (C E A : ℝ) : ℝ := psiQ C E A - 9 / 8 * log C - 11 / 4 * log E

/-- The weighted faces W (w₁, w₂/2, w₃·⅔). -/
noncomputable def vF (W uc ue ua dc de da : ℝ) : Fin 3 → ℝ :=
  ![W * face1 uc ue dc de, W * face2 uc ua dc da / 2, W * face3 ue ua de da * (2 / 3)]

/-- Their rates when W moves at rate W g. -/
noncomputable def vR (lam W g c e a uc ue ua dc de da : ℝ) : Fin 3 → ℝ :=
  ![W * (g * face1 uc ue dc de + rate1 lam c e a uc ue ua dc de da),
    W * (g * face2 uc ua dc da + rate2 c e a uc ue ua dc de da) / 2,
    W * (g * face3 ue ua de da + rate3 lam c e a uc ue ua dc de da) * (2 / 3)]

/-- Along a path with C, E > 0, ψ moves at the Dulac rate `ShrinkWeak.psiDot`. -/
theorem psi_deriv (lam : ℝ) (C E A : ℝ → ℝ) (t : ℝ)
    (hC : HasDerivAt C (exoC 5 1 (C t) (E t) (A t)) t)
    (hE : HasDerivAt E (exoE 1 7 lam (E t) (A t)) t)
    (hA : HasDerivAt A (exoA 1 (C t) (E t) (A t)) t) (hc : 0 < C t) (he : 0 < E t) :
    HasDerivAt (fun s => psi (C s) (E s) (A s)) (psiDot lam (C t) (E t) (A t)) t := by
  have h := ((((((((((hC.const_mul (-57 / 4 : ℝ)).add (hE.const_mul (-15 : ℝ))).add
    (hA.const_mul (-3 / 2 : ℝ))).add ((hC.pow 2).const_mul (27 / 2 : ℝ))).add
    ((hE.pow 2).const_mul (17 / 2 : ℝ))).add ((hA.pow 2).const_mul (31 / 4 : ℝ))).add
    ((hC.mul hE).const_mul (67 / 8 : ℝ))).add ((hC.mul hA).const_mul (-129 / 8 : ℝ))).add
    ((hE.mul hA).const_mul (-3 / 4 : ℝ))).sub ((hC.log hc.ne').const_mul (9 / 8 : ℝ))).sub
    ((hE.log he.ne').const_mul (11 / 4 : ℝ))
  convert h using 1
  · funext s
    simp only [psi, psiQ, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · simp only [psiDot, psiC, psiE, psiA]
    rw [Shrink.log_c_rate, Shrink.log_e_rate]
    field_simp
    push_cast
    ring

/-- A product of two numbers in [0, 1] is at most 1. -/
private theorem m1 {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (_hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    x * y ≤ 1 := by
  nlinarith

/-- On the cube the quadratic part of ψ is at least −100. -/
theorem psiQ_ge (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) : -100 ≤ psiQ C E A := by
  unfold psiQ
  nlinarith [mul_nonneg hc0 he0, mul_nonneg hc0 ha0, mul_nonneg he0 ha0, m1 hc0 hc1 he0 he1,
    m1 hc0 hc1 ha0 ha1, m1 he0 he1 ha0 ha1, sq_nonneg C, sq_nonneg E, sq_nonneg A]

/-- On the cube the quadratic part of ψ is at most 100. -/
theorem psiQ_le (C E A : ℝ) (hc0 : 0 ≤ C) (hc1 : C ≤ 1) (he0 : 0 ≤ E) (he1 : E ≤ 1)
    (ha0 : 0 ≤ A) (ha1 : A ≤ 1) : psiQ C E A ≤ 100 := by
  unfold psiQ
  nlinarith [mul_nonneg hc0 he0, mul_nonneg hc0 ha0, mul_nonneg he0 ha0, m1 hc0 hc1 he0 he1,
    m1 hc0 hc1 ha0 ha1, m1 he0 he1 ha0 ha1, m1 hc0 hc1 hc0 hc1,
    m1 he0 he1 he0 he1, m1 ha0 ha1 ha0 ha1]

/-- On the cube the Dulac rate is at most 3000 in size. -/
theorem psiDot_le (lam C E A : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hc0 : 0 ≤ C) (hc1 : C ≤ 1)
    (he0 : 0 ≤ E) (he1 : E ≤ 1) (ha0 : 0 ≤ A) (ha1 : A ≤ 1) : |psiDot lam C E A| ≤ 3000 := by
  obtain ⟨fC, fE, fA⟩ := rate_le_F 5 1 1 7 1 lam C E A (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) hc0 hc1 he0 he1 ha0 ha1
  have hF : kF 5 1 1 7 1 lam ≤ 15 := by unfold kF; linarith
  have bC : |psiC C E A| ≤ 70 := by unfold psiC; rw [abs_le]; constructor <;> linarith
  have bE : |psiE C E A| ≤ 50 := by unfold psiE; rw [abs_le]; constructor <;> linarith
  have bA : |psiA C E A| ≤ 60 := by unfold psiA; rw [abs_le]; constructor <;> linarith
  have p1 : |psiC C E A * exoC 5 1 C E A| ≤ 70 * 15 := by
    rw [abs_mul]; exact mul_le_mul bC (fC.trans hF) (abs_nonneg _) (by norm_num)
  have p2 : |psiE C E A * exoE 1 7 lam E A| ≤ 50 * 15 := by
    rw [abs_mul]; exact mul_le_mul bE (fE.trans hF) (abs_nonneg _) (by norm_num)
  have p3 : |psiA C E A * exoA 1 C E A| ≤ 60 * 15 := by
    rw [abs_mul]; exact mul_le_mul bA (fA.trans hF) (abs_nonneg _) (by norm_num)
  have l1 : |5 * A * (1 - C) - E| ≤ 6 := by
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg ha0 (sub_nonneg.2 hc1)]
  have l2 : |-lam + 7 * (1 - A) * (1 - E)| ≤ 8 := by
    rw [abs_le]; constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 he1), m1 (sub_nonneg.2 ha1)
        (by linarith : 1 - A ≤ 1) (sub_nonneg.2 he1) (by linarith : 1 - E ≤ 1)]
  unfold psiDot
  rw [abs_le]
  constructor <;> linarith [(abs_le.1 p1).1, (abs_le.1 p1).2, (abs_le.1 p2).1, (abs_le.1 p2).2,
    (abs_le.1 p3).1, (abs_le.1 p3).2, (abs_le.1 l1).1, (abs_le.1 l1).2, (abs_le.1 l2).1,
    (abs_le.1 l2).2]

/-- **The largest weighted face is never thin.** If the chord is mixed by m and d is in the
order cone, the largest of W (w₁, w₂/2, w₃·⅔) is at least m W |d| / 2. -/
theorem face_low (m W uc ue ua dc de da : ℝ) (i : Fin 3) (hm : 0 ≤ m) (hW : 0 < W)
    (hmix : m ≤ mix uc ue ua) (hdc : 0 ≤ dc) (hde : de ≤ 0) (hda : 0 ≤ da)
    (hmax : ∀ j, |vF W uc ue ua dc de da j| ≤ |vF W uc ue ua dc de da i|) :
    m * max |dc| (max |de| |da|) * W ≤ 2 * |vF W uc ue ua dc de da i| := by
  have hw := wedge_ge m uc ue ua dc de da hm hmix hdc hde hda
  have h0 := hmax 0
  have h1 := hmax 1
  have h2 := hmax 2
  have e0 : vF W uc ue ua dc de da 0 = W * face1 uc ue dc de := rfl
  have e1 : vF W uc ue ua dc de da 1 = W * face2 uc ua dc da / 2 := rfl
  have e2 : vF W uc ue ua dc de da 2 = W * face3 ue ua de da * (2 / 3) := rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [abs_mul, abs_of_pos hW] at h0
  rw [abs_mul, abs_mul, abs_of_pos hW, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at h2
  rw [abs_div, abs_mul, abs_of_pos hW, abs_two] at h1
  simp only [face1, face2, face3] at h0 h1 h2
  have b0 : W * |uc * de - ue * dc| ≤ 2 * |vF W uc ue ua dc de da i| := by
    linarith [abs_nonneg (vF W uc ue ua dc de da i)]
  have b1 : W * |uc * da - ua * dc| ≤ 2 * |vF W uc ue ua dc de da i| := by linarith
  have b2 : W * |ue * da - ua * de| ≤ 2 * |vF W uc ue ua dc de da i| := by
    linarith [abs_nonneg (vF W uc ue ua dc de da i)]
  have hmw := mul_le_mul_of_nonneg_right hw hW.le
  have hmx : max |uc * de - ue * dc| (max |uc * da - ua * dc| |ue * da - ua * de|) * W ≤
      2 * |vF W uc ue ua dc de da i| := by
    rcases max_cases |uc * de - ue * dc| (max |uc * da - ua * dc| |ue * da - ua * de|)
      with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; linarith
    · rw [h]
      rcases max_cases |uc * da - ua * dc| |ue * da - ua * de| with ⟨h', -⟩ | ⟨h', -⟩
      · rw [h']; linarith
      · rw [h']; linarith
  linarith

/-- **Away from the kink the largest weighted face shrinks.** If p, p + u and p + d are on one
side of E = C, the weight moves at the Dulac rate at q, and u, d are small enough next to the
chord's mix m, the largest weighted face shrinks at rate at least 1/2000. -/
theorem push_good (lam W g U D m c e a uc ue ua dc de da : ℝ) (i : Fin 3)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ Shrink.lamc / 10) (hW : 0 < W) (hm : 0 < m) (hp : cube c e a)
    (hu : cube (c + uc) (e + ue) (a + ua)) (hd : cube (c + dc) (e + de) (a + da))
    (hside : ∃ s, side s c e ∧ side s (c + uc) (e + ue) ∧ side s (c + dc) (e + de))
    (hucU : |uc| ≤ U) (hueU : |ue| ≤ U) (huaU : |ua| ≤ U)
    (hdcD : |dc| ≤ D) (hdeD : |de| ≤ D) (hdaD : |da| ≤ D)
    (hg : g = psiDot lam (c + dc) (e + de) (a + da))
    (hlow : m * D * W ≤ 2 * |vF W uc ue ua dc de da i|)
    (hsmall : 500 * (U + D) * U ≤ m / 2000)
    (hmax : ∀ j, |vF W uc ue ua dc de da j| ≤ |vF W uc ue ua dc de da i|) :
    vF W uc ue ua dc de da i * vR lam W g c e a uc ue ua dc de da i ≤
      -(1 / 2000) * vF W uc ue ua dc de da i ^ 2 := by
  obtain ⟨s, hsp, hsu, hsd⟩ := hside
  obtain ⟨r1, r2, r3⟩ := wrows_shrink lam s _ _ _ hl0 hl1 hd hsd
  have hU : 0 ≤ U := (abs_nonneg _).trans hucU
  have hD : 0 ≤ D := (abs_nonneg _).trans hdcD
  have hX : 0 ≤ 250 * (U + D) * U := by positivity
  -- the remainder is at most v²/2000
  have key : ∀ v : ℝ, m * D * W ≤ 2 * |v| →
      250 * (U + D) * U * D * W * |v| ≤ 1 / 2000 * v ^ 2 := by
    intro v hv
    have h1 : m * (250 * (U + D) * U * D * W * |v|) ≤ 250 * (U + D) * U * (2 * |v|) * |v| := by
      have := mul_le_mul_of_nonneg_left hv (mul_nonneg hX (abs_nonneg v))
      nlinarith [abs_nonneg v]
    have h2 : 250 * (U + D) * U * (2 * |v|) * |v| ≤ m / 2000 * v ^ 2 := by
      have : |v| * |v| = v ^ 2 := by rw [abs_mul_abs_self, sq]
      nlinarith
    have h3 : m * (250 * (U + D) * U * D * W * |v|) ≤ m * (1 / 2000 * v ^ 2) := by linarith
    exact le_of_mul_le_mul_left h3 hm
  have hmax0 := hmax 0
  have hmax1 := hmax 1
  have hmax2 := hmax 2
  fin_cases i <;>
    simp only [vF, vR, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      at hmax0 hmax1 hmax2 hlow ⊢
  · have h := wpush1 lam s W g U D c e a uc ue ua dc de da hW hp hu hd hsp hsu hsd hucU hueU
      huaU hdcD hdeD hdaD hmax1 hmax2
    have k := key _ hlow
    rw [hg] at h
    nlinarith [sq_nonneg (W * face1 uc ue dc de)]
  · have h := wpush2 lam s W g U D c e a uc ue ua dc de da hW hp hu hd hsp hsu hsd hucU hueU
      huaU hdcD hdeD hdaD hmax0 hmax2
    have k := key _ hlow
    rw [hg] at h
    nlinarith [sq_nonneg (W * face2 uc ua dc da / 2)]
  · have h := wpush3 lam s W g U D c e a uc ue ua dc de da hW hp hu hd hsp hsu hsd hucU hueU
      huaU hdcD hdeD hdaD hmax0 hmax1
    have k := key _ hlow
    rw [hg] at h
    nlinarith [sq_nonneg (W * face3 ue ua de da * (2 / 3))]

/-- A rate pushed by g, plus a bounded remainder. -/
private theorem bad_core (v g k r Gb B : ℝ) (hg : |g| ≤ Gb) (hk : 0 ≤ k) (hr : k * |r| * |v| ≤ B) :
    v * (g * v + k * r) ≤ Gb * v ^ 2 + B := by
  have h1 : v * (g * v) ≤ Gb * v ^ 2 := by
    have : v * (g * v) = g * v ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right ((le_abs_self g).trans hg) (sq_nonneg v)
  have h2 : v * (k * r) ≤ k * |r| * |v| := by
    calc v * (k * r) ≤ |v * (k * r)| := le_abs_self _
      _ = k * |r| * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg hk]; ring
  nlinarith

/-- A product of two bounded numbers is bounded by the product of the bounds. -/
private theorem mb {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- **Near the kink the largest weighted face grows at most at a fixed rate.** If the rates are
L-Lipschitz along u and d, the weight's rate is at most Gb in size, and u is small next to the
chord's mix m, the largest weighted face grows at most at rate Rb. -/
theorem push_bad (lam W g U D m L Gb Rb c e a uc ue ua dc de da : ℝ) (i : Fin 3) (hW : 0 < W)
    (hm : 0 < m) (hL : 0 ≤ L)
    (hCu : |mC c e a uc ue ua| ≤ L * U) (hEu : |mE lam e a ue ua| ≤ L * U)
    (hAu : |mA c e a uc ue ua| ≤ L * U) (hCd : |mC c e a dc de da| ≤ L * D)
    (hEd : |mE lam e a de da| ≤ L * D) (hAd : |mA c e a dc de da| ≤ L * D)
    (hucU : |uc| ≤ U) (hueU : |ue| ≤ U) (huaU : |ua| ≤ U)
    (hdcD : |dc| ≤ D) (hdeD : |de| ≤ D) (hdaD : |da| ≤ D) (hg : |g| ≤ Gb)
    (hlow : m * D * W ≤ 2 * |vF W uc ue ua dc de da i|) (hbig : 8 * L * U ≤ (Rb - Gb) * m) :
    vF W uc ue ua dc de da i * vR lam W g c e a uc ue ua dc de da i ≤
      Rb * vF W uc ue ua dc de da i ^ 2 := by
  have hU : 0 ≤ U := (abs_nonneg _).trans hucU
  have hD : 0 ≤ D := (abs_nonneg _).trans hdcD
  -- each face's rate is at most 4 L U D
  have r1 : |rate1 lam c e a uc ue ua dc de da| ≤ 4 * L * U * D := by
    unfold rate1
    have a1 := abs_le.1 (mb hCu hdeD)
    have a2 := abs_le.1 (mb hucU hEd)
    have a3 := abs_le.1 (mb hEu hdcD)
    have a4 := abs_le.1 (mb hueU hCd)
    rw [abs_le]
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have r2 : |rate2 c e a uc ue ua dc de da| ≤ 4 * L * U * D := by
    unfold rate2
    have a1 := abs_le.1 (mb hCu hdaD)
    have a2 := abs_le.1 (mb hucU hAd)
    have a3 := abs_le.1 (mb hAu hdcD)
    have a4 := abs_le.1 (mb huaU hCd)
    rw [abs_le]
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have r3 : |rate3 lam c e a uc ue ua dc de da| ≤ 4 * L * U * D := by
    unfold rate3
    have a1 := abs_le.1 (mb hEu hdaD)
    have a2 := abs_le.1 (mb hueU hAd)
    have a3 := abs_le.1 (mb hAu hdeD)
    have a4 := abs_le.1 (mb huaU hEd)
    rw [abs_le]
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  -- the remainder against the face
  have key : ∀ (k r v : ℝ), 0 ≤ k → k ≤ 1 → |r| ≤ 4 * L * U * D → m * D * W ≤ 2 * |v| →
      W * k * |r| * |v| ≤ (Rb - Gb) * v ^ 2 := by
    intro k r v hk0 hk1 hr hv
    have hLU : 0 ≤ 4 * L * U := by positivity
    have s1 : W * k * |r| * |v| ≤ W * (4 * L * U * D) * |v| := by
      have : k * |r| ≤ 1 * (4 * L * U * D) := mul_le_mul hk1 hr (abs_nonneg _) zero_le_one
      have h' := mul_le_mul_of_nonneg_left this (mul_nonneg hW.le (abs_nonneg v))
      linarith
    have s2 : m * (W * (4 * L * U * D) * |v|) ≤ 4 * L * U * (2 * |v|) * |v| := by
      have := mul_le_mul_of_nonneg_left hv (mul_nonneg hLU (abs_nonneg v))
      linarith
    have s3 : 4 * L * U * (2 * |v|) * |v| ≤ (Rb - Gb) * m * v ^ 2 := by
      have hv2 : |v| * |v| = v ^ 2 := by rw [abs_mul_abs_self, sq]
      have e : 4 * L * U * (2 * |v|) * |v| = 8 * L * U * v ^ 2 := by rw [← hv2]; ring
      have := mul_le_mul_of_nonneg_right hbig (sq_nonneg v)
      linarith
    have s4 : m * (W * (4 * L * U * D) * |v|) ≤ m * ((Rb - Gb) * v ^ 2) := by linarith
    exact s1.trans (le_of_mul_le_mul_left s4 hm)
  fin_cases i <;>
    simp only [vF, vR, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hlow ⊢
  · have e : W * (g * face1 uc ue dc de + rate1 lam c e a uc ue ua dc de da) =
        g * (W * face1 uc ue dc de) + (W * 1) * rate1 lam c e a uc ue ua dc de da := by ring
    rw [e]
    have := bad_core _ g _ _ Gb _ hg (by positivity) (key 1 _ _ zero_le_one le_rfl r1 hlow)
    linarith
  · have e : W * (g * face2 uc ua dc da + rate2 c e a uc ue ua dc de da) / 2 =
        g * (W * face2 uc ua dc da / 2) + (W * (1 / 2)) * rate2 c e a uc ue ua dc de da := by ring
    rw [e]
    have := bad_core _ g _ _ Gb _ hg (by positivity)
      (key (1 / 2) _ _ (by norm_num) (by norm_num) r2 hlow)
    linarith
  · have e : W * (g * face3 ue ua de da + rate3 lam c e a uc ue ua dc de da) * (2 / 3) =
        g * (W * face3 ue ua de da * (2 / 3))
          + (W * (2 / 3)) * rate3 lam c e a uc ue ua dc de da := by
      ring
    rw [e]
    have := bad_core _ g _ _ Gb _ hg (by positivity)
      (key (2 / 3) _ _ (by norm_num) (by norm_num) r3 hlow)
    linarith

/-- **The largest weighted face, at any time.** Near the kink (|E − C| ≤ r) it grows at most at
rate R, and away from it (with u and d small next to r) it shrinks at rate at least 1/2000; either
way at most at a rate ρ that is ≥ R near the kink and ≥ −1/2000 everywhere. -/
theorem push_any (lam W g U D m R r ρt c e a uc ue ua dc de da : ℝ) (i : Fin 3)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ Shrink.lamc / 10) (hW : 0 < W) (hm : 0 < m) (hp : cube c e a)
    (hu : cube (c + uc) (e + ue) (a + ua)) (hd : cube (c + dc) (e + de) (a + da))
    (hucU : |uc| ≤ U) (hueU : |ue| ≤ U) (huaU : |ua| ≤ U)
    (hdcD : |dc| ≤ D) (hdeD : |de| ≤ D) (hdaD : |da| ≤ D)
    (hg : g = psiDot lam (c + dc) (e + de) (a + da))
    (hlow : m * D * W ≤ 2 * |vF W uc ue ua dc de da i|)
    (hmax : ∀ j, |vF W uc ue ua dc de da j| ≤ |vF W uc ue ua dc de da i|)
    (hsmall : 500 * (U + D) * U ≤ m / 2000) (hU4 : 2 * U ≤ r / 4) (hD4 : 2 * D ≤ r / 4)
    (hbig : 8 * kLip 5 1 1 7 1 lam * U ≤ (R - 3000) * m)
    (hρbad : |e - c| ≤ r → R ≤ ρt) (hρlo : -(1 / 2000) ≤ ρt) :
    vF W uc ue ua dc de da i * vR lam W g c e a uc ue ua dc de da i ≤
      ρt * vF W uc ue ua dc de da i ^ 2 := by
  have hlc : Shrink.lamc = 35 / 36 := rfl
  have hl0' : 0 ≤ lam := hl0
  have hl1' : lam ≤ 1 := by linarith
  obtain ⟨hc0, hc1, he0, he1, ha0, ha1⟩ := hp
  obtain ⟨huc0, huc1, hue0, hue1, hua0, hua1⟩ := hu
  obtain ⟨hdc0, hdc1, hde0, hde1, hda0, hda1⟩ := hd
  have hv2 := sq_nonneg (vF W uc ue ua dc de da i)
  by_cases hk : |e - c| ≤ r
  · have hR := hρbad hk
    have lu := rates_lip 5 1 1 7 1 lam (c + uc) (e + ue) (a + ua) c e a U (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) huc0 huc1 hue0 hue1 hua0 hua1
      hc0 hc1 he0 he1 ha0 ha1 (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left])
      (by rwa [add_sub_cancel_left])
    have ld := rates_lip 5 1 1 7 1 lam (c + dc) (e + de) (a + da) c e a D (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) hdc0 hdc1 hde0 hde1 hda0 hda1
      hc0 hc1 he0 he1 ha0 ha1 (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left])
      (by rwa [add_sub_cancel_left])
    have hgb : |g| ≤ 3000 := by
      rw [hg]
      exact psiDot_le lam _ _ _ hl0' hl1' hdc0 hdc1 hde0 hde1 hda0 hda1
    have hL : 0 ≤ kLip 5 1 1 7 1 lam := by unfold kLip; linarith
    have h := push_bad lam W g U D m (kLip 5 1 1 7 1 lam) 3000 R c e a uc ue ua dc de da i hW hm
      hL lu.1 lu.2.1 lu.2.2 ld.1 ld.2.1 ld.2.2 hucU hueU huaU hdcD hdeD hdaD hgb hlow hbig
    nlinarith
  · push Not at hk
    have bu := abs_le.1 hucU
    have bv := abs_le.1 hueU
    have bd := abs_le.1 hdcD
    have be := abs_le.1 hdeD
    have hside : ∃ s, side s c e ∧ side s (c + uc) (e + ue) ∧ side s (c + dc) (e + de) := by
      rcases le_or_gt e c with h | h
      · rw [abs_of_nonpos (by linarith)] at hk
        exact ⟨0, Or.inl ⟨rfl, h⟩, Or.inl ⟨rfl, by linarith⟩, Or.inl ⟨rfl, by linarith⟩⟩
      · rw [abs_of_pos (by linarith)] at hk
        exact ⟨1, Or.inr ⟨rfl, h.le⟩, Or.inr ⟨rfl, by linarith⟩, Or.inr ⟨rfl, by linarith⟩⟩
    have h := push_good lam W g U D m c e a uc ue ua dc de da i hl0 hl1 hW hm
      ⟨hc0, hc1, he0, he1, ha0, ha1⟩ ⟨huc0, huc1, hue0, hue1, hua0, hua1⟩
      ⟨hdc0, hdc1, hde0, hde1, hda0, hda1⟩ hside hucU hueU huaU hdcD hdeD hdaD hg
      hlow hsmall hmax
    nlinarith

/-- The weighted faces of three paths p, p₂, p₃ (u = p₂ − p, d = p₃ − p) move at the rates `vR`,
when the weight W moves at rate W g. -/
theorem vF_deriv (lam : ℝ) (C E A C2 E2 A2 C3 E3 A3 W : ℝ → ℝ) (g t : ℝ) (i : Fin 3)
    (hC : HasDerivAt C (exoC 5 1 (C t) (E t) (A t)) t)
    (hE : HasDerivAt E (exoE 1 7 lam (E t) (A t)) t)
    (hA : HasDerivAt A (exoA 1 (C t) (E t) (A t)) t)
    (hC2 : HasDerivAt C2 (exoC 5 1 (C2 t) (E2 t) (A2 t)) t)
    (hE2 : HasDerivAt E2 (exoE 1 7 lam (E2 t) (A2 t)) t)
    (hA2 : HasDerivAt A2 (exoA 1 (C2 t) (E2 t) (A2 t)) t)
    (hC3 : HasDerivAt C3 (exoC 5 1 (C3 t) (E3 t) (A3 t)) t)
    (hE3 : HasDerivAt E3 (exoE 1 7 lam (E3 t) (A3 t)) t)
    (hA3 : HasDerivAt A3 (exoA 1 (C3 t) (E3 t) (A3 t)) t)
    (hW : HasDerivAt W (W t * g) t) :
    HasDerivAt (fun s => vF (W s) (C2 s - C s) (E2 s - E s) (A2 s - A s) (C3 s - C s)
        (E3 s - E s) (A3 s - A s) i)
      (vR lam (W t) g (C t) (E t) (A t) (C2 t - C t) (E2 t - E t) (A2 t - A t) (C3 t - C t)
        (E3 t - E t) (A3 t - A t) i) t := by
  fin_cases i
  · have h := hW.mul (((hC2.sub hC).mul (hE3.sub hE)).sub ((hE2.sub hE).mul (hC3.sub hC)))
    convert h using 1
    · funext s
      simp only [vF, Fin.zero_eta, Matrix.cons_val_zero, face1, Pi.mul_apply, Pi.sub_apply]
    · simp only [vR, Fin.zero_eta, Matrix.cons_val_zero, face1, rate1, mC, mE, add_sub_cancel,
        Pi.mul_apply, Pi.sub_apply]
      ring
  · change HasDerivAt (fun s => W s * face2 (C2 s - C s) (A2 s - A s) (C3 s - C s) (A3 s - A s) / 2)
      (W t * (g * face2 (C2 t - C t) (A2 t - A t) (C3 t - C t) (A3 t - A t) + rate2 (C t) (E t)
        (A t) (C2 t - C t) (E2 t - E t) (A2 t - A t) (C3 t - C t) (E3 t - E t) (A3 t - A t)) / 2) t
    have h := (hW.mul (((hC2.sub hC).mul (hA3.sub hA)).sub ((hA2.sub hA).mul
      (hC3.sub hC)))).div_const 2
    convert h using 1
    · funext s
      simp only [face2, Pi.mul_apply, Pi.sub_apply]
    · simp only [face2, rate2, mC, mA, add_sub_cancel, Pi.mul_apply, Pi.sub_apply]
      ring
  · have h := (hW.mul (((hE2.sub hE).mul (hA3.sub hA)).sub ((hA2.sub hA).mul
      (hE3.sub hE)))).mul_const (2 / 3)
    convert h using 1
    · funext s
      simp only [vF, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        face3, Pi.mul_apply, Pi.sub_apply]
    · simp only [vR, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        face3, rate3, mE, mA, add_sub_cancel, Pi.mul_apply, Pi.sub_apply]
      ring

/-- The faces of u ∧ d and of u ∧ (d − u) are the same. -/
theorem vF_shift (W uc ue ua dc de da : ℝ) (i : Fin 3) :
    vF W uc ue ua (dc - uc) (de - ue) (da - ua) i = vF W uc ue ua dc de da i := by
  fin_cases i <;>
    simp only [vF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, face1, face2,
      face3] <;> ring

/-- A weighted face of u ∧ d is at most 2 W U² when u and d are at most U. -/
theorem vF_small (W U uc ue ua dc de da : ℝ) (i : Fin 3) (hW : 0 ≤ W)
    (hucU : |uc| ≤ U) (hueU : |ue| ≤ U) (huaU : |ua| ≤ U)
    (hdcU : |dc| ≤ U) (hdeU : |de| ≤ U) (hdaU : |da| ≤ U) :
    |vF W uc ue ua dc de da i| ≤ W * (2 * U * U) := by
  have two : ∀ x y z w : ℝ, |x| ≤ U → |y| ≤ U → |z| ≤ U → |w| ≤ U →
      |x * y - z * w| ≤ 2 * U * U := by
    intro x y z w hx hy hz hw
    have a := abs_le.1 (mb hx hy)
    have b := abs_le.1 (mb hz hw)
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have hU : 0 ≤ U := (abs_nonneg _).trans hucU
  fin_cases i <;>
    simp only [vF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, face1, face2,
      face3]
  · rw [abs_mul, abs_of_nonneg hW]
    exact mul_le_mul_of_nonneg_left (two _ _ _ _ hucU hdeU hueU hdcU) hW
  · rw [abs_div, abs_mul, abs_of_nonneg hW, abs_two]
    have := mul_le_mul_of_nonneg_left (two _ _ _ _ hucU hdaU huaU hdcU) hW
    have h2 : 0 ≤ W * |uc * da - ua * dc| := mul_nonneg hW (abs_nonneg _)
    linarith
  · rw [abs_mul, abs_mul, abs_of_nonneg hW, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    have := mul_le_mul_of_nonneg_left (two _ _ _ _ hueU hdaU huaU hdeU) hW
    have h2 : 0 ≤ W * |ue * da - ua * de| := mul_nonneg hW (abs_nonneg _)
    linarith

set_option maxHeartbeats 1000000 in
-- one long assembly (about 300 lines of bounds); the default limit counts the whole proof.
/-- **No loops at weak forces.** At the app's constants, for every force above 0 up to λc/10, a
loop whose self C stays above 0 stands still. -/
theorem no_loop_weak (lam P : ℝ) (C E A : ℝ → ℝ) (hl0 : 0 < lam) (hl1 : lam ≤ Shrink.lamc / 10)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (exoC 5 1 (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (exoE 1 7 lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (exoA 1 (C t) (E t) (A t)) t)
    (hE0 : 0 ≤ E 0) (hE10 : E 0 ≤ 1) (hC0 : 0 ≤ C 0) (hC10 : C 0 ≤ 1)
    (hA00 : 0 ≤ A 0) (hA10 : A 0 ≤ 1)
    (hP : 0 < P) (hpC : Function.Periodic C P) (hpE : Function.Periodic E P)
    (hpA : Function.Periodic A P) (hCpos : ∀ t, 0 < C t) :
    ∀ t s, C t = C s ∧ E t = E s ∧ A t = A s := by
  by_contra hcon
  have hmove : ∃ t s, C t ≠ C s ∨ E t ≠ E s ∨ A t ≠ A s := by
    by_contra h
    push Not at h
    exact hcon h
  have hlc : Shrink.lamc = 35 / 36 := rfl
  have hlam0 : 0 < lam := hl0
  have hlam1 : lam < 1 := by linarith
  have hcube := fun t => Wedge.loop_cube 5 1 1 7 1 lam P C E A (by norm_num) (by norm_num)
    (by linarith) hC hE hA hE0 hE10 hC0 hC10 hA00 hA10 hP hpC hpE hpA t
  have hEpos := NoLoop.loop_E_pos lam P C E A hlam0 hC hE hA hE0 hE10 hC0 hC10 hA00 hA10 hP hpC
    hpE hpA hCpos hmove
  have hCc : Continuous C := loop_cont C _ P hP hpC hC
  have hEc : Continuous E := loop_cont E _ P hP hpE hE
  obtain ⟨c₀, hc₀, hCmin⟩ := NoLoop.periodic_min_pos C P hP hCc hpC hCpos
  obtain ⟨e₀, he₀, hEmin⟩ := NoLoop.periodic_min_pos E P hP hEc hpE hEpos
  obtain ⟨m₀, hm₀, h₀, hh₀, hchord⟩ := chord_margin 5 1 1 7 1 lam P C E A (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) hC hE hA hE0 hE10 hC0 hC10 hA00 hA10
    hP hpC hpE hpA hmove
  set F := kF 5 1 1 7 1 lam with hFdef
  have hF0 : 0 < F := by rw [hFdef]; unfold kF; linarith
  set L := kLip 5 1 1 7 1 lam with hLdef
  have hL0 : 0 ≤ L := by rw [hLdef]; unfold kLip; linarith
  set R := 3000 + 16 * L * F / m₀ with hRdef
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨r, hr, ρ, hρc, hρp, hρlo, hρhi, hρbad, hρint⟩ := Wedge.rate_budget lam P C E A
    hlam0.le hlam1 hC hE hA hE0 hE10 hC0 hC10 hA00 hA10 hP hpC hpE hpA hCpos hmove R (1 / 2000)
    hR0 (by norm_num)
  -- the constants
  set δ₁ := min (r / 8) (m₀ / (4000000 * F)) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδr : δ₁ ≤ r / 8 := min_le_left _ _
  have hδm : δ₁ ≤ m₀ / (4000000 * F) := min_le_right _ _
  set Wmin := exp (-100) with hWmin
  have hWmin0 : 0 < Wmin := exp_pos _
  set W0 := exp (100 - 9 / 8 * log c₀ - 11 / 4 * log e₀) with hW0
  have hW00 : 0 < W0 := exp_pos _
  set B := exp (R * P) with hB
  have hB0 : 0 < B := exp_pos _
  set h := min h₀ (min (δ₁ / (2 * F)) (δ₁ * m₀ * Wmin / (16 * W0 * F ^ 2 * B))) with hhdef
  have hh : 0 < h := lt_min hh₀ (lt_min (by positivity) (by positivity))
  have hhh₀ : h ≤ h₀ := min_le_left _ _
  have hhF : F * h ≤ δ₁ / 2 := by
    have : h ≤ δ₁ / (2 * F) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hhK : 16 * W0 * F ^ 2 * B * h ≤ δ₁ * m₀ * Wmin := by
    have : h ≤ δ₁ * m₀ * Wmin / (16 * W0 * F ^ 2 * B) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set m := h * m₀ / 2 with hmdef
  have hm : 0 < m := by positivity
  set U := F * h with hUdef
  have hU0 : 0 < U := by positivity
  -- the shifted loop and the path q above both
  have hCh : ∀ t, 0 ≤ t → HasDerivAt (fun s => C (s + h))
      (exoC 5 1 (C (t + h)) (E (t + h)) (A (t + h))) t :=
    fun t ht => (hC (t + h) (by linarith)).comp_add_const t h
  have hEh : ∀ t, 0 ≤ t → HasDerivAt (fun s => E (s + h))
      (exoE 1 7 lam (E (t + h)) (A (t + h))) t :=
    fun t ht => (hE (t + h) (by linarith)).comp_add_const t h
  have hAh : ∀ t, 0 ≤ t → HasDerivAt (fun s => A (s + h))
      (exoA 1 (C (t + h)) (E (t + h)) (A (t + h))) t :=
    fun t ht => (hA (t + h) (by linarith)).comp_add_const t h
  obtain ⟨c0a, c0b, e0a, e0b, a0a, a0b⟩ := hcube 0
  obtain ⟨cha, chb, eha, ehb, aha, ahb⟩ := hcube h
  obtain ⟨Cq, Eq, Aq, hq0C, hq0E, hq0A, hCq, hEq, hAq, hqcube⟩ := PathExists.path_exists 5 1 1 7 1
    lam (max (C 0) (C h)) (min (E 0) (E h)) (max (A 0) (A h)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (le_max_of_le_left c0a) (max_le c0b chb)
    (le_min e0a eha) (min_le_of_left_le e0b) (le_max_of_le_left a0a) (max_le a0b ahb)
  have hk1 := order_kept 5 1 1 7 1 lam C E A Cq Eq Aq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) hC hE hA hCq hEq hAq hE0 hE10 hC0 hC10 hA00 hA10
    (by rw [hq0E]; exact le_min e0a eha) (by rw [hq0E]; exact min_le_of_left_le e0b)
    (by rw [hq0C]; exact le_max_of_le_left c0a) (by rw [hq0C]; exact max_le c0b chb)
    (by rw [hq0A]; exact le_max_of_le_left a0a) (by rw [hq0A]; exact max_le a0b ahb)
    (by rw [hq0C]; exact le_max_left _ _) (by rw [hq0E]; exact min_le_left _ _)
    (by rw [hq0A]; exact le_max_left _ _)
  have hk2 := order_kept 5 1 1 7 1 lam (fun s => C (s + h)) (fun s => E (s + h))
    (fun s => A (s + h)) Cq Eq Aq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) hCh hEh hAh hCq hEq hAq (by simpa using eha) (by simpa using ehb)
    (by simpa using cha) (by simpa using chb) (by simpa using aha) (by simpa using ahb)
    (by rw [hq0E]; exact le_min e0a eha) (by rw [hq0E]; exact min_le_of_left_le e0b)
    (by rw [hq0C]; exact le_max_of_le_left c0a) (by rw [hq0C]; exact max_le c0b chb)
    (by rw [hq0A]; exact le_max_of_le_left a0a) (by rw [hq0A]; exact max_le a0b ahb)
    (by rw [hq0C]; simp) (by rw [hq0E]; simp) (by rw [hq0A]; simp)
  -- q keeps C and E above 0
  have hCqpos : ∀ t, 0 ≤ t → 0 < Cq t := fun t ht =>
    (hc₀.trans_le (hCmin t)).trans_le (hk1 t ht).1
  have hEqc : ContinuousOn Eq (Ici 0) := fun t ht => (hEq t ht).continuousAt.continuousWithinAt
  have hAqc : ContinuousOn Aq (Ici 0) := fun t ht => (hAq t ht).continuousAt.continuousWithinAt
  have hEqpos : ∀ t, 0 ≤ t → 0 < Eq t := by
    intro t ht
    refine stays_pos_upto Eq (fun s => exoE 1 7 lam (Eq s) (Aq s))
      (fun s => -lam + 7 * (1 - Aq s) * (1 - Eq s)) t ht hEq ?_ ?_ ?_
    · exact (continuousOn_const.add ((continuousOn_const.mul (continuousOn_const.sub hAqc)).mul
        (continuousOn_const.sub hEqc)))
    · intro s _ _
      rw [Shrink.log_e_rate]
      linarith
    · rw [hq0E]
      exact lt_min (he₀.trans_le (hEmin 0)) (he₀.trans_le (hEmin h))
  -- the weight
  have hWd : ∀ t, 0 ≤ t → HasDerivAt (fun s => exp (psi (Cq s) (Eq s) (Aq s)))
      (exp (psi (Cq t) (Eq t) (Aq t)) * psiDot lam (Cq t) (Eq t) (Aq t)) t := fun t ht =>
    (psi_deriv lam Cq Eq Aq t (hCq t ht) (hEq t ht) (hAq t ht) (hCqpos t ht) (hEqpos t ht)).exp
  have hWlow : ∀ t, 0 ≤ t → Wmin ≤ exp (psi (Cq t) (Eq t) (Aq t)) := by
    intro t ht
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hqcube t ht
    apply exp_le_exp.2
    have l1 : log (Cq t) ≤ 0 := log_nonpos (hCqpos t ht).le q2
    have l2 : log (Eq t) ≤ 0 := log_nonpos (hEqpos t ht).le q4
    have := psiQ_ge _ _ _ q1 q2 q3 q4 q5 q6
    unfold psi
    linarith
  have hW0le : exp (psi (Cq 0) (Eq 0) (Aq 0)) ≤ W0 := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hqcube 0 le_rfl
    apply exp_le_exp.2
    have l1 : log c₀ ≤ log (Cq 0) := log_le_log hc₀ ((hCmin 0).trans (hk1 0 le_rfl).1)
    have l2 : log e₀ ≤ log (Eq 0) := log_le_log he₀ (by rw [hq0E]; exact le_min (hEmin 0) (hEmin h))
    have := psiQ_le _ _ _ q1 q2 q3 q4 q5 q6
    unfold psi
    linarith
  -- the weighted faces and their rates
  set Wf : ℝ → ℝ := fun s => exp (psi (Cq s) (Eq s) (Aq s)) with hWf
  set V : Fin 3 → ℝ → ℝ := fun i s => vF (Wf s) (C (s + h) - C s) (E (s + h) - E s)
    (A (s + h) - A s) (Cq s - C s) (Eq s - E s) (Aq s - A s) i with hV
  set V' : Fin 3 → ℝ → ℝ := fun i s => vR lam (Wf s) (psiDot lam (Cq s) (Eq s) (Aq s)) (C s) (E s)
    (A s) (C (s + h) - C s) (E (s + h) - E s) (A (s + h) - A s) (Cq s - C s) (Eq s - E s)
    (Aq s - A s) i with hV'
  have hVd : ∀ i t, 0 ≤ t → HasDerivAt (V i) (V' i t) t := fun i t ht =>
    vF_deriv lam C E A (fun s => C (s + h)) (fun s => E (s + h)) (fun s => A (s + h)) Cq Eq Aq Wf
      _ t i (hC t ht) (hE t ht) (hA t ht) (hCh t ht) (hEh t ht) (hAh t ht) (hCq t ht) (hEq t ht)
      (hAq t ht) (hWd t ht)
  -- chords are at most U = F h
  have hsp : ∀ t, 0 ≤ t → |C (t + h) - C t| ≤ U ∧ |E (t + h) - E t| ≤ U ∧
      |A (t + h) - A t| ≤ U := by
    intro t ht
    have := speed 5 1 1 7 1 lam C E A (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) hC hE hA hE0 hE10 hC0 hC10 hA00 hA10 t (t + h) ht (by linarith)
    rw [add_sub_cancel_left] at this
    exact this
  -- the face at a time where d is at most δ₁ is pushed at most at rate ρ
  have hpush : ∀ t, 0 ≤ t → |Cq t - C t| ≤ δ₁ → |Eq t - E t| ≤ δ₁ → |Aq t - A t| ≤ δ₁ →
      ∀ i, (∀ j, |V j t| ≤ |V i t|) → V i t * V' i t ≤ ρ t * V i t ^ 2 := by
    intro t ht hdc hde hda i hmax
    obtain ⟨s1, s2, s3⟩ := hsp t ht
    set Dm := max |Cq t - C t| (max |Eq t - E t| |Aq t - A t|) with hDm
    have hDmδ : Dm ≤ δ₁ := max_le hdc (max_le hde hda)
    have hDm0 : 0 ≤ Dm := (abs_nonneg _).trans (le_max_left _ _)
    have hlow := face_low m (Wf t) (C (t + h) - C t) (E (t + h) - E t) (A (t + h) - A t)
      (Cq t - C t) (Eq t - E t) (Aq t - A t) i hm.le (exp_pos _) (hchord h hh hhh₀ t ht)
      (sub_nonneg.2 (hk1 t ht).1) (sub_nonpos.2 (hk1 t ht).2.1) (sub_nonneg.2 (hk1 t ht).2.2) hmax
    have hcp : cube (C t) (E t) (A t) := hcube t
    have hcu : cube (C t + (C (t + h) - C t)) (E t + (E (t + h) - E t))
        (A t + (A (t + h) - A t)) := by
      simp only [add_sub_cancel]
      exact hcube (t + h)
    have hcd : cube (C t + (Cq t - C t)) (E t + (Eq t - E t)) (A t + (Aq t - A t)) := by
      simp only [add_sub_cancel]
      exact hqcube t ht
    have hsmall : 500 * (U + Dm) * U ≤ m / 2000 := by
      have a : U + Dm ≤ 3 / 2 * (m₀ / (4000000 * F)) := by linarith
      have e1 : 500 * (3 / 2 * (m₀ / (4000000 * F))) * (F * h) = 3 / 16000 * (m₀ * h) := by
        field_simp
        ring
      have b := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left a (by norm_num : (0 : ℝ) ≤ 500)) hU0.le
      rw [hmdef]
      nlinarith [mul_pos hm₀ hh]
    have hbig : 8 * L * U ≤ (R - 3000) * m := by
      have : (R - 3000) * m = 8 * L * U := by
        rw [hRdef, hmdef, hUdef]
        field_simp
        ring
      linarith
    have := push_any lam (Wf t) (psiDot lam (Cq t) (Eq t) (Aq t)) U Dm m R r (ρ t) (C t) (E t)
      (A t) (C (t + h) - C t)
      (E (t + h) - E t) (A (t + h) - A t) (Cq t - C t) (Eq t - E t) (Aq t - A t) i hl0.le hl1
      (exp_pos _) hm hcp hcu hcd s1 s2 s3 (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      (by simp only [add_sub_cancel]) hlow hmax hsmall (by linarith) (by linarith) hbig
      (hρbad t) (hρlo t)
    exact this
  -- Grönwall on any window [0, τ] where d stays at most δ₁
  set G : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..s, ρ x with hGdef
  have hGd : ∀ t, HasDerivAt G (ρ t) t := fun t => (hρc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hG0 : G 0 = 0 := by simp [hGdef]
  have hGle : ∀ t, 0 ≤ t → G t - G 0 ≤ R * P := by
    intro t ht
    rw [hG0, sub_zero]
    have hneg : ∫ x in (0 : ℝ)..P, ρ x ≤ 0 := by
      have : 0 ≤ 1 / 2000 * P / 2 := by positivity
      linarith
    exact Wedge.integral_le_period ρ P R hP hρc hρp hρhi hR0 hneg t ht
  set K := W0 * (2 * U * U) with hKdef
  have hK0 : 0 < K := mul_pos hW00 (by positivity)
  have hd0 : |Cq 0 - C 0| ≤ U ∧ |Eq 0 - E 0| ≤ U ∧ |Aq 0 - A 0| ≤ U := by
    obtain ⟨s1, s2, s3⟩ := hsp 0 le_rfl
    rw [zero_add] at s1 s2 s3
    rw [hq0C, hq0E, hq0A]
    refine ⟨?_, ?_, ?_⟩
    · rcases le_total (C 0) (C h) with hc | hc
      · rwa [max_eq_right hc]
      · rw [max_eq_left hc, sub_self, abs_zero]; exact hU0.le
    · rcases le_total (E 0) (E h) with hc | hc
      · rw [min_eq_left hc, sub_self, abs_zero]; exact hU0.le
      · rwa [min_eq_right hc]
    · rcases le_total (A 0) (A h) with hc | hc
      · rwa [max_eq_right hc]
      · rw [max_eq_left hc, sub_self, abs_zero]; exact hU0.le
  have hV0 : ∀ i, |V i 0| ≤ K := by
    intro i
    obtain ⟨s1, s2, s3⟩ := hsp 0 le_rfl
    obtain ⟨d1, d2, d3⟩ := hd0
    have := vF_small (Wf 0) U _ _ _ _ _ _ i (exp_pos _).le s1 s2 s3 d1 d2 d3
    have h2 : Wf 0 * (2 * U * U) ≤ W0 * (2 * U * U) :=
      mul_le_mul_of_nonneg_right hW0le (by positivity)
    exact this.trans h2
  have gron : ∀ τ, 0 < τ → (∀ s, 0 ≤ s → s ≤ τ → |Cq s - C s| ≤ δ₁ ∧ |Eq s - E s| ≤ δ₁ ∧
      |Aq s - A s| ≤ δ₁) → ∀ i, |V i τ| ≤ K * exp (G τ - G 0) := by
    intro τ hτ hall
    exact Wedge.max_gronwall_on V V' ρ G K τ hK0.le hτ (fun i t ht _ => hVd i t ht)
      (fun t _ _ => hGd t) hV0
      (fun t ht htτ i hmax => hpush t ht (hall t ht htτ).1 (hall t ht htτ).2.1 (hall t ht htτ).2.2
        i hmax)
  -- the largest weighted face bounds d (the parallelogram is never thin)
  have dbound : ∀ t, 0 ≤ t → ∃ i, m * max |Cq t - C t| (max |Eq t - E t| |Aq t - A t|) * Wmin ≤
      2 * |V i t| ∧ m * max |Cq t - C (t + h)| (max |Eq t - E (t + h)| |Aq t - A (t + h)|) * Wmin
        ≤ 2 * |V i t| := by
    intro t ht
    obtain ⟨i, hi⟩ := Finite.exists_max (fun j => |V j t|)
    refine ⟨i, ?_, ?_⟩
    · have hlow := face_low m (Wf t) (C (t + h) - C t) (E (t + h) - E t) (A (t + h) - A t)
        (Cq t - C t) (Eq t - E t) (Aq t - A t) i hm.le (exp_pos _) (hchord h hh hhh₀ t ht)
        (sub_nonneg.2 (hk1 t ht).1) (sub_nonpos.2 (hk1 t ht).2.1) (sub_nonneg.2 (hk1 t ht).2.2) hi
      have hmD : 0 ≤ m * max |Cq t - C t| (max |Eq t - E t| |Aq t - A t|) :=
        mul_nonneg hm.le ((abs_nonneg _).trans (le_max_left _ _))
      exact (mul_le_mul_of_nonneg_left (hWlow t ht) hmD).trans hlow
    · have hmax' : ∀ j, |vF (Wf t) (C (t + h) - C t) (E (t + h) - E t) (A (t + h) - A t)
          ((Cq t - C t) - (C (t + h) - C t)) ((Eq t - E t) - (E (t + h) - E t))
          ((Aq t - A t) - (A (t + h) - A t)) j| ≤ |vF (Wf t) (C (t + h) - C t) (E (t + h) - E t)
          (A (t + h) - A t) ((Cq t - C t) - (C (t + h) - C t)) ((Eq t - E t) - (E (t + h) - E t))
          ((Aq t - A t) - (A (t + h) - A t)) i| := by
        intro j
        rw [vF_shift, vF_shift]
        exact hi j
      have hlow := face_low m (Wf t) (C (t + h) - C t) (E (t + h) - E t) (A (t + h) - A t)
        ((Cq t - C t) - (C (t + h) - C t)) ((Eq t - E t) - (E (t + h) - E t))
        ((Aq t - A t) - (A (t + h) - A t)) i hm.le (exp_pos _) (hchord h hh hhh₀ t ht)
        (by linarith [(hk2 t ht).1]) (by linarith [(hk2 t ht).2.1]) (by linarith [(hk2 t ht).2.2])
        hmax'
      rw [vF_shift] at hlow
      have e1 : Cq t - C t - (C (t + h) - C t) = Cq t - C (t + h) := by ring
      have e2 : Eq t - E t - (E (t + h) - E t) = Eq t - E (t + h) := by ring
      have e3 : Aq t - A t - (A (t + h) - A t) = Aq t - A (t + h) := by ring
      rw [e1, e2, e3] at hlow
      have hmD : 0 ≤ m * max |Cq t - C (t + h)| (max |Eq t - E (t + h)| |Aq t - A (t + h)|) :=
        mul_nonneg hm.le ((abs_nonneg _).trans (le_max_left _ _))
      exact (mul_le_mul_of_nonneg_left (hWlow t ht) hmD).trans hlow
  -- 2 K B is below m δ₁ Wmin: so on any window where d stays at most δ₁, it stays below δ₁
  have hKB : 2 * K * B < m * δ₁ * Wmin := by
    have e : 2 * K * B = h / 2 * (8 * W0 * F ^ 2 * B * h) := by
      rw [hKdef, hUdef]
      ring
    have e2 : m * δ₁ * Wmin = h / 2 * (δ₁ * m₀ * Wmin) := by
      rw [hmdef]
      ring
    have lt : 8 * W0 * F ^ 2 * B * h < δ₁ * m₀ * Wmin := by
      have : 0 < 8 * W0 * F ^ 2 * B * h := by positivity
      linarith
    rw [e, e2]
    exact mul_lt_mul_of_pos_left lt (by positivity)
  have hCqc : ContinuousOn Cq (Ici 0) := fun t ht => (hCq t ht).continuousAt.continuousWithinAt
  have hAc : Continuous A := loop_cont A _ P hP hpA hA
  have hboot : ∀ t, 0 ≤ t → 0 < δ₁ - |Cq t - C t| ∧ 0 < δ₁ - |Eq t - E t| ∧
      0 < δ₁ - |Aq t - A t| := by
    intro t ht
    obtain ⟨d1, d2, d3⟩ := hd0
    refine first_exit3 (fun s => δ₁ - |Cq s - C s|) (fun s => δ₁ - |Eq s - E s|)
      (fun s => δ₁ - |Aq s - A s|) (continuousOn_const.sub (hCqc.sub hCc.continuousOn).abs)
      (continuousOn_const.sub (hEqc.sub hEc.continuousOn).abs)
      (continuousOn_const.sub (hAqc.sub hAc.continuousOn).abs) (by linarith) (by linarith)
      (by linarith) ?_ t ht
    intro τ hτ hall
    have hall' : ∀ s, 0 ≤ s → s ≤ τ → |Cq s - C s| ≤ δ₁ ∧ |Eq s - E s| ≤ δ₁ ∧
        |Aq s - A s| ≤ δ₁ := by
      intro s hs hsτ
      obtain ⟨a1, a2, a3⟩ := hall s hs hsτ
      exact ⟨by linarith, by linarith, by linarith⟩
    rcases hτ.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact ⟨by linarith, by linarith, by linarith⟩
    · have gb := gron τ hpos hall'
      obtain ⟨i, hD1, -⟩ := dbound τ hτ
      have hexp : exp (G τ - G 0) ≤ B := exp_le_exp.2 (hGle τ hτ)
      have hV := (gb i).trans (mul_le_mul_of_nonneg_left hexp hK0.le)
      have hmw : 0 < m * Wmin := mul_pos hm hWmin0
      have hlt : m * Wmin * max |Cq τ - C τ| (max |Eq τ - E τ| |Aq τ - A τ|) < m * Wmin * δ₁ := by
        nlinarith
      have hD := lt_of_mul_lt_mul_left hlt hmw.le
      refine ⟨?_, ?_, ?_⟩
      · linarith [le_max_left |Cq τ - C τ| (max |Eq τ - E τ| |Aq τ - A τ|)]
      · linarith [(le_max_left |Eq τ - E τ| |Aq τ - A τ|).trans
          (le_max_right |Cq τ - C τ| (max |Eq τ - E τ| |Aq τ - A τ|))]
      · linarith [(le_max_right |Eq τ - E τ| |Aq τ - A τ|).trans
          (le_max_right |Cq τ - C τ| (max |Eq τ - E τ| |Aq τ - A τ|))]
  -- so the faces shrink forever; after enough periods they are too small for the chord
  set x := m ^ 2 * Wmin / (4 * K) with hxdef
  have hx : 0 < x := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (4000 * (-log x) / P)
  set τ := ((n : ℝ) + 1) * P with hτdef
  have hτ : 0 < τ := by positivity
  have gb := gron τ hτ (fun s hs _ => by
    obtain ⟨a1, a2, a3⟩ := hboot s hs
    exact ⟨by linarith, by linarith, by linarith⟩)
  have hGτ : G τ - G 0 ≤ -(((n : ℝ) + 1) * (P / 4000)) := by
    have hper := Wedge.integral_periods ρ P hρc hρp (n + 1)
    push_cast at hper
    rw [hG0, sub_zero]
    change ∫ x in (0 : ℝ)..((n : ℝ) + 1) * P, ρ x ≤ _
    rw [hper]
    have : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hρint this
    linarith
  have hlogx : -(((n : ℝ) + 1) * (P / 4000)) < log x := by
    rw [div_lt_iff₀ hP] at hn
    nlinarith
  have hexp : exp (G τ - G 0) < x := by
    calc exp (G τ - G 0) ≤ exp (-(((n : ℝ) + 1) * (P / 4000))) := exp_le_exp.2 hGτ
      _ < exp (log x) := exp_lt_exp.2 hlogx
      _ = x := exp_log hx
  obtain ⟨i, hD1, hD2⟩ := dbound τ hτ.le
  have hV : |V i τ| < K * x := (gb i).trans_lt (mul_lt_mul_of_pos_left hexp hK0)
  have hKx : 4 * (K * x) = m ^ 2 * Wmin := by
    rw [hxdef]
    field_simp
  -- the chord is the gap between the two parts of d
  have hmix := (hchord h hh hhh₀ τ hτ.le).trans (NoLoop.mix_le _ _ _)
  set D1 := max |Cq τ - C τ| (max |Eq τ - E τ| |Aq τ - A τ|) with hD1def
  set D2 := max |Cq τ - C (τ + h)| (max |Eq τ - E (τ + h)| |Aq τ - A (τ + h)|) with hD2def
  have tri : ∀ a b c : ℝ, |b - a| ≤ |c - a| + |c - b| := by
    intro a b c
    have : b - a = (c - a) - (c - b) := by ring
    rw [this]
    exact abs_sub _ _
  have hu : max |C (τ + h) - C τ| (max |E (τ + h) - E τ| |A (τ + h) - A τ|) ≤ D1 + D2 := by
    have c1 := tri (C τ) (C (τ + h)) (Cq τ)
    have c2 := tri (E τ) (E (τ + h)) (Eq τ)
    have c3 := tri (A τ) (A (τ + h)) (Aq τ)
    have m1 : |Cq τ - C τ| ≤ D1 := le_max_left _ _
    have m2 : |Eq τ - E τ| ≤ D1 := (le_max_left _ _).trans (le_max_right _ _)
    have m3 : |Aq τ - A τ| ≤ D1 := (le_max_right _ _).trans (le_max_right _ _)
    have n1 : |Cq τ - C (τ + h)| ≤ D2 := le_max_left _ _
    have n2 : |Eq τ - E (τ + h)| ≤ D2 := (le_max_left _ _).trans (le_max_right _ _)
    have n3 : |Aq τ - A (τ + h)| ≤ D2 := (le_max_right _ _).trans (le_max_right _ _)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hmm : m * m * Wmin ≤ m * (D1 + D2) * Wmin := by
    have := mul_le_mul_of_nonneg_left (hmix.trans hu) hm.le
    exact mul_le_mul_of_nonneg_right this hWmin0.le
  nlinarith

end NoLoopWeak
