import Return
import Shrink

/-!
# Faces of a small parallelogram along the flow (app constants)

The next piece of the long build toward "no loops below λc". Take three nearby paths: p, the same
path a short time later (p + u, so u is a chord of the loop), and a path q = p + d. The three
faces of the parallelogram spanned by u and d are

  w₁ = u_C d_E − u_E d_C,  w₂ = u_C d_A − u_A d_C,  w₃ = u_E d_A − u_A d_E.

Each path follows the rates, so the faces move too. This file proves the exact rule for that
movement, up to an error. Away from the kink E = C, the faces move by the second compound of the
Jacobian at q (the matrix whose rows `Shrink.area_shrinks` bounds), and the error is at most
250 (U + D) U D when each part of u is at most U and each part of d is at most D (`face_rates`).
The error is a polynomial; each of its terms has a part of u, a part of d and one more part of
either, so the bound comes from term-by-term estimates (`err_uC`, `err_uE`, `err_dC`, `err_dE`).

Weighted by W and by (1, ½, 1), the largest face then shrinks at the row's rate plus the weight's
own rate g, up to the same error (`face_push1`, `face_push2`, `face_push3`). With g the Dulac
rate `Shrink.psiDot` at q, `area_shrinks` makes that rate at most −1/1000 (`rows_shrink`).

What is not here: the time-dependent assembly (the faces along actual paths, the size of d, and
the contradiction with a loop). That is the last step of the long build.
-/

namespace Faces

open Return Shrink

/-- The cube [0, 1]³. -/
def cube (c e a : ℝ) : Prop := 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ a ∧ a ≤ 1

/-- The side of the kink E = C: s = 0 where E ≤ C, s = 1 where C ≤ E. -/
def side (s c e : ℝ) : Prop := (s = 0 ∧ e ≤ c) ∨ (s = 1 ∧ c ≤ e)

/-- Jacobian entry ∂C'/∂C. -/
noncomputable def j11 (C E A : ℝ) : ℝ := 5 * A * (1 - 2 * C) - E
/-- Jacobian entry ∂C'/∂A. -/
noncomputable def j13 (C : ℝ) : ℝ := 5 * C * (1 - C)
/-- Jacobian entry ∂E'/∂E. -/
noncomputable def j22 (lam E A : ℝ) : ℝ := -lam + 7 * (1 - A) * (1 - 2 * E)
/-- Jacobian entry ∂E'/∂A. -/
noncomputable def j23 (E : ℝ) : ℝ := -7 * (1 - E) * E

/-- How much the C rate changes from (c, e, a) to (c + x, e + y, a + z). -/
noncomputable def mC (c e a x y z : ℝ) : ℝ := exoC 5 1 (c + x) (e + y) (a + z) - exoC 5 1 c e a
/-- How much the E rate changes. -/
noncomputable def mE (lam e a y z : ℝ) : ℝ := exoE 1 7 lam (e + y) (a + z) - exoE 1 7 lam e a
/-- How much the A rate changes. -/
noncomputable def mA (c e a x y z : ℝ) : ℝ := exoA 1 (c + x) (e + y) (a + z) - exoA 1 c e a

/-- The C–E face of u ∧ d. -/
def face1 (uc ue dc de : ℝ) : ℝ := uc * de - ue * dc
/-- The C–A face of u ∧ d. -/
def face2 (uc ua dc da : ℝ) : ℝ := uc * da - ua * dc
/-- The E–A face of u ∧ d. -/
def face3 (ue ua de da : ℝ) : ℝ := ue * da - ua * de

/-- The rate of the C–E face (product rule, with u' and d' the rate changes). -/
noncomputable def rate1 (lam c e a uc ue ua dc de da : ℝ) : ℝ :=
  mC c e a uc ue ua * de + uc * mE lam e a de da - mE lam e a ue ua * dc - ue * mC c e a dc de da
/-- The rate of the C–A face. -/
noncomputable def rate2 (c e a uc ue ua dc de da : ℝ) : ℝ :=
  mC c e a uc ue ua * da + uc * mA c e a dc de da - mA c e a uc ue ua * dc - ua * mC c e a dc de da
/-- The rate of the E–A face. -/
noncomputable def rate3 (lam c e a uc ue ua dc de da : ℝ) : ℝ :=
  mE lam e a ue ua * da + ue * mA c e a dc de da - mA c e a uc ue ua * de - ua * mE lam e a de da

/-- A product of two bounded numbers is bounded by the product of the bounds. -/
private theorem mb {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- The C-part of the chord's rate, less its linear part at q, is second order. -/
theorem err_uC (c e a uc ue ua dc de da U D : ℝ) (hc1 : |c| ≤ 1) (ha1 : |a| ≤ 1)
    (hucU : |uc| ≤ U) (hueU : |ue| ≤ U) (hua1 : |ua| ≤ 1) (huaU : |ua| ≤ U) (hdc1 : |dc| ≤ 1)
    (hdcD : |dc| ≤ D) (hdeD : |de| ≤ D) (hda1 : |da| ≤ 1) (hdaD : |da| ≤ D) :
    |mC c e a uc ue ua - (j11 (c + dc) (e + de) (a + da) * uc - (c + dc) * ue + j13 (c + dc) *
      ua)| ≤ 26 * U * U + 57 * U * D := by
  have key : mC c e a uc ue ua - (j11 (c + dc) (e + de) (a + da) * uc - (c + dc) * ue + j13 (c +
    dc) * ua) =
      10*a*dc*uc - 5*a*uc^2 + 10*c*da*uc + 10*c*dc*ua - 10*c*ua*uc + 10*da*dc*uc - 5*da*uc +
        5*dc^2*ua - 5*dc*ua + dc*ue + de*uc - 5*ua*uc^2 + 5*ua*uc - uc*ue := by
    unfold mC j11 j13 exoC
    ring
  rw [key]
  have f0 := abs_le.mp (mb (mb hc1 hucU) huaU)
  have f1 := abs_le.mp (mb (mb hc1 hucU) hdaD)
  have f2 := abs_le.mp (mb (mb hc1 huaU) hdcD)
  have f3 := abs_le.mp (mb (mb ha1 hucU) hucU)
  have f4 := abs_le.mp (mb (mb ha1 hucU) hdcD)
  have f5 := abs_le.mp (mb (mb hucU hucU) hua1)
  have f6 := abs_le.mp (mb hucU hueU)
  have f7 := abs_le.mp (mb hucU huaU)
  have f8 := abs_le.mp (mb (mb hucU hdcD) hda1)
  have f9 := abs_le.mp (mb hucU hdeD)
  have f10 := abs_le.mp (mb hucU hdaD)
  have f11 := abs_le.mp (mb hueU hdcD)
  have f12 := abs_le.mp (mb (mb huaU hdcD) hdc1)
  have f13 := abs_le.mp (mb huaU hdcD)
  rw [abs_le]
  constructor <;> linarith [f0.1, f0.2, f1.1, f1.2, f2.1, f2.2, f3.1, f3.2, f4.1, f4.2, f5.1,
    f5.2, f6.1, f6.2, f7.1, f7.2, f8.1, f8.2, f9.1, f9.2, f10.1, f10.2, f11.1, f11.2, f12.1,
    f12.2, f13.1, f13.2]

/-- The E-part of the chord's rate, less its linear part at q, is second order. -/
theorem err_uE (lam e a ue ua de da U D : ℝ) (he1 : |e| ≤ 1) (ha1 : |a| ≤ 1) (hueU : |ue| ≤ U)
    (hua1 : |ua| ≤ 1) (huaU : |ua| ≤ U) (hde1 : |de| ≤ 1) (hdeD : |de| ≤ D) (hda1 : |da| ≤ 1)
    (hdaD : |da| ≤ D) :
    |mE lam e a ue ua - (j22 lam (e + de) (a + da) * ue + j23 (e + de) * ua)| ≤ 42 * U * U + 91 *
      U * D := by
  have key : mE lam e a ue ua - (j22 lam (e + de) (a + da) * ue + j23 (e + de) * ua) =
      -14*a*de*ue + 7*a*ue^2 - 14*da*de*ue - 14*da*e*ue + 7*da*ue - 7*de^2*ua - 14*de*e*ua +
        7*de*ua + 14*de*ue + 14*e*ua*ue + 7*ua*ue^2 - 7*ua*ue - 7*ue^2 := by
    unfold mE j22 j23 exoE
    ring
  rw [key]
  have f0 := abs_le.mp (mb (mb he1 hueU) huaU)
  have f1 := abs_le.mp (mb (mb he1 hueU) hdaD)
  have f2 := abs_le.mp (mb (mb he1 huaU) hdeD)
  have f3 := abs_le.mp (mb (mb ha1 hueU) hueU)
  have f4 := abs_le.mp (mb (mb ha1 hueU) hdeD)
  have f5 := abs_le.mp (mb (mb hueU hueU) hua1)
  have f6 := abs_le.mp (mb hueU hueU)
  have f7 := abs_le.mp (mb hueU huaU)
  have f8 := abs_le.mp (mb (mb hueU hdeD) hda1)
  have f9 := abs_le.mp (mb hueU hdeD)
  have f10 := abs_le.mp (mb hueU hdaD)
  have f11 := abs_le.mp (mb (mb huaU hdeD) hde1)
  have f12 := abs_le.mp (mb huaU hdeD)
  rw [abs_le]
  constructor <;> linarith [f0.1, f0.2, f1.1, f1.2, f2.1, f2.2, f3.1, f3.2, f4.1, f4.2, f5.1,
    f5.2, f6.1, f6.2, f7.1, f7.2, f8.1, f8.2, f9.1, f9.2, f10.1, f10.2, f11.1, f11.2, f12.1,
    f12.2]

/-- The C-part of the gap's rate, less its linear part at q, is second order. -/
theorem err_dC (c e a dc de da D : ℝ) (hc1 : |c| ≤ 1) (ha1 : |a| ≤ 1) (hdcD : |dc| ≤ D)
    (hdeD : |de| ≤ D) (hda1 : |da| ≤ 1) (hdaD : |da| ≤ D) :
    |mC c e a dc de da - (j11 (c + dc) (e + de) (a + da) * dc - (c + dc) * de + j13 (c + dc) *
      da)| ≤ 31 * D * D := by
  have key : mC c e a dc de da - (j11 (c + dc) (e + de) (a + da) * dc - (c + dc) * de + j13 (c +
    dc) * da) =
      5*a*dc^2 + 10*c*da*dc + 10*da*dc^2 - 5*da*dc + dc*de := by
    unfold mC j11 j13 exoC
    ring
  rw [key]
  have f0 := abs_le.mp (mb (mb hc1 hdcD) hdaD)
  have f1 := abs_le.mp (mb (mb ha1 hdcD) hdcD)
  have f2 := abs_le.mp (mb (mb hdcD hdcD) hda1)
  have f3 := abs_le.mp (mb hdcD hdeD)
  have f4 := abs_le.mp (mb hdcD hdaD)
  rw [abs_le]
  constructor <;> linarith [f0.1, f0.2, f1.1, f1.2, f2.1, f2.2, f3.1, f3.2, f4.1, f4.2]

/-- The E-part of the gap's rate, less its linear part at q, is second order. -/
theorem err_dE (lam e a de da D : ℝ) (he1 : |e| ≤ 1) (ha1 : |a| ≤ 1) (hdeD : |de| ≤ D)
    (hda1 : |da| ≤ 1) (hdaD : |da| ≤ D) :
    |mE lam e a de da - (j22 lam (e + de) (a + da) * de + j23 (e + de) * da)| ≤ 49 * D * D := by
  have key : mE lam e a de da - (j22 lam (e + de) (a + da) * de + j23 (e + de) * da) =
      -7*a*de^2 - 14*da*de^2 - 14*da*de*e + 7*da*de + 7*de^2 := by
    unfold mE j22 j23 exoE
    ring
  rw [key]
  have f0 := abs_le.mp (mb (mb he1 hdeD) hdaD)
  have f1 := abs_le.mp (mb (mb ha1 hdeD) hdeD)
  have f2 := abs_le.mp (mb (mb hdeD hdeD) hda1)
  have f3 := abs_le.mp (mb hdeD hdeD)
  have f4 := abs_le.mp (mb hdeD hdaD)
  rw [abs_le]
  constructor <;> linarith [f0.1, f0.2, f1.1, f1.2, f2.1, f2.2, f3.1, f3.2, f4.1, f4.2]

/-- On one side of the kink the A rate is linear: 1 − s(E − C) − A. -/
theorem exoA_side (s c e a : ℝ) (h : side s c e) : exoA 1 c e a = 1 - s * (e - c) - a := by
  unfold exoA
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith)]
    ring

/-- **Face rates.** If p, p + u and p + d are in the cube and on one side s of the kink, each
face moves by the second compound of the Jacobian at q = p + d, up to 250 (U + D) U D. -/
theorem face_rates (lam s c e a uc ue ua dc de da U D : ℝ) (hp : cube c e a)
    (hu : cube (c + uc) (e + ue) (a + ua)) (hd : cube (c + dc) (e + de) (a + da))
    (hsp : side s c e) (hsu : side s (c + uc) (e + ue)) (hsd : side s (c + dc) (e + de))
    (hucU : |uc| ≤ U) (hueU : |ue| ≤ U) (huaU : |ua| ≤ U)
    (hdcD : |dc| ≤ D) (hdeD : |de| ≤ D) (hdaD : |da| ≤ D) :
    |rate1 lam c e a uc ue ua dc de da - ((j11 (c + dc) (e + de) (a + da) + j22 lam (e + de)
        (a + da)) * face1 uc ue dc de + j23 (e + de) * face2 uc ua dc da
        - j13 (c + dc) * face3 ue ua de da)| ≤ 250 * (U + D) * U * D ∧
    |rate2 c e a uc ue ua dc de da - (-s * face1 uc ue dc de + (j11 (c + dc) (e + de) (a + da)
        - 1) * face2 uc ua dc da - (c + dc) * face3 ue ua de da)| ≤ 250 * (U + D) * U * D ∧
    |rate3 lam c e a uc ue ua dc de da - (-s * face1 uc ue dc de + (j22 lam (e + de) (a + da)
        - 1) * face3 ue ua de da)| ≤ 250 * (U + D) * U * D := by
  obtain ⟨hc0, hc1, he0, he1, ha0, ha1⟩ := hp
  obtain ⟨huc0, huc1, hue0, hue1, hua0, hua1⟩ := hu
  obtain ⟨hdc0, hdc1, hde0, hde1, hda0, hda1⟩ := hd
  have ac : |c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ae : |e| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have aa : |a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have auc : |uc| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have aua : |ua| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have adc : |dc| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ade : |de| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ada : |da| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hU : 0 ≤ U := (abs_nonneg _).trans hucU
  have hD : 0 ≤ D := (abs_nonneg _).trans hdcD
  have hUUD : 0 ≤ U * U * D := mul_nonneg (mul_nonneg hU hU) hD
  have hUDD : 0 ≤ U * D * D := mul_nonneg (mul_nonneg hU hD) hD
  have x1 := err_uC c e a uc ue ua dc de da U D ac aa hucU hueU aua huaU adc hdcD hdeD ada hdaD
  have x2 := err_uE lam e a ue ua de da U D ae aa hueU aua huaU ade hdeD ada hdaD
  have x3 := err_dC c e a dc de da D ac aa hdcD hdeD ada hdaD
  have x4 := err_dE lam e a de da D ae aa hdeD ada hdaD
  have mAu : mA c e a uc ue ua = s * uc - s * ue - ua := by
    unfold mA
    rw [exoA_side s _ _ _ hsu, exoA_side s _ _ _ hsp]
    ring
  have mAd : mA c e a dc de da = s * dc - s * de - da := by
    unfold mA
    rw [exoA_side s _ _ _ hsd, exoA_side s _ _ _ hsp]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have g1 := abs_le.mp (mb x1 hdeD)
    have g2 := abs_le.mp (mb hucU x4)
    have g3 := abs_le.mp (mb x2 hdcD)
    have g4 := abs_le.mp (mb hueU x3)
    rw [abs_le]
    unfold rate1 face1 face2 face3
    constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, g4.1, g4.2]
  · have g1 := abs_le.mp (mb x1 hdaD)
    have g4 := abs_le.mp (mb huaU x3)
    rw [abs_le]
    unfold rate2 face1 face2 face3
    rw [mAu, mAd]
    constructor <;> linarith [g1.1, g1.2, g4.1, g4.2]
  · have g1 := abs_le.mp (mb x2 hdaD)
    have g4 := abs_le.mp (mb huaU x4)
    rw [abs_le]
    unfold rate3 face1 face3
    rw [mAu, mAd]
    constructor <;> linarith [g1.1, g1.2, g4.1, g4.2]

/-- The largest of three numbers, pushed by a row: the diagonal B plus the sizes of the two
off-diagonal entries, plus the remainder's size. -/
theorem push_core (vi vj vk g B α β R : ℝ) (hj : |vj| ≤ |vi|) (hk : |vk| ≤ |vi|) :
    vi * (g * vi + B * vi + α * vj + β * vk + R) ≤
      (g + B + |α| + |β|) * vi ^ 2 + |R| * |vi| := by
  have off : ∀ γ v : ℝ, |v| ≤ |vi| → vi * (γ * v) ≤ |γ| * vi ^ 2 := by
    intro γ v hv
    calc vi * (γ * v) ≤ |vi * (γ * v)| := le_abs_self _
      _ = |γ| * (|vi| * |v|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |γ| * (|vi| * |vi|) := by gcongr
      _ = |γ| * vi ^ 2 := by rw [abs_mul_abs_self, sq]
  have hR : vi * R ≤ |R| * |vi| := by
    calc vi * R ≤ |vi * R| := le_abs_self _
      _ = |R| * |vi| := by rw [abs_mul, mul_comm]
  have h1 := off α vj hj
  have h2 := off β vk hk
  have e : vi * (g * vi + B * vi + α * vj + β * vk + R) =
      (g + B) * vi ^ 2 + vi * (α * vj) + vi * (β * vk) + vi * R := by ring
  rw [e]
  linarith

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

/-- **The C–E face pushed.** If the weighted C–E face W w₁ is the largest of W w₁, W w₂/2,
W w₃, it moves at most at rate row₁(q) + g, up to the remainder. -/
theorem face_push1 (lam s W g U D c e a uc ue ua dc de da : ℝ) (hW : 0 < W) (hp : cube c e a)
    (hu : cube (c + uc) (e + ue) (a + ua)) (hd : cube (c + dc) (e + de) (a + da))
    (hsp : side s c e) (hsu : side s (c + uc) (e + ue)) (hsd : side s (c + dc) (e + de))
    (hucU : |uc| ≤ U) (hueU : |ue| ≤ U) (huaU : |ua| ≤ U)
    (hdcD : |dc| ≤ D) (hdeD : |de| ≤ D) (hdaD : |da| ≤ D)
    (h2 : |W * face2 uc ua dc da / 2| ≤ |W * face1 uc ue dc de|)
    (h3 : |W * face3 ue ua de da| ≤ |W * face1 uc ue dc de|) :
    W * face1 uc ue dc de * (W * (g * face1 uc ue dc de + rate1 lam c e a uc ue ua dc de da)) ≤
      (row1 lam (c + dc) (e + de) (a + da) + g) * (W * face1 uc ue dc de) ^ 2
        + 250 * (U + D) * U * D * W * |W * face1 uc ue dc de| := by
  obtain ⟨R, -, -⟩ := face_rates lam s c e a uc ue ua dc de da U D hp hu hd hsp hsu hsd
    hucU hueU huaU hdcD hdeD hdaD
  obtain ⟨-, -, -, -, -, -⟩ := hp
  obtain ⟨hdc0, hdc1, hde0, hde1, -, -⟩ := hd
  obtain ⟨s23, s13⟩ := q_signs (c + dc) (e + de) hdc0 hdc1 hde0 hde1
  have key := push_core (W * face1 uc ue dc de) (W * face2 uc ua dc da / 2)
    (W * face3 ue ua de da) g (j11 (c + dc) (e + de) (a + da) + j22 lam (e + de) (a + da))
    (2 * j23 (e + de)) (-j13 (c + dc))
    (W * 1 * (rate1 lam c e a uc ue ua dc de da - ((j11 (c + dc) (e + de) (a + da) + j22 lam
      (e + de) (a + da)) * face1 uc ue dc de + j23 (e + de) * face2 uc ua dc da
      - j13 (c + dc) * face3 ue ua de da))) h2 h3
  rw [abs_of_nonpos (by linarith), abs_neg, abs_of_nonneg s13] at key
  have hrb := rem_bound W 1 _ _ (W * face1 uc ue dc de) hW zero_le_one le_rfl R
  have hrow : row1 lam (c + dc) (e + de) (a + da) = j11 (c + dc) (e + de) (a + da)
      + j22 lam (e + de) (a + da) + -(2 * j23 (e + de)) + j13 (c + dc) := by
    unfold row1 j11 j22 j23 j13
    ring
  rw [hrow]
  have e : W * face1 uc ue dc de * (W * (g * face1 uc ue dc de + rate1 lam c e a uc ue ua dc de da))
      = W * face1 uc ue dc de * (g * (W * face1 uc ue dc de) + (j11 (c + dc) (e + de) (a + da)
        + j22 lam (e + de) (a + da)) * (W * face1 uc ue dc de) + 2 * j23 (e + de) *
        (W * face2 uc ua dc da / 2) + -j13 (c + dc) * (W * face3 ue ua de da)
        + W * 1 * (rate1 lam c e a uc ue ua dc de da - ((j11 (c + dc) (e + de) (a + da)
        + j22 lam (e + de) (a + da)) * face1 uc ue dc de + j23 (e + de) * face2 uc ua dc da
        - j13 (c + dc) * face3 ue ua de da))) := by ring
  rw [e]
  linarith

/-- **The C–A face pushed.** If W w₂/2 is the largest weighted face, it moves at most at rate
row₂(q) + g, up to the remainder. -/
theorem face_push2 (lam s W g U D c e a uc ue ua dc de da : ℝ) (hW : 0 < W) (hp : cube c e a)
    (hu : cube (c + uc) (e + ue) (a + ua)) (hd : cube (c + dc) (e + de) (a + da))
    (hsp : side s c e) (hsu : side s (c + uc) (e + ue)) (hsd : side s (c + dc) (e + de))
    (hucU : |uc| ≤ U) (hueU : |ue| ≤ U) (huaU : |ua| ≤ U)
    (hdcD : |dc| ≤ D) (hdeD : |de| ≤ D) (hdaD : |da| ≤ D)
    (h1 : |W * face1 uc ue dc de| ≤ |W * face2 uc ua dc da / 2|)
    (h3 : |W * face3 ue ua de da| ≤ |W * face2 uc ua dc da / 2|) :
    W * face2 uc ua dc da / 2 * (W * (g * face2 uc ua dc da + rate2 c e a uc ue ua dc de da) / 2)
      ≤ (row2 s (c + dc) (e + de) (a + da) + g) * (W * face2 uc ua dc da / 2) ^ 2
        + 250 * (U + D) * U * D * W * |W * face2 uc ua dc da / 2| := by
  obtain ⟨-, R, -⟩ := face_rates lam s c e a uc ue ua dc de da U D hp hu hd hsp hsu hsd
    hucU hueU huaU hdcD hdeD hdaD
  obtain ⟨hdc0, -, -, -, -, -⟩ := hd
  have hs0 : 0 ≤ s := by rcases hsp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have key := push_core (W * face2 uc ua dc da / 2) (W * face1 uc ue dc de)
    (W * face3 ue ua de da) g (j11 (c + dc) (e + de) (a + da) - 1) (-s / 2) (-(c + dc) / 2)
    (W * (1 / 2) * (rate2 c e a uc ue ua dc de da - (-s * face1 uc ue dc de
      + (j11 (c + dc) (e + de) (a + da) - 1) * face2 uc ua dc da - (c + dc) * face3 ue ua de da)))
    h1 h3
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at key
  have hrb := rem_bound W (1 / 2) _ _ (W * face2 uc ua dc da / 2) hW (by norm_num) (by norm_num) R
  have hrow : row2 s (c + dc) (e + de) (a + da) = j11 (c + dc) (e + de) (a + da) - 1
      + -(-s / 2) + -(-(c + dc) / 2) := by
    unfold row2 j11
    ring
  rw [hrow]
  have e : W * face2 uc ua dc da / 2 * (W * (g * face2 uc ua dc da
      + rate2 c e a uc ue ua dc de da) / 2) = W * face2 uc ua dc da / 2 *
      (g * (W * face2 uc ua dc da / 2) + (j11 (c + dc) (e + de) (a + da) - 1) *
        (W * face2 uc ua dc da / 2) + -s / 2 * (W * face1 uc ue dc de)
        + -(c + dc) / 2 * (W * face3 ue ua de da)
        + W * (1 / 2) * (rate2 c e a uc ue ua dc de da - (-s * face1 uc ue dc de
        + (j11 (c + dc) (e + de) (a + da) - 1) * face2 uc ua dc da
        - (c + dc) * face3 ue ua de da))) := by ring
  rw [e]
  linarith

/-- **The E–A face pushed.** If W w₃ is the largest weighted face, it moves at most at rate
row₃(q) + g, up to the remainder. -/
theorem face_push3 (lam s W g U D c e a uc ue ua dc de da : ℝ) (hW : 0 < W) (hp : cube c e a)
    (hu : cube (c + uc) (e + ue) (a + ua)) (hd : cube (c + dc) (e + de) (a + da))
    (hsp : side s c e) (hsu : side s (c + uc) (e + ue)) (hsd : side s (c + dc) (e + de))
    (hucU : |uc| ≤ U) (hueU : |ue| ≤ U) (huaU : |ua| ≤ U)
    (hdcD : |dc| ≤ D) (hdeD : |de| ≤ D) (hdaD : |da| ≤ D)
    (h1 : |W * face1 uc ue dc de| ≤ |W * face3 ue ua de da|)
    (h2 : |W * face2 uc ua dc da / 2| ≤ |W * face3 ue ua de da|) :
    W * face3 ue ua de da * (W * (g * face3 ue ua de da + rate3 lam c e a uc ue ua dc de da)) ≤
      (row3 s lam (e + de) (a + da) + g) * (W * face3 ue ua de da) ^ 2
        + 250 * (U + D) * U * D * W * |W * face3 ue ua de da| := by
  obtain ⟨-, -, R⟩ := face_rates lam s c e a uc ue ua dc de da U D hp hu hd hsp hsu hsd
    hucU hueU huaU hdcD hdeD hdaD
  have hs0 : 0 ≤ s := by rcases hsp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have key := push_core (W * face3 ue ua de da) (W * face1 uc ue dc de)
    (W * face2 uc ua dc da / 2) g (j22 lam (e + de) (a + da) - 1) (-s) 0
    (W * 1 * (rate3 lam c e a uc ue ua dc de da - (-s * face1 uc ue dc de
      + (j22 lam (e + de) (a + da) - 1) * face3 ue ua de da))) h1 h2
  rw [abs_of_nonpos (by linarith), abs_zero] at key
  have hrb := rem_bound W 1 _ _ (W * face3 ue ua de da) hW zero_le_one le_rfl R
  have hrow : row3 s lam (e + de) (a + da) = j22 lam (e + de) (a + da) - 1 + -(-s) + 0 := by
    unfold row3 j22
    ring
  rw [hrow]
  have e : W * face3 ue ua de da * (W * (g * face3 ue ua de da
      + rate3 lam c e a uc ue ua dc de da)) = W * face3 ue ua de da *
      (g * (W * face3 ue ua de da) + (j22 lam (e + de) (a + da) - 1) * (W * face3 ue ua de da)
        + -s * (W * face1 uc ue dc de) + 0 * (W * face2 uc ua dc da / 2)
        + W * 1 * (rate3 lam c e a uc ue ua dc de da - (-s * face1 uc ue dc de
        + (j22 lam (e + de) (a + da) - 1) * face3 ue ua de da))) := by ring
  rw [e]
  linarith

/-- **Rows shrink at q.** With the Dulac rate as the weight's rate, every row is at most
−1/1000 (`Shrink.area_shrinks`, on q's side of the kink). -/
theorem rows_shrink (lam s C E A : ℝ) (hl0 : lamc / 10 ≤ lam) (hl1 : lam ≤ lamc)
    (hq : cube C E A) (hs : side s C E) :
    row1 lam C E A + psiDot lam C E A ≤ -1 / 1000 ∧ row2 s C E A + psiDot lam C E A ≤ -1 / 1000 ∧
      row3 s lam E A + psiDot lam C E A ≤ -1 / 1000 := by
  obtain ⟨hc0, hc1, he0, he1, ha0, ha1⟩ := hq
  have h := area_shrinks lam C E A hl0 hl1 hc0 hc1 he0 he1 ha0 ha1
  rcases hs with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · exact h.1 hs
  · exact h.2 hs

end Faces
