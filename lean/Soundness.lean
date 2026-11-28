import Return
import PathExists
import Certify

/-!
# Theorem 4: Algorithm 1 is sound

Algorithm 1 (`certify.py`) carries two points in y = (ℓ, E, A), ℓ = ln C: a lower point and
an upper point in the order (ℓ up, E down, A up). Each step moves a point by its Euler step
h f(y) and then widens it by the remainder Δ (`Certify.Dl`, `DE`, `DA`, with rounding room ρ),
clipping E and A to [0, 1] and the upper ℓ to at most 0.

This file proves Theorem 4 (a) of the paper for a constant force: at every step n,

  lower point ≤ the exact state at time n h ≤ upper point.

The proof puts three files together. From a point in the cube, PathExists gives an exact path.
Certify says one step of it lands within Δ of the Euler step, so inside the widened point.
Return's Kamke order (`order_kept`) says the path from the lower point stays below the true
path, and the path from the upper point stays above it. Induction on n finishes the proof.
-/

namespace Soundness

/-- The field of Algorithm 1 in y = (ℓ, E, A). -/
noncomputable def fl (α γ : ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  Certify.gl α γ (Real.exp y.1) y.2.1 y.2.2
noncomputable def fE (β δ lam : ℝ) (y : ℝ × ℝ × ℝ) : ℝ := Certify.exoE β δ lam y.2.1 y.2.2
noncomputable def fA (η : ℝ) (y : ℝ × ℝ × ℝ) : ℝ := Certify.exoA η (Real.exp y.1) y.2.1 y.2.2

/-- The remainders Δ of one step from y, with rounding room ρ. -/
noncomputable def dl (α β γ δ η lam h ρ : ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  Certify.Dl α β γ δ η lam h ρ (fl α γ y) (fE β δ lam y) (fA η y)
noncomputable def dE (α β γ δ η lam h ρ : ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  Certify.DE α β γ δ η lam h ρ (fE β δ lam y) (fA η y)
noncomputable def dA (α β γ δ η lam h ρ : ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  Certify.DA α β γ δ η lam h ρ (fl α γ y) (fE β δ lam y) (fA η y)

/-- One step of the lower point, as in `certify.py`. -/
noncomputable def stepLo (α β γ δ η lam h ρ : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (y.1 + h * fl α γ y - dl α β γ δ η lam h ρ y,
    min 1 (y.2.1 + h * fE β δ lam y + dE α β γ δ η lam h ρ y),
    max 0 (y.2.2 + h * fA η y - dA α β γ δ η lam h ρ y))

/-- One step of the upper point, as in `certify.py`. -/
noncomputable def stepHi (α β γ δ η lam h ρ : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (min 0 (y.1 + h * fl α γ y + dl α β γ δ η lam h ρ y),
    max 0 (y.2.1 + h * fE β δ lam y - dE α β γ δ η lam h ρ y),
    min 1 (y.2.2 + h * fA η y + dA α β γ δ η lam h ρ y))

/-- The lower point after n steps. -/
noncomputable def lo (α β γ δ η lam h ρ : ℝ) (y0 : ℝ × ℝ × ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => y0
  | n + 1 => stepLo α β γ δ η lam h ρ (lo α β γ δ η lam h ρ y0 n)

/-- The upper point after n steps. -/
noncomputable def hi (α β γ δ η lam h ρ : ℝ) (y0 : ℝ × ℝ × ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => y0
  | n + 1 => stepHi α β γ δ η lam h ρ (hi α β γ δ η lam h ρ y0 n)

/-- y sits below the state (C, E, A) in the order (ℓ up, E down, A up). -/
abbrev below (y : ℝ × ℝ × ℝ) (C E A : ℝ) : Prop :=
  y.1 ≤ Real.log C ∧ E ≤ y.2.1 ∧ y.2.2 ≤ A

/-- y sits above the state (C, E, A) in the order. -/
abbrev above (y : ℝ × ℝ × ℝ) (C E A : ℝ) : Prop :=
  Real.log C ≤ y.1 ∧ y.2.1 ≤ E ∧ A ≤ y.2.2

/-- The lower point's E stays at most 1 and its A at least 0 (the clips). -/
theorem lo_box (α β γ δ η lam h ρ : ℝ) (y0 : ℝ × ℝ × ℝ) (h1 : y0.2.1 ≤ 1) (h2 : 0 ≤ y0.2.2) :
    ∀ n, (lo α β γ δ η lam h ρ y0 n).2.1 ≤ 1 ∧ 0 ≤ (lo α β γ δ η lam h ρ y0 n).2.2 := by
  intro n
  cases n with
  | zero => exact ⟨h1, h2⟩
  | succ n =>
    change min 1 _ ≤ 1 ∧ 0 ≤ max 0 _
    exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- The upper point's ℓ stays at most 0, its E at least 0 and its A at most 1 (the clips). -/
theorem hi_box (α β γ δ η lam h ρ : ℝ) (y0 : ℝ × ℝ × ℝ) (h1 : y0.1 ≤ 0) (h2 : 0 ≤ y0.2.1)
    (h3 : y0.2.2 ≤ 1) :
    ∀ n, (hi α β γ δ η lam h ρ y0 n).1 ≤ 0 ∧ 0 ≤ (hi α β γ δ η lam h ρ y0 n).2.1 ∧
      (hi α β γ δ η lam h ρ y0 n).2.2 ≤ 1 := by
  intro n
  cases n with
  | zero => exact ⟨h1, h2, h3⟩
  | succ n =>
    change min 0 _ ≤ 0 ∧ 0 ≤ max 0 _ ∧ min 1 _ ≤ 1
    exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _⟩

/-- With ρ = 0 the remainders are the widened ones less ρ. -/
theorem rem_rho (α β γ δ η lam h ρ : ℝ) (y : ℝ × ℝ × ℝ) :
    Certify.Dl α β γ δ η lam h 0 (Certify.gl α γ (Real.exp y.1) y.2.1 y.2.2)
        (Certify.exoE β δ lam y.2.1 y.2.2) (Certify.exoA η (Real.exp y.1) y.2.1 y.2.2)
        = dl α β γ δ η lam h ρ y - ρ ∧
      Certify.DE α β γ δ η lam h 0 (Certify.exoE β δ lam y.2.1 y.2.2)
        (Certify.exoA η (Real.exp y.1) y.2.1 y.2.2) = dE α β γ δ η lam h ρ y - ρ ∧
      Certify.DA α β γ δ η lam h 0 (Certify.gl α γ (Real.exp y.1) y.2.1 y.2.2)
        (Certify.exoE β δ lam y.2.1 y.2.2) (Certify.exoA η (Real.exp y.1) y.2.1 y.2.2)
        = dA α β γ δ η lam h ρ y - ρ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dl fl fE fA Certify.Dl
    ring
  · unfold dE fE fA Certify.DE
    ring
  · unfold dA fl fE fA Certify.DA
    ring

/-- One step of the lower point stays below the exact path. -/
theorem one_lo (α β γ δ η lam h ρ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (y : ℝ × ℝ × ℝ) (hy : below y (C 0) (E 0) (A 0)) (hyE : y.2.1 ≤ 1) (hyA : 0 ≤ y.2.2) :
    below (stepLo α β γ δ η lam h ρ y) (C h) (E h) (A h) := by
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hw 0 le_rfl
  have hex : Real.exp y.1 ≤ C 0 := by
    have := Real.exp_le_exp.mpr hy1
    rwa [Real.exp_log c0] at this
  obtain ⟨Y1, Y2, Y3, h10, h20, h30, dY1, dY2, dY3, hYw⟩ :=
    PathExists.path_exists α β γ δ η lam (Real.exp y.1) y.2.1 y.2.2 hα hγ hδ hη.le hβlam
      (Real.exp_pos _).le (hex.trans c1) (e0.trans hy2) hyE hyA (hy3.trans a1)
  have hYpos : ∀ t, 0 ≤ t → 0 < Y1 t :=
    Return.c_pos α β γ δ η lam Y1 Y2 Y3 hα hγ hη hβlam dY1 dY2 dY3
      (by rw [h20]; linarith) (by rw [h20]; exact hyE) (by rw [h10]; exact Real.exp_pos _)
      (by rw [h10]; linarith) (by rw [h30]; exact hyA) (by rw [h30]; linarith)
  have hYw' : ∀ t, 0 ≤ t →
      0 < Y1 t ∧ Y1 t ≤ 1 ∧ 0 ≤ Y2 t ∧ Y2 t ≤ 1 ∧ 0 ≤ Y3 t ∧ Y3 t ≤ 1 :=
    fun t ht => ⟨hYpos t ht, (hYw t ht).2⟩
  have hs := Certify.one_step α β γ δ η lam h Y1 Y2 Y3 hα hγ hδ hη.le hβlam hh dY1 dY2 dY3 hYw'
  rw [h10, h20, h30, Real.log_exp] at hs
  obtain ⟨r1, r2, r3⟩ := rem_rho α β γ δ η lam h ρ y
  rw [r1, r2, r3, abs_le, abs_le, abs_le] at hs
  obtain ⟨s1, s2, s3⟩ := hs
  have ho := Return.order_kept α β γ δ η lam Y1 Y2 Y3 C E A hα hγ hδ hη hβlam dY1 dY2 dY3
    hC hE hA (by rw [h20]; linarith) (by rw [h20]; exact hyE)
    (by rw [h10]; exact (Real.exp_pos _).le) (by rw [h10]; linarith) (by rw [h30]; exact hyA)
    (by rw [h30]; linarith)
    e0 e1 c0.le c1 a0 a1 (by rw [h10]; exact hex) (by rw [h20]; exact hy2) (by rw [h30]; exact hy3)
  obtain ⟨o1, o2, o3⟩ := ho h hh
  have hl : Real.log (Y1 h) ≤ Real.log (C h) := Real.log_le_log (hYpos h hh) o1
  obtain ⟨-, -, -, eh1, ah0, -⟩ := hw h hh
  have hfl : fl α γ y = Certify.gl α γ (Real.exp y.1) y.2.1 y.2.2 := rfl
  have hfE : fE β δ lam y = Certify.exoE β δ lam y.2.1 y.2.2 := rfl
  have hfA : fA η y = Certify.exoA η (Real.exp y.1) y.2.1 y.2.2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · change y.1 + h * fl α γ y - dl α β γ δ η lam h ρ y ≤ Real.log (C h)
    rw [hfl]
    linarith [s1.1]
  · change E h ≤ min 1 (y.2.1 + h * fE β δ lam y + dE α β γ δ η lam h ρ y)
    rw [hfE]
    exact le_min eh1 (by linarith [s2.2])
  · change max 0 (y.2.2 + h * fA η y - dA α β γ δ η lam h ρ y) ≤ A h
    rw [hfA]
    exact max_le ah0 (by linarith [s3.1])

/-- One step of the upper point stays above the exact path. -/
theorem one_hi (α β γ δ η lam h ρ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (y : ℝ × ℝ × ℝ) (hy : above y (C 0) (E 0) (A 0)) (hyl : y.1 ≤ 0) (hyE : 0 ≤ y.2.1)
    (hyA : y.2.2 ≤ 1) :
    above (stepHi α β γ δ η lam h ρ y) (C h) (E h) (A h) := by
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hw 0 le_rfl
  have hex : C 0 ≤ Real.exp y.1 := by
    have := Real.exp_le_exp.mpr hy1
    rwa [Real.exp_log c0] at this
  have hex1 : Real.exp y.1 ≤ 1 := by
    have := Real.exp_le_exp.mpr hyl
    rwa [Real.exp_zero] at this
  obtain ⟨Y1, Y2, Y3, h10, h20, h30, dY1, dY2, dY3, hYw⟩ :=
    PathExists.path_exists α β γ δ η lam (Real.exp y.1) y.2.1 y.2.2 hα hγ hδ hη.le hβlam
      (Real.exp_pos _).le hex1 hyE (hy2.trans e1) (a0.trans hy3) hyA
  have hYpos : ∀ t, 0 ≤ t → 0 < Y1 t :=
    Return.c_pos α β γ δ η lam Y1 Y2 Y3 hα hγ hη hβlam dY1 dY2 dY3
      (by rw [h20]; exact hyE) (by rw [h20]; linarith) (by rw [h10]; exact Real.exp_pos _)
      (by rw [h10]; exact hex1) (by rw [h30]; linarith) (by rw [h30]; exact hyA)
  have hYw' : ∀ t, 0 ≤ t →
      0 < Y1 t ∧ Y1 t ≤ 1 ∧ 0 ≤ Y2 t ∧ Y2 t ≤ 1 ∧ 0 ≤ Y3 t ∧ Y3 t ≤ 1 :=
    fun t ht => ⟨hYpos t ht, (hYw t ht).2⟩
  have hs := Certify.one_step α β γ δ η lam h Y1 Y2 Y3 hα hγ hδ hη.le hβlam hh dY1 dY2 dY3 hYw'
  rw [h10, h20, h30, Real.log_exp] at hs
  obtain ⟨r1, r2, r3⟩ := rem_rho α β γ δ η lam h ρ y
  rw [r1, r2, r3, abs_le, abs_le, abs_le] at hs
  obtain ⟨s1, s2, s3⟩ := hs
  have ho := Return.order_kept α β γ δ η lam C E A Y1 Y2 Y3 hα hγ hδ hη hβlam hC hE hA
    dY1 dY2 dY3 e0 e1 c0.le c1 a0 a1
    (by rw [h20]; exact hyE) (by rw [h20]; linarith) (by rw [h10]; exact (Real.exp_pos _).le)
    (by rw [h10]; exact hex1) (by rw [h30]; linarith) (by rw [h30]; exact hyA)
    (by rw [h10]; exact hex) (by rw [h20]; exact hy2) (by rw [h30]; exact hy3)
  obtain ⟨o1, o2, o3⟩ := ho h hh
  obtain ⟨ch0, ch1, eh0, -, -, ah1⟩ := hw h hh
  have hl : Real.log (C h) ≤ Real.log (Y1 h) := Real.log_le_log ch0 o1
  have hl0 : Real.log (C h) ≤ 0 := by
    have := Real.log_le_log ch0 ch1
    rwa [Real.log_one] at this
  have hfl : fl α γ y = Certify.gl α γ (Real.exp y.1) y.2.1 y.2.2 := rfl
  have hfE : fE β δ lam y = Certify.exoE β δ lam y.2.1 y.2.2 := rfl
  have hfA : fA η y = Certify.exoA η (Real.exp y.1) y.2.1 y.2.2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · change Real.log (C h) ≤ min 0 (y.1 + h * fl α γ y + dl α β γ δ η lam h ρ y)
    rw [hfl]
    exact le_min hl0 (by linarith [s1.2])
  · change max 0 (y.2.1 + h * fE β δ lam y - dE α β γ δ η lam h ρ y) ≤ E h
    rw [hfE]
    exact max_le eh0 (by linarith [s2.1])
  · change A h ≤ min 1 (y.2.2 + h * fA η y + dA α β γ δ η lam h ρ y)
    rw [hfA]
    exact le_min ah1 (by linarith [s3.2])

/-- Theorem 4 (a): at every step n the lower and upper points enclose the exact state at
time n h. The path starts in the cube with C(0) > 0, and both points start at it. -/
theorem enclosure (α β γ δ η lam h ρ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : 0 < C 0) :
    ∀ n : ℕ,
      below (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n) (C (n * h)) (E (n * h))
          (A (n * h)) ∧
        above (hi α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n) (C (n * h)) (E (n * h))
          (A (n * h)) := by
  obtain ⟨-, c1, e0, e1, a0, a1⟩ := hw 0 le_rfl
  have hpos : ∀ t, 0 ≤ t → 0 < C t :=
    Return.c_pos α β γ δ η lam C E A hα hγ hη hβlam hC hE hA e0 e1 hC0 c1 a0 a1
  have hw' : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 :=
    fun t ht => ⟨hpos t ht, (hw t ht).2⟩
  have hl0 : Real.log (C 0) ≤ 0 := by
    have := Real.log_le_log hC0 c1
    rwa [Real.log_one] at this
  have hlo := lo_box α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) e1 a0
  have hhi := hi_box α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) hl0 e0 a1
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact ⟨⟨le_rfl, le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl, le_rfl⟩⟩
  | succ n ih =>
    have ha : (0 : ℝ) ≤ n * h := mul_nonneg (Nat.cast_nonneg n) hh
    have sC := Return.shift_deriv C (fun s => Return.exoC α γ (C s) (E s) (A s)) (n * h) ha hC
    have sE := Return.shift_deriv E (fun s => Return.exoE β δ lam (E s) (A s)) (n * h) ha hE
    have sA := Return.shift_deriv A (fun s => Return.exoA η (C s) (E s) (A s)) (n * h) ha hA
    have sw : ∀ t, 0 ≤ t → 0 < C (t + n * h) ∧ C (t + n * h) ≤ 1 ∧ 0 ≤ E (t + n * h) ∧
        E (t + n * h) ≤ 1 ∧ 0 ≤ A (t + n * h) ∧ A (t + n * h) ≤ 1 :=
      fun t ht => hw' (t + n * h) (by linarith)
    have ht : ((n + 1 : ℕ) : ℝ) * h = h + n * h := by
      push_cast
      ring
    obtain ⟨blo, bhi⟩ := ih
    obtain ⟨l1, l2⟩ := hlo n
    obtain ⟨u1, u2, u3⟩ := hhi n
    rw [ht]
    refine ⟨one_lo α β γ δ η lam h ρ (fun s => C (s + n * h)) (fun s => E (s + n * h))
        (fun s => A (s + n * h)) hα hγ hδ hη hβlam hh hρ sC sE sA sw _ ?_ l1 l2,
      one_hi α β γ δ η lam h ρ (fun s => C (s + n * h)) (fun s => E (s + n * h))
        (fun s => A (s + n * h)) hα hγ hδ hη hβlam hh hρ sC sE sA sw _ ?_ u1 u2 u3⟩
    · simp only [zero_add]
      exact blo
    · simp only [zero_add]
      exact bhi

/-! ## Theorem 4 (b): the verdicts

Algorithm 1 says Asis when the lower point enters R1 or R2, and Vanature when the upper point
enters the region of no return V. Each verdict is proved here for the exact path, from the
enclosure. R1 is upward closed, so the true state is in R1 too. R2 is not, so a path from the
lower point reaches Asis and Kamke's order (`above_reaches_asis`) carries the true path along.
V holds the true state because it is below the upper point. -/

/-- The sizes of `Return.sizes_exist`, for any m₂ with 0 < m₂ ≤ 1 and δ m₂ < βλ. -/
theorem sizes_for (α β γ δ η lam m₂ : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hm₂0 : 0 < m₂) (hm₂1 : m₂ ≤ 1) (hf₂ : δ * m₂ < β * lam) :
    ∃ K₂ s₂ c e m s K : ℝ,
      1 ≤ K₂ ∧ 2 * η ≤ K₂ * (β * lam - δ * m₂) ∧ 0 < s₂ ∧ s₂ ≤ η ∧ s₂ * K₂ ≤ η ∧
      0 < c ∧ c < 1 ∧ 0 < e ∧ e < c ∧ 0 < m ∧ m ≤ 1 ∧
      δ * m < β * lam ∧ γ * e < α * (1 - m) * (1 - c) ∧
      0 ≤ K ∧ K * (β * lam - δ * m) = 2 * γ ∧
      0 < s ∧ s ≤ α * (1 - m) * c ∧ 2 * s ≤ β * lam - δ * m ∧ s ≤ η := by
  have hr₂ : 0 < β * lam - δ * m₂ := by linarith
  obtain ⟨x, hxid, hx0⟩ : ∃ x : ℝ, (β * lam - δ * m₂) * x = 2 * η ∧ 0 ≤ x :=
    ⟨2 * η / (β * lam - δ * m₂), mul_div_cancel₀ _ hr₂.ne', div_nonneg (by linarith) hr₂.le⟩
  have hK₂r : 2 * η ≤ (1 + x) * (β * lam - δ * m₂) := by nlinarith
  have h2K : 0 < 2 * (1 + x) := by linarith
  obtain ⟨y, hyid, hy0⟩ : ∃ y : ℝ, 2 * (1 + x) * y = η ∧ 0 < y :=
    ⟨η / (2 * (1 + x)), mul_div_cancel₀ _ h2K.ne', div_pos hη h2K⟩
  have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0.le
  have hyη : y ≤ η := by nlinarith
  have hyK : y * (1 + x) ≤ η := by nlinarith
  have hag : 0 < 8 * (α + γ) := by linarith
  obtain ⟨e, heid, he0⟩ : ∃ z : ℝ, 8 * (α + γ) * z = α ∧ 0 < z :=
    ⟨α / (8 * (α + γ)), mul_div_cancel₀ _ hag.ne', div_pos hα hag⟩
  have hγe : 0 ≤ γ * e := mul_nonneg hγ he0.le
  have hαe : 0 < α * e := mul_pos hα he0
  have hec : e < 1 / 2 := by nlinarith
  have hαm : 0 ≤ α * (1 - m₂) := mul_nonneg hα.le (by linarith)
  have hroom : γ * e < α * (1 - m₂ / 2) * (1 - 1 / 2) := by nlinarith
  have hδm : 0 ≤ δ * m₂ := mul_nonneg hδ hm₂0.le
  have hfm : δ * (m₂ / 2) < β * lam := by nlinarith
  have hr : 0 < β * lam - δ * (m₂ / 2) := by linarith
  obtain ⟨K, hKid, hK0⟩ : ∃ k : ℝ, (β * lam - δ * (m₂ / 2)) * k = 2 * γ ∧ 0 ≤ k :=
    ⟨2 * γ / (β * lam - δ * (m₂ / 2)), mul_div_cancel₀ _ hr.ne',
      div_nonneg (by linarith) hr.le⟩
  have hKr : K * (β * lam - δ * (m₂ / 2)) = 2 * γ := by linarith
  have hsα : 0 < α * (1 - m₂ / 2) * (1 / 2) := by
    have h : 0 < 1 - m₂ / 2 := by linarith
    exact mul_pos (mul_pos hα h) (by norm_num)
  have hs0 : 0 < min (α * (1 - m₂ / 2) * (1 / 2)) (min ((β * lam - δ * (m₂ / 2)) / 2) η) :=
    lt_min hsα (lt_min (by linarith) hη)
  have hs1 : min (α * (1 - m₂ / 2) * (1 / 2)) (min ((β * lam - δ * (m₂ / 2)) / 2) η)
      ≤ α * (1 - m₂ / 2) * (1 / 2) := min_le_left _ _
  have hs2 : min (α * (1 - m₂ / 2) * (1 / 2)) (min ((β * lam - δ * (m₂ / 2)) / 2) η)
      ≤ (β * lam - δ * (m₂ / 2)) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hs3 : min (α * (1 - m₂ / 2) * (1 / 2)) (min ((β * lam - δ * (m₂ / 2)) / 2) η)
      ≤ η := le_trans (min_le_right _ _) (min_le_right _ _)
  exact ⟨1 + x, y, 1 / 2, e, m₂ / 2,
    min (α * (1 - m₂ / 2) * (1 / 2)) (min ((β * lam - δ * (m₂ / 2)) / 2) η), K,
    by linarith, hK₂r, hy0, hyη, hyK,
    by norm_num, by norm_num, he0, hec, by linarith, by linarith, hfm, hroom,
    hK0, hKr, hs0, hs1, by linarith, hs3⟩

/-- A path that starts in R1 (βλ > δ max(1 − A, E)), off its edge (E < 1, A > 0), reaches
Asis: from some time T on, W = (1 − C) + K E + (1 − A) shrinks at a rate s > 0. -/
theorem r1_point (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hR1 : δ * (1 - A 0) < β * lam) (hR1' : δ * E 0 < β * lam) (hE1 : E 0 < 1)
    (hA0 : 0 < A 0) :
    ∃ s K T B : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T)) ≤ B * Real.exp (-s * t) := by
  obtain ⟨c0, c1, e0, -, -, a1⟩ := hw 0 le_rfl
  have hmax : δ * max (1 - A 0) (E 0) < β * lam := by
    rcases le_total (1 - A 0) (E 0) with h | h
    · rw [max_eq_right h]
      exact hR1'
    · rw [max_eq_left h]
      exact hR1
  obtain ⟨M, hMA, hME, hM1, hδM⟩ :
      ∃ M : ℝ, 1 - A 0 ≤ M ∧ E 0 ≤ M ∧ M < 1 ∧ δ * M < β * lam :=
    ⟨_, le_max_left _ _, le_max_right _ _, max_lt (by linarith) hE1, hmax⟩
  -- m₂ = M + u with u = (1 − M) r / (2 (r + δ (1 − M))), r = βλ − δ M
  have hr : 0 < β * lam - δ * M := by linarith
  have hd : 0 < 1 - M := by linarith
  have hδd : 0 ≤ δ * (1 - M) := mul_nonneg hδ hd.le
  have hq : 0 < (β * lam - δ * M) + δ * (1 - M) := by linarith
  obtain ⟨u, hu, hu0⟩ : ∃ u : ℝ, 2 * ((β * lam - δ * M) + δ * (1 - M)) * u
      = (1 - M) * (β * lam - δ * M) ∧ 0 < u :=
    ⟨(1 - M) * (β * lam - δ * M) / (2 * ((β * lam - δ * M) + δ * (1 - M))),
      mul_div_cancel₀ _ (mul_pos two_pos hq).ne', div_pos (mul_pos hd hr) (mul_pos two_pos hq)⟩
  have k1 : ((1 - M) - 2 * u) * ((β * lam - δ * M) + δ * (1 - M))
      = δ * (1 - M) * (1 - M) := by
    linear_combination (-1 : ℝ) * hu
  have k2 : ((β * lam - δ * M) - 2 * δ * u) * ((β * lam - δ * M) + δ * (1 - M))
      = (β * lam - δ * M) * (β * lam - δ * M) := by
    linear_combination (-δ) * hu
  have g1 : 0 ≤ (1 - M) - 2 * u := le_of_mul_le_mul_right
    (by rw [zero_mul, k1]; exact mul_nonneg hδd hd.le) hq
  have g2 : 0 ≤ (β * lam - δ * M) - 2 * δ * u := le_of_mul_le_mul_right
    (by rw [zero_mul, k2]; exact mul_nonneg hr.le hr.le) hq
  have hsplit : δ * (M + u) = δ * M + δ * u := by ring
  have hm₂0 : 0 < M + u := by linarith
  have hm₂1 : M + u ≤ 1 := by linarith
  have hf₂ : δ * (M + u) < β * lam := by
    rw [hsplit]
    linarith
  obtain ⟨K₂, s₂, c, e, m, s, K, hK₂, hK₂r, hs₂, hs₂η, hs₂K, hc, hc1, he, hec, hm, hm1, hforce,
    hroom, hK0, hK, hs0, hs1, hs2, hs3⟩ :=
    sizes_for α β γ δ η lam (M + u) hα hγ hδ hη hm₂0 hm₂1 hf₂
  obtain ⟨T, hT, hb⟩ := Return.r1_reaches_asis α β γ δ η lam (M + u / 2) (M + u) K₂ s₂ c e m
    s K C E A hα.le hγ hδ hη (by linarith) (by linarith) hm₂1 hf₂ hK₂ hK₂r hs₂ hs₂η hs₂K hc
    hc1 he hec hm hm1 hforce hroom hK0 hK hs1 hs2 hs3 hC hE hA e0 (by linarith) c0 c1
    (by linarith) a1
  exact ⟨s, K, T, _, hs0, hK0, hT, hb⟩

/-- A path above a point of R2 reaches Asis: a path from the point does (R2), and the
order carries the path above it along. -/
theorem r2_point (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (y : ℝ × ℝ × ℝ) (hy : below y (C 0) (E 0) (A 0)) (hyE : y.2.1 ≤ 1) (hyA : 0 ≤ y.2.2)
    (h1 : 0 < Real.exp y.1 - y.2.1) (h2 : 0 < α * y.2.2 * (1 - y.2.1) - γ * y.2.1)
    (h3 : 0 ≤ β * lam - δ * (1 - y.2.2) * (1 - y.2.1)) :
    ∃ s K T B : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T)) + K * E (t + T) + (1 - A (t + T)) ≤ B * Real.exp (-s * t) := by
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨c0, c1, e0, e1, a0, a1⟩ := hw 0 le_rfl
  have hex : Real.exp y.1 ≤ C 0 := by
    have := Real.exp_le_exp.mpr hy1
    rwa [Real.exp_log c0] at this
  obtain ⟨Y1, Y2, Y3, h10, h20, h30, dY1, dY2, dY3, -⟩ :=
    PathExists.path_exists α β γ δ η lam (Real.exp y.1) y.2.1 y.2.2 hα.le hγ hδ hη.le hL.le
      (Real.exp_pos _).le (hex.trans c1) (e0.trans hy2) hyE hyA (hy3.trans a1)
  obtain ⟨s, K, T, hs, hK, hT, hb⟩ := Return.r2_closed_reaches_asis α β γ δ η lam Y1 Y2 Y3
    hα hγ hδ hη hL dY1 dY2 dY3 (by rw [h20]; linarith) (by rw [h20]; exact hyE)
    (by rw [h10]; exact (Real.exp_pos _).le) (by rw [h10]; linarith) (by rw [h30]; exact hyA)
    (by rw [h30]; linarith) (by rw [h10, h20]; exact h1) (by rw [h20, h30]; exact h2)
    (by rw [h20, h30]; exact h3)
  have hr := Return.above_reaches_asis α β γ δ η lam s K T Y1 Y2 Y3 C E A hα.le hγ hδ hη hL.le
    hK hT dY1 dY2 dY3 hC hE hA (by rw [h20]; linarith) (by rw [h20]; exact hyE)
    (by rw [h10]; exact (Real.exp_pos _).le) (by rw [h10]; linarith) (by rw [h30]; exact hyA)
    (by rw [h30]; linarith) e0 e1 c0.le c1 a0 a1 (by rw [h10]; exact hex)
    (by rw [h20]; exact hy2) (by rw [h30]; exact hy3) hb
  exact ⟨s, K, T, _, hs, hK, hT, hr⟩

/-- A path below a point of V never returns: its self decays at the rate γ e − α a₀ > 0,
with e the point's E and a₀ = max(A, 1 − E + C) at the point. -/
theorem v_point (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (y : ℝ × ℝ × ℝ) (hy : above y (C 0) (E 0) (A 0)) (hyA : y.2.2 ≤ 1)
    (hV0 : Real.exp y.1 < y.2.1)
    (hV1 : α * max y.2.2 (1 - y.2.1 + Real.exp y.1) < γ * y.2.1)
    (hV2 : β * lam ≤ δ * (1 - max y.2.2 (1 - y.2.1 + Real.exp y.1)) * (1 - y.2.1)) :
    0 < γ * y.2.1 - α * max y.2.2 (1 - y.2.1 + Real.exp y.1) ∧
      ∀ t, 0 ≤ t → C t ≤ C 0 *
        Real.exp (-(γ * y.2.1 - α * max y.2.2 (1 - y.2.1 + Real.exp y.1)) * t) := by
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨c0, c1, e0, e1, a00, a1⟩ := hw 0 le_rfl
  have hex : C 0 ≤ Real.exp y.1 := by
    have := Real.exp_le_exp.mpr hy1
    rwa [Real.exp_log c0] at this
  refine ⟨by linarith, ?_⟩
  exact Return.no_return_decay α β γ δ η lam (Real.exp y.1) y.2.1
    (max y.2.2 (1 - y.2.1 + Real.exp y.1)) C E A hα hγ hδ hη hβlam hC hE hA e0 e1 c0.le c1 a00
    a1 (max_le hyA (by linarith)) (le_max_right _ _) hV1.le hV2 hex hy2
    (hy3.trans (le_max_left _ _))

/-- A path in the cube with C > 0, moved on by a ≥ 0, is still such a path. -/
theorem shifted (α β γ δ η lam : ℝ) (C E A : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1) :
    (∀ t, 0 ≤ t → HasDerivAt (fun s => C (s + a))
        (Return.exoC α γ (C (t + a)) (E (t + a)) (A (t + a))) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt (fun s => E (s + a))
        (Return.exoE β δ lam (E (t + a)) (A (t + a))) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt (fun s => A (s + a))
        (Return.exoA η (C (t + a)) (E (t + a)) (A (t + a))) t) ∧
      (∀ t, 0 ≤ t → 0 < C (t + a) ∧ C (t + a) ≤ 1 ∧ 0 ≤ E (t + a) ∧ E (t + a) ≤ 1 ∧
        0 ≤ A (t + a) ∧ A (t + a) ≤ 1) :=
  ⟨Return.shift_deriv C (fun s => Return.exoC α γ (C s) (E s) (A s)) a ha hC,
    Return.shift_deriv E (fun s => Return.exoE β δ lam (E s) (A s)) a ha hE,
    Return.shift_deriv A (fun s => Return.exoA η (C s) (E s) (A s)) a ha hA,
    fun t ht => hw (t + a) (by linarith)⟩

/-- Theorem 4 (b), Asis by R1: if the lower point is in R1 (off its edge) at step n, the
exact path reaches Asis. -/
theorem verdict_r1 (α β γ δ η lam h ρ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : 0 < C 0) (n : ℕ)
    (hR1 : δ * (1 - (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.2) < β * lam)
    (hR1' : δ * (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.1 < β * lam)
    (hE1 : (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.1 < 1)
    (hA0 : 0 < (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.2) :
    ∃ s K T B : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T + n * h)) + K * E (t + T + n * h) + (1 - A (t + T + n * h))
        ≤ B * Real.exp (-s * t) := by
  obtain ⟨-, c1, e0, e1, a0, a1⟩ := hw 0 le_rfl
  have hpos : ∀ t, 0 ≤ t → 0 < C t :=
    Return.c_pos α β γ δ η lam C E A hα.le hγ hη hβlam hC hE hA e0 e1 hC0 c1 a0 a1
  have hw' : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 :=
    fun t ht => ⟨hpos t ht, (hw t ht).2⟩
  obtain ⟨⟨-, hEn, hAn⟩, -⟩ := enclosure α β γ δ η lam h ρ C E A hα.le hγ hδ hη hβlam hh hρ
    hC hE hA hw hC0 n
  have ha : (0 : ℝ) ≤ n * h := mul_nonneg (Nat.cast_nonneg n) hh
  obtain ⟨sC, sE, sA, sw⟩ := shifted α β γ δ η lam C E A (n * h) ha hC hE hA hw'
  exact r1_point α β γ δ η lam (fun s => C (s + n * h)) (fun s => E (s + n * h))
    (fun s => A (s + n * h)) hα hγ hδ hη sC sE sA sw
    (by simp only [zero_add]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) hδ) hR1)
    (by simp only [zero_add]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hEn hδ) hR1')
    (by simp only [zero_add]; exact lt_of_le_of_lt hEn hE1)
    (by simp only [zero_add]; exact lt_of_lt_of_le hA0 hAn)

/-- Theorem 4 (b), Asis by R2: if the lower point is in R2 at step n, the exact path
reaches Asis. -/
theorem verdict_r2 (α β γ δ η lam h ρ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : 0 < C 0) (n : ℕ)
    (h1 : 0 < Real.exp (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).1
      - (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.1)
    (h2 : 0 < α * (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.2
      * (1 - (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.1)
      - γ * (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.1)
    (h3 : 0 ≤ β * lam - δ * (1 - (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.2)
      * (1 - (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.1)) :
    ∃ s K T B : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T + n * h)) + K * E (t + T + n * h) + (1 - A (t + T + n * h))
        ≤ B * Real.exp (-s * t) := by
  obtain ⟨-, c1, e0, e1, a0, a1⟩ := hw 0 le_rfl
  have hpos : ∀ t, 0 ≤ t → 0 < C t :=
    Return.c_pos α β γ δ η lam C E A hα.le hγ hη hL.le hC hE hA e0 e1 hC0 c1 a0 a1
  have hw' : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 :=
    fun t ht => ⟨hpos t ht, (hw t ht).2⟩
  obtain ⟨hb, -⟩ := enclosure α β γ δ η lam h ρ C E A hα.le hγ hδ hη hL.le hh hρ
    hC hE hA hw hC0 n
  obtain ⟨l1, l2⟩ := lo_box α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) e1 a0 n
  have ha : (0 : ℝ) ≤ n * h := mul_nonneg (Nat.cast_nonneg n) hh
  obtain ⟨sC, sE, sA, sw⟩ := shifted α β γ δ η lam C E A (n * h) ha hC hE hA hw'
  exact r2_point α β γ δ η lam (fun s => C (s + n * h)) (fun s => E (s + n * h))
    (fun s => A (s + n * h)) hα hγ hδ hη hL sC sE sA sw _
    (by simp only [zero_add]; exact hb) l1 l2 h1 h2 h3

/-- Theorem 4 (b), Vanature: if the upper point is in V at step n, the exact path never
returns: from time n h on its self decays at a rate above 0. -/
theorem verdict_v (α β γ δ η lam h ρ : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : 0 < C 0) (n : ℕ) (c e a₀ : ℝ)
    (hc : c = Real.exp (hi α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).1)
    (he : e = (hi α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.1)
    (ha₀ : a₀ = max (hi α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.2 (1 - e + c))
    (hV0 : c < e) (hV1 : α * a₀ < γ * e) (hV2 : β * lam ≤ δ * (1 - a₀) * (1 - e)) :
    0 < γ * e - α * a₀ ∧
      ∀ t, 0 ≤ t → C (t + n * h) ≤ C (n * h) * Real.exp (-(γ * e - α * a₀) * t) := by
  obtain ⟨-, c1, e0, e1, a0, a1⟩ := hw 0 le_rfl
  have hpos : ∀ t, 0 ≤ t → 0 < C t :=
    Return.c_pos α β γ δ η lam C E A hα hγ hη hβlam hC hE hA e0 e1 hC0 c1 a0 a1
  have hw' : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 :=
    fun t ht => ⟨hpos t ht, (hw t ht).2⟩
  have hl0 : Real.log (C 0) ≤ 0 := by
    have := Real.log_le_log hC0 c1
    rwa [Real.log_one] at this
  obtain ⟨-, hb⟩ := enclosure α β γ δ η lam h ρ C E A hα hγ hδ hη hβlam hh hρ
    hC hE hA hw hC0 n
  obtain ⟨-, -, u3⟩ := hi_box α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) hl0 e0 a1 n
  have ha : (0 : ℝ) ≤ n * h := mul_nonneg (Nat.cast_nonneg n) hh
  obtain ⟨sC, sE, sA, sw⟩ := shifted α β γ δ η lam C E A (n * h) ha hC hE hA hw'
  subst hc he ha₀
  obtain ⟨hgap, hdec⟩ := v_point α β γ δ η lam (fun s => C (s + n * h)) (fun s => E (s + n * h))
    (fun s => A (s + n * h)) hα hγ hδ hη hβlam sC sE sA sw _
    (by simp only [zero_add]; exact hb) u3 hV0 hV1 hV2
  refine ⟨hgap, fun t ht => ?_⟩
  have hd := hdec t ht
  simp only [zero_add] at hd
  exact hd

/-- The ε-box: once the lower point is within ε of Asis, so is the exact state. -/
theorem eps_box (α β γ δ η lam h ρ ε : ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlam : 0 ≤ β * lam)
    (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ lam (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : 0 < C 0) (n : ℕ)
    (hbE : (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.1 ≤ ε)
    (hbC : 1 - Real.exp (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).1 ≤ ε)
    (hbA : 1 - (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).2.2 ≤ ε) :
    E (n * h) ≤ ε ∧ 1 - C (n * h) ≤ ε ∧ 1 - A (n * h) ≤ ε := by
  obtain ⟨-, c1, e0, e1, a0, a1⟩ := hw 0 le_rfl
  have hpos : ∀ t, 0 ≤ t → 0 < C t :=
    Return.c_pos α β γ δ η lam C E A hα hγ hη hβlam hC hE hA e0 e1 hC0 c1 a0 a1
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := enclosure α β γ δ η lam h ρ C E A hα hγ hδ hη hβlam hh hρ
    hC hE hA hw hC0 n
  have ha : (0 : ℝ) ≤ n * h := mul_nonneg (Nat.cast_nonneg n) hh
  have hx : Real.exp (lo α β γ δ η lam h ρ (Real.log (C 0), E 0, A 0) n).1 ≤ C (n * h) := by
    have := Real.exp_le_exp.mpr b1
    rwa [Real.exp_log (hpos _ ha)] at this
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ## A force that changes in time

With a force λ(t), Algorithm 1 steps the lower point with the lowest force on the step and
the upper point with the highest. A higher force pushes the outside word down faster, so
Kamke's order still holds between a path under a lower force and one under a higher force.
The comparison is needed on one step only, so it is proved on a window [0, T]. -/

/-- A continuous g above 0 before τ, starting above 0, is not below 0 at τ (on [0, τ]). -/
theorem first_touch_on (g : ℝ → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (hg : ContinuousOn g (Set.Icc 0 τ))
    (h0 : 0 < g 0) (hbefore : ∀ s, 0 ≤ s → s < τ → 0 < g s) : 0 ≤ g τ := by
  by_contra hneg
  have hlt : g τ < 0 := not_le.mp hneg
  have hmem : (0 : ℝ) ∈ Set.Icc (g τ) (g 0) := ⟨hlt.le, h0.le⟩
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' hτ hg hmem
  rcases hs.2.lt_or_eq with hs' | heq
  · exact (hbefore s hs.1 hs').ne' hgs
  · rw [heq] at hgs
    linarith

/-- `Return.barrier3` on a window: three margins above 0 at the start, pushed strictly
up whenever one reaches 0 inside [0, T], stay above 0 on [0, T]. -/
theorem barrier3_on (g1 g2 g3 g1' g2' g3' : ℝ → ℝ) (T : ℝ)
    (hd1 : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt g1 (g1' t) t)
    (hd2 : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt g2 (g2' t) t)
    (hd3 : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt g3 (g3' t) t)
    (h01 : 0 < g1 0) (h02 : 0 < g2 0) (h03 : 0 < g3 0)
    (hpush : ∀ t, 0 ≤ t → t ≤ T → 0 ≤ g1 t → 0 ≤ g2 t → 0 ≤ g3 t →
      (g1 t = 0 → 0 < g1' t) ∧ (g2 t = 0 → 0 < g2' t) ∧ (g3 t = 0 → 0 < g3' t))
    (t1 : ℝ) (ht1 : 0 ≤ t1) (ht1T : t1 ≤ T) : 0 < g1 t1 ∧ 0 < g2 t1 ∧ 0 < g3 t1 := by
  have hc1 : ContinuousOn g1 (Set.Icc 0 t1) := fun t ht =>
    (hd1 t ht.1 (ht.2.trans ht1T)).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn g2 (Set.Icc 0 t1) := fun t ht =>
    (hd2 t ht.1 (ht.2.trans ht1T)).continuousAt.continuousWithinAt
  have hc3 : ContinuousOn g3 (Set.Icc 0 t1) := fun t ht =>
    (hd3 t ht.1 (ht.2.trans ht1T)).continuousAt.continuousWithinAt
  by_contra hcon
  have hbad : g1 t1 ≤ 0 ∨ g2 t1 ≤ 0 ∨ g3 t1 ≤ 0 := by
    rcases le_or_gt (g1 t1) 0 with k1 | k1
    · exact Or.inl k1
    rcases le_or_gt (g2 t1) 0 with k2 | k2
    · exact Or.inr (Or.inl k2)
    rcases le_or_gt (g3 t1) 0 with k3 | k3
    · exact Or.inr (Or.inr k3)
    exact (hcon ⟨k1, k2, k3⟩).elim
  have hm : ∀ t, min (g1 t) (min (g2 t) (g3 t)) ≤ 0 ↔ g1 t ≤ 0 ∨ g2 t ≤ 0 ∨ g3 t ≤ 0 :=
    fun t => by rw [min_le_iff, min_le_iff]
  set S : Set ℝ := Set.Icc 0 t1 ∩ (fun t => min (g1 t) (min (g2 t) (g3 t))) ⁻¹' Set.Iic 0
  have hcl : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 t1) →
      IsClosed (Set.Icc 0 t1 ∩ g ⁻¹' Set.Iic 0) := fun g hg =>
    hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSeq : S = (Set.Icc 0 t1 ∩ g1 ⁻¹' Set.Iic 0 ∪ Set.Icc 0 t1 ∩ g2 ⁻¹' Set.Iic 0) ∪
      Set.Icc 0 t1 ∩ g3 ⁻¹' Set.Iic 0 := by
    ext t
    change (t ∈ Set.Icc 0 t1 ∧ min (g1 t) (min (g2 t) (g3 t)) ≤ 0) ↔
      ((t ∈ Set.Icc 0 t1 ∧ g1 t ≤ 0 ∨ t ∈ Set.Icc 0 t1 ∧ g2 t ≤ 0) ∨
        t ∈ Set.Icc 0 t1 ∧ g3 t ≤ 0)
    rw [hm t]
    tauto
  have hSc : IsClosed S := by
    rw [hSeq]
    exact ((hcl g1 hc1).union (hcl g2 hc2)).union (hcl g3 hc3)
  have hSne : S.Nonempty := ⟨t1, ⟨ht1, le_rfl⟩, (hm t1).2 hbad⟩
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hτS : sInf S ∈ S := hSc.csInf_mem hSne hSb
  set τ := sInf S
  have hτ0 : 0 ≤ τ := hτS.1.1
  have hτ1 : τ ≤ t1 := hτS.1.2
  have hτT : τ ≤ T := hτ1.trans ht1T
  have hbefore : ∀ s, 0 ≤ s → s < τ → 0 < g1 s ∧ 0 < g2 s ∧ 0 < g3 s := by
    intro s hs hsτ
    by_contra hns
    have hb : g1 s ≤ 0 ∨ g2 s ≤ 0 ∨ g3 s ≤ 0 := by
      rcases le_or_gt (g1 s) 0 with k1 | k1
      · exact Or.inl k1
      rcases le_or_gt (g2 s) 0 with k2 | k2
      · exact Or.inr (Or.inl k2)
      rcases le_or_gt (g3 s) 0 with k3 | k3
      · exact Or.inr (Or.inr k3)
      exact (hns ⟨k1, k2, k3⟩).elim
    exact absurd (csInf_le hSb ⟨⟨hs, hsτ.le.trans hτ1⟩, (hm s).2 hb⟩) (not_le.2 hsτ)
  have hsub : Set.Icc 0 τ ⊆ Set.Icc 0 t1 := Set.Icc_subset_Icc le_rfl hτ1
  have hat1 := first_touch_on g1 τ hτ0 (hc1.mono hsub) h01 (fun s hs hst => (hbefore s hs hst).1)
  have hat2 := first_touch_on g2 τ hτ0 (hc2.mono hsub) h02
    (fun s hs hst => (hbefore s hs hst).2.1)
  have hat3 := first_touch_on g3 τ hτ0 (hc3.mono hsub) h03
    (fun s hs hst => (hbefore s hs hst).2.2)
  have hp := hpush τ hτ0 hτT hat1 hat2 hat3
  have hτpos : 0 < τ := by
    rcases hτ0.lt_or_eq with k | k
    · exact k
    · exfalso
      have hz : (0 : ℝ) ∈ S := by rw [k]; exact hτS
      rcases (hm 0).1 hz.2 with k' | k' | k'
      · exact absurd k' (not_le.2 h01)
      · exact absurd k' (not_le.2 h02)
      · exact absurd k' (not_le.2 h03)
  rcases (hm τ).1 hτS.2 with k | k | k
  · have hz : g1 τ = 0 := le_antisymm k hat1
    exact Return.touch_contra g1 _ τ (hd1 τ hτ0 hτT) (hp.1 hz) hz hτpos
      (fun s hs hst => (hbefore s hs hst).1)
  · have hz : g2 τ = 0 := le_antisymm k hat2
    exact Return.touch_contra g2 _ τ (hd2 τ hτ0 hτT) (hp.2.1 hz) hz hτpos
      (fun s hs hst => (hbefore s hs hst).2.1)
  · have hz : g3 τ = 0 := le_antisymm k hat3
    exact Return.touch_contra g3 _ τ (hd3 τ hτ0 hτT) (hp.2.2 hz) hz hτpos
      (fun s hs hst => (hbefore s hs hst).2.2)

/-- `Return.barrier3_weak` on a window [0, T]. -/
theorem barrier3_weak_on (g1 g2 g3 g1' g2' g3' : ℝ → ℝ) (L T : ℝ) (hL : 0 ≤ L)
    (hd1 : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt g1 (g1' t) t)
    (hd2 : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt g2 (g2' t) t)
    (hd3 : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt g3 (g3' t) t)
    (h01 : 0 ≤ g1 0) (h02 : 0 ≤ g2 0) (h03 : 0 ≤ g3 0)
    (hpush : ∀ t, 0 ≤ t → t ≤ T → ∀ d, 0 < d → -d ≤ g1 t → -d ≤ g2 t → -d ≤ g3 t →
      (g1 t = -d → -(L * d) ≤ g1' t) ∧ (g2 t = -d → -(L * d) ≤ g2' t) ∧
      (g3 t = -d → -(L * d) ≤ g3' t))
    (t1 : ℝ) (ht1 : 0 ≤ t1) (ht1T : t1 ≤ T) : 0 ≤ g1 t1 ∧ 0 ≤ g2 t1 ∧ 0 ≤ g3 t1 := by
  have hlin : ∀ t, HasDerivAt (fun x => (L + 1) * x) (L + 1) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (L + 1)
  have key : ∀ ε, 0 < ε → 0 < g1 t1 + ε * Real.exp ((L + 1) * t1) ∧
      0 < g2 t1 + ε * Real.exp ((L + 1) * t1) ∧ 0 < g3 t1 + ε * Real.exp ((L + 1) * t1) := by
    intro ε hε
    have hexp : ∀ t, HasDerivAt (fun x => ε * Real.exp ((L + 1) * x))
        (ε * (Real.exp ((L + 1) * t) * (L + 1))) t := fun t => ((hlin t).exp).const_mul ε
    have hp : ∀ t, 0 ≤ t → t ≤ T → 0 ≤ g1 t + ε * Real.exp ((L + 1) * t) →
        0 ≤ g2 t + ε * Real.exp ((L + 1) * t) → 0 ≤ g3 t + ε * Real.exp ((L + 1) * t) →
        (g1 t + ε * Real.exp ((L + 1) * t) = 0 →
          0 < g1' t + ε * (Real.exp ((L + 1) * t) * (L + 1))) ∧
        (g2 t + ε * Real.exp ((L + 1) * t) = 0 →
          0 < g2' t + ε * (Real.exp ((L + 1) * t) * (L + 1))) ∧
        (g3 t + ε * Real.exp ((L + 1) * t) = 0 →
          0 < g3' t + ε * (Real.exp ((L + 1) * t) * (L + 1))) := by
      intro t ht htT k1 k2 k3
      have hd : 0 < ε * Real.exp ((L + 1) * t) := mul_pos hε (Real.exp_pos _)
      obtain ⟨p1, p2, p3⟩ := hpush t ht htT _ hd (by linarith) (by linarith) (by linarith)
      have hLd : 0 ≤ L * (ε * Real.exp ((L + 1) * t)) := mul_nonneg hL hd.le
      refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
      · have k := p1 (by linarith)
        nlinarith
      · have k := p2 (by linarith)
        nlinarith
      · have k := p3 (by linarith)
        nlinarith
    exact barrier3_on (fun t => g1 t + ε * Real.exp ((L + 1) * t))
      (fun t => g2 t + ε * Real.exp ((L + 1) * t)) (fun t => g3 t + ε * Real.exp ((L + 1) * t))
      (fun t => g1' t + ε * (Real.exp ((L + 1) * t) * (L + 1)))
      (fun t => g2' t + ε * (Real.exp ((L + 1) * t) * (L + 1)))
      (fun t => g3' t + ε * (Real.exp ((L + 1) * t) * (L + 1))) T
      (fun t ht htT => (hd1 t ht htT).add (hexp t)) (fun t ht htT => (hd2 t ht htT).add (hexp t))
      (fun t ht htT => (hd3 t ht htT).add (hexp t))
      (by simp only [mul_zero, Real.exp_zero, mul_one]; linarith)
      (by simp only [mul_zero, Real.exp_zero, mul_one]; linarith)
      (by simp only [mul_zero, Real.exp_zero, mul_one]; linarith) hp t1 ht1 ht1T
  have fin : ∀ x : ℝ, (∀ ε, 0 < ε → 0 < x + ε * Real.exp ((L + 1) * t1)) → 0 ≤ x := by
    intro x hx
    by_contra hneg
    have hlt : x < 0 := not_le.mp hneg
    have he : (-x * Real.exp (-((L + 1) * t1))) * Real.exp ((L + 1) * t1) = -x := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    have h' := hx (-x * Real.exp (-((L + 1) * t1))) (mul_pos (by linarith) (Real.exp_pos _))
    rw [he] at h'
    linarith
  exact ⟨fin _ (fun ε hε => (key ε hε).1), fin _ (fun ε hε => (key ε hε).2.1),
    fin _ (fun ε hε => (key ε hε).2.2)⟩

/-- Kamke with two forces, on a window [0, T]: a path under a lower force l₁ that starts
below a path under a higher force l₂ stays below it (C up, E down, A up). -/
theorem order_kept_on (α β γ δ η : ℝ) (l1 l2 : ℝ → ℝ) (T : ℝ) (C₁ E₁ A₁ C₂ E₂ A₂ : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hl : ∀ t, 0 ≤ t → t ≤ T → 0 ≤ β * l1 t ∧ β * l1 t ≤ β * l2 t)
    (hC₁ : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt C₁ (Return.exoC α γ (C₁ t) (E₁ t) (A₁ t)) t)
    (hE₁ : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt E₁ (Return.exoE β δ (l1 t) (E₁ t) (A₁ t)) t)
    (hA₁ : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt A₁ (Return.exoA η (C₁ t) (E₁ t) (A₁ t)) t)
    (hC₂ : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt C₂ (Return.exoC α γ (C₂ t) (E₂ t) (A₂ t)) t)
    (hE₂ : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt E₂ (Return.exoE β δ (l2 t) (E₂ t) (A₂ t)) t)
    (hA₂ : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt A₂ (Return.exoA η (C₂ t) (E₂ t) (A₂ t)) t)
    (hw₁ : ∀ t, 0 ≤ t → t ≤ T →
      0 ≤ C₁ t ∧ C₁ t ≤ 1 ∧ 0 ≤ E₁ t ∧ E₁ t ≤ 1 ∧ 0 ≤ A₁ t ∧ A₁ t ≤ 1)
    (hw₂ : ∀ t, 0 ≤ t → t ≤ T →
      0 ≤ C₂ t ∧ C₂ t ≤ 1 ∧ 0 ≤ E₂ t ∧ E₂ t ≤ 1 ∧ 0 ≤ A₂ t ∧ A₂ t ≤ 1)
    (hoC : C₁ 0 ≤ C₂ 0) (hoE : E₂ 0 ≤ E₁ 0) (hoA : A₁ 0 ≤ A₂ 0) :
    ∀ t, 0 ≤ t → t ≤ T → C₁ t ≤ C₂ t ∧ E₂ t ≤ E₁ t ∧ A₁ t ≤ A₂ t := by
  have hL : 0 ≤ 2 * α + γ + 2 * δ + η := by linarith
  have hpush : ∀ t, 0 ≤ t → t ≤ T → ∀ d, 0 < d → -d ≤ C₂ t - C₁ t → -d ≤ E₁ t - E₂ t →
      -d ≤ A₂ t - A₁ t →
      (C₂ t - C₁ t = -d → -((2 * α + γ + 2 * δ + η) * d) ≤
        Return.exoC α γ (C₂ t) (E₂ t) (A₂ t) - Return.exoC α γ (C₁ t) (E₁ t) (A₁ t)) ∧
      (E₁ t - E₂ t = -d → -((2 * α + γ + 2 * δ + η) * d) ≤
        Return.exoE β δ (l1 t) (E₁ t) (A₁ t) - Return.exoE β δ (l2 t) (E₂ t) (A₂ t)) ∧
      (A₂ t - A₁ t = -d → -((2 * α + γ + 2 * δ + η) * d) ≤
        Return.exoA η (C₂ t) (E₂ t) (A₂ t) - Return.exoA η (C₁ t) (E₁ t) (A₁ t)) := by
    intro t ht htT d hd k1 k2 k3
    obtain ⟨-, -, hE₁n, hE₁1, hA₁n, hA₁1⟩ := hw₁ t ht htT
    obtain ⟨hC₂n, hC₂1, hE₂n, -, hA₂n, hA₂1⟩ := hw₂ t ht htT
    obtain ⟨hl0, hl12⟩ := hl t ht htT
    have hαd := mul_nonneg hα hd.le
    have hγd := mul_nonneg hγ hd.le
    have hδd := mul_nonneg hδ hd.le
    have hηd := mul_nonneg hη.le hd.le
    refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
    · have k := Return.kamke_C α γ (C₁ t) (E₁ t) (A₁ t) (C₂ t) (E₂ t) (A₂ t) d hα hγ hd
        hC₂n hC₂1 hE₁n hA₁n hA₁1 k2 k3 hz
      linarith
    · have k := Return.kamke_E β δ (l1 t) (E₁ t) (A₁ t) (E₂ t) (A₂ t) d hδ hl0 hd hE₁n hE₁1
        hA₂n hA₂1 k3 hz
      have hsp : Return.exoE β δ (l1 t) (E₂ t) (A₂ t) - Return.exoE β δ (l2 t) (E₂ t) (A₂ t)
          = (β * l2 t - β * l1 t) * E₂ t := by
        unfold Return.exoE
        ring
      have hnn : 0 ≤ (β * l2 t - β * l1 t) * E₂ t := mul_nonneg (by linarith) hE₂n
      linarith
    · have k := Return.kamke_A η (C₁ t) (E₁ t) (A₁ t) (C₂ t) (E₂ t) (A₂ t) d hη hd k1 k2 hz
      linarith
  intro t ht htT
  have hb := barrier3_weak_on (fun t => C₂ t - C₁ t) (fun t => E₁ t - E₂ t)
    (fun t => A₂ t - A₁ t)
    (fun t => Return.exoC α γ (C₂ t) (E₂ t) (A₂ t) - Return.exoC α γ (C₁ t) (E₁ t) (A₁ t))
    (fun t => Return.exoE β δ (l1 t) (E₁ t) (A₁ t) - Return.exoE β δ (l2 t) (E₂ t) (A₂ t))
    (fun t => Return.exoA η (C₂ t) (E₂ t) (A₂ t) - Return.exoA η (C₁ t) (E₁ t) (A₁ t))
    (2 * α + γ + 2 * δ + η) T hL
    (fun t ht htT => (hC₂ t ht htT).sub (hC₁ t ht htT))
    (fun t ht htT => (hE₁ t ht htT).sub (hE₂ t ht htT))
    (fun t ht htT => (hA₂ t ht htT).sub (hA₁ t ht htT))
    (by show 0 ≤ C₂ 0 - C₁ 0; linarith) (by show 0 ≤ E₁ 0 - E₂ 0; linarith)
    (by show 0 ≤ A₂ 0 - A₁ 0; linarith) hpush t ht htT
  have k : 0 ≤ C₂ t - C₁ t ∧ 0 ≤ E₁ t - E₂ t ∧ 0 ≤ A₂ t - A₁ t := hb
  exact ⟨by linarith [k.1], by linarith [k.2.1], by linarith [k.2.2]⟩

/-- Kamke with two forces for all t ≥ 0. -/
theorem order_kept_two (α β γ δ η : ℝ) (l1 l2 : ℝ → ℝ) (C₁ E₁ A₁ C₂ E₂ A₂ : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hl : ∀ t, 0 ≤ t → 0 ≤ β * l1 t ∧ β * l1 t ≤ β * l2 t)
    (hC₁ : ∀ t, 0 ≤ t → HasDerivAt C₁ (Return.exoC α γ (C₁ t) (E₁ t) (A₁ t)) t)
    (hE₁ : ∀ t, 0 ≤ t → HasDerivAt E₁ (Return.exoE β δ (l1 t) (E₁ t) (A₁ t)) t)
    (hA₁ : ∀ t, 0 ≤ t → HasDerivAt A₁ (Return.exoA η (C₁ t) (E₁ t) (A₁ t)) t)
    (hC₂ : ∀ t, 0 ≤ t → HasDerivAt C₂ (Return.exoC α γ (C₂ t) (E₂ t) (A₂ t)) t)
    (hE₂ : ∀ t, 0 ≤ t → HasDerivAt E₂ (Return.exoE β δ (l2 t) (E₂ t) (A₂ t)) t)
    (hA₂ : ∀ t, 0 ≤ t → HasDerivAt A₂ (Return.exoA η (C₂ t) (E₂ t) (A₂ t)) t)
    (hw₁ : ∀ t, 0 ≤ t → 0 ≤ C₁ t ∧ C₁ t ≤ 1 ∧ 0 ≤ E₁ t ∧ E₁ t ≤ 1 ∧ 0 ≤ A₁ t ∧ A₁ t ≤ 1)
    (hw₂ : ∀ t, 0 ≤ t → 0 ≤ C₂ t ∧ C₂ t ≤ 1 ∧ 0 ≤ E₂ t ∧ E₂ t ≤ 1 ∧ 0 ≤ A₂ t ∧ A₂ t ≤ 1)
    (hoC : C₁ 0 ≤ C₂ 0) (hoE : E₂ 0 ≤ E₁ 0) (hoA : A₁ 0 ≤ A₂ 0) :
    ∀ t, 0 ≤ t → C₁ t ≤ C₂ t ∧ E₂ t ≤ E₁ t ∧ A₁ t ≤ A₂ t := fun t ht =>
  order_kept_on α β γ δ η l1 l2 t C₁ E₁ A₁ C₂ E₂ A₂ hα hγ hδ hη (fun s hs _ => hl s hs)
    (fun s hs _ => hC₁ s hs) (fun s hs _ => hE₁ s hs) (fun s hs _ => hA₁ s hs)
    (fun s hs _ => hC₂ s hs) (fun s hs _ => hE₂ s hs) (fun s hs _ => hA₂ s hs)
    (fun s hs _ => hw₁ s hs) (fun s hs _ => hw₂ s hs) hoC hoE hoA t ht le_rfl

/-- C stays above 0 on a path in the cube that starts with C > 0 (any force). -/
theorem c_pos_cube (α γ : ℝ) (C E A : ℝ → ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : 0 < C 0) : ∀ t, 0 ≤ t → 0 < C t := by
  intro t ht
  refine Return.stays_pos_upto C (fun t => Return.exoC α γ (C t) (E t) (A t)) (fun _ => -γ) t ht
    hC continuousOn_const ?_ hC0
  intro x hx _
  obtain ⟨hCnn, hC1, -, hE1, hAnn, -⟩ := hw x hx
  unfold Return.exoC
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hα hAnn) hCnn) (sub_nonneg.2 hC1),
    mul_nonneg (mul_nonneg hγ hCnn) (sub_nonneg.2 hE1)]

/-- One step of the lower point with a constant force lamLo at most the path's force on
the step stays below the exact path. -/
theorem one_lo_t (α β γ δ η lamLo h ρ : ℝ) (lam : ℝ → ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβlo : 0 ≤ β * lamLo)
    (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hlam : ∀ t, 0 ≤ t → t ≤ h → β * lamLo ≤ β * lam t)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ (lam t) (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (y : ℝ × ℝ × ℝ) (hy : below y (C 0) (E 0) (A 0)) (hyE : y.2.1 ≤ 1) (hyA : 0 ≤ y.2.2) :
    below (stepLo α β γ δ η lamLo h ρ y) (C h) (E h) (A h) := by
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨c0, c1, e0, -, -, a1⟩ := hw 0 le_rfl
  have hex : Real.exp y.1 ≤ C 0 := by
    have := Real.exp_le_exp.mpr hy1
    rwa [Real.exp_log c0] at this
  obtain ⟨Y1, Y2, Y3, h10, h20, h30, dY1, dY2, dY3, hYw⟩ :=
    PathExists.path_exists α β γ δ η lamLo (Real.exp y.1) y.2.1 y.2.2 hα hγ hδ hη.le hβlo
      (Real.exp_pos _).le (hex.trans c1) (e0.trans hy2) hyE hyA (hy3.trans a1)
  have hYpos : ∀ t, 0 ≤ t → 0 < Y1 t :=
    Return.c_pos α β γ δ η lamLo Y1 Y2 Y3 hα hγ hη hβlo dY1 dY2 dY3
      (by rw [h20]; linarith) (by rw [h20]; exact hyE) (by rw [h10]; exact Real.exp_pos _)
      (by rw [h10]; linarith) (by rw [h30]; exact hyA) (by rw [h30]; linarith)
  have hYw' : ∀ t, 0 ≤ t →
      0 < Y1 t ∧ Y1 t ≤ 1 ∧ 0 ≤ Y2 t ∧ Y2 t ≤ 1 ∧ 0 ≤ Y3 t ∧ Y3 t ≤ 1 :=
    fun t ht => ⟨hYpos t ht, (hYw t ht).2⟩
  have hs := Certify.one_step α β γ δ η lamLo h Y1 Y2 Y3 hα hγ hδ hη.le hβlo hh dY1 dY2 dY3 hYw'
  rw [h10, h20, h30, Real.log_exp] at hs
  obtain ⟨r1, r2, r3⟩ := rem_rho α β γ δ η lamLo h ρ y
  rw [r1, r2, r3, abs_le, abs_le, abs_le] at hs
  obtain ⟨s1, s2, s3⟩ := hs
  have ho := order_kept_on α β γ δ η (fun _ => lamLo) lam h Y1 Y2 Y3 C E A hα hγ hδ hη
    (fun t ht hth => ⟨hβlo, hlam t ht hth⟩) (fun t ht _ => dY1 t ht) (fun t ht _ => dY2 t ht)
    (fun t ht _ => dY3 t ht) (fun t ht _ => hC t ht) (fun t ht _ => hE t ht)
    (fun t ht _ => hA t ht) (fun t ht _ => hYw t ht)
    (fun t ht _ => ⟨(hw t ht).1.le, (hw t ht).2⟩)
    (by rw [h10]; exact hex) (by rw [h20]; exact hy2) (by rw [h30]; exact hy3)
  obtain ⟨o1, o2, o3⟩ := ho h hh le_rfl
  have hl : Real.log (Y1 h) ≤ Real.log (C h) := Real.log_le_log (hYpos h hh) o1
  obtain ⟨-, -, -, eh1, ah0, -⟩ := hw h hh
  have hfl : fl α γ y = Certify.gl α γ (Real.exp y.1) y.2.1 y.2.2 := rfl
  have hfE : fE β δ lamLo y = Certify.exoE β δ lamLo y.2.1 y.2.2 := rfl
  have hfA : fA η y = Certify.exoA η (Real.exp y.1) y.2.1 y.2.2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · change y.1 + h * fl α γ y - dl α β γ δ η lamLo h ρ y ≤ Real.log (C h)
    rw [hfl]
    linarith [s1.1]
  · change E h ≤ min 1 (y.2.1 + h * fE β δ lamLo y + dE α β γ δ η lamLo h ρ y)
    rw [hfE]
    exact le_min eh1 (by linarith [s2.2])
  · change max 0 (y.2.2 + h * fA η y - dA α β γ δ η lamLo h ρ y) ≤ A h
    rw [hfA]
    exact max_le ah0 (by linarith [s3.1])

/-- One step of the upper point with a constant force lamHi at least the path's force on
the step stays above the exact path. -/
theorem one_hi_t (α β γ δ η lamHi h ρ : ℝ) (lam : ℝ → ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hβhi : 0 ≤ β * lamHi)
    (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hlam : ∀ t, 0 ≤ t → t ≤ h → 0 ≤ β * lam t ∧ β * lam t ≤ β * lamHi)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ (lam t) (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (y : ℝ × ℝ × ℝ) (hy : above y (C 0) (E 0) (A 0)) (hyl : y.1 ≤ 0) (hyE : 0 ≤ y.2.1)
    (hyA : y.2.2 ≤ 1) :
    above (stepHi α β γ δ η lamHi h ρ y) (C h) (E h) (A h) := by
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨c0, -, -, e1, a0, -⟩ := hw 0 le_rfl
  have hex : C 0 ≤ Real.exp y.1 := by
    have := Real.exp_le_exp.mpr hy1
    rwa [Real.exp_log c0] at this
  have hex1 : Real.exp y.1 ≤ 1 := by
    have := Real.exp_le_exp.mpr hyl
    rwa [Real.exp_zero] at this
  obtain ⟨Y1, Y2, Y3, h10, h20, h30, dY1, dY2, dY3, hYw⟩ :=
    PathExists.path_exists α β γ δ η lamHi (Real.exp y.1) y.2.1 y.2.2 hα hγ hδ hη.le hβhi
      (Real.exp_pos _).le hex1 hyE (hy2.trans e1) (a0.trans hy3) hyA
  have hYpos : ∀ t, 0 ≤ t → 0 < Y1 t :=
    Return.c_pos α β γ δ η lamHi Y1 Y2 Y3 hα hγ hη hβhi dY1 dY2 dY3
      (by rw [h20]; exact hyE) (by rw [h20]; linarith) (by rw [h10]; exact Real.exp_pos _)
      (by rw [h10]; exact hex1) (by rw [h30]; linarith) (by rw [h30]; exact hyA)
  have hYw' : ∀ t, 0 ≤ t →
      0 < Y1 t ∧ Y1 t ≤ 1 ∧ 0 ≤ Y2 t ∧ Y2 t ≤ 1 ∧ 0 ≤ Y3 t ∧ Y3 t ≤ 1 :=
    fun t ht => ⟨hYpos t ht, (hYw t ht).2⟩
  have hs := Certify.one_step α β γ δ η lamHi h Y1 Y2 Y3 hα hγ hδ hη.le hβhi hh dY1 dY2 dY3 hYw'
  rw [h10, h20, h30, Real.log_exp] at hs
  obtain ⟨r1, r2, r3⟩ := rem_rho α β γ δ η lamHi h ρ y
  rw [r1, r2, r3, abs_le, abs_le, abs_le] at hs
  obtain ⟨s1, s2, s3⟩ := hs
  have ho := order_kept_on α β γ δ η lam (fun _ => lamHi) h C E A Y1 Y2 Y3 hα hγ hδ hη
    (fun t ht hth => hlam t ht hth) (fun t ht _ => hC t ht) (fun t ht _ => hE t ht)
    (fun t ht _ => hA t ht) (fun t ht _ => dY1 t ht) (fun t ht _ => dY2 t ht)
    (fun t ht _ => dY3 t ht) (fun t ht _ => ⟨(hw t ht).1.le, (hw t ht).2⟩)
    (fun t ht _ => hYw t ht)
    (by rw [h10]; exact hex) (by rw [h20]; exact hy2) (by rw [h30]; exact hy3)
  obtain ⟨o1, o2, o3⟩ := ho h hh le_rfl
  obtain ⟨ch0, ch1, eh0, -, -, ah1⟩ := hw h hh
  have hl : Real.log (C h) ≤ Real.log (Y1 h) := Real.log_le_log ch0 o1
  have hl0 : Real.log (C h) ≤ 0 := by
    have := Real.log_le_log ch0 ch1
    rwa [Real.log_one] at this
  have hfl : fl α γ y = Certify.gl α γ (Real.exp y.1) y.2.1 y.2.2 := rfl
  have hfE : fE β δ lamHi y = Certify.exoE β δ lamHi y.2.1 y.2.2 := rfl
  have hfA : fA η y = Certify.exoA η (Real.exp y.1) y.2.1 y.2.2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · change Real.log (C h) ≤ min 0 (y.1 + h * fl α γ y + dl α β γ δ η lamHi h ρ y)
    rw [hfl]
    exact le_min hl0 (by linarith [s1.2])
  · change max 0 (y.2.1 + h * fE β δ lamHi y - dE α β γ δ η lamHi h ρ y) ≤ E h
    rw [hfE]
    exact max_le eh0 (by linarith [s2.1])
  · change A h ≤ min 1 (y.2.2 + h * fA η y + dA α β γ δ η lamHi h ρ y)
    rw [hfA]
    exact le_min ah1 (by linarith [s3.2])

/-- The lower point after n steps, step k with force lamLo k. -/
noncomputable def loT (α β γ δ η h ρ : ℝ) (lamLo : ℕ → ℝ) (y0 : ℝ × ℝ × ℝ) :
    ℕ → ℝ × ℝ × ℝ
  | 0 => y0
  | n + 1 => stepLo α β γ δ η (lamLo n) h ρ (loT α β γ δ η h ρ lamLo y0 n)

/-- The upper point after n steps, step k with force lamHi k. -/
noncomputable def hiT (α β γ δ η h ρ : ℝ) (lamHi : ℕ → ℝ) (y0 : ℝ × ℝ × ℝ) :
    ℕ → ℝ × ℝ × ℝ
  | 0 => y0
  | n + 1 => stepHi α β γ δ η (lamHi n) h ρ (hiT α β γ δ η h ρ lamHi y0 n)

/-- The clips of the lower point, with a force for each step. -/
theorem loT_box (α β γ δ η h ρ : ℝ) (lamLo : ℕ → ℝ) (y0 : ℝ × ℝ × ℝ) (h1 : y0.2.1 ≤ 1)
    (h2 : 0 ≤ y0.2.2) :
    ∀ n, (loT α β γ δ η h ρ lamLo y0 n).2.1 ≤ 1 ∧ 0 ≤ (loT α β γ δ η h ρ lamLo y0 n).2.2 := by
  intro n
  cases n with
  | zero => exact ⟨h1, h2⟩
  | succ n =>
    change min 1 _ ≤ 1 ∧ 0 ≤ max 0 _
    exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- The clips of the upper point, with a force for each step. -/
theorem hiT_box (α β γ δ η h ρ : ℝ) (lamHi : ℕ → ℝ) (y0 : ℝ × ℝ × ℝ) (h1 : y0.1 ≤ 0)
    (h2 : 0 ≤ y0.2.1) (h3 : y0.2.2 ≤ 1) :
    ∀ n, (hiT α β γ δ η h ρ lamHi y0 n).1 ≤ 0 ∧ 0 ≤ (hiT α β γ δ η h ρ lamHi y0 n).2.1 ∧
      (hiT α β γ δ η h ρ lamHi y0 n).2.2 ≤ 1 := by
  intro n
  cases n with
  | zero => exact ⟨h1, h2, h3⟩
  | succ n =>
    change min 0 _ ≤ 0 ∧ 0 ≤ max 0 _ ∧ min 1 _ ≤ 1
    exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _⟩

/-- Theorem 4 (a) with a force λ(t): when each step's forces bound λ on that step, the
lower and upper points enclose the exact state at every step. -/
theorem enclosure_t (α β γ δ η h ρ : ℝ) (lam : ℝ → ℝ) (lamLo lamHi : ℕ → ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hlo : ∀ n : ℕ, ∀ t, n * h ≤ t → t ≤ n * h + h →
      0 ≤ β * lamLo n ∧ β * lamLo n ≤ β * lam t)
    (hhi : ∀ n : ℕ, ∀ t, n * h ≤ t → t ≤ n * h + h →
      0 ≤ β * lam t ∧ β * lam t ≤ β * lamHi n)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ (lam t) (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : 0 < C 0) :
    ∀ n : ℕ,
      below (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n) (C (n * h)) (E (n * h))
          (A (n * h)) ∧
        above (hiT α β γ δ η h ρ lamHi (Real.log (C 0), E 0, A 0) n) (C (n * h)) (E (n * h))
          (A (n * h)) := by
  obtain ⟨-, c1, e0, e1, a0, a1⟩ := hw 0 le_rfl
  have hpos := c_pos_cube α γ C E A hα hγ hC hw hC0
  have hw' : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 :=
    fun t ht => ⟨hpos t ht, (hw t ht).2⟩
  have hl0 : Real.log (C 0) ≤ 0 := by
    have := Real.log_le_log hC0 c1
    rwa [Real.log_one] at this
  have hlob := loT_box α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) e1 a0
  have hhib := hiT_box α β γ δ η h ρ lamHi (Real.log (C 0), E 0, A 0) hl0 e0 a1
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact ⟨⟨le_rfl, le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl, le_rfl⟩⟩
  | succ n ih =>
    have ha : (0 : ℝ) ≤ n * h := mul_nonneg (Nat.cast_nonneg n) hh
    have sC := Return.shift_deriv C (fun s => Return.exoC α γ (C s) (E s) (A s)) (n * h) ha hC
    have sE := Return.shift_deriv E (fun s => Return.exoE β δ (lam s) (E s) (A s)) (n * h) ha
      hE
    have sA := Return.shift_deriv A (fun s => Return.exoA η (C s) (E s) (A s)) (n * h) ha hA
    have sw : ∀ t, 0 ≤ t → 0 < C (t + n * h) ∧ C (t + n * h) ≤ 1 ∧ 0 ≤ E (t + n * h) ∧
        E (t + n * h) ≤ 1 ∧ 0 ≤ A (t + n * h) ∧ A (t + n * h) ≤ 1 :=
      fun t ht => hw' (t + n * h) (by linarith)
    have ht : ((n + 1 : ℕ) : ℝ) * h = h + n * h := by
      push_cast
      ring
    have hbl : 0 ≤ β * lamLo n := (hlo n (n * h) le_rfl (by linarith)).1
    have hbh : 0 ≤ β * lamHi n :=
      le_trans (hhi n (n * h) le_rfl (by linarith)).1 (hhi n (n * h) le_rfl (by linarith)).2
    obtain ⟨blo, bhi⟩ := ih
    obtain ⟨l1, l2⟩ := hlob n
    obtain ⟨u1, u2, u3⟩ := hhib n
    rw [ht]
    refine ⟨one_lo_t α β γ δ η (lamLo n) h ρ (fun s => lam (s + n * h))
        (fun s => C (s + n * h)) (fun s => E (s + n * h)) (fun s => A (s + n * h))
        hα hγ hδ hη hbl hh hρ
        (fun t ht0 hth => (hlo n (t + n * h) (by linarith) (by linarith)).2)
        sC sE sA sw _ ?_ l1 l2,
      one_hi_t α β γ δ η (lamHi n) h ρ (fun s => lam (s + n * h))
        (fun s => C (s + n * h)) (fun s => E (s + n * h)) (fun s => A (s + n * h))
        hα hγ hδ hη hbh hh hρ
        (fun t ht0 hth => hhi n (t + n * h) (by linarith) (by linarith))
        sC sE sA sw _ ?_ u1 u2 u3⟩
    · simp only [zero_add]
      exact blo
    · simp only [zero_add]
      exact bhi

/-- Theorem 4 (b), Asis with a force λ(t): if from step n on the force stays at least a
floor f > 0, and the lower point at step n is in R1 (off its edge) or R2 for f, the exact
path reaches Asis. -/
theorem verdict_asis_t (α β γ δ η h ρ f : ℝ) (lam : ℝ → ℝ) (lamLo lamHi : ℕ → ℝ)
    (C E A : ℝ → ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hlo : ∀ n : ℕ, ∀ t, n * h ≤ t → t ≤ n * h + h →
      0 ≤ β * lamLo n ∧ β * lamLo n ≤ β * lam t)
    (hhi : ∀ n : ℕ, ∀ t, n * h ≤ t → t ≤ n * h + h →
      0 ≤ β * lam t ∧ β * lam t ≤ β * lamHi n)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ (lam t) (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : 0 < C 0) (n : ℕ) (hL : 0 < β * f)
    (hfl : ∀ t, n * h ≤ t → β * f ≤ β * lam t)
    (hR : (δ * (1 - (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).2.2) < β * f ∧
        δ * (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).2.1 < β * f ∧
        (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).2.1 < 1 ∧
        0 < (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).2.2) ∨
      (0 < Real.exp (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).1
          - (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).2.1 ∧
        0 < α * (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).2.2
          * (1 - (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).2.1)
          - γ * (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).2.1 ∧
        0 ≤ β * f - δ * (1 - (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).2.2)
          * (1 - (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).2.1))) :
    ∃ s K T B : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T + n * h)) + K * E (t + T + n * h) + (1 - A (t + T + n * h))
        ≤ B * Real.exp (-s * t) := by
  obtain ⟨-, -, -, e1, a0, -⟩ := hw 0 le_rfl
  have hpos := c_pos_cube α γ C E A hα.le hγ hC hw hC0
  obtain ⟨⟨hy1, hy2, hy3⟩, -⟩ := enclosure_t α β γ δ η h ρ lam lamLo lamHi C E A hα.le hγ hδ hη
    hh hρ hlo hhi hC hE hA hw hC0 n
  obtain ⟨l1, l2⟩ := loT_box α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) e1 a0 n
  set y := loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n
  have ha : (0 : ℝ) ≤ n * h := mul_nonneg (Nat.cast_nonneg n) hh
  obtain ⟨-, cn1, en0, -, -, an1⟩ := hw (n * h) ha
  have hex : Real.exp y.1 ≤ C (n * h) := by
    have := Real.exp_le_exp.mpr hy1
    rwa [Real.exp_log (hpos _ ha)] at this
  -- Z: a path from the lower point under the constant floor f
  obtain ⟨Y1, Y2, Y3, h10, h20, h30, dY1, dY2, dY3, hYw⟩ :=
    PathExists.path_exists α β γ δ η f (Real.exp y.1) y.2.1 y.2.2 hα.le hγ hδ hη.le hL.le
      (Real.exp_pos _).le (hex.trans cn1) (en0.trans hy2) l1 l2 (hy3.trans an1)
  have hYpos : ∀ t, 0 ≤ t → 0 < Y1 t :=
    Return.c_pos α β γ δ η f Y1 Y2 Y3 hα.le hγ hη hL.le dY1 dY2 dY3
      (by rw [h20]; linarith) (by rw [h20]; exact l1) (by rw [h10]; exact Real.exp_pos _)
      (by rw [h10]; linarith) (by rw [h30]; exact l2) (by rw [h30]; linarith)
  have hYw' : ∀ t, 0 ≤ t →
      0 < Y1 t ∧ Y1 t ≤ 1 ∧ 0 ≤ Y2 t ∧ Y2 t ≤ 1 ∧ 0 ≤ Y3 t ∧ Y3 t ≤ 1 :=
    fun t ht => ⟨hYpos t ht, (hYw t ht).2⟩
  have hZ : ∃ s K T B : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - Y1 (t + T)) + K * Y2 (t + T) + (1 - Y3 (t + T)) ≤ B * Real.exp (-s * t) := by
    rcases hR with ⟨r1, r2, r3, r4⟩ | ⟨q1, q2, q3⟩
    · exact r1_point α β γ δ η f Y1 Y2 Y3 hα hγ hδ hη dY1 dY2 dY3 hYw'
        (by rw [h30]; exact r1) (by rw [h20]; exact r2) (by rw [h20]; exact r3)
        (by rw [h30]; exact r4)
    · obtain ⟨s, K, T, hs, hK, hT, hb⟩ := Return.r2_closed_reaches_asis α β γ δ η f Y1 Y2 Y3
        hα hγ hδ hη hL dY1 dY2 dY3 (by rw [h20]; linarith) (by rw [h20]; exact l1)
        (by rw [h10]; exact (Real.exp_pos _).le) (by rw [h10]; linarith)
        (by rw [h30]; exact l2) (by rw [h30]; linarith) (by rw [h10, h20]; exact q1)
        (by rw [h20, h30]; exact q2) (by rw [h20, h30]; exact q3)
      exact ⟨s, K, T, _, hs, hK, hT, hb⟩
  obtain ⟨s, K, T, B, hs, hK, hT, hb⟩ := hZ
  -- the exact path, from step n on, stays above Z
  have sC := Return.shift_deriv C (fun s => Return.exoC α γ (C s) (E s) (A s)) (n * h) ha hC
  have sE := Return.shift_deriv E (fun s => Return.exoE β δ (lam s) (E s) (A s)) (n * h) ha hE
  have sA := Return.shift_deriv A (fun s => Return.exoA η (C s) (E s) (A s)) (n * h) ha hA
  have ho := order_kept_two α β γ δ η (fun _ => f) (fun s => lam (s + n * h)) Y1 Y2 Y3
    (fun s => C (s + n * h)) (fun s => E (s + n * h)) (fun s => A (s + n * h)) hα.le hγ hδ hη
    (fun t ht => ⟨hL.le, hfl (t + n * h) (by linarith)⟩) dY1 dY2 dY3 sC sE sA hYw
    (fun t ht => hw (t + n * h) (by linarith))
    (by simp only [zero_add]; rw [h10]; exact hex) (by simp only [zero_add]; rw [h20]; exact hy2)
    (by simp only [zero_add]; rw [h30]; exact hy3)
  refine ⟨s, K, T, B, hs, hK, hT, fun t ht => ?_⟩
  obtain ⟨o1, o2, o3⟩ := ho (t + T) (by linarith)
  have hbt := hb t ht
  nlinarith [mul_le_mul_of_nonneg_left o2 hK]

/-- Theorem 3 inside Algorithm 1 with a force λ(t): if from step n on the force stays at
least a floor f above λc, the exact path reaches Asis. -/
theorem verdict_floor_t (α β γ δ η f : ℝ) (lam : ℝ → ℝ) (C E A : ℝ → ℝ) (a : ℝ)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (ha : 0 ≤ a) (hL : 0 < β * f)
    (hno : δ * α * γ < β * f * (α + γ) ^ 2) (hq : α ≤ γ → δ < 4 * (β * f))
    (hfl : ∀ t, a ≤ t → β * f ≤ β * lam t)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ (lam t) (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : 0 < C 0) :
    ∃ s K T B : ℝ, 0 < s ∧ 0 ≤ K ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t →
      (1 - C (t + T + a)) + K * E (t + T + a) + (1 - A (t + T + a))
        ≤ B * Real.exp (-s * t) := by
  have hpos := c_pos_cube α γ C E A hα.le hγ hC hw hC0
  obtain ⟨cn0, cn1, en0, en1, an0, an1⟩ := hw a ha
  obtain ⟨Y1, Y2, Y3, h10, h20, h30, dY1, dY2, dY3, hYw⟩ :=
    PathExists.path_exists α β γ δ η f (C a) (E a) (A a) hα.le hγ hδ hη.le hL.le
      cn0 cn1 en0 en1 an0 an1
  obtain ⟨s, K, T, hs, hK, hT, hb⟩ := Return.global_between α β γ δ η f Y1 Y2 Y3 hα hγ hδ hη
    hL hno hq dY1 dY2 dY3 (by rw [h20]; exact en0) (by rw [h20]; exact en1)
    (by rw [h10]; exact hpos a ha) (by rw [h10]; exact cn1) (by rw [h30]; exact an0)
    (by rw [h30]; exact an1)
  have sC := Return.shift_deriv C (fun s => Return.exoC α γ (C s) (E s) (A s)) a ha hC
  have sE := Return.shift_deriv E (fun s => Return.exoE β δ (lam s) (E s) (A s)) a ha hE
  have sA := Return.shift_deriv A (fun s => Return.exoA η (C s) (E s) (A s)) a ha hA
  have ho := order_kept_two α β γ δ η (fun _ => f) (fun s => lam (s + a)) Y1 Y2 Y3
    (fun s => C (s + a)) (fun s => E (s + a)) (fun s => A (s + a)) hα.le hγ hδ hη
    (fun t ht => ⟨hL.le, hfl (t + a) (by linarith)⟩) dY1 dY2 dY3 sC sE sA hYw
    (fun t ht => hw (t + a) (by linarith))
    (by simp only [zero_add]; exact h10.le) (by simp only [zero_add]; exact h20.ge)
    (by simp only [zero_add]; exact h30.le)
  refine ⟨s, K, T, (1 - Y1 T) + K * Y2 T + (1 - Y3 T), hs, hK, hT, fun t ht => ?_⟩
  obtain ⟨o1, o2, o3⟩ := ho (t + T) (by linarith)
  have hbt := hb t ht
  nlinarith [mul_le_mul_of_nonneg_left o2 hK]

/-- Theorem 4 (b), Vanature with a force λ(t): if from step n on the force stays at most a
ceiling g, and the upper point at step n is in V for g, the exact self decays from then on. -/
theorem verdict_v_t (α β γ δ η h ρ g : ℝ) (lam : ℝ → ℝ) (lamLo lamHi : ℕ → ℝ)
    (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hlo : ∀ n : ℕ, ∀ t, n * h ≤ t → t ≤ n * h + h →
      0 ≤ β * lamLo n ∧ β * lamLo n ≤ β * lam t)
    (hhi : ∀ n : ℕ, ∀ t, n * h ≤ t → t ≤ n * h + h →
      0 ≤ β * lam t ∧ β * lam t ≤ β * lamHi n)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ (lam t) (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : 0 < C 0) (n : ℕ) (hg0 : 0 ≤ β * g)
    (hgc : ∀ t, n * h ≤ t → 0 ≤ β * lam t ∧ β * lam t ≤ β * g) (c e a₀ : ℝ)
    (hc : c = Real.exp (hiT α β γ δ η h ρ lamHi (Real.log (C 0), E 0, A 0) n).1)
    (he : e = (hiT α β γ δ η h ρ lamHi (Real.log (C 0), E 0, A 0) n).2.1)
    (ha₀ : a₀ = max (hiT α β γ δ η h ρ lamHi (Real.log (C 0), E 0, A 0) n).2.2 (1 - e + c))
    (hV0 : c < e) (hV1 : α * a₀ < γ * e) (hV2 : β * g ≤ δ * (1 - a₀) * (1 - e)) :
    0 < γ * e - α * a₀ ∧ ∀ t, 0 ≤ t → C (t + n * h) ≤ c * Real.exp (-(γ * e - α * a₀) * t) := by
  obtain ⟨-, c1, e0, -, -, a1⟩ := hw 0 le_rfl
  have hpos := c_pos_cube α γ C E A hα hγ hC hw hC0
  have hl0 : Real.log (C 0) ≤ 0 := by
    have := Real.log_le_log hC0 c1
    rwa [Real.log_one] at this
  obtain ⟨-, ⟨hy1, hy2, hy3⟩⟩ := enclosure_t α β γ δ η h ρ lam lamLo lamHi C E A hα hγ hδ hη
    hh hρ hlo hhi hC hE hA hw hC0 n
  obtain ⟨u1, u2, u3⟩ := hiT_box α β γ δ η h ρ lamHi (Real.log (C 0), E 0, A 0) hl0 e0 a1 n
  set y := hiT α β γ δ η h ρ lamHi (Real.log (C 0), E 0, A 0) n
  have ha : (0 : ℝ) ≤ n * h := mul_nonneg (Nat.cast_nonneg n) hh
  obtain ⟨-, -, -, en1, an0, -⟩ := hw (n * h) ha
  have hex : C (n * h) ≤ Real.exp y.1 := by
    have := Real.exp_le_exp.mpr hy1
    rwa [Real.exp_log (hpos _ ha)] at this
  have hex1 : Real.exp y.1 ≤ 1 := by
    have := Real.exp_le_exp.mpr u1
    rwa [Real.exp_zero] at this
  -- Z: a path from the upper point under the constant ceiling g
  obtain ⟨Y1, Y2, Y3, h10, h20, h30, dY1, dY2, dY3, hYw⟩ :=
    PathExists.path_exists α β γ δ η g (Real.exp y.1) y.2.1 y.2.2 hα hγ hδ hη.le hg0
      (Real.exp_pos _).le hex1 u2 (hy2.trans en1) (an0.trans hy3) u3
  subst hc he ha₀
  have hdec := Return.no_return_decay α β γ δ η g (Real.exp y.1) y.2.1
    (max y.2.2 (1 - y.2.1 + Real.exp y.1)) Y1 Y2 Y3 hα hγ hδ hη hg0 dY1 dY2 dY3
    (by rw [h20]; exact u2) (by rw [h20]; linarith) (by rw [h10]; exact (Real.exp_pos _).le)
    (by rw [h10]; exact hex1) (by rw [h30]; linarith) (by rw [h30]; exact u3)
    (max_le u3 (by linarith)) (le_max_right _ _) hV1.le hV2 h10.le h20.ge
    (by rw [h30]; exact le_max_left _ _)
  have sC := Return.shift_deriv C (fun s => Return.exoC α γ (C s) (E s) (A s)) (n * h) ha hC
  have sE := Return.shift_deriv E (fun s => Return.exoE β δ (lam s) (E s) (A s)) (n * h) ha hE
  have sA := Return.shift_deriv A (fun s => Return.exoA η (C s) (E s) (A s)) (n * h) ha hA
  have ho := order_kept_two α β γ δ η (fun s => lam (s + n * h)) (fun _ => g)
    (fun s => C (s + n * h)) (fun s => E (s + n * h)) (fun s => A (s + n * h)) Y1 Y2 Y3
    hα hγ hδ hη (fun t ht => hgc (t + n * h) (by linarith)) sC sE sA dY1 dY2 dY3
    (fun t ht => hw (t + n * h) (by linarith)) hYw
    (by simp only [zero_add]; rw [h10]; exact hex) (by simp only [zero_add]; rw [h20]; exact hy2)
    (by simp only [zero_add]; rw [h30]; exact hy3)
  refine ⟨by linarith, fun t ht => ?_⟩
  obtain ⟨o1, -, -⟩ := ho t ht
  have hd := hdec t ht
  rw [h10] at hd
  exact o1.trans hd

/-- The ε-box with a force λ(t): once the lower point is within ε of Asis, so is the exact
state. -/
theorem eps_box_t (α β γ δ η h ρ ε : ℝ) (lam : ℝ → ℝ) (lamLo lamHi : ℕ → ℝ) (C E A : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hlo : ∀ n : ℕ, ∀ t, n * h ≤ t → t ≤ n * h + h →
      0 ≤ β * lamLo n ∧ β * lamLo n ≤ β * lam t)
    (hhi : ∀ n : ℕ, ∀ t, n * h ≤ t → t ≤ n * h + h →
      0 ≤ β * lam t ∧ β * lam t ≤ β * lamHi n)
    (hC : ∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) (E t) (A t)) t)
    (hE : ∀ t, 0 ≤ t → HasDerivAt E (Return.exoE β δ (lam t) (E t) (A t)) t)
    (hA : ∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) (E t) (A t)) t)
    (hw : ∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)
    (hC0 : 0 < C 0) (n : ℕ)
    (hbE : (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).2.1 ≤ ε)
    (hbC : 1 - Real.exp (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).1 ≤ ε)
    (hbA : 1 - (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).2.2 ≤ ε) :
    E (n * h) ≤ ε ∧ 1 - C (n * h) ≤ ε ∧ 1 - A (n * h) ≤ ε := by
  have hpos := c_pos_cube α γ C E A hα hγ hC hw hC0
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := enclosure_t α β γ δ η h ρ lam lamLo lamHi C E A hα hγ hδ hη
    hh hρ hlo hhi hC hE hA hw hC0 n
  have ha : (0 : ℝ) ≤ n * h := mul_nonneg (Nat.cast_nonneg n) hh
  have hx : Real.exp (loT α β γ δ η h ρ lamLo (Real.log (C 0), E 0, A 0) n).1 ≤ C (n * h) := by
    have := Real.exp_le_exp.mpr b1
    rwa [Real.exp_log (hpos _ ha)] at this
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Proposition 4, paths that are not slowed: more force never slows the way to Asis. Two
paths from the same start, under constant forces lc ≤ lam: if the one under lc is in the
ε-box at time T, so is the one under lam. So the time to the ε-box above λc is at most its
value at λc, and only paths that do not reach Asis at λc itself (those that pass the
bottleneck or the Vanature point) can be slowed. -/
theorem not_slowed (α β γ δ η lc lam ε T : ℝ) (C₁ E₁ A₁ C₂ E₂ A₂ : ℝ → ℝ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hl0 : 0 ≤ β * lc)
    (hl : β * lc ≤ β * lam) (hT : 0 ≤ T)
    (hC₁ : ∀ t, 0 ≤ t → HasDerivAt C₁ (Return.exoC α γ (C₁ t) (E₁ t) (A₁ t)) t)
    (hE₁ : ∀ t, 0 ≤ t → HasDerivAt E₁ (Return.exoE β δ lc (E₁ t) (A₁ t)) t)
    (hA₁ : ∀ t, 0 ≤ t → HasDerivAt A₁ (Return.exoA η (C₁ t) (E₁ t) (A₁ t)) t)
    (hC₂ : ∀ t, 0 ≤ t → HasDerivAt C₂ (Return.exoC α γ (C₂ t) (E₂ t) (A₂ t)) t)
    (hE₂ : ∀ t, 0 ≤ t → HasDerivAt E₂ (Return.exoE β δ lam (E₂ t) (A₂ t)) t)
    (hA₂ : ∀ t, 0 ≤ t → HasDerivAt A₂ (Return.exoA η (C₂ t) (E₂ t) (A₂ t)) t)
    (hw₁ : ∀ t, 0 ≤ t → 0 ≤ C₁ t ∧ C₁ t ≤ 1 ∧ 0 ≤ E₁ t ∧ E₁ t ≤ 1 ∧ 0 ≤ A₁ t ∧ A₁ t ≤ 1)
    (hw₂ : ∀ t, 0 ≤ t → 0 ≤ C₂ t ∧ C₂ t ≤ 1 ∧ 0 ≤ E₂ t ∧ E₂ t ≤ 1 ∧ 0 ≤ A₂ t ∧ A₂ t ≤ 1)
    (hC0 : C₁ 0 = C₂ 0) (hE0 : E₁ 0 = E₂ 0) (hA0 : A₁ 0 = A₂ 0)
    (hbox : 1 - C₁ T ≤ ε ∧ E₁ T ≤ ε ∧ 1 - A₁ T ≤ ε) :
    1 - C₂ T ≤ ε ∧ E₂ T ≤ ε ∧ 1 - A₂ T ≤ ε := by
  obtain ⟨kC, kE, kA⟩ := order_kept_two α β γ δ η (fun _ => lc) (fun _ => lam)
    C₁ E₁ A₁ C₂ E₂ A₂ hα hγ hδ hη (fun _ _ => ⟨hl0, hl⟩) hC₁ hE₁ hA₁ hC₂ hE₂ hA₂ hw₁ hw₂
    hC0.le hE0.ge hA0.le T hT
  obtain ⟨b1, b2, b3⟩ := hbox
  exact ⟨by linarith, by linarith, by linarith⟩

end Soundness
