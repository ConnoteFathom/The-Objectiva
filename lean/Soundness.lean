import Return
import PathExists
import Certify

/-!
# Theorem 4 (a): Algorithm 1's enclosures hold the exact path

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

end Soundness
