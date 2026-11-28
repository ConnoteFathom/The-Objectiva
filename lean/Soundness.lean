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

end Soundness
