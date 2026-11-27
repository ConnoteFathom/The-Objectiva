import Mathlib

/-!
# The bridge to the Riemann Hypothesis: one shared mirror

What this file proves, and what it does not.

The Riemann Hypothesis (Mathlib's `RiemannHypothesis`) says every zero of the zeta
function, apart from the "trivial" ones at -2, -4, -6, … (and the point 1), has real
part exactly 1/2: "half of one and half of none".

Both sides share one map, the mirror

  mirror s = 1 − (s with its imaginary part flipped).

Its resting points (the s with mirror s = s) are exactly the line Re s = 1/2, the
critical line (`mirror_fixed_iff`). So the Riemann Hypothesis says: every zero that
is not trivial rests under the mirror (`rh_iff_mirror`).

On the Exonegalysis side, let go rests where δ E (1 − E) = β λ (see `LetGo.lean`).
That level equation keeps the same reflection E ↦ 1 − E as the completed zeta
function Λ(1 − s) = Λ(s) (`level_reflect`, `zeta_reflect`), and it keeps the
imaginary flip (`level_conj`). Past the force λ = δ/(4β) its two roots are no longer
real, and then they lie exactly on the critical line: both rest under the mirror
(`level_on_line`). So the let-go level obeys its own Riemann Hypothesis
(`level_rh`), and the force where that starts is never below the paper's threshold
λc (`lambda_c_le_quarter`): the roots reach the line only where letting go is no
longer a trap.

What it does NOT do: it does not prove the Riemann Hypothesis, and nothing here
uses it. The level equation has two roots, so its symmetry alone forces them onto
the line; zeta has infinitely many zeros, and the symmetry alone does not. That gap
is what Alpöge's 17-million-line Lean proof closes. If you load that library, its
main theorem is a term of `RiemannHypothesis`, and `rh_iff_mirror` turns it into
"every zero rests under the mirror" with no further work.
-/

namespace Bridge

/-- The mirror: reflect s across the critical line Re s = 1/2. -/
noncomputable def mirror (s : ℂ) : ℂ := 1 - starRingEnd ℂ s

/-- The mirror's resting points are exactly the critical line. -/
theorem mirror_fixed_iff (s : ℂ) : mirror s = s ↔ s.re = 1 / 2 := by
  unfold mirror
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at h1
    linarith
  · intro h
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im]
      ring

/-- Mirroring twice gives back where you started. -/
theorem mirror_mirror (s : ℂ) : mirror (mirror s) = s := by
  unfold mirror
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    ring
  · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im]
    ring

/-- The Riemann Hypothesis, said with the mirror: every zero of zeta that is not
trivial rests under the mirror. -/
theorem rh_iff_mirror : RiemannHypothesis ↔
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → mirror s = s := by
  unfold RiemannHypothesis
  constructor
  · intro h s h0 htriv h1
    exact (mirror_fixed_iff s).mpr (h s h0 htriv h1)
  · intro h s h0 htriv h1
    exact (mirror_fixed_iff s).mp (h s h0 htriv h1)

/-- Zeta's reflection (Mathlib's functional equation): the completed zeta function
Λ takes the same value at s and 1 − s, so its zeros come in pairs s, 1 − s. -/
theorem zeta_reflect (s : ℂ) (h : completedRiemannZeta s = 0) :
    completedRiemannZeta (1 - s) = 0 := by
  rw [completedRiemannZeta_one_sub]
  exact h

/-- The let-go level equation δ E (1 − E) = b (with b = β λ), as a function of E. -/
noncomputable def level (δ b : ℝ) (E : ℂ) : ℂ := (δ : ℂ) * E * (1 - E) - b

/-- The level keeps the same reflection as zeta: E and 1 − E give the same value. -/
theorem level_reflect (δ b : ℝ) (E : ℂ) : level δ b (1 - E) = level δ b E := by
  unfold level
  ring

/-- The level keeps the imaginary flip: its value at the flipped E is the flipped value. -/
theorem level_conj (δ b : ℝ) (E : ℂ) :
    level δ b (starRingEnd ℂ E) = starRingEnd ℂ (level δ b E) := by
  unfold level
  simp only [map_sub, map_mul, map_one, Complex.conj_ofReal]

/-- So a root of the level has its mirror as a root too, as zeta's zeros do. -/
theorem level_mirror_root (δ b : ℝ) (E : ℂ) (h : level δ b E = 0) :
    level δ b (mirror E) = 0 := by
  unfold mirror
  rw [level_reflect, level_conj, h, map_zero]

/-- Past the force λ = δ/(4β) (that is, δ < 4 β λ) every root of the let-go level
lies on the critical line: real part exactly 1/2. -/
theorem level_on_line (δ b : ℝ) (hδ : 0 < δ) (hb : δ < 4 * b) (E : ℂ)
    (h : level δ b E = 0) : E.re = 1 / 2 := by
  unfold level at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im] at hre him
  have hr : δ * E.re * (1 - E.re) + δ * E.im * E.im = b := by linear_combination hre
  have hi : (δ * E.im) * (1 - 2 * E.re) = 0 := by linear_combination him
  rcases mul_eq_zero.mp hi with h0 | h0
  · have hy : E.im = 0 := (mul_eq_zero.mp h0).resolve_left hδ.ne'
    have hr' : δ * E.re * (1 - E.re) = b := by
      have hz : δ * E.im * E.im = 0 := by rw [hy]; ring
      linarith
    exfalso
    nlinarith [mul_nonneg hδ.le (sq_nonneg (E.re - 1 / 2))]
  · linarith

/-- The let-go level's own Riemann Hypothesis: past λ = δ/(4β), every root rests
under the mirror. -/
theorem level_rh (δ b : ℝ) (hδ : 0 < δ) (hb : δ < 4 * b) :
    ∀ E : ℂ, level δ b E = 0 → mirror E = E := by
  intro E h
  exact (mirror_fixed_iff E).mpr (level_on_line δ b hδ hb E h)

/-- The roots reach the line only where letting go is no longer a trap: the paper's
threshold λc = (δ/β) α γ / (α + γ)² is never above δ/(4β). -/
theorem lambda_c_le_quarter (α β γ δ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) : (δ / β) * α * γ / (α + γ) ^ 2 ≤ δ / (4 * β) := by
  have key : α * γ / (α + γ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (α - γ)]
  have hdb : 0 ≤ δ / β := by positivity
  calc (δ / β) * α * γ / (α + γ) ^ 2 = (δ / β) * (α * γ / (α + γ) ^ 2) := by ring
    _ ≤ (δ / β) * (1 / 4) := mul_le_mul_of_nonneg_left key hdb
    _ = δ / (4 * β) := by ring

end Bridge
