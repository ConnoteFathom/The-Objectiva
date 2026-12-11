import Soundness
import Threshold

/-!
# Proposition 3 (c): how big a kick it takes to relapse

At Asis a self never relapses on its own, at any force (`Return.no_relapse`); only a kick
can move it. The paper measured, for the constants (α, β, γ, δ, η) = (1, 1, 3, 4, 1), how
big a kick from Asis to (1, E_k, 1) it takes to make the self relapse: E_k about 0.33 at
0.05 λc, 0.47 at 0.2 λc, 0.71 at 0.5 λc, and no kick up to E_k = 1 at 0.9 λc. This file
proves those four measurements.

For these constants α ≤ γ, so λc = δ/(4β) = 1 (`lc_is_one`: states of no return exist
exactly when λ < 1). The results (`kicks_005`, `kicks_02`, `kicks_05`, `kicks_09`):

* at λ = 1/20: every kick up to 0.32 comes home, every kick from 0.34 on does not;
* at λ = 1/5: every kick up to 0.46 comes home, every kick from 0.48 on does not;
* at λ = 1/2: every kick up to 0.70 comes home, every kick from 0.72 on does not;
* at λ = 9/10: every kick, up to E_k = 1, comes home.

So the smallest relapse kick is between 0.32 and 0.34, 0.46 and 0.48, 0.70 and 0.72, and
there is none at 0.9 λc, as the paper says.

How. Algorithm 1 is proved sound (`Soundness.one_lo`, `Soundness.one_hi`). Here it is run
in exact fractions (`loQ`, `hiQ`), with every number rounded outward to a multiple of 2⁻⁴⁸
(`dn`, `up`) and the self kept as C itself, not ln C: the lower self is moved by the factor
1 + x and the upper one by 1/(1 − x), which are below and above e^x (`loQ_below`,
`hiQ_above`). So each fraction step stays below (or above) the proved step, and the exact
path. The runs (`okLo`, `okHi`) are checked by Lean's kernel, step by step
(`decide +kernel`): about 1,000 to 1,600 steps of length 1/250 each. A lower point that
reaches R2 means the path comes home (`home_of_lo`: `Threshold.late_home`, then
`Threshold.home_up`); an upper point that reaches the region of no return means its self
fades to 0, so it never comes home (`not_home_of_hi`: `Soundness.v_point`). Every kick
below a returning one also returns, and every kick above a relapsing one also relapses,
because a run from one start also encloses every start beyond it in the order.

Not here: the paper's survey of 300 random constant sets (138 with a relapse, the smallest
relapse kick always above α/(α + γ)); that is a statistical check, run by the engine
(`check_kicks` in paper.py). The bound α/(α + γ) itself is `Return.kick_absorbed`.

In the engine: `exact_kick_run` in paper.py repeats these runs with Python fractions.
-/

namespace Kicks

open Real Set Filter Topology Soundness

/-! ## Fractions rounded outward -/

/-- The grid: numbers are rounded to multiples of 2⁻⁴⁸. -/
def grid : ℚ := 2 ^ 48

theorem grid_pos : (0 : ℚ) < grid := by
  unfold grid
  positivity

/-- Round down to the grid. -/
def dn (q : ℚ) : ℚ := (⌊q * grid⌋ : ℚ) / grid

/-- Round up to the grid. -/
def up (q : ℚ) : ℚ := (⌈q * grid⌉ : ℚ) / grid

theorem dn_le (q : ℚ) : dn q ≤ q := by
  unfold dn
  rw [div_le_iff₀ grid_pos]
  exact Int.floor_le _

theorem le_up (q : ℚ) : q ≤ up q := by
  unfold up
  rw [le_div_iff₀ grid_pos]
  exact Int.le_ceil _

/-! ## Algorithm 1 in fractions -/

/-- The rates at (c, E, A): f_ℓ, f_E and f_A of `Soundness`. -/
def ql (α γ c E A : ℚ) : ℚ := α * A * (1 - c) - γ * E
def qE (β δ lam E A : ℚ) : ℚ := -β * lam * E + δ * (1 - A) * (1 - E) * E
def qA (η c E A : ℚ) : ℚ := η * (1 - max (E - c) 0 - A)

/-- The remainders Δ of `Certify`, with no rounding room (ρ = 0): rounding is outward. -/
def qGl (α β γ δ η lam : ℚ) : ℚ := α * (α + γ) + γ * (β * lam + δ / 4) + α * η
def qGE (β δ η lam : ℚ) : ℚ := (β * lam + δ) * (β * lam + δ / 4) + δ / 4 * η
def qGA (α β γ δ η lam : ℚ) : ℚ := η * ((α + γ) + (β * lam + δ / 4) + η)
def qDl (α β γ δ η lam h fl fE fA : ℚ) : ℚ :=
  h ^ 2 / 2 * (α * (|fl| + h * qGl α β γ δ η lam) + γ * (|fE| + h * qGE β δ η lam)
    + α * (|fA| + h * qGA α β γ δ η lam))
def qDE (α β γ δ η lam h fE fA : ℚ) : ℚ :=
  h ^ 2 / 2 * ((β * lam + δ) * (|fE| + h * qGE β δ η lam)
    + δ / 4 * (|fA| + h * qGA α β γ δ η lam))
def qDA (α β γ δ η lam h fl fE fA : ℚ) : ℚ :=
  h ^ 2 / 2 * (η * (|fl| + h * qGl α β γ δ η lam) + η * (|fE| + h * qGE β δ η lam)
    + η * (|fA| + h * qGA α β γ δ η lam))

section Steps

variable (α β γ δ η lam h : ℚ)

/-- The three remainders at a state s = (c, E, A). -/
def rl (s : ℚ × ℚ × ℚ) : ℚ :=
  qDl α β γ δ η lam h (ql α γ s.1 s.2.1 s.2.2) (qE β δ lam s.2.1 s.2.2) (qA η s.1 s.2.1 s.2.2)
def rE (s : ℚ × ℚ × ℚ) : ℚ :=
  qDE α β γ δ η lam h (qE β δ lam s.2.1 s.2.2) (qA η s.1 s.2.1 s.2.2)
def rA (s : ℚ × ℚ × ℚ) : ℚ :=
  qDA α β γ δ η lam h (ql α γ s.1 s.2.1 s.2.2) (qE β δ lam s.2.1 s.2.2) (qA η s.1 s.2.1 s.2.2)

/-- The lower point's step in ℓ: h f_ℓ − Δ_ℓ. -/
def xLo (s : ℚ × ℚ × ℚ) : ℚ := h * ql α γ s.1 s.2.1 s.2.2 - rl α β γ δ η lam h s

/-- The upper point's step in ℓ: h f_ℓ + Δ_ℓ. -/
def xHi (s : ℚ × ℚ × ℚ) : ℚ := h * ql α γ s.1 s.2.1 s.2.2 + rl α β γ δ η lam h s

/-- One step of the lower point, in fractions: the self times 1 + x (at most e^x), E up and
A down by their remainders, each rounded outward. -/
def loQ (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (dn (s.1 * (1 + xLo α β γ δ η lam h s)),
    min 1 (up (s.2.1 + h * qE β δ lam s.2.1 s.2.2 + rE α β γ δ η lam h s)),
    max 0 (dn (s.2.2 + h * qA η s.1 s.2.1 s.2.2 - rA α β γ δ η lam h s)))

/-- One step of the upper point, in fractions: the self divided by 1 − x (at least e^x). -/
def hiQ (s : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (min 1 (up (s.1 / (1 - xHi α β γ δ η lam h s))),
    max 0 (dn (s.2.1 + h * qE β δ lam s.2.1 s.2.2 - rE α β γ δ η lam h s)),
    min 1 (up (s.2.2 + h * qA η s.1 s.2.1 s.2.2 + rA α β γ δ η lam h s)))

/-- R2, strictly, with a self above 0. -/
def r2Q (s : ℚ × ℚ × ℚ) : Bool :=
  decide (0 < s.1) && decide (0 < s.1 - s.2.1) &&
    decide (0 < α * s.2.2 * (1 - s.2.1) - γ * s.2.1) &&
    decide (0 ≤ β * lam - δ * (1 - s.2.2) * (1 - s.2.1))

/-- The region of no return (V), with a self above 0. -/
def vQ (s : ℚ × ℚ × ℚ) : Bool :=
  decide (0 < s.1) && decide (s.1 < s.2.1) &&
    decide (α * max s.2.2 (1 - s.2.1 + s.1) < γ * s.2.1) &&
    decide (β * lam ≤ δ * (1 - max s.2.2 (1 - s.2.1 + s.1)) * (1 - s.2.1))

/-- The lower point reaches R2 within n steps. -/
def okLo : ℕ → ℚ × ℚ × ℚ → Bool
  | 0, s => r2Q α β γ δ lam s
  | n + 1, s => r2Q α β γ δ lam s ||
      (decide (0 < s.1) && decide (0 < 1 + xLo α β γ δ η lam h s) &&
        okLo n (loQ α β γ δ η lam h s))

/-- The upper point reaches V within n steps. -/
def okHi : ℕ → ℚ × ℚ × ℚ → Bool
  | 0, s => vQ α β γ δ lam s
  | n + 1, s => vQ α β γ δ lam s ||
      (decide (0 < s.1) && decide (s.1 ≤ 1) && decide (xHi α β γ δ η lam h s < 1) &&
        okHi n (hiQ α β γ δ η lam h s))

end Steps

/-! ## Each fraction step is below (above) the proved step -/

/-- A fraction state as a point of Algorithm 1: (ln c, E, A). -/
noncomputable def ys (s : ℚ × ℚ × ℚ) : ℝ × ℝ × ℝ := (Real.log (s.1 : ℝ), (s.2.1 : ℝ), (s.2.2 : ℝ))

theorem fl_cast (α γ : ℚ) (s : ℚ × ℚ × ℚ) (hc : 0 < s.1) :
    fl (α : ℝ) γ (ys s) = (ql α γ s.1 s.2.1 s.2.2 : ℝ) := by
  have hc' : (0 : ℝ) < s.1 := by exact_mod_cast hc
  simp only [fl, ys, Real.exp_log hc', Certify.gl, ql]
  push_cast
  ring

theorem fE_cast (β δ lam : ℚ) (s : ℚ × ℚ × ℚ) :
    fE (β : ℝ) δ lam (ys s) = (qE β δ lam s.2.1 s.2.2 : ℝ) := by
  simp only [fE, ys, Certify.exoE, qE]
  push_cast
  ring

theorem fA_cast (η : ℚ) (s : ℚ × ℚ × ℚ) (hc : 0 < s.1) :
    fA (η : ℝ) (ys s) = (qA η s.1 s.2.1 s.2.2 : ℝ) := by
  have hc' : (0 : ℝ) < s.1 := by exact_mod_cast hc
  simp only [fA, ys, Real.exp_log hc', Certify.exoA, qA]
  push_cast
  ring

theorem dl_cast (α β γ δ η lam h : ℚ) (s : ℚ × ℚ × ℚ) (hc : 0 < s.1) :
    dl (α : ℝ) β γ δ η lam h 0 (ys s) = (rl α β γ δ η lam h s : ℝ) := by
  simp only [dl, fl_cast α γ s hc, fE_cast β δ lam s, fA_cast η s hc, Certify.Dl, Certify.Gl,
    Certify.GE, Certify.GA, rl, qDl, qGl, qGE, qGA]
  push_cast
  ring

theorem dE_cast (α β γ δ η lam h : ℚ) (s : ℚ × ℚ × ℚ) (hc : 0 < s.1) :
    dE (α : ℝ) β γ δ η lam h 0 (ys s) = (rE α β γ δ η lam h s : ℝ) := by
  simp only [dE, fE_cast β δ lam s, fA_cast η s hc, Certify.DE, Certify.GE, Certify.GA, rE,
    qDE, qGE, qGA]
  push_cast
  ring

theorem dA_cast (α β γ δ η lam h : ℚ) (s : ℚ × ℚ × ℚ) (hc : 0 < s.1) :
    dA (α : ℝ) β γ δ η lam h 0 (ys s) = (rA α β γ δ η lam h s : ℝ) := by
  simp only [dA, fl_cast α γ s hc, fE_cast β δ lam s, fA_cast η s hc, Certify.DA, Certify.Gl,
    Certify.GE, Certify.GA, rA, qDA, qGl, qGE, qGA]
  push_cast
  ring

/-- The lower fraction step is below the proved lower step, so below anything that is above
the proved one. -/
theorem loQ_below (α β γ δ η lam h : ℚ) (s : ℚ × ℚ × ℚ) (hc : 0 < s.1)
    (hx : 0 < 1 + xLo α β γ δ η lam h s) (hn : 0 < (loQ α β γ δ η lam h s).1) (C E A : ℝ)
    (hb : below (stepLo (α : ℝ) β γ δ η lam h 0 (ys s)) C E A) :
    below (ys (loQ α β γ δ η lam h s)) C E A := by
  obtain ⟨b1, b2, b3⟩ := hb
  have hc' : (0 : ℝ) < s.1 := by exact_mod_cast hc
  have hx' : (0 : ℝ) < 1 + (xLo α β γ δ η lam h s : ℝ) := by exact_mod_cast hx
  have hn' : (0 : ℝ) < ((loQ α β γ δ η lam h s).1 : ℝ) := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · change Real.log ((loQ α β γ δ η lam h s).1 : ℝ) ≤ Real.log C
    have e1 : (stepLo (α : ℝ) β γ δ η lam h 0 (ys s)).1
        = Real.log (s.1 : ℝ) + (xLo α β γ δ η lam h s : ℝ) := by
      change (ys s).1 + (h : ℝ) * fl (α : ℝ) γ (ys s) - dl (α : ℝ) β γ δ η lam h 0 (ys s) = _
      rw [fl_cast α γ s hc, dl_cast α β γ δ η lam h s hc]
      simp only [ys, xLo]
      push_cast
      ring
    have hd : ((loQ α β γ δ η lam h s).1 : ℝ)
        ≤ (s.1 : ℝ) * (1 + (xLo α β γ δ η lam h s : ℝ)) := by
      have := dn_le (s.1 * (1 + xLo α β γ δ η lam h s))
      exact_mod_cast this
    have hl1 := Real.log_le_log hn' hd
    rw [Real.log_mul hc'.ne' hx'.ne'] at hl1
    have hl2 := Real.log_le_sub_one_of_pos hx'
    linarith
  · change E ≤ ((loQ α β γ δ η lam h s).2.1 : ℝ)
    have e2 : (stepLo (α : ℝ) β γ δ η lam h 0 (ys s)).2.1
        = (min 1 (s.2.1 + h * qE β δ lam s.2.1 s.2.2 + rE α β γ δ η lam h s) : ℚ) := by
      change min 1 ((ys s).2.1 + (h : ℝ) * fE (β : ℝ) δ lam (ys s)
        + dE (α : ℝ) β γ δ η lam h 0 (ys s)) = _
      rw [fE_cast β δ lam s, dE_cast α β γ δ η lam h s hc]
      simp only [ys]
      push_cast
      ring_nf
    have hu : (min 1 (s.2.1 + h * qE β δ lam s.2.1 s.2.2 + rE α β γ δ η lam h s) : ℚ)
        ≤ (loQ α β γ δ η lam h s).2.1 := min_le_min_left _ (le_up _)
    have hu' : ((min 1 (s.2.1 + h * qE β δ lam s.2.1 s.2.2 + rE α β γ δ η lam h s) : ℚ) : ℝ)
        ≤ ((loQ α β γ δ η lam h s).2.1 : ℝ) := by exact_mod_cast hu
    linarith
  · change ((loQ α β γ δ η lam h s).2.2 : ℝ) ≤ A
    have e3 : (stepLo (α : ℝ) β γ δ η lam h 0 (ys s)).2.2
        = (max 0 (s.2.2 + h * qA η s.1 s.2.1 s.2.2 - rA α β γ δ η lam h s) : ℚ) := by
      change max 0 ((ys s).2.2 + (h : ℝ) * fA (η : ℝ) (ys s)
        - dA (α : ℝ) β γ δ η lam h 0 (ys s)) = _
      rw [fA_cast η s hc, dA_cast α β γ δ η lam h s hc]
      simp only [ys]
      push_cast
      ring_nf
    have hu : (loQ α β γ δ η lam h s).2.2
        ≤ (max 0 (s.2.2 + h * qA η s.1 s.2.1 s.2.2 - rA α β γ δ η lam h s) : ℚ) :=
      max_le_max_left _ (dn_le _)
    have hu' : ((loQ α β γ δ η lam h s).2.2 : ℝ)
        ≤ ((max 0 (s.2.2 + h * qA η s.1 s.2.1 s.2.2 - rA α β γ δ η lam h s) : ℚ) : ℝ) := by
      exact_mod_cast hu
    linarith

/-- The upper fraction step is above the proved upper step. -/
theorem hiQ_above (α β γ δ η lam h : ℚ) (s : ℚ × ℚ × ℚ) (hc : 0 < s.1)
    (hx : xHi α β γ δ η lam h s < 1) (C E A : ℝ)
    (hb : above (stepHi (α : ℝ) β γ δ η lam h 0 (ys s)) C E A) :
    above (ys (hiQ α β γ δ η lam h s)) C E A := by
  obtain ⟨b1, b2, b3⟩ := hb
  have hc' : (0 : ℝ) < s.1 := by exact_mod_cast hc
  have hx' : (0 : ℝ) < 1 - (xHi α β γ δ η lam h s : ℝ) := by
    have : (xHi α β γ δ η lam h s : ℝ) < 1 := by exact_mod_cast hx
    linarith
  refine ⟨?_, ?_, ?_⟩
  · change Real.log C ≤ Real.log ((hiQ α β γ δ η lam h s).1 : ℝ)
    have e1 : (stepHi (α : ℝ) β γ δ η lam h 0 (ys s)).1
        = min 0 (Real.log (s.1 : ℝ) + (xHi α β γ δ η lam h s : ℝ)) := by
      change min 0 ((ys s).1 + (h : ℝ) * fl (α : ℝ) γ (ys s)
        + dl (α : ℝ) β γ δ η lam h 0 (ys s)) = _
      rw [fl_cast α γ s hc, dl_cast α β γ δ η lam h s hc]
      simp only [ys, xHi]
      push_cast
      ring_nf
    rw [e1] at b1
    set z : ℚ := s.1 / (1 - xHi α β γ δ η lam h s) with hz
    have hz' : (z : ℝ) = (s.1 : ℝ) / (1 - (xHi α β γ δ η lam h s : ℝ)) := by
      rw [hz]
      push_cast
      ring
    have hzpos : (0 : ℝ) < z := by
      rw [hz']
      exact div_pos hc' hx'
    have hlz : Real.log (s.1 : ℝ) + (xHi α β γ δ η lam h s : ℝ) ≤ Real.log (z : ℝ) := by
      rw [hz', Real.log_div hc'.ne' hx'.ne']
      have := Real.log_le_sub_one_of_pos hx'
      linarith
    have hm : (hiQ α β γ δ η lam h s).1 = min 1 (up z) := rfl
    rcases min_cases (1 : ℚ) (up z) with ⟨hmin, -⟩ | ⟨hmin, hlt⟩
    · rw [hm, hmin]
      simp only [Rat.cast_one, Real.log_one]
      exact b1.trans (min_le_left _ _)
    · rw [hm, hmin]
      have hu : (z : ℝ) ≤ (up z : ℝ) := by exact_mod_cast le_up z
      have hl := Real.log_le_log hzpos hu
      exact b1.trans ((min_le_right _ _).trans (hlz.trans hl))
  · change ((hiQ α β γ δ η lam h s).2.1 : ℝ) ≤ E
    have e2 : (stepHi (α : ℝ) β γ δ η lam h 0 (ys s)).2.1
        = (max 0 (s.2.1 + h * qE β δ lam s.2.1 s.2.2 - rE α β γ δ η lam h s) : ℚ) := by
      change max 0 ((ys s).2.1 + (h : ℝ) * fE (β : ℝ) δ lam (ys s)
        - dE (α : ℝ) β γ δ η lam h 0 (ys s)) = _
      rw [fE_cast β δ lam s, dE_cast α β γ δ η lam h s hc]
      simp only [ys]
      push_cast
      ring_nf
    have hu : (hiQ α β γ δ η lam h s).2.1
        ≤ (max 0 (s.2.1 + h * qE β δ lam s.2.1 s.2.2 - rE α β γ δ η lam h s) : ℚ) :=
      max_le_max_left _ (dn_le _)
    have hu' : ((hiQ α β γ δ η lam h s).2.1 : ℝ)
        ≤ ((max 0 (s.2.1 + h * qE β δ lam s.2.1 s.2.2 - rE α β γ δ η lam h s) : ℚ) : ℝ) := by
      exact_mod_cast hu
    linarith
  · change A ≤ ((hiQ α β γ δ η lam h s).2.2 : ℝ)
    have e3 : (stepHi (α : ℝ) β γ δ η lam h 0 (ys s)).2.2
        = (min 1 (s.2.2 + h * qA η s.1 s.2.1 s.2.2 + rA α β γ δ η lam h s) : ℚ) := by
      change min 1 ((ys s).2.2 + (h : ℝ) * fA (η : ℝ) (ys s)
        + dA (α : ℝ) β γ δ η lam h 0 (ys s)) = _
      rw [fA_cast η s hc, dA_cast α β γ δ η lam h s hc]
      simp only [ys]
      push_cast
      ring_nf
    have hu : (min 1 (s.2.2 + h * qA η s.1 s.2.1 s.2.2 + rA α β γ δ η lam h s) : ℚ)
        ≤ (hiQ α β γ δ η lam h s).2.2 := min_le_min_left _ (le_up _)
    have hu' : ((min 1 (s.2.2 + h * qA η s.1 s.2.1 s.2.2 + rA α β γ δ η lam h s) : ℚ) : ℝ)
        ≤ ((hiQ α β γ δ η lam h s).2.2 : ℝ) := by exact_mod_cast hu
    linarith

/-! ## The runs enclose the exact path -/

theorem okLo_pos (α β γ δ η lam h : ℚ) (n : ℕ) (s : ℚ × ℚ × ℚ)
    (hok : okLo α β γ δ η lam h n s = true) : 0 < s.1 := by
  cases n with
  | zero =>
    simp only [okLo, r2Q, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1
  | succ n =>
    simp only [okLo, r2Q, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with h | h
    · exact h.1.1.1
    · exact h.1.1

/-- A lower run that reaches R2: some time T ≥ 0 has the exact state above a fraction state
in R2 (strictly) and in the cube. -/
theorem lo_run (α β γ δ η lam h : ℚ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) (hh : 0 ≤ h) :
    ∀ (n : ℕ) (s : ℚ × ℚ × ℚ) (C E A : ℝ → ℝ),
      (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC (α : ℝ) γ (C t) (E t) (A t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE (β : ℝ) δ lam (E t) (A t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA (η : ℝ) (C t) (E t) (A t)) t) →
      (∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1) →
      okLo α β γ δ η lam h n s = true →
      below (ys s) (C 0) (E 0) (A 0) → (s.2.1 : ℝ) ≤ 1 → (0 : ℝ) ≤ s.2.2 →
      ∃ (z : ℚ × ℚ × ℚ) (T : ℝ), 0 ≤ T ∧ r2Q α β γ δ lam z = true ∧ z.2.1 ≤ 1 ∧ 0 ≤ z.2.2 ∧
        (z.1 : ℝ) ≤ C T ∧ E T ≤ z.2.1 ∧ (z.2.2 : ℝ) ≤ A T := by
  have hα' : (0 : ℝ) ≤ α := by exact_mod_cast hα
  have hγ' : (0 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hδ' : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  have hL' : (0 : ℝ) ≤ (β : ℝ) * lam := by exact_mod_cast hL
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  intro n
  induction n with
  | zero =>
    intro s C E A _ _ _ hw hok hb hE1 hA0
    have hpos := okLo_pos α β γ δ η lam h 0 s hok
    obtain ⟨b1, b2, b3⟩ := hb
    have hc' : (0 : ℝ) < s.1 := by exact_mod_cast hpos
    refine ⟨s, 0, le_rfl, hok, by exact_mod_cast hE1, by exact_mod_cast hA0, ?_, b2, b3⟩
    have := Real.exp_le_exp.mpr b1
    rwa [ys, Real.exp_log hc', Real.exp_log (hw 0 le_rfl).1] at this
  | succ n ih =>
    intro s C E A hC hE hA hw hok hb hE1 hA0
    have hpos := okLo_pos α β γ δ η lam h (n + 1) s hok
    have hc' : (0 : ℝ) < s.1 := by exact_mod_cast hpos
    simp only [okLo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with hr | ⟨⟨-, hx⟩, hnext⟩
    · obtain ⟨b1, b2, b3⟩ := hb
      refine ⟨s, 0, le_rfl, hr, by exact_mod_cast hE1, by exact_mod_cast hA0, ?_, b2, b3⟩
      have := Real.exp_le_exp.mpr b1
      rwa [ys, Real.exp_log hc', Real.exp_log (hw 0 le_rfl).1] at this
    · have hstep := one_lo (α : ℝ) β γ δ η lam h 0 C E A hα' hγ' hδ' hη' hL' hh' le_rfl
        hC hE hA hw (ys s) hb hE1 hA0
      have hn := okLo_pos α β γ δ η lam h n _ hnext
      have hb' := loQ_below α β γ δ η lam h s hpos hx hn (C h) (E h) (A h) hstep
      have sC := Return.shift_deriv C (fun s => Return.exoC (α : ℝ) γ (C s) (E s) (A s)) h hh' hC
      have sE := Return.shift_deriv E (fun s => Return.exoE (β : ℝ) δ lam (E s) (A s)) h hh' hE
      have sA := Return.shift_deriv A (fun s => Return.exoA (η : ℝ) (C s) (E s) (A s)) h hh' hA
      have hE1' : (((loQ α β γ δ η lam h s).2.1 : ℚ) : ℝ) ≤ 1 := by
        have : (loQ α β γ δ η lam h s).2.1 ≤ 1 := min_le_left _ _
        exact_mod_cast this
      have hA0' : (0 : ℝ) ≤ (((loQ α β γ δ η lam h s).2.2 : ℚ) : ℝ) := by
        have : 0 ≤ (loQ α β γ δ η lam h s).2.2 := le_max_left _ _
        exact_mod_cast this
      obtain ⟨z, T, hT, hz, z1, z2, zc, ze, za⟩ := ih (loQ α β γ δ η lam h s)
        (fun t => C (t + h)) (fun t => E (t + h)) (fun t => A (t + h)) sC sE sA
        (fun t ht => hw (t + h) (by linarith)) hnext (by simpa using hb') hE1' hA0'
      exact ⟨z, T + h, by linarith, hz, z1, z2, zc, ze, za⟩

theorem okHi_pos (α β γ δ η lam h : ℚ) (n : ℕ) (s : ℚ × ℚ × ℚ)
    (hok : okHi α β γ δ η lam h n s = true) : 0 < s.1 := by
  cases n with
  | zero =>
    simp only [okHi, vQ, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1
  | succ n =>
    simp only [okHi, vQ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with h | h
    · exact h.1.1.1
    · exact h.1.1.1

/-- An upper run that reaches V: from some time T ≥ 0 on the exact self decays at a rate
above 0. -/
theorem hi_run (α β γ δ η lam h : ℚ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 ≤ β * lam) (hh : 0 ≤ h) :
    ∀ (n : ℕ) (s : ℚ × ℚ × ℚ) (C E A : ℝ → ℝ),
      (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC (α : ℝ) γ (C t) (E t) (A t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE (β : ℝ) δ lam (E t) (A t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA (η : ℝ) (C t) (E t) (A t)) t) →
      (∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1) →
      okHi α β γ δ η lam h n s = true →
      above (ys s) (C 0) (E 0) (A 0) → s.1 ≤ 1 → (0 : ℝ) ≤ s.2.1 → (s.2.2 : ℝ) ≤ 1 →
      ∃ r T : ℝ, 0 < r ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t → C (t + T) ≤ C T * Real.exp (-r * t) := by
  have hα' : (0 : ℝ) ≤ α := by exact_mod_cast hα
  have hγ' : (0 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hδ' : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  have hL' : (0 : ℝ) ≤ (β : ℝ) * lam := by exact_mod_cast hL
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  -- V at the state s gives the decay from time 0
  have atV : ∀ (s : ℚ × ℚ × ℚ) (C E A : ℝ → ℝ),
      (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC (α : ℝ) γ (C t) (E t) (A t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt E (Return.exoE (β : ℝ) δ lam (E t) (A t)) t) →
      (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA (η : ℝ) (C t) (E t) (A t)) t) →
      (∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1) →
      vQ α β γ δ lam s = true → above (ys s) (C 0) (E 0) (A 0) → (s.2.2 : ℝ) ≤ 1 →
      ∃ r T : ℝ, 0 < r ∧ 0 ≤ T ∧ ∀ t, 0 ≤ t → C (t + T) ≤ C T * Real.exp (-r * t) := by
    intro s C E A hC hE hA hw hv hb hA1
    simp only [vQ, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hc, h1⟩, h2⟩, h3⟩ := hv
    have hc' : (0 : ℝ) < s.1 := by exact_mod_cast hc
    have hex : Real.exp (ys s).1 = (s.1 : ℝ) := Real.exp_log hc'
    have h1' : Real.exp (ys s).1 < (ys s).2.1 := by
      rw [hex]
      change ((s.1 : ℚ) : ℝ) < ((s.2.1 : ℚ) : ℝ)
      exact_mod_cast h1
    have h2' : (α : ℝ) * max (ys s).2.2 (1 - (ys s).2.1 + Real.exp (ys s).1)
        < (γ : ℝ) * (ys s).2.1 := by
      rw [hex]
      simp only [ys]
      exact_mod_cast h2
    have h3' : (β : ℝ) * lam ≤ (δ : ℝ) * (1 - max (ys s).2.2 (1 - (ys s).2.1
        + Real.exp (ys s).1)) * (1 - (ys s).2.1) := by
      rw [hex]
      simp only [ys]
      exact_mod_cast h3
    obtain ⟨hr, hd⟩ := v_point (α : ℝ) β γ δ η lam C E A hα' hγ' hδ' hη' hL' hC hE hA hw
      (ys s) hb hA1 h1' h2' h3'
    refine ⟨_, 0, hr, le_rfl, fun t ht => ?_⟩
    simpa using hd t ht
  intro n
  induction n with
  | zero =>
    intro s C E A hC hE hA hw hok hb _ _ hA1
    exact atV s C E A hC hE hA hw hok hb hA1
  | succ n ih =>
    intro s C E A hC hE hA hw hok hb hs1 hE0 hA1
    have hpos := okHi_pos α β γ δ η lam h (n + 1) s hok
    simp only [okHi, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with hv | ⟨⟨⟨-, -⟩, hx⟩, hnext⟩
    · exact atV s C E A hC hE hA hw hv hb hA1
    · have hl0 : (ys s).1 ≤ 0 := by
        have hc' : (0 : ℝ) < s.1 := by exact_mod_cast hpos
        have h1 : (s.1 : ℝ) ≤ 1 := by exact_mod_cast hs1
        exact Real.log_nonpos hc'.le h1
      have hstep := one_hi (α : ℝ) β γ δ η lam h 0 C E A hα' hγ' hδ' hη' hL' hh' le_rfl
        hC hE hA hw (ys s) hb hl0 hE0 hA1
      have hb' := hiQ_above α β γ δ η lam h s hpos hx (C h) (E h) (A h) hstep
      have sC := Return.shift_deriv C (fun s => Return.exoC (α : ℝ) γ (C s) (E s) (A s)) h hh' hC
      have sE := Return.shift_deriv E (fun s => Return.exoE (β : ℝ) δ lam (E s) (A s)) h hh' hE
      have sA := Return.shift_deriv A (fun s => Return.exoA (η : ℝ) (C s) (E s) (A s)) h hh' hA
      have hs1' : (hiQ α β γ δ η lam h s).1 ≤ 1 := min_le_left _ _
      have hE0' : (0 : ℝ) ≤ (((hiQ α β γ δ η lam h s).2.1 : ℚ) : ℝ) := by
        have : 0 ≤ (hiQ α β γ δ η lam h s).2.1 := le_max_left _ _
        exact_mod_cast this
      have hA1' : (((hiQ α β γ δ η lam h s).2.2 : ℚ) : ℝ) ≤ 1 := by
        have : (hiQ α β γ δ η lam h s).2.2 ≤ 1 := min_le_left _ _
        exact_mod_cast this
      obtain ⟨r, T, hr, hT, hd⟩ := ih (hiQ α β γ δ η lam h s)
        (fun t => C (t + h)) (fun t => E (t + h)) (fun t => A (t + h)) sC sE sA
        (fun t ht => hw (t + h) (by linarith)) hnext (by simpa using hb') hs1' hE0' hA1'
      refine ⟨r, T + h, hr, by linarith, fun t ht => ?_⟩
      have := hd t ht
      rw [show t + (T + h) = t + T + h by ring]
      exact this

/-! ## From the runs to coming home, or not -/

/-- A lower run that reaches R2 makes every path from a start above its first point come
home. -/
theorem home_of_lo (α β γ δ η lam h : ℚ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hh : 0 ≤ h) (n : ℕ) (s : ℚ × ℚ × ℚ)
    (hok : okLo α β γ δ η lam h n s = true) (hE1 : s.2.1 ≤ 1)
    (hA0 : 0 ≤ s.2.2) (c e a : ℝ) (hx : Threshold.Cube c e a) (hc : (s.1 : ℝ) ≤ c)
    (he : e ≤ s.2.1) (ha : (s.2.2 : ℝ) ≤ a) :
    Threshold.Home (α : ℝ) β γ δ η lam c e a := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hγ' : (0 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hδ' : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  have hL' : (0 : ℝ) < (β : ℝ) * lam := by exact_mod_cast hL
  intro C E A hp
  have hcube := Threshold.stays_cube (α : ℝ) β γ δ η lam c e a C E A hγ' hη' hL'.le hp hx
  obtain ⟨p1, p2, p3, pC, pE, pA⟩ := hp
  have hpos0 : (0 : ℝ) < s.1 := by exact_mod_cast okLo_pos α β γ δ η lam h n s hok
  have hCpos : ∀ t, 0 ≤ t → 0 < C t := by
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
    exact Return.c_pos (α : ℝ) β γ δ η lam C E A hα'.le hγ' hη' hL'.le pC pE pA
      (by rw [p2]; exact x3) (by rw [p2]; exact x4) (by rw [p1]; linarith)
      (by rw [p1]; exact x2) (by rw [p3]; exact x5) (by rw [p3]; exact x6)
  have hw : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 :=
    fun t ht => ⟨hCpos t ht, (hcube t ht).2⟩
  have hb : below (ys s) (C 0) (E 0) (A 0) := by
    refine ⟨?_, by rw [p2]; exact he, by rw [p3]; exact ha⟩
    exact Real.log_le_log hpos0 (by rw [p1]; exact hc)
  obtain ⟨z, T, hT, hz, z1, z2, zc, ze, za⟩ := lo_run α β γ δ η lam h hα.le hγ hδ hη hL.le hh
    n s C E A pC pE pA hw hok hb (by exact_mod_cast hE1) (by exact_mod_cast hA0)
  -- the fraction state z comes home (it is in R2)
  simp only [r2Q, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨⟨hz0, hz1⟩, hz2⟩, hz3⟩ := hz
  have hzc : Threshold.Cube (z.1 : ℝ) z.2.1 z.2.2 := by
    have hz1' : z.1 ≤ 1 := by
      have : (z.1 : ℝ) ≤ 1 := zc.trans (hw T hT).2.1
      exact_mod_cast this
    refine ⟨by exact_mod_cast hz0.le, by exact_mod_cast hz1', ?_, by exact_mod_cast z1,
      by exact_mod_cast z2, ?_⟩
    · have : (0 : ℝ) ≤ E T := (hw T hT).2.2.1
      exact this.trans ze
    · exact za.trans (hw T hT).2.2.2.2.2
  have hzh : Threshold.Home (α : ℝ) β γ δ η lam z.1 z.2.1 z.2.2 := by
    intro C' E' A' hp'
    have hp'' := hp'
    obtain ⟨q1, q2, q3, -, -, -⟩ := hp'
    exact Threshold.late_home (α : ℝ) β γ δ η lam z.1 z.2.1 z.2.2 0 C' E' A' hα' hγ' hδ' hη'
      hL' hp'' hzc le_rfl (by rw [q1, q2]; exact_mod_cast hz1)
      (by rw [q2, q3]; exact_mod_cast hz2) (by rw [q2, q3]; exact_mod_cast hz3)
  -- so the state at time T comes home, and the path is the path from it
  have hTh := Threshold.home_up (α : ℝ) β γ δ η lam z.1 z.2.1 z.2.2 (C T) (E T) (A T) hα'.le
    hγ' hδ' hη' hL'.le hzc (hcube T hT) zc ze za hzh
  have sC := Return.shift_deriv C (fun s => Return.exoC (α : ℝ) γ (C s) (E s) (A s)) T hT pC
  have sE := Return.shift_deriv E (fun s => Return.exoE (β : ℝ) δ lam (E s) (A s)) T hT pE
  have sA := Return.shift_deriv A (fun s => Return.exoA (η : ℝ) (C s) (E s) (A s)) T hT pA
  obtain ⟨t1, t2, t3⟩ := hTh (fun t => C (t + T)) (fun t => E (t + T)) (fun t => A (t + T))
    ⟨by simp, by simp, by simp, sC, sE, sA⟩
  have hsh : Tendsto (fun t : ℝ => t - T) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine ⟨?_, ?_, ?_⟩
  · have := t1.comp hsh
    simpa [Function.comp_def] using this
  · have := t2.comp hsh
    simpa [Function.comp_def] using this
  · have := t3.comp hsh
    simpa [Function.comp_def] using this

/-- An upper run that reaches V keeps every start below its first point from coming home. -/
theorem not_home_of_hi (α β γ δ η lam h : ℚ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hh : 0 ≤ h) (n : ℕ) (s : ℚ × ℚ × ℚ)
    (hok : okHi α β γ δ η lam h n s = true) (hs1 : s.1 ≤ 1) (hE0 : 0 ≤ s.2.1)
    (hA1 : s.2.2 ≤ 1) (c e a : ℝ) (hx : Threshold.Cube c e a) (hc0 : 0 < c)
    (hc : c ≤ s.1) (he : (s.2.1 : ℝ) ≤ e) (ha : a ≤ s.2.2) :
    ¬ Threshold.Home (α : ℝ) β γ δ η lam c e a := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hγ' : (0 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  have hL' : (0 : ℝ) < (β : ℝ) * lam := by exact_mod_cast hL
  obtain ⟨C, E, A, hp⟩ := Threshold.path_of (α : ℝ) β γ δ η lam c e a hα'.le hγ'
    (by exact_mod_cast hδ) hη'.le hL'.le hx
  have hcube := Threshold.stays_cube (α : ℝ) β γ δ η lam c e a C E A hγ' hη' hL'.le hp hx
  have hp' := hp
  obtain ⟨p1, p2, p3, pC, pE, pA⟩ := hp'
  have hCpos : ∀ t, 0 ≤ t → 0 < C t := by
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
    exact Return.c_pos (α : ℝ) β γ δ η lam C E A hα'.le hγ' hη' hL'.le pC pE pA
      (by rw [p2]; exact x3) (by rw [p2]; exact x4) (by rw [p1]; exact hc0)
      (by rw [p1]; exact x2) (by rw [p3]; exact x5) (by rw [p3]; exact x6)
  have hw : ∀ t, 0 ≤ t → 0 < C t ∧ C t ≤ 1 ∧ 0 ≤ E t ∧ E t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1 :=
    fun t ht => ⟨hCpos t ht, (hcube t ht).2⟩
  have hb : above (ys s) (C 0) (E 0) (A 0) := by
    refine ⟨?_, by rw [p2]; exact he, by rw [p3]; exact ha⟩
    exact Real.log_le_log (by rw [p1]; exact hc0) (by rw [p1]; exact hc)
  obtain ⟨r, T, hr, hT, hd⟩ := hi_run α β γ δ η lam h hα.le hγ hδ hη hL.le hh n s C E A
    pC pE pA hw hok hb hs1 (by exact_mod_cast hE0) (by exact_mod_cast hA1)
  -- the self falls below 1/2 for good
  have hlim : Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => -r * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    exact Real.tendsto_exp_atBot.comp this
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by
    norm_num)))
  refine Threshold.not_home_of_low (α : ℝ) β γ δ η lam c e a C E A hp (max T₁ 0 + T)
    fun t ht => ?_
  have ht0 : 0 ≤ t - T := by linarith [le_max_right T₁ 0]
  have h1 := hd (t - T) ht0
  rw [sub_add_cancel] at h1
  have h2 := hT₁ (t - T) (by linarith [le_max_left T₁ 0])
  have h3 : C T ≤ 1 := (hw T hT).2.1
  have h4 : 0 < Real.exp (-r * (t - T)) := Real.exp_pos _
  nlinarith

/-! ## The paper's constants (1, 1, 3, 4, 1) -/

/-- For (α, β, γ, δ, η) = (1, 1, 3, 4, 1), α ≤ γ, so λc = δ/(4β) = 1: states of no return
(with a self) exist exactly when the force is below 1 (`Return.v_exists`,
`Return.v_needs_low_force`). -/
theorem lc_is_one (lam : ℝ) (hL : 0 < lam) :
    (∃ C E A : ℝ, 0 < C ∧ C < E ∧ E ≤ 1 ∧ 0 ≤ A ∧ A ≤ 1 ∧
      1 * max A (1 - E + C) < 3 * E ∧ 1 * lam ≤ 4 * (1 - max A (1 - E + C)) * (1 - E))
      ↔ lam < 1 := by
  constructor
  · rintro ⟨C, E, A, hC, -, hE1, -, -, hV1, hV2⟩
    have := (Return.v_needs_low_force 1 1 3 4 lam C E A one_pos (by norm_num) (by norm_num)
      (by linarith) hC hE1 hV1 hV2).2 (by norm_num)
    linarith
  · intro hlt
    obtain ⟨C, E, A, hC, hCE, hE1, hA0, hA1, hV1, hV2⟩ := Return.v_exists 1 1 3 4 lam one_pos
      (by norm_num) (by norm_num) (by linarith)
      ⟨fun h => absurd h (by norm_num), fun _ => by linarith⟩
    exact ⟨C, E, A, hC, hCE, hE1, hA0, hA1, hV1, hV2⟩

/-- The runs, checked by the kernel: the step is 1/250. -/
theorem run_005_lo : okLo 1 1 3 4 1 (1 / 20) (1 / 250) 1314 (1, 8 / 25, 1) = true := by
  decide +kernel

theorem run_005_hi : okHi 1 1 3 4 1 (1 / 20) (1 / 250) 1481 (1, 17 / 50, 1) = true := by
  decide +kernel

theorem run_02_lo : okLo 1 1 3 4 1 (1 / 5) (1 / 250) 974 (1, 23 / 50, 1) = true := by
  decide +kernel

theorem run_02_hi : okHi 1 1 3 4 1 (1 / 5) (1 / 250) 1145 (1, 12 / 25, 1) = true := by
  decide +kernel

theorem run_05_lo : okLo 1 1 3 4 1 (1 / 2) (1 / 250) 1583 (1, 7 / 10, 1) = true := by
  decide +kernel

theorem run_05_hi : okHi 1 1 3 4 1 (1 / 2) (1 / 250) 1341 (1, 18 / 25, 1) = true := by
  decide +kernel

theorem run_09_lo : okLo 1 1 3 4 1 (9 / 10) (1 / 250) 960 (1, 1, 1) = true := by
  decide +kernel

/-- A kick from Asis to (1, e, 1) at or below a returning run's kick comes home. -/
theorem kick_home (lam ek : ℚ) (hL : 0 < lam) (n : ℕ) (hek : ek ≤ 1)
    (hok : okLo 1 1 3 4 1 lam (1 / 250) n (1, ek, 1) = true) (e : ℝ) (he0 : 0 ≤ e)
    (he : e ≤ ek) : Threshold.Home 1 1 3 4 1 (lam : ℝ) 1 e 1 := by
  have := home_of_lo 1 1 3 4 1 lam (1 / 250) one_pos (by norm_num) (by norm_num) one_pos
    (by linarith) (by norm_num) n (1, ek, 1) hok hek zero_le_one 1 e 1
    ⟨zero_le_one, le_rfl, he0, he.trans (by exact_mod_cast hek), zero_le_one, le_rfl⟩
    (by norm_num) he (by norm_num)
  simpa using this

/-- A kick from Asis to (1, e, 1) at or above a relapsing run's kick does not come home. -/
theorem kick_relapse (lam ek : ℚ) (hL : 0 < lam) (n : ℕ) (hek : 0 ≤ ek)
    (hok : okHi 1 1 3 4 1 lam (1 / 250) n (1, ek, 1) = true) (e : ℝ) (he : (ek : ℝ) ≤ e)
    (he1 : e ≤ 1) : ¬ Threshold.Home 1 1 3 4 1 (lam : ℝ) 1 e 1 := by
  have := not_home_of_hi 1 1 3 4 1 lam (1 / 250) one_pos (by norm_num) (by norm_num) one_pos
    (by linarith) (by norm_num) n (1, ek, 1) hok le_rfl hek le_rfl 1 e 1
    ⟨zero_le_one, le_rfl, (by exact_mod_cast hek : (0 : ℝ) ≤ ek).trans he, he1, zero_le_one,
      le_rfl⟩ one_pos (by norm_num) he (by norm_num)
  simpa using this

/-- Proposition 3 (c) at 0.05 λc: kicks up to 0.32 come home, kicks from 0.34 on relapse. -/
theorem kicks_005 :
    (∀ e : ℝ, 0 ≤ e → e ≤ 8 / 25 → Threshold.Home 1 1 3 4 1 (1 / 20) 1 e 1) ∧
      (∀ e : ℝ, 17 / 50 ≤ e → e ≤ 1 → ¬ Threshold.Home 1 1 3 4 1 (1 / 20) 1 e 1) := by
  refine ⟨fun e he0 he => ?_, fun e he he1 => ?_⟩
  · have := kick_home (1 / 20) (8 / 25) (by norm_num) 1314 (by norm_num) run_005_lo e he0
      (by push_cast; linarith)
    simpa using this
  · have := kick_relapse (1 / 20) (17 / 50) (by norm_num) 1481 (by norm_num) run_005_hi e
      (by push_cast; linarith) he1
    simpa using this

/-- Proposition 3 (c) at 0.2 λc: kicks up to 0.46 come home, kicks from 0.48 on relapse. -/
theorem kicks_02 :
    (∀ e : ℝ, 0 ≤ e → e ≤ 23 / 50 → Threshold.Home 1 1 3 4 1 (1 / 5) 1 e 1) ∧
      (∀ e : ℝ, 12 / 25 ≤ e → e ≤ 1 → ¬ Threshold.Home 1 1 3 4 1 (1 / 5) 1 e 1) := by
  refine ⟨fun e he0 he => ?_, fun e he he1 => ?_⟩
  · have := kick_home (1 / 5) (23 / 50) (by norm_num) 974 (by norm_num) run_02_lo e he0
      (by push_cast; linarith)
    simpa using this
  · have := kick_relapse (1 / 5) (12 / 25) (by norm_num) 1145 (by norm_num) run_02_hi e
      (by push_cast; linarith) he1
    simpa using this

/-- Proposition 3 (c) at 0.5 λc: kicks up to 0.70 come home, kicks from 0.72 on relapse. -/
theorem kicks_05 :
    (∀ e : ℝ, 0 ≤ e → e ≤ 7 / 10 → Threshold.Home 1 1 3 4 1 (1 / 2) 1 e 1) ∧
      (∀ e : ℝ, 18 / 25 ≤ e → e ≤ 1 → ¬ Threshold.Home 1 1 3 4 1 (1 / 2) 1 e 1) := by
  refine ⟨fun e he0 he => ?_, fun e he he1 => ?_⟩
  · have := kick_home (1 / 2) (7 / 10) (by norm_num) 1583 (by norm_num) run_05_lo e he0
      (by push_cast; linarith)
    simpa using this
  · have := kick_relapse (1 / 2) (18 / 25) (by norm_num) 1341 (by norm_num) run_05_hi e
      (by push_cast; linarith) he1
    simpa using this

/-- Proposition 3 (c) at 0.9 λc: every kick, up to E_k = 1, comes home. -/
theorem kicks_09 : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → Threshold.Home 1 1 3 4 1 (9 / 10) 1 e 1 := by
  intro e he0 he
  have := kick_home (9 / 10) 1 (by norm_num) 960 le_rfl run_09_lo e he0 (by push_cast; linarith)
  simpa using this

end Kicks
