import Mathlib

/-!
# The "we" coupling (linked speakers share wholeness)

An optional extension (owner's choice, 2026-11-27, off by default). Speakers linked
by a "we" on a word share wholeness for that word: each linked cell's A is drawn
toward the others' at rate ω,

  dA_i/dt = η (1 − (E_i − C_i)+ − A_i) + ω Σ_j w i j (A_j − A_i),

where w i j ≥ 0 says how strongly i and j are linked (1 if linked, 0 if not), and
links go both ways (w i j = w j i). In the engine this is `we_share` / `rhs_linked`
in dynamics.py and `Bath.omega` in bath.py.

Proved here:
* the coupling adds nothing when all linked selves are equally whole, so Asis
  stays a resting point (`share_equal`, `share_at_asis`);
* the pairwise pulls cancel into a sum of squares (`share_sum_identity`);
* so, writing u_i = 1 − A_i for how far each self is from whole, the coupling never
  slows the return of wholeness: Σ u_i u_i' ≤ −η Σ u_i² (`we_energy`);
* for two linked speakers at Asis the wholeness rates are exactly −η and −η − 2ω,
  both negative (`we_two_charpoly`, `we_two_stable`).
-/

namespace WeLink

open Finset

variable {n : ℕ}

/-- The coupling's pull on cell i's wholeness. -/
def share (ω : ℝ) (w : Fin n → Fin n → ℝ) (A : Fin n → ℝ) (i : Fin n) : ℝ :=
  ω * ∑ j, w i j * (A j - A i)

/-- When every linked self is equally whole the coupling adds nothing. -/
theorem share_equal (ω a : ℝ) (w : Fin n → Fin n → ℝ) (i : Fin n) :
    share ω w (fun _ => a) i = 0 := by
  simp [share]

/-- In particular at Asis (every A = 1), so Asis stays a resting point. -/
theorem share_at_asis (ω : ℝ) (w : Fin n → Fin n → ℝ) (i : Fin n) :
    share ω w (fun _ => 1) i = 0 :=
  share_equal ω 1 w i

/-- With links both ways, the pulls cancel into a sum of squares. -/
theorem share_sum_identity (w : Fin n → Fin n → ℝ) (hw : ∀ i j, w i j = w j i)
    (u : Fin n → ℝ) :
    2 * ∑ i, ∑ j, w i j * u i * (u j - u i) = -∑ i, ∑ j, w i j * (u i - u j) ^ 2 := by
  have h : ∑ i, ∑ j, w i j * u i * (u j - u i) = ∑ i, ∑ j, w i j * u j * (u i - u j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hw]
  have hpt : ∀ i j, w i j * u i * (u j - u i) + w i j * u j * (u i - u j)
      = -(w i j * (u i - u j) ^ 2) := by
    intro i j
    ring
  rw [two_mul]
  nth_rewrite 2 [h]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, hpt, Finset.sum_neg_distrib]

/-- The coupling never slows the return of wholeness: with u_i = 1 − A_i and the
self's own pull −η u_i, the total Σ u_i u_i' is at most −η Σ u_i². -/
theorem we_energy (η ω : ℝ) (hω : 0 ≤ ω) (w : Fin n → Fin n → ℝ)
    (hw0 : ∀ i j, 0 ≤ w i j) (hw : ∀ i j, w i j = w j i) (u : Fin n → ℝ) :
    ∑ i, u i * (-η * u i + ω * ∑ j, w i j * (u j - u i)) ≤ -η * ∑ i, u i ^ 2 := by
  have hid := share_sum_identity w hw u
  have hsq : 0 ≤ ∑ i, ∑ j, w i j * (u i - u j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hw0 i j) (sq_nonneg _)))
  have hS : ∑ i, ∑ j, w i j * u i * (u j - u i) ≤ 0 := by linarith
  have hpt : ∀ i, u i * (ω * ∑ j, w i j * (u j - u i))
      = ω * ∑ j, w i j * u i * (u j - u i) := by
    intro i
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hω' := mul_le_mul_of_nonneg_left hS hω
  calc ∑ i, u i * (-η * u i + ω * ∑ j, w i j * (u j - u i))
      = ∑ i, (-η * u i ^ 2 + ω * ∑ j, w i j * u i * (u j - u i)) :=
        Finset.sum_congr rfl (fun i _ => by rw [mul_add, hpt i]; ring)
    _ = -η * ∑ i, u i ^ 2 + ω * ∑ i, ∑ j, w i j * u i * (u j - u i) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ -η * ∑ i, u i ^ 2 := by linarith

/-- Two linked speakers at Asis: the wholeness part of the straight-line system. -/
def weJ (η ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-η - ω, ω; ω, -η - ω]

/-- Its rates are exactly −η and −η − 2ω. -/
theorem we_two_charpoly (η ω x : ℝ) :
    (weJ η ω - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (x + η) * (x + η + 2 * ω) := by
  rw [Matrix.det_fin_two]
  simp [weJ, Matrix.sub_apply, Matrix.smul_apply]
  ring

/-- Both are negative: linked speakers at Asis still return to wholeness. -/
theorem we_two_stable (η ω : ℝ) (hη : 0 < η) (hω : 0 ≤ ω) : -η < 0 ∧ -η - 2 * ω < 0 := by
  constructor <;> linarith

end WeLink
