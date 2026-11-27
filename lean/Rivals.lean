import Mathlib

/-!
# Rivals, rehearsal, and all the optional parts together

Three optional extensions (owner's choices, off by default except rivals, which act
only between words the user names):

* rivals (κ, 2026-10-25): self-descriptions of one speaker that compete for the same
  place, so each one's C also falls with its rivals' C;
* rehearsal (ρ, 2026-10-25): a self that keeps restating what it is wears the outside word down,
  the faster the more firmly it holds itself;
* the "we" coupling (ω, 2026-11-27, see WeLink.lean): linked speakers share wholeness.

For cell i, with r i j = 1 when j is a rival of i (else 0) and w i j = 1 when i and j
are linked by a "we" (else 0):

  dC_i/dt = α A_i C_i (1 − C_i − κ Σ_j r i j C_j) − γ E_i C_i
  dE_i/dt = −(β λ + ρ C_i) E_i + δ (1 − A_i)(1 − E_i) E_i
  dA_i/dt = η (1 − (E_i − C_i)+ − A_i) + ω Σ_j w i j (A_j − A_i)

In the engine this is `rhs_rivals` and `simulate_rivals` in dynamics.py.

Proved here:
* with κ, ρ and ω all 0 each cell follows the paper's three equations exactly
  (`together_off`); with no rivals named, κ does nothing (`rivals_none`);
* C = 0 and E = 0 stay put, as in the paper (`face_C`, `face_E`);
* one rival held whole and the others gone is a resting point, with all three parts
  on (`winner_rest`, `rehearse_face`, `together_A_rest`);
* near a winner and a gone rival the straight-line part is `rivJ`, whose rates are
  −α and α(1 − κ) (`expand_winner`, `expand_loser`, `rival_charpoly`): above κ = 1
  the winner takes all and a rival that is not yet there cannot get in
  (`winner_takes_all`); below κ = 1 it can (`rival_gets_in`), and two rivals rest
  together at C = 1/(1 + κ) (`coexist_rest`);
* exactly, not only near rest: once a rival's hold reaches 1/κ, this self can only
  fall (`displaced_falls`);
* rehearsal only ever wears the outside word down (`rehearse_lowers`), adds −ρ to
  its rate at Asis (`expand_rehearse`), so Asis returns to balance even with no
  outside force (`rehearse_stable`), and it changes nothing at let go, where C = 0
  (`rehearse_letgo_same`).
-/

namespace Rivals

open Finset

/-! ## One cell, with the rivals' total hold given -/

/-- dC/dt for a cell whose rivals hold `Cr` in total. -/
def pairC (α γ κ C E A Cr : ℝ) : ℝ := α * A * C * (1 - C - κ * Cr) - γ * E * C

/-- dE/dt with rehearsal at strength ρ. -/
def rehE (β δ lam ρ C E A : ℝ) : ℝ := -(β * lam + ρ * C) * E + δ * (1 - A) * (1 - E) * E

/-! ## Many cells -/

variable {n : ℕ}

def rivC (α γ κ : ℝ) (r : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ) (i : Fin n) : ℝ :=
  pairC α γ κ (C i) (E i) (A i) (∑ j, r i j * C j)

def rivE (β δ lam ρ : ℝ) (C E A : Fin n → ℝ) (i : Fin n) : ℝ :=
  rehE β δ lam ρ (C i) (E i) (A i)

def rivA (η ω : ℝ) (w : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ) (i : Fin n) : ℝ :=
  η * (1 - max (E i - C i) 0 - A i) + ω * ∑ j, w i j * (A j - A i)

/-- With κ, ρ and ω all 0, every cell follows the paper's three equations. -/
theorem together_off (α β γ δ η lam : ℝ) (r w : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ)
    (i : Fin n) :
    rivC α γ 0 r C E A i = α * A i * C i * (1 - C i) - γ * E i * C i ∧
    rivE β δ lam 0 C E A i = -β * lam * E i + δ * (1 - A i) * (1 - E i) * E i ∧
    rivA η 0 w C E A i = η * (1 - max (E i - C i) 0 - A i) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [rivC, pairC] <;> ring
  · simp only [rivE, rehE] <;> ring
  · simp only [rivA] <;> ring

/-- A cell with no rivals named follows the paper, whatever κ is. -/
theorem rivals_none (α γ κ : ℝ) (r : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ) (i : Fin n)
    (h : ∀ j, r i j = 0) :
    rivC α γ κ r C E A i = α * A i * C i * (1 - C i) - γ * E i * C i := by
  simp only [rivC, pairC, h, zero_mul, Finset.sum_const_zero] <;> ring

/-- A self that is gone stays gone (C = 0 does not move). -/
theorem face_C (α γ κ : ℝ) (r : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ) (i : Fin n)
    (h : C i = 0) : rivC α γ κ r C E A i = 0 := by
  simp only [rivC, pairC, h] <;> ring

/-- An outside word that is gone stays gone (E = 0 does not move), rehearsal or not. -/
theorem face_E (β δ lam ρ : ℝ) (C E A : Fin n → ℝ) (i : Fin n)
    (h : E i = 0) : rivE β δ lam ρ C E A i = 0 := by
  simp only [rivE, rehE, h] <;> ring

/-! ## Resting points -/

/-- A cell that is gone, or held whole with every rival gone, rests (with no outside
word and full wholeness). -/
theorem winner_rest (α γ κ : ℝ) (r : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ) (i : Fin n)
    (hE : E i = 0) (hA : A i = 1) (h : C i = 0 ∨ (C i = 1 ∧ ∑ j, r i j * C j = 0)) :
    rivC α γ κ r C E A i = 0 := by
  rcases h with h0 | ⟨h1, hs⟩
  · simp only [rivC, pairC, h0] <;> ring
  · simp only [rivC, pairC, hE, hA, h1, hs] <;> ring

/-- With no outside word, rehearsal adds nothing, so those cells rest in E too. -/
theorem rehearse_face (β δ lam ρ C A : ℝ) : rehE β δ lam ρ C 0 A = 0 := by
  simp only [rehE] <;> ring

/-- With everyone whole and no outside word on this cell, the A equation (coupling
included) rests too. -/
theorem together_A_rest (η ω : ℝ) (w : Fin n → Fin n → ℝ) (C E A : Fin n → ℝ) (i : Fin n)
    (hA : ∀ j, A j = 1) (hE : E i = 0) (hC : 0 ≤ C i) :
    rivA η ω w C E A i = 0 := by
  have hmax : max (E i - C i) 0 = 0 := max_eq_right (by rw [hE]; linarith)
  simp [rivA, hmax, hA]

/-! ## Two rivals: a winner and one that is gone -/

/-- Near the winner (C = 1 + c₁, E = 0, A = 1) with its rival at C = c₂: straight-line
part plus products of small amounts. -/
theorem expand_winner (α γ κ c₁ c₂ : ℝ) :
    pairC α γ κ (1 + c₁) 0 1 c₂ = (-α * c₁ - α * κ * c₂) + (-α * c₁ ^ 2 - α * κ * c₁ * c₂) := by
  simp only [pairC] <;> ring

/-- The rival that is gone (C = c₂, E = 0, A = 1) while the winner is at 1 + c₁. -/
theorem expand_loser (α γ κ c₁ c₂ : ℝ) :
    pairC α γ κ c₂ 0 1 (1 + c₁) = α * (1 - κ) * c₂ + (-α * c₂ ^ 2 - α * κ * c₁ * c₂) := by
  simp only [pairC] <;> ring

/-- The straight-line part in (c₁, c₂). -/
def rivJ (α κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-α, -(α * κ); 0, α * (1 - κ)]

/-- Its rates are exactly −α and α(1 − κ). -/
theorem rival_charpoly (α κ x : ℝ) :
    (rivJ α κ - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (-α - x) * (α * (1 - κ) - x) := by
  rw [Matrix.det_fin_two]
  simp [rivJ, Matrix.sub_apply, Matrix.smul_apply] <;> ring

/-- Above κ = 1 both are negative: the winner keeps its place, and a rival that is
not yet there cannot get in. -/
theorem winner_takes_all (α κ : ℝ) (hα : 0 < α) (hκ : 1 < κ) : -α < 0 ∧ α * (1 - κ) < 0 := by
  have h : 1 - κ < 0 := by linarith
  exact ⟨by linarith, mul_neg_of_pos_of_neg hα h⟩

/-- Below κ = 1 the gone rival's rate is positive: it can come back in. -/
theorem rival_gets_in (α κ : ℝ) (hα : 0 < α) (hκ : κ < 1) : 0 < α * (1 - κ) := by
  have h : 0 < 1 - κ := by linarith
  exact mul_pos hα h

/-- Two rivals can rest together, each at C = 1/(1 + κ). -/
theorem coexist_rest (α γ κ : ℝ) (hκ : 0 ≤ κ) :
    pairC α γ κ (1 / (1 + κ)) 0 1 (1 / (1 + κ)) = 0 := by
  have hne : (1 + κ) ≠ 0 := (by linarith : (0 : ℝ) < 1 + κ).ne'
  have hc : 1 / (1 + κ) * (1 + κ) = 1 := one_div_mul_cancel hne
  simp only [pairC]
  linear_combination (-(α * (1 / (1 + κ)))) * hc

/-- Exactly: once the rivals' hold reaches 1/κ (κ Cr ≥ 1), this self can only fall. -/
theorem displaced_falls (α γ κ C E A Cr : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hr : 1 ≤ κ * Cr) :
    pairC α γ κ C E A Cr ≤ 0 := by
  have h1 : 0 ≤ α * A * C := mul_nonneg (mul_nonneg hα hA) hC
  have h2 : 1 - C - κ * Cr ≤ 0 := by linarith
  have h4 : 0 ≤ γ * E * C := mul_nonneg (mul_nonneg hγ hE) hC
  simp only [pairC]
  nlinarith [mul_nonneg h1 (neg_nonneg.mpr h2)]

/-! ## Rehearsal -/

/-- Rehearsal only ever wears the outside word down. -/
theorem rehearse_lowers (β δ lam ρ C E A : ℝ) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hE : 0 ≤ E) :
    rehE β δ lam ρ C E A ≤ rehE β δ lam 0 C E A := by
  have h : 0 ≤ ρ * C * E := mul_nonneg (mul_nonneg hρ hC) hE
  simp only [rehE]
  nlinarith

/-- Near Asis (C = 1 + c, E = e, A = 1 + a) the outside word's straight-line rate is
−(βλ + ρ). -/
theorem expand_rehearse (β δ lam ρ c e a : ℝ) :
    rehE β δ lam ρ (1 + c) e (1 + a)
      = (-(β * lam + ρ) * e) + (-ρ * c * e - δ * a * e + δ * a * e ^ 2) := by
  simp only [rehE] <;> ring

/-- So with rehearsal on, Asis returns to balance even with no outside force. -/
theorem rehearse_stable (β lam ρ : ℝ) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (hρ : 0 < ρ) :
    -(β * lam + ρ) < 0 := by
  have h : 0 ≤ β * lam := mul_nonneg hβ hlam
  linarith

/-- At let go (C = 0) rehearsal changes nothing: let go and λc are the paper's. -/
theorem rehearse_letgo_same (β δ lam ρ E A : ℝ) :
    rehE β δ lam ρ 0 E A = rehE β δ lam 0 0 E A := by
  simp only [rehE] <;> ring

end Rivals
