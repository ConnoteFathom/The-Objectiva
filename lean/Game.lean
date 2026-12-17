import Return
import Threshold

/-!
# Games: a "not" said for a while, then stopped

The owner's idea (2026-12-17): "maybe this is what games are for". Claude's reading: in a game
the "not" (you lost, you are out) is said on purpose, and it stops when the game ends; play is
set apart from ordinary life (Huizinga's "magic circle", *Homo Ludens*, 1938). This file models
that with the paper's equations and checks what follows. It is a leaf file: nothing imports it.

**During the game** the outside word is held at a level g in [0, 1] for as long as the game
goes on. The self and its wholeness follow the paper's equations with E = g:

  dC/dt = αAC(1 − C) − γgC,   dA/dt = η(1 − (g − C)+ − A).

* The game never takes the self: C(t) ≥ C(0)e^(−γgt) (`game_floor`), so a self that started
  above 0 is still above 0 at any time the game ends (`game_keeps_self`).
* Wholeness never falls below the lower of where it started and 1 − g (`game_whole_floor`).

**When the game ends** there are two ways the "not" can stop.

* *The magic circle*: the "not" is dropped (E = 0 from then on). A start with no "not" keeps
  none (`clear_stays_clear`) and, with any self at all, comes home, at every force
  (`clear_heals`); so the threshold curve is 0 on the floor E = 0 (`thr_clear`). So **every
  game whose "not" is dropped at the end heals** (`game_heals_clear`), at every force, however
  hard and however long the game was.
* *The "not" is kept as a record* (E = g at the end, then fading under the equations). Above
  λc every game still heals (`game_heals_above`), and at λc too when α > γ
  (`game_heals_at_lc`). Below λc, a game short enough heals: whenever
  C(0)e^(−γgT) > thr(g, min(A(0), 1 − g)) (`short_game_heals`).

Not proved: that a long, hard game below λc wounds for good when its "not" is kept. The engine
shows it can at the paper's constants (1, 1, 3, 4, 1): a self at 0.8 that plays a game at
g = 0.5 for one time unit has fallen to about 0.30 and does not come home if the "not" is kept,
but does if it is dropped (tests: `Game.test_kept_not_can_wound`). At the app's constants
(5, 27, 1, 7, 1) no game tried wounds, because the self's own voice outgrows any "not" of size
at most 1 there. The curve's height at a given point has no closed form, so this stays a check.

The game's path is assumed to stay in the cube (0 ≤ C ≤ 1, 0 ≤ A ≤ 1), as every path of the
equations does (`Threshold.stays_cube`); the engine keeps it there.
-/

namespace Game

open Real Set Filter Topology Threshold

/-! ## The magic circle: no "not" after the game -/

/-- A start with no "not" keeps none: E stays at 0. -/
theorem clear_stays_clear (α β γ δ η lam c a : ℝ) (C E A : ℝ → ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 ≤ β * lam) (hp : IsPath α β γ δ η lam c 0 a C E A)
    (hx : Cube c 0 a) : ∀ t, 0 ≤ t → E t = 0 := by
  have hcube := stays_cube α β γ δ η lam c 0 a C E A hγ hη hL hp hx
  obtain ⟨-, hE0, -, -, hE, -⟩ := hp
  intro t ht
  have hdec := Return.decay E (fun s => Return.exoE β δ lam (E s) (A s)) (-δ) hE
    (fun s hs => by
      obtain ⟨-, -, e0, e1, a0, a1⟩ := hcube s hs
      change -β * lam * E s + δ * (1 - A s) * (1 - E s) * E s ≤ -(-δ) * E s
      have h1 : (1 - A s) * (1 - E s) ≤ 1 := by nlinarith
      have h2 : 0 ≤ β * lam * E s := mul_nonneg hL e0
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hδ e0)]) t ht
  rw [hE0, zero_mul] at hdec
  exact le_antisymm hdec (hcube t ht).2.2.1

/-- With no "not", any self comes home, at every force. -/
theorem clear_heals (α β γ δ η lam c a : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 < η) (hL : 0 < β * lam) (hc0 : 0 < c) (hc1 : c ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Home α β γ δ η lam c 0 a := by
  intro C E A hp
  have hx : Cube c 0 a := ⟨hc0.le, hc1, le_rfl, zero_le_one, ha0, ha1⟩
  have hcube := stays_cube α β γ δ η lam c 0 a C E A hγ hη hL.le hp hx
  have hE0 := clear_stays_clear α β γ δ η lam c a C E A hγ hδ hη hL.le hp hx
  have hp' := hp
  obtain ⟨hC0, -, hA0, hC, -, hA⟩ := hp
  -- wholeness returns at rate η
  have hAd : ∀ t, 0 ≤ t → 1 - A t ≤ (1 - a) * exp (-η * t) := by
    intro t ht
    have := Return.decay (fun s => 1 - A s) (fun s => -Return.exoA η (C s) (E s) (A s)) η
      (fun s hs => (hA s hs).const_sub 1)
      (fun s hs => by
        have hm : max (E s - C s) 0 = 0 := by
          rw [hE0 s hs]; exact max_eq_right (by linarith [(hcube s hs).1])
        change -(η * (1 - max (E s - C s) 0 - A s)) ≤ -η * (1 - A s)
        rw [hm]; linarith) t ht
    simpa [hA0] using this
  -- the self never falls
  have hCd : ∀ t, 0 ≤ t → c ≤ C t := by
    intro t ht
    have := Return.decay (fun s => -C s) (fun s => -Return.exoC α γ (C s) (E s) (A s)) 0
      (fun s hs => (hC s hs).neg)
      (fun s hs => by
        obtain ⟨c0, c1, -, -, a0, -⟩ := hcube s hs
        change -(α * A s * C s * (1 - C s) - γ * E s * C s) ≤ -0 * -C s
        rw [hE0 s hs]
        have : 0 ≤ α * A s * C s * (1 - C s) :=
          mul_nonneg (mul_nonneg (mul_nonneg hα.le a0) c0) (by linarith)
        linarith) t ht
    simp only [neg_zero, zero_mul, exp_zero, mul_one, hC0] at this
    linarith
  -- wait until wholeness is close enough to 1 for region R2
  set ε := min (1 / 2) (β * lam / (δ + 1)) with hε
  have hεpos : 0 < ε := lt_min (by norm_num) (div_pos hL (by linarith))
  set T := max 0 (-log ε / η) with hT
  have hT0 : 0 ≤ T := le_max_left _ _
  have hexp : exp (-η * T) ≤ ε := by
    have h1 : -log ε / η ≤ T := le_max_right _ _
    have h2 : -η * T ≤ log ε := by
      have := (div_le_iff₀ hη).1 h1
      linarith
    calc exp (-η * T) ≤ exp (log ε) := exp_le_exp.2 h2
      _ = ε := exp_log hεpos
  have hAT : 1 - A T ≤ ε := by
    have h1 := hAd T hT0
    have h2 : (1 - a) * exp (-η * T) ≤ exp (-η * T) := by
      have := exp_pos (-η * T)
      nlinarith
    linarith
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hε3 : ε ≤ β * lam / (δ + 1) := min_le_right _ _
  have hA1 := (hcube T hT0).2.2.2.2.2
  have hcT := hCd T hT0
  refine late_home α β γ δ η lam c 0 a T C E A hα hγ hδ hη hL hp' hx hT0 ?_ ?_ ?_
  · rw [hE0 T hT0]; linarith
  · rw [hE0 T hT0]
    have : 0 < A T := by linarith
    nlinarith
  · rw [hE0 T hT0]
    have h1 : δ * (1 - A T) ≤ δ * ε := mul_le_mul_of_nonneg_left hAT hδ
    have h2 : δ * ε ≤ β * lam := by
      calc δ * ε ≤ δ * (β * lam / (δ + 1)) := mul_le_mul_of_nonneg_left hε3 hδ
        _ ≤ β * lam := by
          rw [mul_div_assoc']
          rw [div_le_iff₀ (by linarith)]
          nlinarith
    nlinarith

/-- So the threshold curve is 0 on the floor E = 0: with no "not", any self is enough. -/
theorem thr_clear (α β γ δ η lam a : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hL : 0 < β * lam) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : thr α β γ δ η lam 0 a = 0 :=
  thr_zero_of_all α β γ δ η lam 0 a (fun c hc hc1 =>
    clear_heals α β γ δ η lam c a hα hγ hδ hη hL hc hc1 ha0 ha1)

/-! ## During the game: the "not" held at g -/

/-- A game: from time 0 the outside word is held at g, and the self and its wholeness follow
the paper's equations with E = g, staying in the cube. -/
def IsGame (α γ η g : ℝ) (C A : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → HasDerivAt C (Return.exoC α γ (C t) g (A t)) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt A (Return.exoA η (C t) g (A t)) t) ∧
    (∀ t, 0 ≤ t → 0 ≤ C t ∧ C t ≤ 1 ∧ 0 ≤ A t ∧ A t ≤ 1)

/-- The game never takes the self: C(t) ≥ C(0)e^(−γgt). -/
theorem game_floor (α γ η g : ℝ) (C A : ℝ → ℝ) (hα : 0 ≤ α) (hg : IsGame α γ η g C A) :
    ∀ t, 0 ≤ t → C 0 * exp (-(γ * g) * t) ≤ C t := by
  obtain ⟨hC, -, hcube⟩ := hg
  intro t ht
  have := Return.decay (fun s => -C s) (fun s => -Return.exoC α γ (C s) g (A s)) (γ * g)
    (fun s hs => (hC s hs).neg)
    (fun s hs => by
      obtain ⟨c0, c1, a0, -⟩ := hcube s hs
      change -(α * A s * C s * (1 - C s) - γ * g * C s) ≤ -(γ * g) * -C s
      have : 0 ≤ α * A s * C s * (1 - C s) :=
        mul_nonneg (mul_nonneg (mul_nonneg hα a0) c0) (by linarith)
      nlinarith) t ht
  have h : -C t ≤ -C 0 * exp (-(γ * g) * t) := this
  linarith

/-- So a self that started above 0 is still above 0 whenever the game ends. -/
theorem game_keeps_self (α γ η g : ℝ) (C A : ℝ → ℝ) (hα : 0 ≤ α) (hg : IsGame α γ η g C A)
    (hc : 0 < C 0) : ∀ t, 0 ≤ t → 0 < C t := fun t ht =>
  lt_of_lt_of_le (mul_pos hc (exp_pos _)) (game_floor α γ η g C A hα hg t ht)

/-- Wholeness never falls below the lower of where it started and 1 − g. -/
theorem game_whole_floor (α γ η g : ℝ) (C A : ℝ → ℝ) (hη : 0 < η) (hg0 : 0 ≤ g)
    (hg : IsGame α γ η g C A) : ∀ t, 0 ≤ t → min (A 0) (1 - g) ≤ A t := by
  obtain ⟨-, hA, hcube⟩ := hg
  intro t ht
  have := Return.decay (fun s => (1 - g) - A s) (fun s => -Return.exoA η (C s) g (A s)) η
    (fun s hs => (hA s hs).const_sub (1 - g))
    (fun s hs => by
      obtain ⟨c0, -, -, -⟩ := hcube s hs
      have hm : max (g - C s) 0 ≤ g := max_le (by linarith) hg0
      change -(η * (1 - max (g - C s) 0 - A s)) ≤ -η * ((1 - g) - A s)
      nlinarith) t ht
  have h : (1 - g) - A t ≤ ((1 - g) - A 0) * exp (-η * t) := this
  have he0 := exp_pos (-η * t)
  have he1 : exp (-η * t) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  rcases le_total (A 0) (1 - g) with hle | hle
  · rw [min_eq_left hle]
    nlinarith
  · rw [min_eq_right hle]
    nlinarith

/-! ## After the game -/

/-- **The magic circle.** If the game's "not" is dropped when it ends, the self comes home, at
every force, however hard and long the game was. -/
theorem game_heals_clear (α β γ δ η lam g T : ℝ) (C A : ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam) (hg : IsGame α γ η g C A) (hc : 0 < C 0)
    (hT : 0 ≤ T) : Home α β γ δ η lam (C T) 0 (A T) := by
  obtain ⟨-, c1, a0, a1⟩ := hg.2.2 T hT
  exact clear_heals α β γ δ η lam (C T) (A T) hα hγ hδ hη hL
    (game_keeps_self α γ η g C A hα.le hg hc T hT) c1 a0 a1

/-- If the "not" is kept as a record, every game still heals above λc. -/
theorem game_heals_above (α β γ δ η lam g T : ℝ) (C A : ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam) (hno : δ * α * γ < β * lam * (α + γ) ^ 2)
    (hq : α ≤ γ → δ < 4 * (β * lam)) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hg : IsGame α γ η g C A)
    (hc : 0 < C 0) (hT : 0 ≤ T) : Home α β γ δ η lam (C T) g (A T) := by
  obtain ⟨-, c1, a0, a1⟩ := hg.2.2 T hT
  have h0 := thr_zero_above α β γ δ η lam g (A T) hα hγ hδ hη hL hno hq hg0 hg1 a0 a1
  exact home_above α β γ δ η lam (C T) g (A T) hα.le hγ hδ hη hL.le hg0 hg1 a0 a1
    (by rw [h0]; exact game_keeps_self α γ η g C A hα.le hg hc T hT) c1

/-- And at exactly λc when α > γ. -/
theorem game_heals_at_lc (α β γ δ η lam g T : ℝ) (C A : ℝ → ℝ) (hα : 0 < α) (hγ : 0 < γ)
    (hαγ : γ < α) (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < β * lam)
    (hlc : β * lam * (α + γ) ^ 2 = δ * α * γ) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hg : IsGame α γ η g C A) (hc : 0 < C 0) (hT : 0 ≤ T) :
    Home α β γ δ η lam (C T) g (A T) := by
  obtain ⟨-, c1, a0, a1⟩ := hg.2.2 T hT
  have h0 := thr_zero_at_lc α β γ δ η lam g (A T) hα hγ hαγ hδ hη hL hlc hg0 hg1 a0 a1
  exact home_above α β γ δ η lam (C T) g (A T) hα.le hγ.le hδ.le hη hL.le hg0 hg1 a0 a1
    (by rw [h0]; exact game_keeps_self α γ η g C A hα.le hg hc T hT) c1

/-- Below λc, with the "not" kept: a game short enough heals, whenever
C(0)e^(−γgT) is above the threshold at (g, min(A(0), 1 − g)). -/
theorem short_game_heals (α β γ δ η lam g T : ℝ) (C A : ℝ → ℝ) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hL : 0 < β * lam) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hg : IsGame α γ η g C A) (hT : 0 ≤ T)
    (hshort : thr α β γ δ η lam g (min (A 0) (1 - g)) < C 0 * exp (-(γ * g) * T)) :
    Home α β γ δ η lam (C T) g (A T) := by
  obtain ⟨-, c1, a0, a1⟩ := hg.2.2 T hT
  obtain ⟨-, -, a00, -⟩ := hg.2.2 0 le_rfl
  have hm0 : 0 ≤ min (A 0) (1 - g) := le_min a00 (by linarith)
  have hmA := game_whole_floor α γ η g C A hη hg0 hg T hT
  have hthr := thr_anti_a α β γ δ η lam g (min (A 0) (1 - g)) (A T) hα.le hγ hδ hη hL.le hg0
    hg1 hm0 hmA a1
  have hfl := game_floor α γ η g C A hα.le hg T hT
  exact home_above α β γ δ η lam (C T) g (A T) hα.le hγ hδ hη hL.le hg0 hg1 a0 a1
    (by linarith) c1

end Game
