module

public import Main
public import Bridge

/-!
# The bridge, joined to the published proof of the Riemann Hypothesis

`Bridge.lean` says the Riemann Hypothesis in the mirror's words (`Bridge.rh_iff_mirror`) but
proves neither side. This file plugs in the published Lean proof: Levent Alpöge's, with Claude
(November 2026), in the Lean community's edition
https://github.com/leanprover-community/riemann-hypothesis (commit 553801f), whose `src/Main.lean`
proves `riemannHypothesis : RiemannHypothesis` and four companions.

So this file cannot be checked in the owner's own Mathlib project: it needs that repository's
build. It is checked in a separate folder (or on Colab), with `lean/colab/check_rh_link.ipynb`.

What is cross-examined here, and what is not:

* Lean checks that the published proof's `RiemannHypothesis` and the one `Bridge.lean` was
  written against are the same statement. If they differed, `zeros_rest_under_mirror` would not
  be accepted.
* The published proof's spelled-out form agrees with Mathlib's (`statement_agrees`), and both
  roads give the same mirror result (`zeros_rest_under_mirror`, `zeros_rest_spelled_out`).
* The published Dirichlet L-function result also rests under the mirror (`dirichlet_zeros_rest`).
* The let-go level's roots past δ/(4β) and every zeta zero that is not trivial now share one
  line (`same_line`). They share it for different reasons: the level has two roots and its
  symmetry alone puts them there; zeta's zeros need the whole published proof. Nothing in the
  Exonegalysis proves, or is used by, that proof.

It is written in Lean's module style (`module`, `public import`), as the published proof is: a
plain file would load every part of the proof's 24,000 build files and pass Colab's limit of
65,530 memory pieces. The notebook turns its copy of `Bridge.lean` into a module the same way.
-/

public section

namespace RHLink

/-- Bridge's mirror form, now proved: every zero of zeta that is not trivial rests under the
mirror. It is `Bridge.rh_iff_mirror` applied to the published `riemannHypothesis`. -/
theorem zeros_rest_under_mirror :
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      Bridge.mirror s = s :=
  Bridge.rh_iff_mirror.mp _root_.riemannHypothesis

/-- The published proof's spelled-out statement is word for word Mathlib's `RiemannHypothesis`,
the one `Bridge.lean` uses. -/
theorem statement_agrees : RiemannZetaZerosOnLine ↔ RiemannHypothesis := Iff.rfl

/-- The same mirror result by the second road: from the published spelled-out theorem
`riemannZeta_eq_zero_re` and `Bridge.mirror_fixed_iff`, without `rh_iff_mirror`. -/
theorem zeros_rest_spelled_out (s : ℂ) (h0 : riemannZeta s = 0)
    (ht : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (h1 : s ≠ 1) : Bridge.mirror s = s :=
  (Bridge.mirror_fixed_iff s).mpr (_root_.riemannZeta_eq_zero_re s h0 ht h1)

/-- The published result for Dirichlet L-functions, in the mirror's words: every zero of
L(χ, s) with 0 < Re s < 1 rests under the mirror. -/
theorem dirichlet_zeros_rest (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ)
    (h0 : 0 < s.re) (h1 : s.re < 1) (hz : DirichletCharacter.LFunction χ s = 0) :
    Bridge.mirror s = s :=
  (Bridge.mirror_fixed_iff s).mpr (_root_.LFunction_eq_zero_re N χ s h0 h1 hz)

/-- One line for both: past λ = δ/(4β) a root of the let-go level and any zero of zeta that is
not trivial have the same real part, 1/2. -/
theorem same_line (δ b : ℝ) (hδ : 0 < δ) (hb : δ < 4 * b) (E s : ℂ)
    (hE : Bridge.level δ b E = 0) (hs : riemannZeta s = 0)
    (ht : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) : E.re = s.re := by
  rw [Bridge.level_on_line δ b hδ hb E hE,
    (Bridge.mirror_fixed_iff s).mp (zeros_rest_under_mirror s hs ht h1)]

end RHLink

-- What each result rests on. Lean prints the axioms used: only `propext`, `Classical.choice`
-- and `Quot.sound` (Lean's standard three) should appear, so nothing is assumed.
#print axioms RHLink.zeros_rest_under_mirror
#print axioms RHLink.dirichlet_zeros_rest
#print axioms RHLink.same_line
