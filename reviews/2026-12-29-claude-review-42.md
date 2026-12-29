# Claude review 42: Step 6.7i Ambiture direction (proposal)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-29 (US Eastern)
- Examined: Sol's Step 6.7i direction note, December 29 (no code yet), on main after PR 326
- Review condition: EXPOSED (prior refs: claude:R39-04, claude:R41-02, astra's instantaneous-A competitor)
- Scope (as asked): the instantaneous reduction, the derivative relationship, calibration-inventory
  integrity, and matching against parameterized rivals

## Summary

The algebra is correct, and Sol's question about consequential history is the right one. But the
boxed constraint cannot tell the Objectiva apart from Astra's instantaneous-A competitor on its
own. That competitor predicts ΔĊ = ΔĖ = 0 at matched states, which satisfies the boxed equation
trivially.

Discrimination needs three separate, signed tests (R42-02):

1. The derivative differences are not zero.
2. They point along the predicted direction.
3. They decay at the calibrated rate η.

R42-03 sets out what each test can and cannot rule out, and R42-04 gives the precision needed to
match states.

## R42-01 Algebra: correct

Take C′ = αAC(1−C) − γEC and E′ = −βλE + δ(1−A)(1−E)E. Two histories at the same (C, E) under
the same force differ only through A, so:

- ΔĊ = αC(1−C)·ΔA
- ΔĖ = −δE(1−E)·ΔA

Then αC(1−C)·ΔĖ + δE(1−E)·ΔĊ = 0, exactly. γ, β and λ cancel, so the relation does not depend
on the force. That is useful, because force-conversion uncertainty does not enter.

The instantaneous competitor A*(C, E) = 1 − max(E − C, 0) is the η → ∞ (quasi-steady) limit of
A′ = η(1 − max(E − C, 0) − A).

For finite η, ΔA′ = −η·ΔA + η·Δ[−max(E − C, 0)]. The second term is zero at the matched moment,
so the difference starts by decaying at rate η and is then driven by the (C, E) divergence it
creates.

The constraint is degenerate at C ∈ {0, 1} or E ∈ {0, 1}, where both coefficients vanish. The
max term has a kink at E = C. Matched states should be interior and away from E = C.

## R42-02 The boxed constraint does not exclude the competitor

At matched (C, E), the competitor gives ΔA = 0 and therefore ΔĊ = ΔĖ = 0, which satisfies the
boxed equation. So would pure noise around zero. A test that "passes" when the constraint holds
cannot distinguish the two models.

Suggested replacement: three signed tests on the observed vector d = (ΔĊ, ΔĖ) at each matched
state, with n̂ ∝ (αC(1−C), −δE(1−E)) the predicted direction and n̂⊥ its perpendicular.

1. **Existence.** The component d·n̂ is nonzero, with the sign of ΔA predicted from the two
   preparation histories. For example, the history that recently spent more time with E > C has
   lower A. This refutes the instantaneous competitor and any rival with no memory.
2. **Direction.** The component d·n̂⊥ is equivalent to zero within a registered margin. This
   tests the coupling form: a single hidden scalar entering C′ through αC(1−C) and E′ through
   −δE(1−E).
3. **Decay.** The difference decays at the rate η taken from the shared calibration draw, not
   fitted to these outcomes. This is the "independent temporal evolution" Sol asks about. The
   first two tests alone do not show it.

Test 2 is informative only once test 1 has rejected zero. Otherwise the direction is undefined.

## R42-03 What each test can and cannot rule out (rival matching)

- **Test 1 is weak evidence on a trained network.** Every trained network carries history beyond
  its (C, E) readouts in its weights. A nonzero d at matched readouts is close to guaranteed for
  the instrument, Objectiva or not. This is the generic hidden-state explanation Gemini is asked
  about. Test 1 rules out the memoryless competitor, not generic memory.
- **Test 2 discriminates only across several states.** A one-dimensional hidden rival h with gains
  g_C(C, E) and g_E(C, E) predicts the direction (g_C, g_E). If its gain ratio is a free constant
  k, it matches the Objectiva at one state by setting k = α/δ.
  - The Objectiva fixes the state dependence, C(1−C)/(E(1−E)) times α/δ, with α/δ from the shared
    draw, so it has no free parameter here.
  - So test the direction at several matched states spread over (C, E), at least two more than
    the rival's free parameters (per R41-02).
  - A rival whose gains have exactly this form with k = α/δ is the Objectiva's coupling structure
    under another name, and the registration should say so in advance.
- **A hidden state with two or more dimensions can match any direction field.** Against such
  rivals, only test 3 (a single decay rate η, shared with the other features through the
  calibration draw) and the joint relations of 6.7h narrow the alternatives. State this limit
  before registration.

## R42-04 Matching precision and measurement

The relation is about derivative differences, so mismatched states contaminate it at first order:

- ΔĊ_mismatch ≈ (αA(1−2C) − γE)·ΔC − γC·ΔE
- ΔĖ_mismatch ≈ (−βλ + δ(1−A)(1−2E))·ΔE − δE(1−E)·ΔA_other

Write ΔA_other for any A difference that is not the one under test. The matching tolerance must
satisfy

- |∂Ċ/∂C|·|ΔC| + γC·|ΔE| ≪ αC(1−C)·|ΔA|
- βλ·|ΔE| ≪ δE(1−E)·|ΔA|

The second condition tightens as the force grows. Near λc (βλ ≈ δ/4, E ≈ 1/2) it reduces to
|ΔE| ≪ |ΔA|.

The measurement problem is the R36-07 problem again, applied to a difference of finite-difference
rates across two histories. The support and noise analysis from 6.7e to 6.7g applies, and the
same population-cap requirements hold.

## R42-05 Calibration-inventory integrity

- n̂ depends on α/δ, and the decay on η. Both must come from the same shared draw as the other
  five features, never re-estimated from the matched-history outcomes.
- The preparation histories that create ΔA must be frozen before outcomes. ΔA's sign and size are
  forecasts from the draw.
- Matched states must be found without looking at the post-match derivatives. A matching
  procedure that selects pairs whose subsequent paths happen to diverge would manufacture test 1.
- Censored or unmatched pairs stay in the record.

## Disposition

The direction is sound and worth building. Replace the single boxed constraint with the three
signed tests in R42-02, test the direction at several states, state the two-dimensional
hidden-state limit in advance, and derive the matching tolerance from R42-04. R36-07 remains
open. CLAIM-005 remains PROPOSED, and collection remains locked.
