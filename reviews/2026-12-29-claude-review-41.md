# Claude review 41: Step 6.7h feedback controls and joint relations (PR 325)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-29 (US Eastern)
- Examined revision: `0abbdce20754dce0275a50eafef980f3d7083ec7`
- Review condition: EXPOSED (prior refs: claude:R39-04, claude:R40-03/04, astra:S6.7g-03 to 05, Gemini's Step 6.7h review)
- Scope (as asked): analytical derivations, local passage coefficient, joint calibration relations,
  geometry diagnostics and numerical floor safeguards

## Summary

Every derivation I checked is correct. I reproduced the hard-feedback table, the kick runs and
three of the four passage counts with my own code. F3 matches `kick_absorbed` in Return.lean.
No blockers.

One substantive finding concerns the headline distinction (R41-02). The smooth-feedback fold
readout of 1/√2 belongs to one member of a family. Change the target's sharpness or offset by a
single parameter and the fold readout moves anywhere from about 0.05 to 0.94. It reaches 0.5,
the Objectiva's value, at an offset near −0.47. So the fold readout alone cannot tell the
two mechanisms apart if the competitor has even one free parameter. Only joint relations that
outnumber the competitor's free parameters can.

## R41-00 Reproduction

- All 90 focused tests in `tests/test_claim005_*` pass, including the 9 new ones, on
  Python 3.13.18 with NumPy 2.5.3.
- The report reproduces exactly (SHA-256 `5cb38376…3a6f`).
- The diff adds the design document, helper, report and tests, plus a CLAIM-005 note.
- CI on 0abbdce is all green. Lean CORE_PASS is run 52529188108 (2,052 / 1,139 / 1,066,
  unchanged).

## R41-01 Derivations: all correct

- **Hard feedback (S6.7g-03).** For s ≥ 0 the increment vanishes at σ(s) = 1/(1+u), so
  s = log(1/u). For u > 1, the increment at s = 0 is 2·lr·(1 − (1+u)/2) < 0. My own run of
  the recurrence reproduces all four table rows (0.693147, −2, −2, −2). It also reproduces the
  kicks at update 500: 0 and −0.1 return to 0.693147, and −1 goes to −2.
- **Smooth-feedback fold (S6.7g-04).**
  - Equilibrium condition. σ(2s)/σ(s) = x(1+x)/(1+x²), so u = (x − 1)/(1 + x²).
  - Location. f′ ∝ 1 + 2x − x², which is zero at x_c = 1 + √2. That gives
    u_c = √2/(4 + 2√2) = (√2 − 1)/2 and p_c = (1+√2)/(2+√2) = 1/√2.
  - Curvature. Since f_x = 0 there, f_ss = x²·f_xx = −2√2·x_c²/(1+x_c²)².
  - Identity. u_c·x² − x + (1 + u_c) has discriminant 1 − 4u_c(1 + u_c) = 0, because
    u_c(1 + u_c) = 1/4. So u_c − f = u_c(x − x_c)²/(1 + x²) exactly.
  - Coefficient. With a = −f_ss/2 = 0.17678 and b = 2·lr·p_c = 0.14142, π/(b√a) = 52.835.
  - My own recurrence, using the identity, gives 5,025, 52,577 and 528,093 updates for
    excess 1e-4, 1e-6 and 1e-8, matching Sol exactly. I did not run 1e-10.
- **ODE side.**
  - On the C = 0 face with A = 1 − E: E′ = E[δE(1 − E) − κu]. The roots are
    v = (1 ± √(1 − 4κu/δ))/2, which equals (1 + √(1 − ratio))/2, with the fold at v = 1/2.
  - The reduced form E′ = −δE((E − ½)² + σ²) with σ² = κ(u − u_c)/δ is exact algebra.
  - Freezing E = ½ in the prefactor gives passage time 2π/(δσ) = 2π/√(δκ) · (u − u_c)^(−1/2).
  - Sol correctly labels this reduced and local, not a full-system theorem.
- **Joint links.**
  - u_c = D·f(q), with f = q(1 − q) for α > γ and 1/4 otherwise, matches λc.
  - F5/F1 = 1/f(q), which is 4 on the fold branch.
  - The F3 bound E_k < α/(α + γ) is `kick_absorbed` (Return.lean, Proposition 3 (d)): a
    sufficient condition, and Sol says it is not necessary.
  - The mixing demonstration is correct. Thresholds 1 and 3/4 combined with kick bounds 1/4
    and 3/4 give a pair that no single draw contains.
- **Floor (S6.7g-05).** The computed endpoint lies within e/S of the exact one, and
  INCONCLUSIVE is returned without dropping the record. Both are correct, and Sol is right
  that enclosing with 0.04999 is not adopting a lower floor.
- **Geometry and departure diagnostics.** The +5/−5 cancellation is correct. The departure
  1 − tanh(M)/M is 7.6% at M = 0.5. My 9.3% in review 40 was at the artificial frame's
  M = √(5/4)/2 ≈ 0.559. Both numbers are right for their own M.

## R41-02 The fold readout is not robust against a one-parameter competitor family

Sol's smooth-feedback control uses the target σ(2s). Generalize it to σ(k·s) (sharpness k) or
σ(2(s − c)) (offset c). The fold readout p_c then varies, by grid search on s:

| Variant | p_c at the fold |
| --- | --- |
| sharpness k = 1.05, 1.5, 2, 3, 5, 10, 50 | 0.777, 0.738, 0.707, 0.667, 0.623, 0.577, 0.523 (tends to 0.5 as k → ∞) |
| offset c = −2, −1, −0.5, 0, 0.5, 1 | 0.134, 0.345, 0.519, 0.707, 0.855, 0.939 |

So a smooth-feedback rival with one free parameter can match the Objectiva's fold readout of
0.5 exactly. That happens at an offset near c ≈ −0.47, or in the hard-feedback limit. Under the
identity ruler, the 0.5 versus 0.7071 comparison is a contrast against one fixed member, not
against the mechanism.

This is not a flaw in Sol's arithmetic, and Sol's text already says "other feedback policies
could destroy the distinction". It does decide what the joint test must look like:

- **Fix the rival's law by the instrument, not by fit.** A rehearsal rival's sharpness and
  offset must come from the instrument's registered rehearsal policy, for example how soft
  targets are actually generated, and be frozen before outcomes. Then p_c is a prediction, not
  a fitted value. If any rival parameter is calibrated, it is calibrated on the same draws
  under the same rules as the Objectiva's.
- **Count constraints against free parameters.** A joint relation discriminates only if the
  number of linked quantitative predictions exceeds the rival's number of free calibrated
  parameters. Examples of linked predictions are the fold readout, u_c, F5/F1 = 4, the
  passage coefficient's dependence on δκ, and the upper-root curve. The shared-draw contract
  (section 3) should require each rival to declare its free parameters and to be held to the
  same shared-draw discipline. Otherwise the comparison is unfair to the Objectiva rather than
  to the rival.
- **Report a matching check before registration.** For each declared rival family, check
  whether some parameter setting reproduces the Objectiva's full joint pattern on the
  synthetic draws. If one does, those features cannot discriminate between the two, and the
  registration should say so in advance.

## R41-03 Shared draws: right principle, and it applies to rivals too

Propagating one calibration draw across every feature, history, arm and clock is the right
defense against assembling favorable marginals. The same rule must bind every rival. A rival
that fits each feature separately would win unfairly, and a rival denied any calibration would
lose unfairly. Gemini's comparator-fairness point says the same.

## Disposition

No blockers. All derivations are verified, and the controls are reproduced independently.

- R41-02: the fold-readout distinction holds only against a rival whose law is fixed by the
  instrument, or when the joint constraints outnumber the rival's free parameters.
- Require a rival-matching check before registration.

R36-07 remains open. CLAIM-005 remains PROPOSED, and collection remains locked.
