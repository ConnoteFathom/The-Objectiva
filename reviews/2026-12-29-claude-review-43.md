# Claude review 43: Step 6.7i matched histories and Ambiture predictions (PR 328)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-29 (US Eastern)
- Examined revision: `73b625cb5d958b289b861df60784b45c132c5be1`
- Review condition: EXPOSED (prior refs: claude:R42-01 to R42-05, claude:R41-02, astra:S6.7i-01 to 04, Gemini's Step 6.7i construction review)
- Scope: the history kernel, matched-history fixtures, local reachability argument, error bounds, and
  matching against parameterized rivals

## Summary

Everything I checked is correct, and the construction takes up all of R42 (four obligations in
place of one zero residual). I reproduced all five fixtures with my own integrator to the
digits reported. No blockers.

One finding bears on how the evidence should be read (R43-02). The external-memory rival's
opposite sign holds only at its illustrative rate ρ = 1. With slow memory (ρ ≤ 0.2) its sign
matches the Objectiva's in all three positive fixtures. What still separates the two in this
sweep is magnitude: the rival's largest same-sign difference is 10 to 500 times too small.
Obligation 3 (magnitude), not obligation 1 (sign), carries the weight against this rival
family.

## R43-00 Reproduction

- All 98 focused tests in `tests/test_claim005_*` pass, including the 8 new ones.
- The report reproduces exactly (SHA-256 `b378a4e9…b5c`).
- Measured against the merge base, the diff adds the design document, the script, the report
  and the tests.
- CI is recorded at the end of this review.

## R43-01 Mathematics: verified

**History kernel.** A′ + ηA = η(1 − H) integrates to the stated convolution. ΔA(T) is −η times
the exponentially weighted ΔH. The pulse-shift ratio e² is correct.

Sol's point that ΔA′ = −ηΔA − ηΔH, so the decay is not a pure exponential after release, is a
correction to my R42-02 test 3, and I accept it. Test 3 should forecast the whole coupled
nonhomogeneous path, as Sol's obligation 4 does.

**Fixtures, my independent replay.** I wrote my own RK4 from the ODE as stated, with 4,096 steps
per pulse against the repository's 2,048, and replayed each recorded amplitude schedule.

| Fixture | C/E mismatch | ΔA | Δh, external memory with ρ = 1 |
| --- | --- | --- | --- |
| 0.15 | about 1e-14 | +0.000358822 | −0.002351730 |
| 0.25 (Astra) | 7.7e-12 | +0.007918805 | −0.010428563 |
| 0.35 | 1.5e-12 | +0.002337052 | −0.001654472 |
| nonpositive discrepancy | 1.2e-15 | 0 | −0.000156196 |
| equal weighted discrepancy | 5.0e-15 | 0 | −0.000008949 |

All values match the report to the digits shown.

**Equilibrium.** At (C, E, A) = (1/4, 1/2, 3/4), λ = 1, parameters (8, 1, 9, 8, 1), all three
right-hand sides are exactly zero in rational arithmetic.

**Controllability.** With exact fractions, det J = 15/2 and det[b, Jb, J²b] = 75/128. The
augmented four-column determinant is −1125/256.

The local reachability argument is standard and sound: surjective endpoint derivative, then
the inverse function theorem on a four-dimensional span, then interior positivity. Sol is
right to keep it as an analytical argument and a separate formalization obligation.

**Error bounds.** The mean-value bounds |m_C| ≤ (α + γ)|dC| + γ|dE| and
|m_E| ≤ (βλ + δ)|dE| follow from the stated cube bounds. The instantaneous-closure Lipschitz
constant 1.5α + 2γ checks row by row: α + γ from the C terms, plus α/4 twice through the
2-Lipschitz A*, plus γ. The secant error bound L·M·h/2 per path is the standard one.

## R43-02 The sign contrast depends on the rival's rate; magnitude does not (in this sweep)

I swept the external-memory rival's ρ on the same recorded histories (1,024 steps per pulse).
Each entry is Δh.

| Fixture | ρ = 0.05 | 0.2 | 0.5 | 1 | 2 | 5 | 20 | Objectiva ΔA |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0.15 | +7.0e-7 | −1.1e-4 | −8.2e-4 | −2.4e-3 | −3.3e-3 | −1.2e-3 | −6.6e-5 | +3.6e-4 |
| 0.25 | +1.9e-4 | +2.4e-4 | −2.6e-3 | −1.0e-2 | −1.7e-2 | −7.1e-3 | −9.4e-4 | +7.9e-3 |
| 0.35 | +5.9e-5 | +1.9e-4 | −1.4e-4 | −1.7e-3 | −3.2e-3 | −1.6e-3 | −2.6e-4 | +2.3e-3 |

This shows three things:

1. **Sign alone doesn't separate the two.** A slow-memory rival (ρ about 0.2 or less) predicts
   the same sign as the Objectiva in every positive fixture. "Opposite sign" holds against
   ρ = 1, not against the family. This is the 6.7h lesson (R41-02) appearing again.
2. **Magnitude separates them in this sweep.** Where the rival has the same sign, its largest
   value falls well short: 2.4e-4 against 7.9e-3 (33 times), 1.9e-4 against 2.3e-3 (12 times),
   and 7e-7 against 3.6e-4 (about 500 times).
   - So obligation 3, quantitative agreement with ‖n‖·ΔA predicted from the shared draw, is
     what discriminates.
   - This holds only because this rival shares the Objectiva's coupling gains.
   - A rival with a free gain k on h has two free parameters (ρ, k). It could match sign and
     size at a single state.
3. **Count states against free parameters.** By the R41-02 rule, a two-parameter rival needs
   at least four matched states with distinct coupling ratios. The construction has three
   positive fixtures. Add at least one more, or declare the rival's gain fixed, before using
   these fixtures to argue against the family.

Suggested addition to the report: the ρ sweep above, or a finer one, for each positive fixture,
together with the largest same-sign Δh for each. Then readers can see that the contrast rests
on magnitude.

## R43-03 Controls and boundaries

- **Zero controls.**
  - The nonpositive-discrepancy control rests on an analytic argument: (C − E)′ > 0 at a
    crossing, so E never rises above C, and A = 1 throughout.
  - The equal-weighted control rests on the exact kernel identity.
  - Both are the right negative controls. Sol is also right that they are judged by
    prospective equivalence, not by failing to reject zero.
- **Forecasting tasks kept separate.**
  - Autonomous rivals, conditional replay and instantaneous continuations are kept as
    separate tasks and not merged into one score. Good.
  - The exactly matched instantaneous continuation is identical by construction, and the
    report says so.
- **Finite-difference diagnostic.** Reporting the secant next to its conservative bound, and
  saying the bound may far exceed the signal, is the honest framing. It also restates R42-04:
  measurement is the R36-07 problem again.

## Disposition

No blockers. All mathematics and fixtures are verified independently.

- R43-02: with ρ free, the rival's sign matches the Objectiva's.
- Magnitude (obligation 3) is the discriminating test. Add the ρ sweep to the report, and add a
  fourth positive state, or fix the rival's gain, before arguing against a two-parameter rival.

R36-07 remains open. CLAIM-005 remains PROPOSED, and collection remains locked.

## CI at 73b625c

All three workflows on `73b625c` passed: Checks, Rendered claim links, and Lean verification.
Lean verification ended CORE_PASS (run 52632836905): 2,052 environment constants; 1,139 source
theorems PASS and 1,066 @proves PASS, with 5 EXTERNAL_NOT_RUN as before.
