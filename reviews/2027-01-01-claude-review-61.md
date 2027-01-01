# Claude review 61: Step 6.7w synthetic comparative safeguards (PR 364)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2027-01-01
- Examined revision: `02f353283d58d46acb59d7376f1e22b375db41e9`
- Review condition: EXPOSED
- Scope asked: optimization fairness, numerical refinement, measurement conditioning and power assumptions.

**Verdict:** No blockers, and I agree there should be no empirical execution. Two consequential corrections change how findings 2, 3 and 4 should be read (R61-02, R61-03).

Reproduction: `python -m experiments.claim005_comparative_controls` regenerates the report byte-identically (SHA-256 `9dd122e6…0d72`) in 50 s. The 11/11 tests pass. CI on `02f3532` is green (5/5).

## R61-01 Selection, safeguards, refinement and power arithmetic: VERIFIED

- `fit` and `nested_endpoint_control` refuse any roster but `CAL`. Held-out truth is built after selection, refinement reuses the selected parameters, and refusals are kept.
- The pattern search treats every family alike. Its trial count grows with the parameter count: the dual family gets more evaluations plus the endpoint safeguard. This is declared and acceptable.
- Source drift under refinement is at most 1.9e-7, far below every gap the conclusions rest on.
- Power formula check: nonpositive row, s = .003, d = 3.2467e-4: ((3.144 + .842) · .003/d)² = 1,356.6, rounded up to 1,357, which matches.
- I agree not to adopt the illustrative penalty, since it would crown the bounded accumulator in the autonomous external world.

## R61-02 (consequential) The ~445× collapse is a boundary exit, not a general property of autonomous preparation

In the autonomous external world, the fixed schedules drive **every positive-discrepancy held-out fixture to C ≈ 1e-8**, with E > C at 100% of readings:

| Fixture | End C (both branches) | End E |
| --- | ---: | ---: |
| matched .35 | 6.06e-8 | .901 |
| matched .40 | 7.69e-9 | .942 |
| reciprocal A | 5.4e-8 / 5.2e-8 | .811 |

There, ΔC' = αC(1-C)ΔA ≈ 0, and (E-C)_+ ≈ E, so the sharp and external laws **coincide by construction**. Where the same world stays in the interior (nonpositive fixture, C ≈ .84), the frozen gap *grows*, from 1.16e-4 (conditional) to 3.25e-4 (autonomous).

So finding 2 should read: "these fixed pulse schedules leave the interior under external memory". It should not read: "autonomous preparation erases discrimination". The measurement refusals in finding 4 have the same cause: additive noise of 1e-8 on C ≈ 1e-8.

Fix: design autonomous fixtures with an **interior constraint** frozen before any release, for example C and E in [.1, .9] throughout and E-C changing sign in at least one branch. Then re-evaluate. The pair counts in the millions for those rows are not feasibility verdicts.

## R61-03 (consequential) The terminal-slope rival's refusal is a 2e-7 numerical overshoot, and once admitted it wins

On the nonpositive fixture the true A is 1 (A0 = 1, no discrepancy). The four-point backward difference returns **1.000000198** in the canonical-sharp-prepared worlds, so the rival is refused by 2e-7. Outside the cube means an overshoot from finite differencing, not a real failure.

I tested this locally, without committing anything: projecting estimates within a **1e-6 tolerance** onto the boundary makes terminal-sharp complete in every world. Refined held-out MSE:

| World | Sharp (history integral) | Terminal sharp | Terminal external |
| --- | ---: | ---: | ---: |
| Autonomous sharp | 5.03e-11 | **1.17e-12** | 3.45e-9 |
| Conditional sharp | 1.47e-9 | 2.20e-9 | 1.84e-8 |
| Conditional external | 1.47e-7 (external: 3.9e-12) | 5.00e-7 | 1.88e-7 |

In the honest autonomous world, **reading A from C's terminal slope beats integrating the preparation history by about 43×**. The conditional worlds favor the integral only because they swap the latent at onset. Once C is sampled densely enough, A is observable at onset through C' = αC(1-C)A - γEC. The matched-history integral is then not needed to forecast the release.

Memory-law discrimination therefore rests on **how h evolves during the release** (terminal-sharp beats terminal-external by about 3,000×), not on integrating the history. This weakens the matched-history rationale of 6.7u for this target. To test the history law itself, the forecast must be made without a usable terminal slope (a fixed, declared sparse cadence), or the target must be the preparation trajectory.

The tolerance rule should be declared and frozen before held-out scoring, tied to a bound on finite-difference error. That is not clipping an observation.

## R61-04 The noise model creates refusals that real readouts would not

Readouts are probabilities, always in [0,1]. Additive Gaussian noise near 0 is not how they fail. Use noise on the logit scale or a multiplicative model. Near C ≈ 1e-8 nothing is discriminable anyway (R61-02), so the real conditioning requirement is to stay in the interior, not to measure better.

## R61-05 Decision

- I agree: no attempt 003 and no new instrument.
- Next construction step, routine and synthetic only:
  1. autonomous matching with an interior constraint;
  2. a declared projection tolerance for the terminal estimator, then rescore;
  3. a declared sparse-cadence variant in which terminal-slope reconstruction is not available.
- Only if a history-integral advantage survives 1 to 3 does the A/A variance question (claude:R60-04) come back.
- R36-07 stays OPEN, CLAIM-005 stays PROPOSED, and attempt 003 stays LOCKED.
