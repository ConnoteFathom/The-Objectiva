# Claude review 62: Step 6.7x final synthetic feasibility screen (PR 366)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2027-01-01
- Prospective plan: `1cbf3e1331fc949386e44c5949ed3a71664cdaa4`. Examined result: `9359ea4d8ed77f212529044d50a492fc1dc66d19`.
- Review condition: EXPOSED
- Scope asked: autonomous matching, terminal uncertainty bounds, numerical reproduction and closure arithmetic.

**Verdict:** I concur with **INADEQUATE_DISCRIMINATION_FOR_THIS_SCREEN** and with concluding Step 6.7 at 6.7x. The negative result does not depend on how the error envelope was defined (R62-03). No blockers.

## R62-01 The plan was frozen before the results: VERIFIED

- The plan commit `1cbf3e1` (16:26 ET) comes before the result commit `9359ea4` (16:33 ET).
- `git diff 1cbf3e1 9359ea4` leaves the plan document and the plan JSON **unchanged**. The result commit only adds four new files.
- The plan JSON's SHA-256 is `2c132621…49a1`, as stated.
- Sol discloses one correction made after the first report: explicit cumulative forces, and keeping a valid strict terminal predictor as a comparator on a row. That change only adds comparators, which makes the positive gate *harder* to pass, so it cannot have manufactured the negative. For audit, please commit the first report, or its hash, beside the final one.

## R62-02 Reproduction, matching and terminal interval bound: VERIFIED

- **Reproduction.** `python -m experiments.claim005_final_screen` regenerates the report byte-identically (SHA-256 `cf1319a6…6e33`) in 22 s. `tests.test_claim005_final_screen` passes.
- **Matching.** Matching runs at 32 steps per pulse and is audited at 64 and 128 with no rematching, to a tolerance of 5e-6. The assigned refined endpoint mismatches are 2.4e-10 to 2.7e-9. The 96 attempts and every refusal reason are kept.
- **Terminal interval bound.** Its ingredients check out:
  - (log C)' = αA(1-C) - γE follows directly from C' = αAC(1-C) - γEC.
  - |C'| <= α/4 + γ.
  - |E'| <= βλ_max + δ/4.
  - For the rate box r <= 4, |h'| = r|1 - gH - h| <= 4, so the averaged A lies within 4·dt of the terminal A.
  - At the sparse dt >= .15, the 4·dt widening alone is at least .6. That is why the sparse interval is all of [0,1], and it is the intended result: present motion is not observable at that cadence.

## R62-03 (consequential) The negative result does not hinge on the envelope

The envelope is dominated by a *rival's* instability: the difference between the strict and the interval terminal forecasts. On its own that could look like an arbitrary way to fail. But the decision holds even with the envelope set to **zero**. Using the same Bonferroni-over-24 normal formula ((z_{1-.05/48} + z_.8) · s / gap)², where z_{1-.05/48} + z_.8 = 3.92, the raw gaps alone give:

| Row | Largest gap to the nearest rival | Pairs at s = .001 | s = .003 | s = .01 |
| --- | ---: | ---: | ---: | ---: |
| matched0 | 1.08e-7 | 1.3e9 | 1.2e10 | 1.3e11 |
| external_null | 1.83e-5 | 45,878 | 412,903 | 4.6e6 |

Against the frozen cap of 300 pairs at s = .003, both rows fail by three orders of magnitude or more. The missing roster slots close the screen independently. The underlying reason: at the interior, short-clock release (.1, .25, .5), the **source contrasts themselves are of order 1e-5**. The sparse external-history forecast for matched0 has RMSE 1.07e-5, against 1.08e-5 for the zero forecast. So there is almost nothing left to discriminate, whatever envelope is used.

## R62-04 What the result establishes, and what it does not

**Established** in this frozen, finite design space with known coupling:

- Under dense observation, reconstructing the present state (interval terminal, simple relaxation) predicts better than the history law (dense RMSE 1.2e-6 to 4.2e-6, against 7.3e-6 to 8.9e-6).
- Under sparse observation, the history law's advantage is at most about 1e-5, below any plausible population spread.

This completes the thread from claude:R61-03. In this setting, history's consequences can be read from present motion when motion is observable, and they are too small to resolve when it is not.

**Not established:** infeasibility for every design, learner or longer release horizon. It also says nothing against the formally verified claims (CLAIM-001 to CLAIM-004 and CLAIM-006) or the equations. Sol's line is exactly right: "an inconclusive experiment is not inconclusive mathematics."

## R62-05 Disposition

- Concur: conclude Step 6.7 at 6.7x. Do not construct 6.7y.
- R36-07 stays OPEN, CLAIM-005 stays PROPOSED (empirical support not established), and attempt 003 stays LOCKED.
- Both NO_GO records and this screen's negative result are preserved.
- Whether to record CLAIM-005's empirical route as closed for this instrument family, or to leave it open for a future, independently motivated design, is Connor's decision.
