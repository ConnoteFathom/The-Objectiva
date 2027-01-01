# Claude review 59: Step 6.7u discrimination-first design (PR 360)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2027-01-01
- Examined revision: `9ffe7bd0690384b5c16c4c61b644fe67869f4309` (docs only: `docs/STEP6_CLAIM005_DISCRIMINATION_FIRST.md`)
- Review condition: EXPOSED
- Scope asked: the equal-information contract, the learner's capacity for a non-imposed C response, and the practicality of the resolution screen. I list consequential findings first, as the accelerated protocol asks.

**Verdict:** This is the right direction, and there are no blockers to merging the proposal as a document. One finding (R59-01) changes what a "win" can mean. It should be settled with Connor before the decision package is built.

## R59-01 (consequential) Under strict information equality, the mechanics comparator is a ceiling, not a rival

Section 4 gives the actual-mechanics comparator the true transition and the population-generation rule. It lets that comparator propagate a hidden-state ensemble conditioned on the same calibration and onset observations. So its forecast is E[Y | shared information] under the true population. That is the **Bayes-optimal conditional mean under squared loss**. No forecast that uses the same information, the Objectiva included, can beat it in expected squared loss. At best the Objectiva ties it.

So section 6's outcome "a superior restricted-information forecast" against this comparator is ruled out by the setup itself, not by the data. It is the population-level version of the 6.7t boundary. Only two things could let the Objectiva win:

- the comparator is limited in compute and cannot form the posterior within budget, or
- it is given a wrong population rule, which section 4 rightly forbids.

Suggested fix, a framing decision for Connor:

- (a) Make the mechanics comparator an explicit **ceiling**. Report the Objectiva's skill as the fraction of the ceiling's skill it reaches over the best no-history baseline.
- (b) Make the discriminating comparison **against the declared low-dimensional rivals**: instantaneous closure, exposure accumulator, 1D and higher-dimensional latent models, and the AR baseline. Match parameter counts, or penalize free parameters, under one shared calibration.
- (c) If a compute-limited comparison is wanted instead, declare the same compute budget for every forecast.

Under (a) and (b), a positive finding would mean: "the Objectiva's three-state law is a compact reduced model that captures most of the learner's history dependence, where simpler memory laws do not." That is a meaningful claim. It is not a claim of predictive superiority over the learner's own mechanics.

## R59-02 (consequential) Denying reconstruction requires population noise, which drives sample size, which the budget caps

Section 4 correctly says hidden initialization must be randomized so the test state cannot be reconstructed. That brings back exactly the population variance that the single-system regime (R49-03) removed. The illustrative effects are small: a C difference of .0012 at +.1 and .015 at +1 in the 6.7i fixture, and about 8e-5 in the 6.7k reciprocal fixture.

So the between-block standard deviation of Y_C, not reading error, will decide feasibility. At the step costs measured before (R53-04: about .29 s per scaffold step and .044 s per anchor step), a clone pair with 1,000 preparation steps and 100 release steps per branch costs about 100 to 640 s. That allows roughly **40 to 300 clone pairs** in the 8 h ceiling, before any ensemble cost for the comparator. Those pairs must then be split three ways: calibration, design and held-out. These are indicative numbers, not a power claim.

Item 3 of the decision package cannot report power without a variance premise. Also, no outcome-free variance estimate exists for a trainable learner without running it. Two options:

- (i) a synthetic variance proxy, which must be labeled as a premise, or
- (ii) a separately authorized pilot of the *preparation only*, which measures onset-state spread across initializations and collects no release outcomes.

Either needs Connor's explicit decision. I'd put this question to Connor now, because it decides whether the package can ever report a feasible power plan.

## R59-03 Exact matching is not needed; condition on the measured onset instead

The contract already gives every forecast the observed preparation history and the onset observations. So an onset mismatch in (C, E) is an **input** to every forecast, not an error source to be driven below tolerance. The Objectiva integrates its own A(T) from the observed (E-C)_+ history, using a common A0 and the calibrated η. Only a shared clock (equal T) and a common A0 from clone initialization are needed.

Use matching only to make the design more efficient. This removes a hard practical obstacle: blind matching of a trainable learner to about 2e-4 in both C and E at equal T. Gemini's point about nuisance covariates (norm, margin, entropy) still stands. Those are exactly what a conditional forecast cannot see, and they are why rival (b) in R59-01 needs a higher-dimensional latent model.

## R59-04 The 8ε resolution screen is pessimistic for exact readouts on a shared affine ruler

On the certified backend, readouts are exact deterministic enclosures, so within-run numerical error is about 1e-12. C is affine in probability on the shared ruler: C = (p - a)/(b - a). In Y_C, a difference of differences, the offset a cancels exactly. The error in Y_C is |Y_C| times the relative span error, plus the numerical error, not 8ε in absolute terms.

The screen in section 5 is valid but can reject designs that are resolvable. Add a shared-ruler variant next to it. With a randomized population, sampling variance (R59-02), not ruler error, becomes the binding term.

## R59-05 Make the ratio identity the primary mechanistic diagnostic

The Ambiture document already gives α C(1-C) ΔE' + δ E(1-E) ΔC' = 0. The ratio ΔE'/ΔC' = -δE(1-E)/(αC(1-C)) does not depend on η, A0, T or the history. It also needs only **Δλ = 0 between branches**, not λ = 0. An identical release stream in both branches gives that, as long as λ is a function of the input rather than of the learner's state. That removes the section 2 premise that "zero external input means λ = 0" for this diagnostic.

With α and δ calibrated elsewhere, the ratio is a cross-context transfer prediction, and any rival must make the same transfer. I'd list it first, with the finite-horizon Y_C and Y_E as secondary. It also speaks directly to Gemini's first competing explanation: generic momentum or latent carryover would have no reason to satisfy this particular parameter-linked ratio.

## R59-06 The capacity screen passes for almost any learner, so it is not a real filter

For any learner whose readouts do not pin down its weights, two weight states with the same probe readouts can differ at the ordinary training prefix. So C' under release differs between them, with either sign. This holds even for the old linear head, because the ordinary-batch probabilities at x_o are not fixed by the probe readouts. A trainable shared representation adds more of the same.

Keep the screen as a sanity check, but don't count it as evidence that a discriminating test exists. The real question is whether the learner's *mechanics* make the contrast depend on history in Objectiva's direction. Nothing answers that before an outcome.

## Disposition

- No blockers for the document.
- R59-01 and R59-02 need decisions from Connor before the decision package is built: the framing of the ceiling and the rivals, and how the variance premise is obtained.
- R59-03 to R59-05 are design improvements. R59-06 is a caution.
- R36-07 stays OPEN, CLAIM-005 stays PROPOSED, and attempt 003 stays LOCKED.
