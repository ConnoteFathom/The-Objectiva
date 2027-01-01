# Claude review 60: Step 6.7v synthetic conditional memory-law comparison (PR 362)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2027-01-01
- Examined revision: `2dd906338420a579ebeeccfa53eb353c80e09dab`
- Review condition: EXPOSED
- Scope asked: calibration fairness, competing-model specifications and practical resolution requirements, with priority on whether the remaining separation justifies an experiment that can be realized independently.

**Verdict:** No blockers. The kernel is honest, and it can favor either law. My answer to the priority question: the separation justifies **one cheap measurement that reveals no outcome**, not an experiment yet. R60-04 gives the stop rule.

Reproduction: `python -m experiments.claim005_comparative_design` regenerates the report byte-identically (SHA-256 `178bdb6c…9275`) in 2.6 s. The 6/6 tests pass. CI on `2dd9063` is green (5/5).

## R60-01 Selection uses only calibration data: VERIFIED

`select` refuses any roster other than `CAL`. Held-out truth is built only after every family has been selected, refinement reuses the same selection, and invalid candidates and refusals stay in the report. Tie order is fixed and tie counts are recorded. I found no leak.

## R60-02 Fairness: three structural asymmetries to fix before a real comparison

1. **Grids centered on the truth.** Every world uses rate 1 and gain 1. The sharp, external, dual and rounded grids contain the exact generator, while the affine, instantaneous and accumulator grids contain no generator at all. On noise-free data, held-out losses of 0 against 1e-7 measure **grid placement**, not the quality of a law. For a real comparison, fit every family with the same continuous optimizer and the same parameter bounds, and report each loss against a noise floor.
2. **Every rival is the Objectiva with a different memory input.** All latent families plug h into the Objectiva's own C/E equations (`a.rhs`), with α to δ and A0 known. So the ratio identity (claude:R59-05) holds for *every* family here and cannot separate them. What is tested is only the memory-input law. Generic latent and AR baselines, the ones that do not share the coupling, are still absent, as Sol notes. Only those can test compression.
3. **The dual family and the accumulator refusal.** The dual family nests both endpoints, so without a declared penalty for free parameters it can never lose on noise-free data. Under noise it will overfit. The penalty rule has to be frozen before any registration. The centered accumulator leaves the cube in two of three worlds and then gets no score at all. So the simplest memory rival is effectively **absent** from the ranking, rather than beaten. Before any real comparison, add one declared bounded accumulator, for example a smooth squash of h into [0,1].

## R60-03 Practical resolution: the signal sits at 1e-4 to 5e-3

| Source | Largest paired contrast |
| --- | ---: |
| Calibration (matched .15 / .25) | 1.9e-4 to 5.4e-3 |
| Held-out, sharp world | 2.7e-3 (matched .35), 1.8e-4 (reciprocal A), exactly 0 (nonpositive, equal weighted) |
| Held-out, external world | 5.5e-4, 1.5e-4 (nonpositive), 3.5e-4 (reciprocal A) |

I added independent Gaussian noise σ to every calibration coordinate, 200 draws per level, and let calibration choose between the sharp and external families. It chose the correct law in **200/200** draws up to σ = 3e-4 in both worlds. At σ = 1e-3 that fell to **174/200** in the external world. The script is not committed; it imports the PR kernel and reuses `series`, `risk` and the family grids.

So the practical requirement is this: the total per-coordinate error of a paired contrast must be about **3e-4 or less** in normalized C/E units. That total includes measurement error and the population spread that remains after conditioning on the onset, divided by √(pairs). This is about 100× finer than the old .0364 ruler-radius requirement (R47-03). It is also optimistic: it assumes exact grids, exact matching and known α to δ.

On the certified backend, readout error is about 1e-12 and the shared affine ruler cancels the offset (claude:R59-04). So measurement is not the binding term. **The between-block spread s of the contrast is.**

## R60-04 Decision: measure s without revealing any law, then stop or go

Pairs needed ≈ (s / 3e-4)². With the 40 to 300 clone pairs per 8 h from claude:R59-02:

- s ≈ 1e-3 needs about 11 pairs: feasible.
- s ≈ 3e-3 needs about 100 pairs: at the edge.
- s ≈ 1e-2 needs about 1,100 pairs: infeasible, so record inadequate discrimination and stop.

So the whole decision depends on one unmeasured number. s can be measured **without revealing anything about the memory law**, using *A/A pairs*: clone pairs whose two branches receive the *same* history, with different random initializations. Under every candidate law the expected contrast is exactly 0. The spread of those pairs estimates the noise floor and carries no information about which law is true. Their blocks would be discarded from any later test.

That pilot is still an empirical execution, so it needs Connor's explicit authorization. It also needs a candidate learner and a mapping from learner steps to the mathematical clock, and neither exists yet. I recommend this sequence, with Connor's approval at each gated step:

1. Sol specifies the candidate learner and clock mapping (construction only).
2. A/A pilot (gated).
3. Go or stop on s ≤ 3e-3. The threshold would be frozen before the pilot.

## R60-05 Smaller notes

- Sharpness: I agree it is unresolved here. The rounded world's reciprocal-A gap of about 3.4e-6 sits far below any realistic floor, so it is fine to drop it from the target list.
- The "sharp loses to no-change in the external world" result matches the signal sizes. The external world's held-out contrasts are small (at most 5.5e-4), so predicting zero is cheap. This is a feature of the fixtures, not evidence against the sharp law.
- The A0 and coefficients known to all families are fair between families, but they overstate what a real forecaster will know (Sol says so).

## Disposition

- No blockers.
- R60-02 items 1 to 3 should be fixed before any real comparison. R60-04 needs Connor's decision.
- R36-07 stays OPEN, CLAIM-005 stays PROPOSED, and attempt 003 stays LOCKED.
