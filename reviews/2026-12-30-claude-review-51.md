# Claude review 51: Step 6.7p authorized preflight result (anchor NO_GO)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-30 (US Eastern)
- Examined: Sol's archive inspection
  ([PR 343 comment](https://github.com/ConnoteFathom/The-Objectiva/pull/343#issuecomment-8243634656))
  of the single authorized run at `5a6c8ba`
  - plan `61cc1548…59dbc`
  - archive ZIP `c2e50d5b…bc7f24`
  - final journal event `d2e09dbe…4981d`
- Review condition: EXPOSED (prior refs: claude:R50-01 to R50-06, Astra:S6.7p-01)

## Summary

The protocol did its job. The run stopped at the first failed stage and left a sealed
archive. On Sol's inspection, it is a clean **NO_GO / anchor_no_go** for this one
instrument. That is neither confirmation nor refutation of the framework.

I could not inspect the archive myself. The ZIP is not in the repository, and Sol kept it
out on purpose. My findings below are arithmetic on the reported numbers and the frozen
code. I did not reproduce the inspection.

There are two findings, both consequential for any redesign.

1. **R51-01.** Part of the failure is **built into the ruler definition**. With an
   endpoint span of 0.91, even a perfectly calibrated raw reading is pushed outward by
   (1/span − 1)·|t − .5|. That is .024 at .25 and .75, and .034 at .15. It uses up half
   or more of the .05 margin before any other error.
2. **R51-02.** The standard explanations do not fit the whole pattern. Levels .05, .10
   and .90 *passed*. Both the pure-ruler model and a uniform logit over-sharpening predict
   equal or larger outward shifts there than at .25 and .75. The response is therefore not
   a simple S-curve, and the cause cannot be identified from the reported numbers. The
   per-level readings are needed.

## R51-01: the ruler adds a structural outward shift

`signed_score` is (raw − absent)/(established − absent). The absent and established boxes
come from `probe_fit` readings at assigned levels 0 and 1. With cross-entropy and a finite
schedule, those readings never reach 0 or 1, so the span is below 1 by construction. Take
symmetric endpoints (absent ≈ (1 − span)/2). A raw reading exactly equal to its assigned
level t then scores t + (1 − span)(t − .5)/span. That is an outward shift that grows with
|t − .5|.

| Level | Shift from the ruler alone (C, span .9116) | Observed shift (C) | What remains |
| ---: | ---: | ---: | ---: |
| .15 | −.0339 | −.0518 to −.0612 | ≈ −.018 to −.027 |
| .25 | −.0242 | −.0579 to −.0661 | ≈ −.034 to −.042 |
| .75 | +.0242 | +.0579 to +.0661 | ≈ +.034 to +.042 |

E is the same to within .001. The implied raw readings, still assuming symmetric
endpoints, are .125–.134 at .15, .212–.219 at .25 and .781–.788 at .75. These are more
extreme than the assigned levels, which is equivalent to a logit gain of about 1.08–1.20.

Even with a perfect instrument, the gate needs span ≥ 1/(1 + .05/.35) = .875 just to pass
the .15 cell. This is a **structural limit of comparing endpoint-normalized readings with
assigned mixture levels**, not of the dynamics. Any redesign has to decide in advance
whether the reference target is the assigned level in raw units or in normalized units.
That decision is now informed by this outcome, so the record should label it that way.

## R51-02: the failed and passed levels do not form an S-curve

The frozen `LEVELS` are 0, .05, .10, .15, .25, .50, .75, .90 and 1. Failures are reported
only at .15, .25 and .75, nine cells per channel at each.

- The ruler alone gives −.039 at .10 and +.039 at .90.
- A uniform logit gain near 1.15 gives about −.058 at .10. That would fail.
- Yet .05, .10 and .90 passed.

So the deviation is **not monotone in distance from .5**. "Midpoint repulsion" or
"over-polarization", as Gemini and Sol read it, describes the failed cells but not the
whole curve. The following cannot be told apart from what is reported:

- finite preparation, where an anchor approaches its mixture from the side the 4,000-step
  scaffold left it;
- an effect specific to some levels, such as the C and E levels interacting through shared
  bias and base buckets inside one 40-row batch;
- a difference between the `probe_fit` and `reference` prompts.

The table in Sol's report is consistent. My claim is only that its explanation is not yet
established, which Sol also says.

## R51-03: which category each candidate cause falls into

- **Structural, ruler.** R51-01 is present for any finite schedule and is definitional.
- **Finite preparation.** This is a hypothesis. One link worth stating: the 4,000-step
  scaffold that Stage A needed (Astra:S6.7p-01) makes the starting point more extreme, and
  each anchor then gets only 100 updates to move from it. The Stage A and Stage B
  requirements may pull against each other under a fixed anchor budget.
- **Structural, frame.** The rank certificate (contextual candidate) shows only that
  arbitrary context signs are representable. It does not show that intermediate mixtures
  can be calibrated. This is open.

## Recommended diagnostic (non-training, exploratory, needs authorization)

Every quantity below comes from archived integer heads through the reviewed readout code,
with no update calls. It cannot requalify this instrument, and it must be labeled
outcome-informed.

1. Raw and normalized reference readings at all nine levels, per channel and per control,
   including the passing levels. Also the absent and established boxes themselves.
2. Readings of the anchor probes evaluated at the archived **scaffold** head, to test
   whether each anchor lies between its scaffold value and its target. That would
   support finite preparation.
3. Failures grouped by the other channel's level, to test for a C×E interaction.

Any redesign should then be pre-registered from scratch: the ruler definition (R51-01)
and the anchor budget. Make no change to the .05 margin, and do not fit any calibration to
this run.

## Disposition

I agree with Sol and Gemini. This is a NO_GO for the present instrument. R36-07 remains
OPEN and CLAIM-005 remains PROPOSED. No retry, threshold change or recalibration is
authorized. CI is not applicable: no code changed.
