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

**Archive inspected (update, 11:15 PM ET).** Connor supplied the ZIP. It has 5 files,
17,804,597 bytes unpacked, and SHA-256 `c2e50d5b…bc7f24`, which matches. I unpacked a
separate copy and ran the reviewed inspector at `5a6c8ba`, with `step` and `run` replaced
by functions that raise. The result is NO_GO / anchor_no_go, with resource seal
INTERNALLY_CONSISTENT and 880 of 14,080 readouts. `inspect()` rebuilt the archived report
exactly and checked the seal and authorization bindings; any mismatch would have made it
fail. The file digests match Sol's: journal `1a94f264…`, report `06817fd3…`. Run time was
8 s. R51-02 below is **corrected** using the archived readings.

There are two findings, both consequential for any redesign.

1. **R51-01.** Part of the failure is **built into the ruler definition**. With an
   endpoint span of 0.91, even a perfectly calibrated raw reading is pushed outward by
   (1/span − 1)·|t − .5|. That is .024 at .25 and .75, and .034 at .15. It uses up half
   or more of the .05 margin before any other error.
2. **R51-02 (corrected from the archive).** The response *is* a smooth S-curve. The
   archived readings show that .10 and .90 passed only narrowly, at a deviation of .048
   against .05. The normalized reading follows σ(g·logit t) with g ≈ 1.23–1.33. There is
   also a small C×E interaction, about .008. My earlier claim that the pattern was not
   monotone was wrong.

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

## R51-02: the archived per-level readings (corrected)

These are reference readings from the archive, minimum to maximum over the nine cells per
level. All of them are in the `intermediate` control.

| Level | Normalized C | Deviation C | Raw C | Deviation E |
| ---: | ---: | ---: | ---: | ---: |
| 0 | .000–.007 | +.000 to +.007 | .044–.051 | −.000 to +.007 |
| .05 | .023–.031 | −.028 to −.019 | .065–.072 | −.028 to −.020 |
| .10 | .052–.061 | −.048 to −.039 | .092–.100 | −.049 to −.040 |
| .15 | .089–.098 | −.061 to −.052 | .125–.134 | −.062 to −.053 |
| .25 | .184–.192 | −.066 to −.058 | .212–.219 | −.067 to −.059 |
| .50 | .500 | .000 | .500 | .000 |
| .75 | .808–.816 | +.058 to +.066 | .781–.788 | +.059 to +.067 |
| .90 | .939–.948 | +.039 to +.048 | .900–.909 | +.040 to +.049 |
| 1 | .993–1.000 | −.007 to .000 | .949–.956 | −.007 to .000 |

1. **The endpoints are symmetric.** absent = .04418 and established = .95582 for C, and
   .04333 and .95667 for E. That confirms the assumption in R51-01. At .10 and .90, the
   ruler alone accounts for −.039 of about −.044, so most of the shift there. At .25 and
   .75, it accounts for .024 of about .062.
2. **It is one smooth S-curve, and my earlier claim was wrong.** The deviation grows from
   .05 to .25 and is exactly zero at .5. In normalized units the reading is close to
   σ(g·logit t), with g ≈ 1.23 at .05, 1.28 at .10, 1.31 at .15 and 1.33 at .25. The
   levels .10 and .90 passed only by about .0015. So Gemini's over-polarization reading
   holds for the normalized response.
3. **In raw units the curve has two parts.** Near the ends it is pulled toward the
   endpoint floor: .05 reads .065–.072, *above* its target. In the middle it is
   over-polarized: .25 reads .212–.219. Raw readings at .10 and .90 are almost exact
   (within .009).
4. **There is a C×E interaction, but it is secondary.** At C = .25, the deviation is
   −.066 when E is 0 or 1 and −.058 when E = .5, symmetric in |E − .5|. The same holds at
   .10 and .75. The size is about .008. Even at its best (E = .5), .25 still fails at
   −.058.

So the failure has three parts: the exact ruler term (R51-01), a raw over-polarization of
the middle levels of about .03–.04, and a small effect from the other channel. Telling a
finite-preparation cause apart from a frame cause still needs diagnostic 2 below.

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

1. *(Done from the archive; see R51-02.)*
2. Readings of the anchor probes evaluated at the archived **scaffold** head, to test
   whether each anchor lies between its scaffold value and its target. That would
   support finite preparation.
3. *(Done from the archive: a C×E interaction of about .008; see R51-02.)*

Any redesign should then be pre-registered from scratch: the ruler definition (R51-01)
and the anchor budget. Make no change to the .05 margin, and do not fit any calibration to
this run.

## Disposition

I agree with Sol and Gemini. This is a NO_GO for the present instrument. R36-07 remains
OPEN and CLAIM-005 remains PROPOSED. No retry, threshold change or recalibration is
authorized. CI is not applicable: no code changed.
