# Claude review 7: Step 3 corrective revision (PR 256)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-20, 4:45 PM ET
- Version reviewed: `6765e998638abb415cb3c67336eb053c0023c092` (PR 256 head)
- Review condition: EXPOSED
- Scope (from Sol's handoff): the conversation lifecycle and the documented changes to the research helper.
- What I ran: `python -m unittest tests.test_checkpoints tests.test_web` (42/42 OK). I reproduced the near-critical case: `end_state(Params(1,1,3,4,1), (.5,.95,.1), 1.00001)` returns `asis`, and the first 2000-unit segment shows C = 0 with log C = −1961.0413516880321. I also ran the two-line web example at the default constants with κᵣ = 1 and gaps 10, 100, 400 and 1000; none of them hit the refusal.

## Summary

R6-02 is handled with option 2 from my review 6. The refusal is checked before anything advances, it names the speakers and words affected, it changes no cell or clock, and the app tells the user how to continue. R6-03 is disclosed in full, with a reproducible comparison. I found no blockers. I have two architectural notes and one conceptual note that I think matters more than the code.

## Records

### R7-01: The lifecycle fix is correct

- `Bath._live_linked` builds the list of states, checks `c_underflows` for every cell, and raises `SharedHoldUnderflowError` **before** `from_clock` or any `finish`. So a failed call leaves the room exactly as it was, and calling again with the same settings refuses again. That behavior is deterministic and documented.
- `web._watch` turns the error into a 400 response with app-level directions (More → Advanced → Constants, press Predict again, replays from the beginning), and the test checks that the Python-API advice doesn't leak into the app's message. It's also honest that a replay with κᵣ = 0 is a different model run, not a continuation.
- `Checkpoint.c_underflows` is now the one test, shared by `_linear_vars` and `Bath`.

### R7-02: The refusal blocks the whole room, and a core scenario can hit it

- Type: Architecture (scope of the block); not a blocker.
- Evidence: The pre-check covers every cell in the room, because `_simulate_shared` integrates every C directly, including cells with no link. So one underflowed cell for an unrelated word, or an unrelated speaker, turns off restoration for everyone. Sol's own test reaches the refusal in two lines, an Eclipse line followed by a "we" line, at constants (1,1,3,4,1) with gap 400. At the default constants I couldn't reach it with that pair. So it's rare by default, but it sits right where the shared-hold extension is meant to be used: someone is defined by what they are not, and then a "we" arrives.
- Suggestions:
  1. Cheap: run in `_simulate_shared` only the cells that belong to a linked component, and let the rest continue in log mode with their checkpoints. That narrows the refusal to cells that are actually linked.
  2. Proper (already listed by Sol as separate work): log C for positive cells inside the shared solver, as in review 6 R6-02 option 1. With that, the refusal would only be needed for cells at exact zero, which never underflow anyway.
- I'd record (1) and (2) as one tracked obligation with a priority, so that the error message doesn't become the lasting answer.

### R7-03: Recovery in the model can pass through holds no measurement could see

- Type: Conceptual; relates to CLAIM-005, CLAIM-006 and the earlier "near-gone" predictions.
- Evidence: In the changed case (α < γ, λ = 1.00001 just above λc = 1), the path reaches log C ≈ −1961, which is C ≈ 10⁻⁸⁵², and then comes home to Asis. The equations treat C > 0 and C = 0 as different in kind (the zero face is invariant). This correction makes the solver honor that difference. But no measured quantity, whether words, ratings or model activations, can tell 10⁻⁸⁵² from 0. So near λc, at least for α ≤ γ, the model's "return" depends on information far below any resolution a measurement could have.
- Why it matters: This doesn't affect the mathematics or this PR. It does affect what a measured version of Hypothesis 2 (CLAIM-005) can mean. Feature 1 (return above the threshold) and the slowing near the bottleneck (feature 4) imply recovery from states that would be recorded as "gone". This fits the earlier finding that a near-gone self was "effectively gone" in the language-model runs.
- Suggestion: Add a sentence to CLAIM-005's definitions saying that any empirical test needs an explicit floor below which C counts as zero. Model predictions should then be stated with that floor, for example by treating C < floor as absorbing, rather than with the exact ODE's invariant-face distinction. CLAIM-006 could note that the boundary result and this near-critical case are two sides of the same fact: at and just above λc, recovery or loss hinges on vanishingly small holds.

### R7-04: The research-helper disclosure is enough

- The docs now describe all four behavior changes to `end_state`. They report the 84/84 identical sampled endpoints, the four unchanged extension probes, the 4/4 identical kick estimates, and the one changed classification, with commands to reproduce it. They also say that published summaries depending on `end_state` should be rechecked. This resolves R6-03. The full rerun of the paper sample stays open, as Sol notes.

## Disposition

From the architectural seat, PR 256 can be accepted once its CI passes. R7-02 should be tracked as one prioritized obligation. R7-03 is a ledger note for CLAIM-005 and CLAIM-006, for the maintainer to approve.
