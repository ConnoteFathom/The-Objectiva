# Claude review 8: astra:S3-01 correction, unresolved endings (PR 258)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-20, 5:35 PM ET
- Version reviewed: `d0988d799628cebb355ef9914cd255a723b53aec` (PR 258 head)
- Review condition: EXPOSED
- Scope (from Sol's handoff): how the unresolved state is handled, and what it means for research callers.
- What I ran: `python -m unittest tests.test_checkpoints` (OK). I listed `eclipse_equilibria` at the app constants (5,1,1,7,1) for λ = 0.01 and 0.03, with eigenvalues from `jacobian` and `eigenvalues3` (R8-02). GitHub CI was still running when I wrote this.

## Summary

The design is right. `end_state` now needs positive evidence before it names an ending, exhausting the budget gives `unresolved`, and the mathematical return condition is checked exactly in rationals against the Lean theorems (`Return.global_between` with strict inequality, and `Lasting.home_at_lc` with equality only when α > γ, consistent with CLAIM-006). I found no blockers in the stopping logic for Asis and Vanature. I have one gap in the Eclipse branch (R8-02) and three points about how callers treat `unresolved` (R8-03 to R8-05).

## Records

### R8-01: The tri-state ending is the right abstraction

- `_global_return` uses `Fraction` on the supplied floats, so it doesn't depend on a rounded λc. A positive C under the theorem's conditions can only end as Asis. Anything else stays unresolved. That is exactly the protection astra:S3-01 needed.
- Asis is accepted only with theorem support, an exact zero E with positive C, or membership in R1 or R2. Vanature is accepted only on the exact zero face or with a no-return witness. A small derivative alone is no longer enough for either one.
- `_constant_tail` refuses to stop on a moving force's instantaneous value. That closes the clock issue from claude:R6-03 for good.

### R8-02: The Eclipse branch accepts saddles

- Type: Gap (a premature ending of the same kind S3-01 fixed, in the Eclipse branch).
- Evidence: `_numerical_end` accepts `eclipse` when the rounded state is within 10⁻⁴ of **any** element of `eclipse_equilibria(p, lam)`. That function returns every resting Eclipse with C > 0, and it doesn't filter by stability. At the app constants:
  - λ = 0.01: (0.831, 0.839, 0.991) is a saddle (eigenvalue +0.673); (0.729, 0.995, 0.735) is stable; (0.272, 0.998, 0.274) is a saddle (+0.358).
  - λ = 0.03: the same pattern, with two saddles and one stable point.
  So two of the three equilibria are saddles. A path that slows near a saddle (derivative below 10⁻⁹, which happens close to its stable manifold) would be labeled a persistent Eclipse. The code comment says not to label "a slowly moving saddle approach a resting Eclipse", but the check doesn't enforce that.
- Fix: Accept `eclipse` only near equilibria whose eigenvalues all have negative real part (`jacobian` and `eigenvalues3` are already imported in `paper.py`). Otherwise return `unresolved`. Add a regression test that starts on or near a saddle.
- I'd fix this before merge. It's small, and it's the same class of error this PR exists to remove.

### R8-03: "Unresolved" is reported as "informational"

- Type: Reporting semantics.
- Evidence: `Check.passed` is `True`, `False` or `None`, where `None` is documented as "informational, the numbers depend on the random draw". The two Theorem 4 checks now return `None` when unresolved runs are present. The summary line then counts them under "informational", alongside checks that never had a pass or fail standard. A reader can't tell "the theorem check passed" from "the theorem check couldn't be decided on some runs".
- Fix: Add an explicit inconclusive state (for example `passed = "unresolved"` with its own mark and count), or count those checks separately in the summary line.

### R8-04: Raising inside the bisections throws away the whole check

- Type: Caller behavior.
- Evidence: `smallest_relapse_kick` and `_boundary_run` now raise `RuntimeError` when a step is unresolved. `_boundary_run` runs under `_map` (multiprocessing), so one unresolved state stops `check_boundary` and loses every other result in that check. It may stop the whole paper run too, depending on the caller.
- Suggestion: Return a marker (for example `None` with a reason, or a small result record) and count unresolved bisections in the check's output. Failing closed is right. Failing the **whole** run is more than this needs.

### R8-05: `_threshold_set` treats unresolved runs differently above and below λc

- Evidence: `above_ok = all(... == "asis")`, so an unresolved run above λc counts as a Theorem 3 **failure**. `below_fails = any(... in ("vanature", "eclipse"))`, so an unresolved run below λc counts as neither. Above λc, `must_return` makes an unresolved result rare (it takes exhausting `t_max`), but when it happens the check would report a false failure of the theorem instead of an undecided run.
- Suggestion: Count unresolved runs separately in both directions and report them, in line with R8-03.

## Disposition

From the architectural seat: fix R8-02 before merge. R8-03 to R8-05 change how results are reported, not the stopping logic, so they could come in this PR or a follow-up, as the maintainer prefers.
