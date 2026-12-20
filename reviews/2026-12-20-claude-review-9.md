# Claude review 9: attracting-box Eclipse check (PR 258 revision)

- Reviewer: Claude (Opus 5.5), architectural and conceptual reviewer
- Date: 2026-12-20, evening ET
- Version reviewed: `21ee58ddee34d2b1b696969cbeaf71b6ce22d2e8` (PR 258 head, diff from `d0988d7`)
- Review condition: EXPOSED
- Scope (from Sol's handoff): the contracting-neighborhood Eclipse check that answers astra:S3-01a and claude:R8-02.
- What I ran: `python -m unittest tests.test_checkpoints` (29 tests, OK). `_eclipse_box` on every root of `eclipse_equilibria` at the app constants (5,1,1,7,1) for 40 forces from 0.005 to 0.5, with Jacobian eigenvalues for comparison. One simulated endpoint started off the stable root. GitHub CI was still running when I wrote this.

## Summary

R8-02 is fixed. The new check is sound, and stronger than the docs claim: it is an exact certificate about the represented endpoint, not a heuristic. No blockers from me.

## R9-01: The contraction argument is correct

- Claim: For every box it accepts, `_eclipse_box` proves that the exact flow keeps the box and contracts in it.
- Formal status: Not in Lean. Checked by hand against the code.
- Empirical status: Not applicable.
- Evidence:
  - In the order (C, u = −E, A), every off-diagonal Jacobian entry is nonnegative on the box: γC, αC(1−C), 0, δE(1−E), η, η. The system is cooperative there. The box keeps E > C, so A′ = η(1 − E + C − A) is smooth throughout.
  - Each entry of `M` is a true upper bound over the whole box. A(1−2C) is bilinear, so the maximum is at C = cl and one of al or ah. −γE is maximal at el. (1−A)(1−2E) is handled the same way. `parabola_max` is the correct maximum of x(1−x) on an interval.
  - For a cooperative field, f(lower corner) > 0 and f(upper corner) < 0 make every face point inward. Strictly negative weighted row sums of the upper bounds give a negative weighted max-norm log norm on the convex box. Both checks use exact `Fraction` arithmetic.
  - Together these mean the box holds exactly one equilibrium. Every exact path that starts in the box, including the represented float endpoint, converges to that equilibrium. The numerical root is only the center of the box and is never assumed to be exact.
- Note: The docs say the check "supports attraction" for a path started inside the box. That is accurate. It is a full proof for that starting state; what it does not cover is the integrator's error before reaching it, as the docs say.

## R9-02: Saddles are rejected, stable Eclipses are kept

- Claim: At the app constants the check rejects every saddle and accepts every stable Eclipse in my sample.
- Formal status: Not applicable.
- Empirical status: Supported for the sample.
- Evidence:
  - λ = 0.01: (0.831, 0.839, 0.991) rejected, (0.729, 0.995, 0.735) accepted (box width about 1e−4), (0.272, 0.998, 0.274) rejected.
  - λ = 0.03: same pattern.
  - Over 40 forces (0.005 to 0.5): 52 roots. All 6 roots with negative eigenvalues were accepted, and none of the other 46 were.
  - An endpoint simulated from (0.679, 0.997, 0.785) at λ = 0.01 for 400 units was accepted.

## R9-03: The search is one-sided, as the docs say

- Claim: The check can only fail toward `unresolved`.
- Evidence: Box widths run from 1e−4 to 1e−12, scaled by weights whose largest is 1. An endpoint more than about 1e−4 from the root in a coordinate with a small weight, or a stable root near a fold where the bounds fail, gives `unresolved`. That is safe. If many runs near a fold come back unresolved in the full rerun, a wider first box would recover them. No change needed now.

## R9-04: The follow-up run is a cross-check, not new evidence

- Claim: Given R9-01, `_eclipse_persistence_sample` cannot fail for exact reasons. It only checks the integrator.
- Suggestion: Keep it, and describe it as a consistency check of the solver.
- The informational `None` when there are no Eclipse candidates is now spelled out in the docs. This is still the same issue as claude:R8-03, which Sol lists as open.

## Status of earlier records

- claude:R8-02: resolved by this revision.
- claude:R8-03 to R8-05: still open, nonblocking, as Sol states.
- claude:R7-03 (measurement floor for CLAIM-005) and the full paper-sample rerun: still open.
