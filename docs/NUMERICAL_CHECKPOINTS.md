# Continuing a numerical trajectory (Step 3)

This correction addresses [Astra:R1-06](../reviews/2026-12-19-astra-review-1.md#r1-06--claim-001-and-claim-002--a-saved-trajectory-can-lose-recovery).
The displayed triple `(C, E, A)` is still a tuple of ordinary floats. A positive
C or E can round to zero when exponentiating its logarithm. Using that
rounded zero as a new initial condition selects a different equation branch.

The equations, constants, existing clipping and integrator are unchanged.
The correction preserves the integrator's log coordinates at the last
accepted time, before exponentiation. It is not a proof of numerical
accuracy, a new mathematical theorem, or an empirical result.

## Continue a run

The existing API continues to accept a three-number state. Every trajectory
returned by `simulate`, `simulate_rivals` or `simulate_restored` also provides a
`checkpoint`. Use the checkpoint, not `final`, when continuing an existing
run. For a moving force, use its continuing clock; force callbacks passed
to the integrator still start at local time zero.

```python
from dataclasses import asdict
import json

from objectiva import Checkpoint, Params, ramp, simulate

p = Params(1, 1, 3, 4, 1)
force = ramp(.1, 2, 400, 401)
first = simulate(p, (.01, .9, .1), force, 400)
print(first.final[0])       # 0.0, rounded for display
print(first.checkpoint.log_c)  # about -1163.38, still represents C > 0

# JSON has finite numbers and null, not NaN or Infinity.
saved = json.dumps({"time": first.t[-1], "state": asdict(first.checkpoint)},
                   allow_nan=False)
record = json.loads(saved)
cp = Checkpoint(**record["state"])
continued = simulate(p, cp, lambda t: force(record["time"] + t), 1400)
print(continued.final)     # (1.0, 0.0, 1.0)
```

The checkpoint corresponds to `trajectory.t[-1]`, not necessarily the
requested duration if the step limit was reached. It contains the represented
state, not the force, elapsed time, parameters, network or adaptive solver's
step-size history. Save those separately as needed; a resumed integration
is numerically comparable, not necessarily bitwise identical to one long run.
A plain tuple, including a literal zero, continues to mean exactly the
provided initial condition. There is no way to reconstruct a lost logarithm
from a previously saved rounded triple.

In the logarithmic solver, `None` is an exact zero-face marker; a finite
nonpositive `log_c` or `log_e` is a positive represented component even when
its displayed value is zero. Intentional coordinate updates replace only
the updated coordinate. The conversation engine and linked-speaker engine
keep checkpoints between calls to `live`, without changing the displayed
state format. An explicit release of C sets its zero-face marker; directly
assigning a cell's public state discards the old checkpoint. The paper's
repeated-integration helper also passes checkpoints and preserves the force
clock when it extends a run; see the comparison below. Its existing
approximate equilibrium stopping criterion is not a proof of convergence.

## Scope boundary: restoration

Where restoration can lift C off zero, the existing solver integrates C
directly instead of as a logarithm. Its checkpoint records that represented
linear C in `linear_c` and still preserves log E. This does **not** extend the
range of the direct-C solver or prove a displayed zero is an exact
mathematical zero. Passing a positive logarithmic C which rounds to zero
into the direct-C solver raises an error instead of silently dropping its
positive hold. Switching to direct-C restoration requires a representable C;
a new integration with a literal zero is an explicit change of the initial
condition, not recovery of the missing value.

### If a shared hold blocks an existing conversation

A new link can activate direct-C restoration for the entire room, including
cells that are not themselves linked. If a positive C cannot be represented
directly, the advance raises `SharedHoldUnderflowError` (a `ValueError`),
naming the affected speakers and words and the room time. No cell,
checkpoint, or room/speaker clock is advanced by that failed call. Previously
applied conversation lines and links remain; the setting is not changed
automatically. Retrying with unchanged settings still refuses the conversion.

For an in-memory `Bath`, the caller can explicitly choose
`bath.kappa_r = 0` and retry the same `live` call. This continues from the
preserved checkpoints and clock with restoration disabled; it changes the
equations for the next interval, not the saved state. Other coupling settings
remain unchanged. It does not claim to compute the requested restored
trajectory.

The app replays the conversation in a fresh room on each prediction. It shows
the affected cells and an instruction to set **More → Advanced → Constants →
shared hold κᵣ** to 0 and press **Predict** again. This reruns the same input
lines with restoration disabled **from the beginning**. It is not the
continuation of an earlier partly restored trajectory. No setting or input
line is changed automatically. The existing direct-C conversion limit
remains; a solver that can restore an unrepresentably small positive C is
separate work.

No claim about the correctness of the language reader, end-state classifier,
different numerical tolerances, stability flags near a threshold, or
general moving-force proofs follows from this correction.

## Paper helper change (PR #254)

Before Step 3, `paper.end_state` restarted each extension from the rounded
triple, advanced its clock by the requested horizon, and passed the same
force callback starting at zero on every extension. Since PR #254 it passes
the actual endpoint checkpoint, shifts a moving force by the elapsed time,
and adds the last accepted time to its clock. In PR #254, if an integration
stopped before the requested horizon and the helper needed another extension,
it raised rather than silently extending. At that revision the existing
return condition (small rounded vector-field norm or elapsed time at least
`t_max`) was checked first; neither that condition nor the classifier was
changed. The subsequent S3-01 correction below changes the helper's stopping
rule, not the general-purpose `classify` function.

The paper's existing callers of `end_state` use constant forces, so shifting
the clock does not affect their forces. Checkpoint continuation and accepted
time accounting can still change results when an extension is needed. A
small reproducible before/after comparison checks sampled numerical results,
not a new proof, full reproduction of the published sample, or empirical
validation. The separate findings about premature termination
(Astra:S3-01) and rehearsal's comparison of rounded values (Astra:S3-02)
were open after that revision.

### Before/after comparison (December 20, 2026)

Compared the complete `objectiva/` package at Step 2's accepted revision
`9810c07cb513c448eeaaeb806e2dbf06ce28c158` with the checkpoint-preserving
engine from PR #254 and this follow-up. Python 3.12.16, seed 0, three workers.
The sampling uses the existing SMALL test scale for the main (40 draws) and
threshold (3 sets of 6 starts, both forces) cases; for return regions it takes
the first 60 draws and retains only those in R1 or R2. It runs the four
fixed-parameter relapse-kick estimates using the existing 14 iterations.
It also adds five deliberate extension probes.

| Sample | Before | After |
| --- | --- | --- |
| Main, 40 | 29 Asis, 11 Vanature | same |
| Threshold, 36 | 32 Asis, 4 Vanature | same |
| Return region, 8 | 8 Asis | same |
| Four short-first-horizon extension probes | 4 Asis | same |
| Near-critical extension probe | Vanature | **Asis** |
| Relapse kicks at 0.05, 0.2, 0.5, 0.9 times λc | 0.33135986328125, 0.47271728515625, 0.71246337890625, none | same |

The first 84 sampled endpoints and accepted segment durations were
identical. None of those 84 required an extension. The four short-horizon
probes kept their classification; their largest displayed-coordinate
difference was about 3.33 × 10⁻¹⁶. All five deliberate probes required
extensions.

**Changed result:** for `Params(1, 1, 3, 4, 1)`, initial state
`(.5, .95, .1)`, and constant λ = 1.00001 (λc = 1), the first
2000-unit segment displays C = 0 while retaining log C ≈ −1961.04135.
Both helpers extend by 8000. Restarting from the rounded triple ends at
`(0, 0, 1)`; restarting from the checkpoint and running uninterrupted
for 10000 both end at `(1, 0, 1)`. The old classification therefore
changes from Vanature to Asis. This is a reproduced numerical discrepancy
under the existing equations and tolerances, not an empirical finding or
a claim that the stopping rule is generally reliable.

Reproduce the comparison by running the same script against each checkout
(the path after `PYTHONPATH=` selects the engine, not the script's location):

```sh
PYTHONPATH=/path/to/before python /path/to/tools/sample_paper_end_states.py --jobs 3 > before.json
PYTHONPATH=/path/to/after python /path/to/tools/sample_paper_end_states.py --jobs 3 > after.json
```

The JSON contains displayed endpoints, classifications, segment durations,
and kick estimates. The deliberately chosen boundary probe is a regression
case, not a random draw. These checks are not the full paper sample or
a complete inventory of numerical results affected by the change. Recheck
published numerical summaries that depend on `end_state` before relying on
their counts; retain the original publication and version provenance.
Astra:S3-01 is a distinct question about when the helper stops.

## Premature termination (Astra:S3-01)

A small displayed derivative is not a convergence certificate. Even after
PR #256 preserved a positive logarithmic hold, the helper could terminate
when the displayed field was nearly zero at an unstable or recoverable state.

For a **known constant future force**, the new helper checks the small
absolute derivative (less than 10⁻⁹) and also checks the proposed ending:

- When C remains positive and the force satisfies `Return.global_between`,
  or the distinct equality case `Lasting.home_at_lc` with α > γ, the only
  acceptable numerical ending is Asis. The branch inequalities are compared
  using exact rational representations of the supplied floating-point
  constants. Equality with α ≤ γ is not included. The theorem is used to
  **reject** incompatible early labels, not to manufacture an Asis endpoint.
- An Asis candidate must also have evidence of return: the global condition,
  the exact E = 0 face with positive C, or a numerical R1/R2 condition.
- A Vanature candidate with positive C requires an upper comparison point
  satisfying the no-return box inequalities. This uses the high Vanature
  root to choose a lower E and an upper A; C is bounded above by the next
  represented number (including the smallest positive subnormal when
  displayed C is zero). The witness inequalities are checked rationally.
  An explicit zero C stays on its invariant face and is not promoted to a
  positive hold.
- An Eclipse candidate needs more than a match within 10⁻⁴ of a
  computed Eclipse equilibrium. The S3-01a correction below requires an
  inward, contracting neighborhood containing the represented endpoint.

These additional conditions are numerical checks on the represented
trajectory, not certified enclosures of the exact path. In particular the
computed root and the integrator itself are approximate. They do not
discharge general convergence or stability obligations.

For a changing force, the helper does not accept a lasting ending from an
instantaneous small derivative. It recognizes constant forces and
nonperiodic piecewise schedules after their final knot; for other callbacks
and schedules with no recognized constant tail it returns the finite
endpoint and `unresolved` at the time limit. This deliberately conservative
policy does not claim those other schedules cannot converge.

The requested integration duration is capped by the remaining time budget.
A shortened integration raises an error even if its displayed endpoint
looks settled. Exhausting the budget without a supported ending returns
`(last_displayed_state, "unresolved")`. The paper's counts distinguish
unresolved from Vanature, Eclipse and Asis. The kick and boundary bisections
raise a descriptive error if an intermediate result is unresolved, rather
than interpreting it as non-return. A comparison with Algorithm 1 excludes
unresolved outcomes from a disagreement verdict and reports their count;
an incomplete comparison is not a passing verification. No general app
classifier or solver equation was changed.

### Direct regression cases

Parameters `(1, 1, 3, 4, 1)`, start `(.5, .95, .1)`, first horizon
2000, total budget 10000, constant force. The previous column is the
independently reproduced finding from Astra's examination of PR #256.

| λ | Previous helper | Corrected helper | Uninterrupted to 10000 |
| --- | --- | --- | --- |
| 1.000009 | Asis | Asis | Asis |
| 1.000010 | Asis | Asis | Asis |
| 1.0000101 | Vanature | Asis | Asis |
| 1.000011 | Vanature | Asis | Asis |
| 1.000012 | Vanature | Asis | Asis |
| 1.000015 | Vanature | Asis | Asis |
| 1.000020 | Vanature | Asis | Asis |

At λ = 1.000011, a budget of just 2000 returns unresolved with displayed
C = 0 and E ≈ 8.85 × 10⁻⁴⁹, rather than calling this Vanature. The
moving-force recovery from the original S3-01 finding also returns Asis
when the horizon is extended from 800 to 1800. A future force transition
beyond the time budget is not interpreted as a settled ending.

Using the existing `tools/sample_paper_end_states.py`, Python 3.12.16,
seed 0 and three workers, compared the S3-01 correction against main at
`43982ee5dbea2ba83d3868e199adb1b0dbb4c57d`. The complete JSON outputs
matched exactly (89 sampled/probe records and four kick estimates).
The affected SMALL-scale paper checks (main, threshold, regions, kicks,
boundary; seed 0, four workers) returned 15 passed, zero failed, and five
informational checks. No Eclipse was found in that 40-run main sample;
a separate direct check starting at the numerically stable Eclipse for
`Params(5, 1, 1, 7, 1)` and λ ≈ 0.03695493 retained the Eclipse label.
This sample does not establish that published numerical counts remain
unchanged. The original [full run](../experiments/paper-checks.md) and any
numerical results depending on the previous stopping method are potentially
affected until rerun and reviewed.

Rehearsal's hidden ordering (Astra:S3-02, addressed separately below),
the direct restoration solver limitation, and the full numerical rerun
were outside this correction.

### An attracting neighborhood, not just an equilibrium match (Astra:S3-01a)

The first submission of PR #258 accepted a small derivative and proximity
to a computed Eclipse equilibrium. Claude:R8-02 and Astra:S3-01a showed why
that was insufficient: the equilibrium finder also returns saddles. At
`Params(.3, .1, .1, .4, .1)`, λ = .747, the resting candidate is
approximately `(.001413308, .750794329, .250618978)` and has a positive
stability eigenvalue of about .00059123. The two initial conditions found
by adding ±10⁻⁷ to its C coordinate have different long-run outcomes.

| Perturbation | First PR #258 submission at 2000 | Corrected, budget 2000 | Corrected, budget 60000 |
| --- | --- | --- | --- |
| +10⁻⁷ | Eclipse | unresolved | Asis |
| −10⁻⁷ | Eclipse | unresolved | Vanature |

The new Eclipse guard seeks a small rectangular box around a computed
root, with the **represented endpoint strictly inside**. It uses the
cooperative coordinate order (C, −E, A) on a box strictly inside the
smooth region 0 < C < E < 1, 0 < A < 1. The positive-weight candidate
is taken from the weight construction in `Lasting.eclipse_stable_of_neg`.
For each proposed box:

- The field at its lower corner must strictly point upward, and at its
  upper corner strictly point downward in that coordinate order. By
  cooperativity these imply inward-pointing faces.
- Entrywise upper bounds on the actual order-turned Jacobian throughout
  the box must have strictly negative row sums **after multiplication by
  the positive weights**. This is a weighted maximum-norm contraction
  check; an isolated estimate of an eigenvalue is not enough.
- All these witness inequalities are calculated in exact rational
  arithmetic on the supplied floats, including the approximate root
  used as the box center. This checks a neighborhood, not whether a
  numerical root is exactly an equilibrium.

A bounded inward, uniformly contracting box supports attraction for an
exact path **started inside that box**. The check does not enclose the
integrator's accumulated error, so it is not a certificate that the exact
trajectory from the original start reached the box; the reported
classification remains numerical. The search is sufficient, not
necessary: a legitimate attracting state may need more integration, or
may remain unresolved if no witness is found. Marginal and saddle
candidates without the strict witness do not authorize an ending. The
general root finder, general app classifier, and Lean files are unchanged.

The research summary now distinguishes the local witness from a separate
finite persistence observation: after accepting an Eclipse candidate, it
runs another 2000-unit numerical trajectory from the represented endpoint
at relative tolerance 10⁻¹² and absolute tolerance 10⁻¹⁴, recording whether
all accepted sampled states stayed inside the checked box. A repeated
equilibrium proximity test would be circular. This additional observation
does not prove infinite-time persistence or empirical validity. When there
are no Eclipse candidates to check, the row is informational, not a
passing persistence test.

Regression tests cover both departing trajectories, a rounded marginal
double-root candidate (C = 11/21, E = 20/21, A = 4/7 with
`Params(3.5, 1, 1, 49, 1)`, λ = 1), the app constants at λ = .03
(two saddle candidates and one attracting candidate), and a mocked
continuation that leaves the box and returns. The 89-record sampled
comparison and four kick estimates remained exactly identical to the
first PR #258 submission. The full published sample remains potentially
affected, including any cases formerly counted as persistent Eclipses.

Claude:R8-03 through R8-05 concern further reporting of unresolved checks
and bisections; they remain separate nonblocking review proposals, not
resolved by this change.

## Rehearsal uses retained ordering (Astra:S3-02)

Rehearsal's existing rule is strict C > E, not merely C > 0.
At t = 800 in the moving-force example above, the displayed C and E
are both zero, yet the retained log C is about -771.619 and log E
about -793.351. The old comparison of rounded values returned no
held attribute. The revised comparison selects the attribute and
restates it once, applying the existing record increment to C.
The E log, A, and conversation clock are unchanged by that record.

When both coordinates use logs that have not been reconstructed from
direct C, ordering compares their retained logarithms directly. None denotes the zero face; any finite log
represents a positive coordinate. Equal retained logs and two zero
faces are not selected. This also distinguishes unequal positive
coordinates that round to the same nonzero display value.

In the direct-C restoration mode, C is the represented float, not a
hidden log. Use the ordinary strict comparison of the displayed C and E
in this mode. A displayed tie does not qualify for rehearsal, even if
the retained E log differs from the log of the represented C. Cells
without checkpoints likewise use their ordinary state triples.

### Direct-C rounding and rehearsal (Astra:S3-02a)

The first submission of PR #260 attempted to break a displayed tie in
direct-C mode by comparing log(C) with the retained log E. Astra found
that the conversion to direct C can round a positive C upward, making
that reconstructed log misleading for the original ordering. With
`Params(1, 1, 3, 4, 1)`, λ = 0, two identical linked speakers start
at log C = -745.1, log E = -745, A = .4. Both C and E display as the
smallest positive float (5e-324). After .01 time units the log-mode
solution has log C about -745.095970 and log E about -744.976120.
Mathematically the restoration contribution cancels for identical
speakers. With restoration enabled, however, linear C is 5e-324 and
its reconstructed log is about -744.440072. The first submission
selected both attributes in this mode and raised their C to .5,
even though the log-mode path did not select either.

The amended comparison retains strict logarithmic ordering in log
mode but leaves ties unselected in direct-C mode. In the reproduced
case neither speaker rehearses with restoration disabled or enabled.
This is a conservative rule: it can leave a genuinely ordered hidden
pair unselected when direct-C rounding makes the display a tie. It
does not restore lost information, refuse additional conversions, or
guarantee that distinct displayed coordinates have the exact ordering
of the underlying mathematical path. Positive representability alone
does not guarantee that ordering has survived. A more accurate
restoration solver remains a separate obligation.

### Provenance across mode transitions (Astra:S3-02b)

Astra found a further case: after the symmetric restoration run above,
disable restoration and invoke GOD. The preceding amendment selected
neither speaker immediately, but both after `live(0.)` or `live(.01)`.
Returning to the log solver reconstructed log C about -744.440072
from 5e-324, even though the original log C was below log E.

A zero-duration call to `Bath.live` or `Lexomorph.live` now leaves every
cell, checkpoint, count and clock unchanged. Playback returns the current
display at the requested times. The solver entry points also return an
existing checkpoint unchanged for a zero-duration run, without evaluating
the force or converting it into the requested mode. If no integration
step is accepted, the solver retains the supplied checkpoint. The
unrepresentable-C refusal still applies when a positive-duration advance
attempts to enter direct restoration.

For actual integration, checkpoints now carry the boolean
`c_from_direct`: C has been carried from direct integration or
reconstructed from direct C since its last explicit replacement.
All direct integration endpoints carry it, and both the single-cell
and grouped log solvers preserve it (or set it when entering from a
direct checkpoint). The field is serialized with the other checkpoint
fields. Older JSON without the field can still be read, defaulting to
false; a direct checkpoint is identifiable by `linear_c`. Historical
log-only checkpoints that already lost their provenance cannot be
distinguished retrospectively.

With either a direct C or a marked reconstructed C, rehearsal uses
only the strict displayed comparison: ties remain unselected. Repeated
positive-duration integrations, serialization, and mode changes do not
remove this restriction. In the counterexample, immediate GOD, GOD
after zero duration, and GOD after .01 of log integration now all
select neither speaker. The original genuinely retained logarithmic
ordering still works in independent log mode.

An explicit edit of C (including a self-record, release or explicit
replacement) starts new provenance for that coordinate. An E-only or
A-only edit leaves the C marker intact. A direct checkpoint remains
direct even after an explicit C edit, so another conversion from it
to log mode marks the reconstructed coordinate again. Explicitly
replacing the whole displayed triple deliberately discards its entire
old checkpoint.

This safeguard is conservative, not a numerical error enclosure:
it can withhold rehearsal for a genuinely ordered pair whose display
ties after direct-C integration. Distinct displayed values may still
differ from exact mathematical ordering due to integration and
conversion error. Claude proposed a rounding margin; that refinement
would require separate examination of error propagation and is not
implemented here. Nor does the marker recover any discarded value.

The same selection applies to the Bath's GOD operation and the web
replay because both delegate to rehearsal. No governing equation, record
increment, equilibrium classification, or other cell selection rule changes. This is a numerical behavior
correction, not a claim about psychological holds. The direct
restoration solver limitation and full published numerical rerun
remain open, and Step 4 requires separate authorization.

## Regression evidence

`python -m unittest -v tests.test_checkpoints` tests the original
uninterrupted/restarted discrepancy, JSON round trip, exact zero faces,
log E preservation, accepted-time reporting, linked/rival/shared-restoration
paths, deliberate release and selective record updates. The test also
checks that the direct solver refuses an unrepresentable positive C at a
mode change, the room's refusal and explicit retry, and the constant-force
near-critical extension. The S3-01 regressions include all seven near-critical
forces, a constrained horizon, moving-force recovery, explicit zero and
positive hidden C, threshold equality branches, incomplete integration,
and unresolved kick bisection. The S3-02 tests cover the original
moving-force case, strict logarithmic ordering, ties including nonzero
subnormals, exact zeros, direct-C mode, explicit state replacement and
multi-speaker rehearsal. The S3-02a tests also cover the linked symmetric
restoration counterexample and direct-C ties at subnormal and near-one
values. The S3-02b tests cover zero-duration solver and conversation
invariance, unaccepted steps, actual positive transitions, per-cell
provenance across independent/rival/linked/restoration paths, JSON,
repeated modes, playback, and deliberate coordinate edits.
`tests.test_web` checks the HTTP error and new
prediction with restoration disabled, and the GOD rehearsal of a
hidden hold, in both playback and non-playback paths. Independent review and the full Python suite remain separate checks.
