# Step 5.2 — historical numerical rerun

**Status: FULL NUMERICAL RERUN INDEPENDENTLY REPRODUCED — corrective record-validation review and fresh CI pending.** December 25–26, 2026 (ET).

The original [October 25 report](paper-checks.md) remains unchanged, including
its December qualification. The source commit that introduced the original
report and its runner is
[`d088ba8a0045760bb182ab4fd005b66053725bde`](https://github.com/ConnoteFathom/The-Objectiva/commit/d088ba8a0045760bb182ab4fd005b66053725bde).
The accepted Step 5.1 baseline is
[`6f4e674ddf72db1fd268b3ac53c512d9d6b27abd`](https://github.com/ConnoteFathom/The-Objectiva/commit/6f4e674ddf72db1fd268b3ac53c512d9d6b27abd).
This candidate changes research accounting, not the ODE or its integration
algorithm. No Lean declaration or canonical claim status changes.

## Method and boundaries

The October record reports `python -m objectiva paper --full --jobs 4 --seed 0`.
The source uses an independently seeded stream for each draw
(`random.Random(hash((seed,) + key))`); the historical and current rounded
`lambda_c` formulas for sampling grids are unchanged. Reproduce on CPython
with the same hash width and recorded runtime. The historical paper's original
raw draws are not supplied; this is a rerun of the October engine's reported
sample, not a reconstruction of the paper author's original unspecified draws.

The Step 5.1 exact threshold relation now determines the strict above,
exactly equal, and strictly below bins. The decay sample uses the exact
strict-above test. These changes resolve Claude:R18-04 without changing
the rounded grid or the original report.

We count all 80 starts on both sides for each threshold set (the historical
Boolean quantifiers could short-circuit). An exhausted kick search or boundary
search is recorded with its sample ID rather than silently dropped or treated
as a relapse. A boundary row with no usable bracket or an unresolved search
cannot support a universal pass. An unknown requested check group fails rather
than yielding an empty successful report.

For the main sample, the resumable runner stores each exact represented input
and result by case ID, committing each case to SQLite. A source/runtime
fingerprint mismatch requires a fresh database. Cached, newly calculated, and
final records are validated against the regenerated seeded input tuple and
exact threshold relation. The report recomputes disagreements from the
recorded destination and certificate status, never solely from cached flags. An interruption does not
establish a result; only all 6,000 cases produce the aggregate and a SHA-256 of
the ordered case records. The historical replay independently reconstructs the
same 6,000 input tuples using the pinned historical source and compares its
labels to the corrected engine's labels. Missing IDs and input mismatches are
errors. This compares numerical outputs, not independently enclosed solutions.

## Reproduction

Run from the candidate checkout with Python 3.12.16, using the full scale and
seed zero. Choose the number of workers appropriate to the machine.

```sh
python -m objectiva paper --full --jobs 4 --seed 0 --only threshold survey decay finite comparison between regions kicks timescales boundary
PYTHONPATH=. python tools/rerun_paper_main.py --db /tmp/objectiva-main.sqlite --jobs 4
```

In a separate checkout at the October source commit, replay the main numerical
endpoints (not the historical certificates) with the new comparison script
using the historical checkout as PYTHONPATH:

```sh
PYTHONPATH=/path/to/historical-checkout python /path/to/candidate/tools/replay_paper_endpoints.py --jobs 4 > historical-endpoints.jsonl
python tools/replay_paper_endpoints.py --compare historical-endpoints.jsonl /tmp/objectiva-main.sqlite
```

The adaptive basin-boundary searches may place new samples in different
locations if decisions along the search change. Aggregate counts and unresolved
search IDs are recorded; a common seed does not by itself establish identical
final boundary points. The same qualification applies to adaptive kick
bisection probes. No comparison against the numerical result establishes a
rigorous enclosure of accumulated integration error.

## Full-scale comparison — all eleven groups executed

| Group | October record | Step 5.2 reproduced result |
| --- | --- | --- |
| Survey | 221/20,000 hits, max ratio 0.145; 0/200 above bound | Identical |
| Decay | 8 cases, 0 saturated; errors 3.2e-12 and 8.1e-12 | Identical |
| Finite | 3219/4000 reached E < eps; 1827/1827 and 1618/1618; ratio 0.79 | Identical |
| Between | 1500/1500; slowest R1 entry 1769 | Identical |
| Regions | 1030/12000 return witnesses, all reach Asis; 1015/40000 no-return witnesses, all obey both checks | Identical |
| Timescales | -0.510, -0.511; 11 to 86; -0.90 | Identical |
| Threshold | 60/60 above; 54/60 with a below-threshold non-return | Same set results; all 4800 starts on each side examined, zero unresolved |
| Comparison | 3000/3000 reach Asis; sampled violation 0.0e+00 | Identical |
| Kicks | 130/300 relapse, margin 0.025, median 1.48; four fixed estimates | Identical; 0 unresolved; exact-fraction and certificate checks also passed |
| Boundary | 485 placements, 0 disagreements; coarse 321 certified, fine 479 certified | Identical aggregate; 0 unresolved searches, endings or missing brackets |
| Main | 6000 outcomes and certificates | All 6000 paired endpoint labels identical; 0 disagreements, 0 unresolved |

The October endpoint replay completed all 6,000 cases with 4,895 Asis, 1,099 Vanature, and 6 Eclipse, reproducing the historical aggregate. The completed current-engine main sample matches every one of the replayed destination labels, with identical represented parameters, initial state and force for all 6,000 cases. The source blobs of the historical runner, dynamics and certificate implementation were independently matched to the pinned Git tree.

The equality of reported summaries is not equality of all underlying results.
All eleven groups have completed (22 passed, 0 failed, 8 informational rows in the revised report). The historical qualification stays in place until independent review and maintainer acceptance. The full rerun does not establish exact integration error bounds. Explicitly distinguish numerical evidence, formal theorem statements,
and empirical evidence; none of these reruns provides empirical validation.



## Main sample: completed paired replay

The October executable replay re-created the reported distribution. It was
compared against the corrected main sample by integer case ID, not by order of
completion.

| October label | Corrected label | Cases |
| --- | --- | ---: |
| Asis | Asis | 4,895 |
| Vanature | Vanature | 1,099 |
| Eclipse | Attracting Eclipse candidate | 6 |
| Any | Unresolved | 0 |

Input tuples matched 6,000/6,000; 0 changed numerical labels. There were
2,828 strictly above-threshold draws (all Asis), 0 exact-equality draws, and
3,172 strictly below-threshold draws (2,067 Asis, 1,099 Vanature, 6 attracting
Eclipse candidates). All six Eclipse candidates remained within their
checked neighborhoods in a separate 2,000-unit sampled continuation.

Algorithm 1 issued 4,895 Asis verdicts (2,828 via Theorem 3, 1,997 via R2,
70 via R1), 1,095 Vanature verdicts and 10 Undecided verdicts. Of the
Undecided cases, six were the Eclipse candidates. All 5,990 issued verdicts
agreed with the resolved numerical outcomes. Of 323 sampled finite box times,
323 were in the numerical eps-box at T; median ratio 0.992. The maximum
entropy at Asis/Vanature endings remained 2.1e-06, and Eclipse candidate
entropy ranged from 0.943 to 0.994 bits.

The ordered current case records SHA-256 is
`a8aaada33f6d1c1ceb6b0edf0858abab5a3698592bac0f480e6b2f0718e866c6`.
The runner's case records bind the represented inputs and numerical outcome,
certificate status, and applicable finite-box and Eclipse follow-up results.
This digest is a reproducibility reference, not a substitute for replay or a
proof. Only the original endpoint labels were replayed individually; the
historical certificate totals and ancillary measurements are compared to the
October report in aggregate. The absence of label changes in this particular seed-zero sample does not
negate separately reproduced counterexamples outside that sample.

Reviewed initial candidate `objectiva/paper.py` SHA-256:
`f63703a0388ed18dde14c6553a135797a5ee134e507e7421c781433e91865e57`.
The underlying Python engine sources other than the research helper were
unchanged from accepted Step 5.1. The survey, decay, finite, between, regions and timescale groups were repeated against the final helper; the comparison group began on the same helper's earlier reporting-only revision (its computation and report were unchanged by later amendments).

All 485 requested adaptive boundary placements were obtained, with no unresolved searches or missing brackets. There were zero numerical-versus-certificate disagreements and zero unresolved endings. At step size 0.01, 321 were certified and 164 undecided; at 0.001, 479 were certified and 6 undecided. These reproduce the October aggregate; we did not pair the adaptive boundary inputs to the historical generated points.

The full local regression suite was started before the seventh focused reporting test was added; all seven focused tests passed separately. Fresh GitHub CI and independent reviews are still required.

## Independent examination and record-validation correction

Astra independently reproduced all eleven groups and the 6,000-case ordered
record digest at review revision
[`4abcf37c78e4f6610c80b784e72c8f670785edc1`](https://github.com/ConnoteFathom/The-Objectiva/commit/4abcf37c78e4f6610c80b784e72c8f670785edc1).
Gemini approved the evidentiary boundaries and interpretation of that revision
within its stated review access, conditional on the remaining verification and
reviews. Python and rendered-link CI subsequently passed for that revision.

**Astra:S5.2-01 (informational).** Astra reports 17 trajectories with differing final floating-point coordinates,
all classified as Asis by both engines: 3 differing C values, 16 differing E
values, and no differing A values (19 scalar differences in total). The largest
absolute difference was approximately 2.386e-13 in case 3339.
Thus agreement of destination labels is not agreement of all final coordinates.

**Astra:S5.2-02 (blocking on the reviewed revision).** Changing only the
stored certificate status from Asis to Vanature in case 0 left a stale
`wrong: false` and allowed the old runner to report success. The corrected
aggregation derives disagreement from the actual reported categories,
rejects inconsistent cached Booleans and malformed report fields, and
preserves the distinction between contradictory and unresolved comparisons.
The runner reconstructs expected parameters, state and force per case ID,
checks the exact threshold relation, and validates existing cases before
skipping them, new records before committing them, and all records before
printing the final report. Tests cover the exact mutation, truthful
contradictions, unresolved cases, category and flag corruption, changed
inputs and threshold relations, finite-box reporting, and a clean resume.

This is internal consistency validation, not authentication of the database
or independent verification of numerical trajectories. A coordinated change
to otherwise consistent results may require replay to detect; a digest
change is evidence of changed records, not proof of their correctness.
The equations, integrator, certificate implementation, sample generator and
record serialization remain unchanged. The source/runtime fingerprint
continues to require a fresh database for a changed runner or paper helper.

### Corrective replay results

The corrected runner regenerated all 6,000 cases from a fresh database with
CPython 3.12.16, seven workers. The ordered digest again matched the original
submission and Astra's independent replay exactly:

`a8aaada33f6d1c1ceb6b0edf0858abab5a3698592bac0f480e6b2f0718e866c6`

| Examination | Corrected result |
| --- | --- |
| Fresh main sample | 6,000/6,000; 7 passed, 0 failed, 4 informational |
| Destination labels | 4,895 Asis; 1,099 Vanature; 6 Eclipse candidates; 0 unresolved |
| Issued verdict comparisons | 5,990/5,990; 0 disagreements |
| Clean resume of completed database | Exit 0; same digest and report |
| Astra's exact status-only mutation on an isolated copy of the completed database | Exit 1; invalid case 0; cached wrong disagrees with destination and certificate status; no digest or success summary emitted |
| Focused reporting and resume regression tests | 13/13 passed |

The amended paper helper SHA-256 is
`bfcc5a0d140a0dd46c937a15bba84ecfeccd1cde530ff491a55b17d4b8bbdb0d`.
The other ten full-scale group computations and reports are unchanged from
the independently reproduced revision; this corrective replay exercised the
affected main sample again. Fresh CI and independent examination of the
record-validation correction remain required before final acceptance.


## Second corrective examination: source attribution and box sampling

Astra independently reconfirmed all 6,000 records and resolved Astra:S5.2-02
at revision [`6daa9fc55a0da95d22d4e31f082afa90ad2cda1a`](https://github.com/ConnoteFathom/The-Objectiva/commit/6daa9fc55a0da95d22d4e31f082afa90ad2cda1a).
Claude and Gemini reported no blockers within their reviewed scopes; both
GitHub workflows passed on that revision.

- **Astra:S5.2-03:** validate the existing serialized certificate source for
  every status. Theorem 3 attribution is equivalent to strictly supercritical
  force in this constant-force sample, and a Vanature certificate requires
  strictly subcritical force. The original serialization is not changed.
- **Astra:S5.2-04:** a finite-box pair is accepted only on an eligible
  case ID divisible by 15. The report marks absence of box measurements as
  insufficient evidence, not a pass. Other empty main-sample comparisons
  are also informational, including the above-threshold check; an actual
  resolved contrary ending fails that check even if another ending is
  unresolved. This also addresses the nonblocking R19-03 reporting items.

The already independently reproduced 6,000-case database was audited
read-only, without altering its source/runtime manifest or regenerating
trajectories. Every record passed the amended validator, the digest remained
`a8aaada33f6d1c1ceb6b0edf0858abab5a3698592bac0f480e6b2f0718e866c6`,
and the report remained 7 passed, 0 failed, 4 informational. The published
aggregate includes 2,828 Theorem 3, 1,997 R2, and 70 R1 certificates,
1,095 Vanature certificates, 10 Undecided, and 323 finite-box measurements.

Controlled changes to copies of individual archived records were rejected:
case 87 R2 to Theorem 3, case 48 unknown Vanature source, case 87 inserted
finite-box pair, and the original case 0 stale disagreement flag. Removing
all 323 finite-box pairs from an in-memory copy of the results produced an
informational row. All 18 focused regression tests passed. The full Python
suite was started and renewed CI and independent reviews remain required.

The record format does not retain whether each eligible case supplied a
finite certificate box time. Consequently it cannot distinguish an omitted
eligible measurement from a genuine absence without a separate replay or
comparison to the independently reproduced ordered-record digest. A change
from R1 to R2 where both are possible likewise cannot be inferred from the
stored fields alone. A versioned record format with explicit availability
metadata could improve future reporting, but is not introduced here.
The prior database is not a normal resume under the changed source
fingerprint; the read-only audit is solely a check of preserved evidence.
No numerical algorithms or canonical claim statuses changed.
