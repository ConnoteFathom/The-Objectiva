# Step 5.2 — historical numerical rerun

**Status: IN PROGRESS — draft, not final acceptance.** December 25, 2026.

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
fingerprint mismatch requires a fresh database. An interruption does not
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

## Initial full-scale comparison (not a complete rerun)

| Group | October record | Step 5.2 initial result |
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
| Boundary | 485 placements, 0 disagreements | Pending |
| Main | 6000 outcomes and certificates | Pending, checkpointed |

The October endpoint replay completed all 6,000 cases with 4,895 Asis, 1,099 Vanature, and 6 Eclipse, reproducing the historical aggregate. Paired comparison against the current main run awaits completion.

The equality of reported summaries is not equality of all underlying results.
The outstanding main and boundary results must be recorded and reviewed
before any full historical-rerun acceptance. The historical qualification stays
in place. Explicitly distinguish numerical evidence, formal theorem statements,
and empirical evidence; none of these reruns provides empirical validation.

