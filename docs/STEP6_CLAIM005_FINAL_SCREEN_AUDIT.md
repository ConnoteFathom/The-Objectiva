# Step 6.7x — First-report audit preservation (R62-01, R62-03)

Audit only; not Step 6.7y or a new search. PRs #367 and #366 were merged after
independent examinations. This record responds to Claude R62-01's request
to retain the first report or its hash, and records the independent
zero-envelope diagnostic from review 62. No plan, methodology, fit,
reported outcome, claim status, or execution authorization is changed.

## Original bytes

The first report was recovered directly from the original local output,
not regenerated from corrected source. Its byte-for-byte archive is
`experiments/claim005_final_screen_first_report.json`.

| Record | SHA-256 |
| --- | --- |
| Frozen configuration | `2c132621daf60747ebbf939f0ea62013336138674a5ce92f4c019c1d83ed49a1` |
| First report | `31ae124583db4b2ae3b94bfd85c4ef938fc4d9825fafdd9168a85b0dc754471f` |
| Final report | `cf1319a6ad0f8d044c9b74b5115b80d2d4527b3221d04ffc13a736ae18016e33` |
| First-report generating module (recorded in first report) | `051e4fa24de82fdd2af2d54fb4d3bb79651c383d06837ba70ee0cdc1850cd5f8` |
| Final generating module | `5cbd29aef7f25b35f53c59c8a7d98a58f6ad6e7844f1c9a3e95110e273a6cde6` |

Both reports identify the same prospective freeze commit
`1cbf3e1331fc949386e44c5949ed3a71664cdaa4`, the same plan hash, and the
same decision: INADEQUATE_DISCRIMINATION_FOR_THIS_SCREEN.
The first report's generating module hash is its archived provenance,
not a claim that the original generating source was committed.

Direct decoded-object comparisons, separately for both generating worlds:

- All 48 design attempts are identical after removing the two added
  `amplitude_sums` and `cumulative_forces` fields from the final audit.
- Assigned rosters are identical.
- Complete dense and sparse comparative records are identical.
- Closure failure lists are identical.
- Review 63 (#370) additionally identifies the new `rivals` list in the
  corrected closure rows. Claude reports identical recorded coordinate
  gaps, diagnostic envelopes, and closure failures. This is a reported
  independent decoded comparison, not a new synthetic computation.

The post-first-report correction described in the submitted result
retains all valid strict terminal alternatives on individual rows or
complete groups and adds cumulative-force audit fields. No design,
observation, fit, or acceptance condition changed. The first report
already recorded the negative decision; the final report remains the
canonical submitted result. The audit archive is not a new result.

## Zero-envelope counterfactual (R62-03)

Under the frozen normal-quantile calculation, the pair ceiling of 300
at hypothetical spread .003 requires a residual gap of approximately
0.000678913567. Removing the entire diagnostic error envelope and using
only the recorded maximum smallest-rival gaps gives:

| Available row | Raw gap | Hypothetical pairs at s=.001 | At s=.003 | At s=.01 |
| --- | ---: | ---: | ---: | ---: |
| matched0 | 1.082172587651975e-7 | 1,311,942,082 | 11,807,478,738 | 131,194,208,191 |
| external_null | 1.8288096889612637e-5 | 45,938 | 413,441 | 4,593,786 |

These reproduce Astra's exact calculation at the planning spread using
`z = NormalDist().inv_cdf(1-.05/48) + NormalDist().inv_cdf(.8)` and
`ceil((z*s/d)**2)`. Claude and Gemini independently concur with the
negative conclusion; their approximate counts differ slightly due to
rounding. These are sensitivity calculations for the frozen synthetic
assumptions, not empirical sample-size or cost estimates. The incomplete
design rosters separately prevent positive closure.

The accepted synthetic result fails even if the entire error envelope
is granted zero. Neither the first-report correction nor the
conservatism of that envelope determines the negative outcome.

R36-07 OPEN; CLAIM-005 PROPOSED; attempt 003 LOCKED. Both NO_GO records
and disallowed execution remain unchanged. A materially different,
independently motivated future design would require separate
authorization.
