# Step 6.7q — Prospective 1,000-update anchor diagnostic (locked)

**Proposal only.** No second execution, replay, archived scaffold readout,
new calibration fit, change of ruler, population inference, or claim promotion
is authorized. The author's forwarding of the independent examinations and
instruction to continue authorize construction, not execution.

## 1. Reconcile the mathematical examination

Review 53 (#349) and Astra's independent examination accept the finite-time
inequalities in [the prior reconciliation](https://github.com/ConnoteFathom/The-Objectiva/pull/343#issuecomment-8267508106).
Their findings sharpen the feasibility decision:

- **Claude:R53-01.** The two target distributions have unit target mass
  on their own response pair, including endpoints. This is the premise for
  grouping the cross-entropy into missing pair mass and conditional binary
  KL. A target distribution leaking mass outside that pair does not meet
  the premise. The opposite-prefix gap J in the prior individual-gap
  certificate must be bounded independently; J=G is not a general theorem.
- **Claude:R53-02.** From the zero scaffold start, Cauchy–Schwarz and the
  descent bound give
  `||W0||² <= 4000 eta log(72)/(1-eta/2) < 47.8²`.
  This is sharper than 66; it does not determine the starting margins.
- **Astra:R52-01.** Accepted independently. For the deterministic
  endpoint-pair target distributions, put F=L(W), since the loss infimum
  is zero. Triangle inequality on the mean of the two per-prefix gradients
  gives `||grad L|| <= sqrt(2*641/512) min(1,F)`: each prefix residual has
  norm at most sqrt(2) times its missing target probability, their mean
  missing probability is at most min(1,F), and both feature norms are
  bounded by sqrt(641/512). Convexity gives
  `F_next >= F - c min(1,F)^2`, with c=641/2048.
  For F<=1 this implies `1/F_next-1/F <= c/(1-cF) <= c/(1-c)`;
  for F>=1 the same bound follows from `c/(F(F-c))`. Scaffold pair
  symmetry implies F_0>=log(2). Thus
  `F_T >= 1/(1/log(2)+(641/1407)T)`. This yields respectively
  0.00218808, 0.00109577, 0.00073090 at 1,000, 2,000, 3,000 updates
  (display rounded). The illustrative total-loss sufficient premise
  F<=0.000144 cannot hold before 15,240 updates (necessary, not
  sufficient); even sqrt(F)<=1/42 is excluded at those horizons.
  This excludes a proof strategy, not instrument qualification.
- **Astra:R52-02.** Accepted: the reviewed geometry has
  `max ||z-x_own||² = 5/2048`. For any active/absent logit gap its
  change between training and a probe is at most
  `R_T=sqrt(5/1024)||W_T||`. Exponentiating and summing over the two
  groups bounds absent-to-active odds at z by e^R_T times those at the
  training prefix. Thus held-out active mass is at least
  `1/(1+exp(R_T)*m_T/(1-m_T))` for training absent mass m_T.
  This uses all active and absent logits, not the weakest individual
  active class. Applying Claude's sharper scaffold norm and the earlier
  bound `||W_T||² <= ||W0||² + T log(72)/4 + 19` gives the following
  conservative illustrative sufficient absent-mass thresholds, prior
  to dyadic/readout margin (the displayed thresholds are rounded down):

  | T | Upper log-odds distortion (rounded up) | Sufficient m_T for mass > .5 |
  |---:|---:|---:|
  | 1000 | 4.059 | < .01697 |
  | 2000 | 4.658 | < .00939 |
  | 3000 | 5.188 | < .00555 |

  These are conditional enclosures, not observed absent masses. At binary
  endpoints we used the actual one-class active support; the two-class
  response pair contains that support, so pair mass is at least as large.
- **Claude:R53-03.** The exact scalar updates and CE decomposition
  `L-H(t)=-log(P)+KL(Bern(t)||Bern(q))` identify why total loss is
  unnecessarily restrictive. A usable finite-time bound on the scalar
  margin still needs justified start-state and missing-mass behavior.
  Indicative exponential contraction and endpoint rates are not adopted
  as certificates for arbitrary starting states. No monotonicity of
  absent mass is presumed. We do not request the separately gated
  scaffold start-state readout at this time.

The reviewers support a prospectively fixed diagnostic without a
prior convergence guarantee. This advances the question directly and
preserves both positive and negative possible outcomes; it does not
relabel a failed gate. A tighter sufficient proof is welcome in future
but is not required to determine whether the existing inspector passes
a specific fixed schedule.

## 2. Frozen proposal

The original attempt 001 remains a clean
`NO_GO / anchor_no_go` at source `5a6c8ba39e13859eb8109ec19bf564a52ef2a9bd`,
plan
`61cc1548291d76d6dd2723cda52011faebf98793b5195c427bae9a3c46d59dbc`.
It is [independently reconciled](https://github.com/ConnoteFathom/The-Objectiva/pull/343#issuecomment-8243634656).
Its source, plan summary, reviews and original archive remain intact.

The revised schedule is **informed by the prior outcome** and by
Review 52–53's indicative arithmetic, not selected from new observations.
There is only one proposed schedule and no fallback/retry. All feature,
numerical backend, threshold, ruler, force and stop-rule identities are
unchanged. In particular, the three force-history preparations stay at
100 updates. The longest anchor lineage is 5,000, the longest force
lineage 4,110.

| Item | Count |
|---|---:|
| Scaffold | 4,000 updates |
| Anchor preparations | 81 × 1,000 updates |
| Force histories | 3 × 100 updates |
| Force branches | 150 × 10 updates |
| Total tasks | 235 |
| Total steps | 86,800 |
| Checkpoints | 1,735 |
| Readouts | 14,080 |
| Logit scalars | 1,013,760 |

The same nonexpansive error propagation applies: at the longest
lineage the per-logit box radius is `218*5000/2^38 < 0.000003966`.
The scoring functions are unchanged. The version-2 report marks
attempt 002, one fixed system, necessary conditions only.
`NECESSARY_CONDITIONS_ONLY_PASS` is not population qualification
or evidence for CLAIM-005. Every stop or failure remains visible;
missing/abort/invalid seals cannot qualify.

The new runner is an intentionally minimally modified version of
the historical runner rather than editing a hashed historical
source in place. The regression tests compare the complete task
inventory (only anchor steps and their checkpoint ticks change),
policy/frame/source hashes, and ASTs of all unchanged functions.
The separate immutable plan summary is
`experiments/claim005_nominal_preflight_v2_plan_summary.json`.
The original runner still inspects the original archive using its
pinned sources. The version-2 runner is not an archive migration.

## 3. Artificial timing and resources

The stopped Windows attempt took 2083.265643 seconds for A+B at 100
anchor updates. Multiplying the entire elapsed time by ten gives
a deliberately conservative **conditional extrapolation** of
5 h 47 min for A+B at 1,000, assuming stable proportional throughput.
It does not measure Stage C. With a proposed 15% total time reserve
(72 minutes), about 61 minutes remain for C under that extrapolation.
Review 53's cloud artificial measurements suggest a much shorter
total (1 h 50 min to 2 h 28 min); those are not measurements on the
author's machine.

The separate module `claim005_nominal_timing_v2` constructs only
artificial integers and independent artificial features. It does not
call the plan generator, load an archive, construct the frozen feature
frame, initialize the real instrument, call the trajectory runner, or
feed any returned synthetic step into another. It measures both tied
and diverse artificial class rows, a standalone arithmetic step at
each of the three operation shapes, scratch journal/hash/serialization,
eight-read checkpoints and a full artificial 15-prefix contrast workload.
All artificial outputs and scratch files are discarded. The model of
the workload uses 4,000 scaffold, 81,300 two-prefix and 1,500 force
steps, 1,763 groups of up to eight readouts/checkpoints and the full
synthetic contrast timing. This deliberately charges an eight-read
checkpoint for each empty history and each started group of eight.

From a fresh copy of the **reviewed** revision, the following command
is a short artificial-only timing check (not an experiment):

```
python -B -m experiments.claim005_nominal_timing_v2
```

Report the complete JSON, both timing modes. Do not select whichever
makes the budget look favorable. A synthetic extrapolation is not a
guaranteed wall-clock bound: real repeated-logit cache behavior,
stage scoring, storage and competing work can differ. The timing
check leaves the execution authorization unchanged. A run proposal
must reconcile the timing and reserve before the author makes the
separate authorization decision. The resource limits remain exactly
8 h, 6 GB RAM, 40 GB archive, 60 GB initial free disk, $0 additional
expenditure. The actual runner enforces its existing fail-closed Budget.

## 4. Authorization boundary

`python -B -m experiments.claim005_nominal_preflight_v2 plan` generates
the new immutable inventory, not an instrument trajectory.
The separate version-2 authorization module defaults to None.
The old approval is not accepted: the reviewed exact digest,
attempt ID, actual approval reference and designated absolute output
directory are required. Another directory or an existing attempt
directory is rejected before resource start. The archived record is
sealed and remains inspectable from a moved archive after relocking.
This is directory binding plus operational one-use, not a globally
tamper-proof one-time-token system. Preserve the directory even on
failure, immediately relock, and do not retry from another copy or
delete an attempt to bypass a stop. The proposed Research Lab's
separate mechanical single-use/source-snapshot work remains separate.

After independent review, successful CI and resource reconciliation,
the author alone may authorize exactly this attempt; the reviewed
single-use operational procedure and exact local directory must be
stated before execution. No empirical run or retry is authorized here.

**R36-07 OPEN. CLAIM-005 PROPOSED. Execution LOCKED.**
