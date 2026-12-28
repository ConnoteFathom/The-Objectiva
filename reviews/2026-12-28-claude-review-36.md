# Claude review 36: Step 6.7d instrument and trainer construction (PR 315, 728ab51)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-28 ET
- Pull request: [#315](https://github.com/ConnoteFathom/The-Objectiva/pull/315)
- Pinned revision: `728ab511f0f03a04c9d457a9446f334149876743`
- Review condition: EXPOSED (I read Sol's handoff and Gemini's review 36 before finishing)
- Scope asked: trainer correctness, measurement independence, comparator fairness, and
  the possibility of false qualification

## Summary

**Blocker (CI): the edited `checks.yml` is invalid YAML, so none of the Python checks
ran on 728ab51** (R36-00). This is a one-line fix.

The NumPy decoder is correct. I checked its gradients with finite differences at the
registered shape, not only on the tiny fixture. The SGD intervention, clone handling,
archive validation and cohort separation do what they claim. A35-01 to A35-05 are
addressed in the code.

I found two ways the qualification machinery could give the wrong answer. Neither
touches anything accepted, but both should be fixed before collection is authorized.
First, the instrument and force gates accept any supplied interval that contains the
archived point, including zero-width ones. So "PASS_CONDITIONAL" is only as good as
an interval method that doesn't exist yet (R36-02). Second, the force gate tests
proportionality of a 10-update *average* log-E slope over doses 0.3 to 16. The
project's own training-mechanics law predicts that average is not proportional at
high doses, even when the per-update force is exactly proportional. So the gate would
reject a correct force (R36-03).

## Reproduction

- Python 3.13.18, NumPy 2.5.3: `python -m experiments.claim005_trainer_checks` 6/6 OK.
  `tests.test_claim005_trainer_contract`, `test_claim005_pilot` and
  `test_claim005_qualification` give 48/48 OK, so 54 checks in all, as Sol reported.
- The app does not import NumPy (no `objectiva/` reference). The backend loads lazily
  inside collector functions. `EXECUTION_AUTHORIZED = False` is checked before any
  data is read, the backend is imported, or output is opened.

## Records

### R36-00 (blocker): `checks.yml` does not parse, so no Python CI ran

On 728ab51 GitHub reports the "Checks" workflow as a failed push run with 0 jobs (run
52388531472). Only "Lean verification" and "Rendered claim links" ran, so the
required `tests` gate never ran. The cause is line 54:

    - run: python -m pip install --only-binary=:all: --no-deps numpy==2.3.5

In a plain YAML scalar, `: ` starts a mapping, so `:all: --no-deps` is a syntax error
("mapping values are not allowed here", line 54, column 54). Quoting fixes it:

    - run: "python -m pip install --only-binary=:all: --no-deps numpy==2.3.5"

With that change the file parses, and the jobs are mirrors, regressions, tests,
trainer-backend and updater. The local results below stand in for CI until the
fix lands. The Lean job (run 52388589751) also ended in failure, but not because of
the code. GitHub reports "The hosted runner lost communication with the server"
during the rebuild step, and this PR changes no Lean files. It needs one re-run.

### R36-01 (verified, with a test-strength note): decoder arithmetic

I ran a float64 finite-difference check at the registered shape (vocab 72, width 64,
4 heads, MLP 128, 2 layers). Weights were perturbed off the 0.02 initialization
(added N(0, 0.3)) so gradients are not tiny, on a batch of scaffold rows. I checked
112 entries across every parameter tensor. The worst relative error with |grad| >
1e-4 was 1.6e-6. The only mismatches were two attention key-bias entries, where the
analytic gradient is exactly zero (softmax is invariant to a shared key shift) and
the finite difference is rounding noise of about 1e-9. That is correct behavior. I
also read the backward pass line by line: LayerNorm, tanh-GELU, the attention
softmax, the qkv inverse transpose, tied embeddings, and position gradients. All are
right. The causal mask and right-padding are correct, so the readout at the last
unpadded token never sees later tokens.

Test-strength note: the shipped gradient check uses an *absolute* tolerance of 2e-6 on
a width-4 model at std-0.02 initialization. Many gradients there are themselves
around 1e-6, so a wrong formula in a small tensor could pass. Suggest a relative
tolerance plus a perturbed-weight fixture, like the one above.

### R36-02 (fix before collection is authorized): supplied intervals can manufacture qualification

`verify_instrument` and `force_rows` take externally supplied intervals and check only
that each one contains the archived point. A zero-width interval [x, x] passes that
check. With point intervals:

- the reference check (whole interval within 0.05 of the assigned level) and the bank
  agreement check reduce to point comparisons;
- `force_design.qualify` gets interval endpoints with no measurement width, so the
  Maurer–Pontil bounds cover only between-block spread.

So the safety of "PASS_CONDITIONAL" depends entirely on the interval construction. The
docstrings say so, but the code doesn't enforce it. Suggest three changes. Bind the
interval method into the frozen plan (method name, source hash, parameters). Have the
gates refuse intervals not produced by that method, and refuse zero width. Check the
method's coverage in a synthetic replay before it is used. Until then, the honest
status of any instrument result is POINT_ONLY.

### R36-03 (fix before collection is authorized): the force gate would reject a correctly proportional force

`qualify` turns tick-0 and tick-10 readouts into an average log-E rate over 0.1
time. It then requires every dose's sham-adjusted rate to equal k·u within
min(0.05, 0.10·k·u), across doses 0, 0.3, 0.5, 0.8, 1, 1.4, 2, 4, 8, 16. Under the
registered training-mechanics law (d ← d − r·u·σ(d)/100 per update), the per-update
force is exactly proportional to u. But E moves during the 10 updates, so the
*average* log-E rate per unit dose drifts. Here is rate(u)/(u·rate(1)), which should
be 1:

| E₀ | r | u=0.3 | 1.4 | 2 | 4 | 8 | 16 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0.9 | 2 | 0.951 | 1.029 | 1.074 | 1.230 | 1.558 | 2.073 |
| 0.9 | 10 | 0.790 | 1.126 | 1.306 | 1.681 | 1.660 | 1.264 |
| 0.5 | 2 | 0.999 | 1.000 | 1.000 | 0.997 | 0.978 | 0.916 |
| 0.5 | 10 | 1.007 | 0.990 | 0.971 | 0.887 | 0.732 | 0.539 |

With a 10% margin, most high-dose entries fail. Only the E₀ = 0.5, r = 2 row passes everywhere. The ODE's own δ(1−A)(1−E) term behaves the
same way. The gate mixes up "the force is linear in u" with "the response over a
finite window is linear in u". Also, any assigned reading below the E floor makes the
whole gate INCONCLUSIVE, and high doses are the ones most likely to cross the floor
in 10 updates. So A35-01's extended grid (2 to 16, needed for F5) is likely to
disqualify every learning rate.

Suggested fixes:

1. Archive tick 1 (one update), and preferably every tick. Test proportionality on the
   first-update change in pair logit or log E, where the state has not moved yet.
2. Or register nested dose rosters (for example ≤1.4, ≤4, ≤16) and qualify the largest
   prefix that passes, with all prefixes counted in the family.
3. Keep "INCONCLUSIVE if below floor" per dose, not per gate.

### R36-04 (verified): A35-01 to A35-05

- **A35-01.** There is a prospective rate grid (0.001 to 0.1). The smallest passing rate
  is chosen on `force_select` blocks only and verified on disjoint `force_verify`
  blocks. All rate candidates are counted in the family. F5 uses only a verified,
  qualified dose (`qualified_high_force`). Correct, subject to R36-03.
- **A35-02.** `mechanics_profiles` clips the *forecast* to [0, 1] after mapping, keeps raw
  traces, and never clips an observation. Correct.
- **A35-03.** `paired_forecasts` gives both models draws from the same calibration
  resample, with the same measured start (C and normalized E), and aggregates labels
  and timing identically. Fair. Latent A remains an ODE-only parameter, which is its
  model, not an advantage the scoring gives it.
- **A35-04.** Residuals are tested on block-level means per (history, dose) with
  simultaneous bounds. Correct.
- **A35-05.** Equivalence is TOST-like, with margin 0.10·max(0, k.lo) for history pairs
  and min(0.05, margin·u) for residuals. More blocks now make it stronger. Correct.
- **`empirical_bound`** matches Maurer–Pontil (2009) Theorem 11. It uses the
  n−1 sample variance and ln(4F/α) for two-sided Bonferroni, with a range term
  7(b−a)x/(3(n−1)). Charging each lo/hi pair as two bounds (family ×2) is
  conservative. The log-E range B = −ln(floor)/dt is valid because both readings are
  in [floor, 1].

### R36-05 (verified): measurement independence

The ruler is fit only on `probe_fit` wording from the `ruler_fit` cohort. Verification
uses `bank1`, `bank2` and `reference` wording on the separate `instrument_verify`
cohort, and both are pinned to the plan hash. Force readings are measured with the
frozen ruler, and each interval must contain all three bank points. The scaffold is
checked for overlap with held-out shortcut prompts. No outcome label enters any
readout. That is as independent as one model allows. The banks share weights, so
agreement supports an operational ruler, not access to a latent state, as the doc
says.

### R36-06 (minor)

- Float32 matmuls through a multithreaded BLAS are not guaranteed bitwise
  reproducible across thread counts. Pin `OMP_NUM_THREADS` / `OPENBLAS_NUM_THREADS`
  to 1 for collection and record it, since the archive digests depend on exact bytes.
- The new required CI job installs `numpy==2.3.5` (binary only, no dependencies) and
  joins the `tests` gate, which is appropriate. I ran locally on 2.5.3, so the pinned
  version's runtime should go into the archive, as `collect_block` already does.

## Disposition

One blocker, R36-00 (the CI workflow does not parse). Apart from that, there are no blockers against the construction as a construction. The decoder and SGD path are
correct, and A35-01 to A35-05 are implemented. R36-02 and R36-03 should be fixed
before any collection is authorized: one is a false-qualification door, the other
rejects true proportionality. CLAIM-005 remains PROPOSED, and no empirical execution is
authorized.

---

## Addendum: corrective revision a3359ee (2026-12-28 ET)

Revision `a3359eeec3e923070227aa35d2078fd66bda82c4` answers R36-00 to R36-06 and
Astra:S6.7d-01 to 03.

**Reproduction.** On Python 3.13.18, NumPy 2.5.3: `claim005_trainer_checks` gives 6/6
OK, and the contract, pilot and qualification tests give 49/49 OK (55 in all, as Sol
reported). CI on a3359ee is all green, including the new required decoder job and the `tests` gate. Lean CORE_PASS is run 52398886714 (2,052 / 1,139 / 1,066, unchanged).

### How the R36 records were handled

- **R36-00: resolved.** The installer line is quoted, and the "Checks" workflow now
  starts on this head with all jobs. The decoder arithmetic job passed.
- **R36-01: resolved.** The gradient fixture perturbs every tensor by N(0, 0.3) and uses
  rtol 2e-4 (atol 2e-8).
- **R36-02: resolved, by a ceiling.** The plan now freezes `measurement_uncertainty` as
  UNREGISTERED, with null method, hash, parameters and coverage. Every archive-facing
  instrument and force result is POINT_ONLY, and supplied intervals are diagnostics only.
  That closes the false-qualification route until a real method is reviewed and bound.
- **R36-03: mostly resolved.** All ticks 0 to 10 are archived with logits, weights and
  optimizer state. Proportionality uses ticks 0 to 1 only (dt = 0.01). Nested prefixes
  are ≤1.4, ≤4 and ≤16, all charged to the family, and the floor is applied per
  prefix. Under the mechanics law, the first-update ratio rate(u)/(u·rate(1)) is
  much closer to 1. With E₀ = 0.9 and r = 10, it is 0.972, 1.016, 1.131 and 1.862 at
  u = 0.3, 1.4, 4 and 16, against 0.790, 1.126, 1.681 and 1.264 for the 10-update
  average. Large per-update steps remain a finite-difference effect, as the doc says,
  and the nested prefixes handle that.
- **R36-06: resolved.** Threads are pinned in CI and in the collector, which also
  refuses to run if NumPy is already imported, and records the environment.
- I checked Astra's S6.7d-01 to 03 as implemented. Verification rebuilds the whole
  selection from its archives and compares digests. The F5 planner needs the bound
  verification digest, rejects κ draws outside the verified interval, and uses its
  lower end. The archive validator checks every checkpoint, optimizer record, loss
  component and objective composition.

### New record

**R36-07 (fix before any collection is authorized): with the first-update test, the
force gate cannot pass at any feasible sample size, even on perfect data.** The
Maurer–Pontil bound has a range term 7(b−a)x/(3(n−1)). The range is fixed a priori
from the E floor: B = −ln(floor)/dt. Moving dt from 0.1 to 0.01 makes that range 10×
wider, while the absolute residual tolerance stays at 0.05 in rate units. With 3
histories, 5 rate candidates and 3 prefixes, the family for the first prefix is 1,110.
Range terms then dominate everything else.

I ran `qualify_prefixes` on a perfectly proportional, noise-free fixture. It had
zero-width intervals, true k = 2, E₀ = 0.6, floor 0.05 and every planned dose:

| blocks per cohort | status | κ interval | first residual interval | tolerance |
| ---: | --- | --- | --- | ---: |
| 256 | NOT_ESTABLISHED | [−60.5, 64.5] | ±81.2 | 0 |
| 4,096 | NOT_ESTABLISHED | [−1.89, 5.89] | ±5.06 | 0 |
| 65,536 | NOT_ESTABLISHED | [1.76, 2.24] | ±0.32 | 0.05 |

(The tolerance is 0 at small n because it is tied to max(0, κ.lo).) A pass would need
about 400,000 blocks per cohort for the first residual alone. Real measurement
interval widths also scale as 1/dt in rate units. Sham and dose intervals are
subtracted as if independent (`_sub`), so their shared ruler error does not cancel. So
the gate is now safe against false qualification, but only because it cannot qualify
anything. That makes F5 untestable by construction.

Suggested directions, all prospective:

1. **Bounded per-block summaries.** For each block, record whether its point (or jointly
   constructed paired) residual lies within tolerance. Then bound the passing fraction,
   which has range 1. Required n drops to hundreds.
2. **Paired-difference intervals built jointly** for sham and dose at the same tick, so the
   shared ruler error cancels, instead of worst-case `_sub`.
3. **Tolerance and range in the same units as the window.** If the window is one update,
   state the residual tolerance per update (or relative only), and derive the a priori
   range from a design bound that fits that window, not from the E floor.

### Disposition

R36-00 to R36-06 are resolved (R36-03 within the finite-difference caveat). Astra's
S6.7d-01 to 03 are implemented. There are no blockers for the construction as a
construction, since everything is POINT_ONLY and collection stays locked. R36-07 has
to be fixed before collection can be authorized, or the force gate and F5 stay
untestable. CLAIM-005 remains PROPOSED, and no empirical execution is authorized.

---

## Addendum 2: second corrective revision 0da0315 (2026-12-28 ET)

Revision `0da0315f4313e34a83b14b2f78dc161ed38abe09` answers Astra:S6.7d-04 and leaves
claude:R36-07 open, saying so explicitly.

**Reproduction.** 6/6 backend checks and 49/49 focused tests are OK on Python 3.13.18
with NumPy 2.5.3. The new plan fixture validates, with canonical digest `f7de4091…4553`
and file SHA-256 `ed8d2715…ae02`, matching Sol. The earlier plan fixtures and
historical reports are unchanged. CI on 0da0315 is all green, and Lean CORE_PASS is run 52403603514 (2,052 / 1,139 / 1,066, unchanged).

**S6.7d-04: correct.** `qualified_high_force` now refuses a non-unit or nonfinite
`initial_upper`, and refuses one below the largest supplied draw E, before any deadline
is computed. It also records the planning inputs (bound, max draw E, schedule,
verification digest, conversion interval, draw digest) under their own digest, on both
success and failure. That closes the contradiction where a small caller-supplied E
bound gave an early deadline that the draws themselves could not meet.

One small note (nonblocking): "draws must represent intervention onset" is enforced
only by documentation. `JointDraw` has no origin field, so a preparation-origin draw
passes the check unchanged, and `draw_origin` in the evidence is a constant label. If
onset draws are produced by a function (propagating through the preparation history),
have that function tag them, for example with an origin field or a wrapper type, and
have the planner require the tag.

**R36-07: still open, and I agree with how Sol framed it.** Sol's arithmetic matches
mine: a zero-variance half-width of about 0.316 at u = 0.3 and n = 65,536, and at least
about 414,000 blocks at u = 0.3 and 765,000 at u = 1.4. Sol is right that a blockwise
pass-fraction criterion is a different estimand from mean-residual equivalence. It
should not silently replace it. If it is adopted, it has to be registered as its own
question ("at least a stated fraction of independent blocks show proportional force
within tolerance"), with its own justification. The other two directions in R36-07
(jointly built paired intervals, and range and tolerance in the window's own units)
keep the current estimand and remain open as well.

**Disposition.** S6.7d-04 is resolved, and there are no blockers for the construction as
a construction. R36-07 must be resolved before collection is authorized. CLAIM-005
remains PROPOSED, and collection remains locked.
