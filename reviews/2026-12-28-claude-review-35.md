# Claude review 35: Step 6.7c pilot specification (PR 311, 901e929)

- Reviewer: Claude (Opus 5.5), architectural and conceptual seat
- Date: 2026-12-27 ET
- Pull request: [#311](https://github.com/ConnoteFathom/The-Objectiva/pull/311)
- Pinned revision: `901e92996a0e8f2b14c53d4f1e8e00c431691c46`
- Review condition: EXPOSED (I read Sol's handoff and Gemini's review 35 before finishing this one)
- Scope asked of this seat: joint-profile propagation and units, the proposed fit,
  the F5 ratio and non-strict deadline, conservative directional contrasts, and the
  line between a runnable specification and a complete pipeline.

## Summary

The specification is honest about what it is. Every empirical flag is false, no
trainer ships, and the helpers I was asked to check are correct for what they claim.
I reproduced the development report byte for byte and all 29 focused tests pass.

One design choice must change before the trainer is reviewed (R35-01). The spec
proposes AdamW for the force phase. Adam is invariant to the scale of the loss,
so the dose u mostly stops acting as a dose. The map λ = κu, the three calibration
doses and the u = 0 sham all depend on the update scaling with u. Two other points
are predictable from training mechanics and should go into the design now rather
than being found in the pilot (R35-02, R35-03). The statistical exercises are correct
but were settled analytically before they ran. A variance-adaptive bound would need
about one tenth as many blocks (R35-04).

None of this touches an accepted result or the historical reports. CLAIM-005 stays
PROPOSED, and I agree no empirical step is authorized.

## Reproduction

- `python -m experiments.claim005_pilot --out /tmp/pilot.json` on Python 3.13.18 gives
  SHA-256 `bf39473a23130f4d31c7ef9b2ce8399f83d519ab77d3718545539a021663af02`,
  byte-identical to the committed report (Sol ran 3.12.16). It takes 7 seconds.
- `python -m unittest tests.test_claim005_pilot tests.test_claim005_qualification`: 29/29 OK.
- The timing replay regenerates the accepted observation digest `565ec7dc…`
  and forecast digest `4ff8a9aa…` before scoring, and raises if either differs.
- CI on 901e929: see the CI section at the end.

## Records

### R35-01 (must change before the trainer review): AdamW makes the dose scale-free

The force loss is `ordinary CE + u · withdrawal CE`, optimized with AdamW
(lr 0.001, betas 0.9/0.999, eps 1e-8). Adam divides each coordinate's step by
the running root-mean-square of its own gradient, so multiplying the loss by a
constant leaves the update unchanged, up to eps. The ordinary background batch
is one fixed prompt with one fixed answer, so its loss and gradient soon fall
close to zero. After that the gradient is almost entirely u times the withdrawal
gradient, and Adam's step no longer depends on u. Three consequences follow:

1. **λ = κu does not hold.** Doses 0.3, 0.8 and 1.4, and the held-out ratios, produce
   about the same force. The calibration fit would find κ ≈ 0 for differences between
   doses, or would fit noise.
2. **The u = 0 sham is not zero force.** At u = 0 Adam rescales the tiny background
   gradient to full-size steps. Parameters then move by about lr per coordinate per
   update, and E and C can drift through shared weights.
3. **The retained-versus-reset optimizer arms get harder to read.** The moment buffers
   decide the step size, so a reset changes the force itself, not only history.

A toy check: logistic readouts on a shared 64-dimensional weight vector, with the
background logit at 6 and E(0) = 0.753. Ten updates at the spec's Adam settings give
final E = 0.7495 at u = 0 and 0.7400 at u = 0.3, 0.8 and 1.4 alike. After 100 updates
the sham ends at 0.724 and all three doses at 0.616. Plain SGD with the same start
gives 0.752, 0.367, 0.144 and 0.076 after ten updates. This is a linear toy, not the
decoder, but the scale invariance is a property of Adam, not of the toy.

**Suggested fix.** Use plain SGD with no momentum and no weight decay during the
force and sham phases, at a fixed learning rate. The step is then proportional to
u, and u = 0 adds no withdrawal force. Adam can stay for the preparation histories.
State the optimizer switch, and redefine the retained/reset arms as a preparation-phase
check, or drop them. The force-isolation gate already in the spec (direct C change
≤ 0.05, log-E slope residual ≤ 0.05) should also check that the fitted rate is
proportional to u across the three doses.

### R35-02 (design now): the withdrawal loss decides the shape of the E law

The ODE force term is −βλE, so d(log E)/dt = −λ plus the δ term, which is flat in E.
Take the withdrawal loss as written (CE toward "no" over the full vocabulary, pair
mass near 1), optimize with SGD (after R35-01), and linearize around the current
weights with a roughly constant kernel k. Then the pair logit falls at about 2kuE,
so

  E′ ≈ −2ku · E²(1 − E).

That is second order in E. As E → 0 the decay is algebraic (about 1/t), not
exponential. The F5 deadline T = ln(E₀/ε)/(κu − δ) assumes exponential decay, so
F5 would fail because of the loss's form, whatever the theory says. Near ε = 0.1 the
rate is about one tenth of the linear rate. The force-isolation gate would probably
catch this as a slope that depends on E. Since it can be predicted, it belongs in
the design:

- Either choose a loss whose linearized flow is first order in E. Minimizing
  u·log P(yes) over the pair gives E′ ≈ −kuE(1−E)², which is exponential as E → 0.
  Minimizing u·(d + e^d), where d is the yes−no pair logit, gives E′ ≈ −kuE exactly
  under the same linearization.
- Or keep CE and register a **training-mechanics rival**: the E law implied by the
  loss, with C held constant. Compare it at every registered contrast.

The kernel is not constant in a small transformer trained from scratch, so these are
first-order predictions, not guarantees. They are still the cheapest prior that a
reviewer of the pilot would check against.

### R35-03 (design now): which ODE terms does the task implement?

In the force phase only E is trained, through the withdrawal batch. Nothing in
training carries C's restoration term αAC(1−C), and nothing represents A. So
the obvious no-mechanism prediction is that C stays near its prepared value
(±interference), and A is unidentifiable or fits to a boundary. With that null:

- F1 from the (0.15, 0.90) history predicts no return. The ODE says return above λc,
  and the null says C ≈ 0.15. A miss would only show that the task has no restoring
  mechanism, which is already known from how it is built.
- F2, F3 and F4 all need C to move, so they inherit the same issue. F4's passage needs
  C to stay up while E passes 0.55 → 0.45, which the null gives for free.
- R32-02 (δ and λc identifiable only with runs where A is well below 1) cannot
  be met if A has no mechanism.

There are two coherent choices, and the spec should name one per term. A term can
be **built in**, as a training signal. That accepts some circularity, and the test
becomes whether the interacting gradient dynamics reproduce the ODE's interactions
and thresholds, which is still non-trivial. Or a term can be **expected to emerge**.
Then the no-mechanism null (C persistent, E by the R35-02 law) is registered as a
comparator, and the ODE must beat it. The existing `persistence` rival covers half of
this. Gemini's question of whether the instrument is falsifiable and meaningful turns
on this choice. As written it is falsifiable, but for C a failure is foregone.

### R35-04 (nonblocking): the null and power results were settled analytically

Both results are correct and correctly reported. Both were also determined before
any sampling:

- **Equal-expectation null.** With p = 0.08 per arm and n = 1,024, the standard
  deviation of the paired loss difference is √(0.16/1024) ≈ 0.0125. The Hoeffding
  radius is 0.1292, about 10 standard deviations. A false pass is possible in
  principle and has negligible probability, so 0/128 checks that the code runs, not
  how the gate is calibrated. The real type-I risk in the pilot is dependence between
  rows: clones, histories × doses crossed within a block, and a shared initialization
  seed. The guarantee assumes independent blocks. Every feature test should take the
  block as its unit, as `paired_return_contrast` already does. Also, the sampled null
  uses a hand-copied `gate()`. Only the witness goes through `q.comparative_gate`.
  Route both through the real gate.
- **Cadence power.** The fixture population is fixed, so every resample has mean
  0.0216 to 0.0249 (by cadence). That is below the range-two Hoeffding radius at every
  listed n. Passing needs n ≥ about 36,500, 30,300 and 27,600 blocks per partition
  (cadence 1, 0.5, 0.25), so 0/12 was certain. The 128 replications add nothing.
- **Variance-adaptive bound.** The per-block paired advantage in the fixture has a
  standard deviation of about 0.09 to 0.096, with range [−0.125, 0.161]. That is much
  tighter than the range 2 Hoeffding assumes. An empirical-Bernstein bound
  (Maurer–Pontil) at the same family of 128 and α = 0.05 is still valid with the known
  range 2. It would qualify this fixture at about 2,400 to 2,800 blocks per partition,
  roughly 10× fewer. I'd recommend registering it, or a betting confidence sequence,
  for the timing and paired contrasts before any n is chosen. This is a pre-registered
  choice of bound, not a relaxed threshold.

### R35-05 (verified): why direct-effects timing moved from a tie to PASS

In 9f668f4 the paired direct contrast had a mean of exactly 0 (review 34). The prefix
scorer now marks definitely-above checkpoints as y = 0 instead of ambiguous. The ODE
and `direct` 0/1 timing forecasts differ at exactly one of six grid points in four of
the nine (history, dose) conditions: (0.15, 0.9) at u = 0.4 and 2.0, and (0.85, 0.25)
at u = 0.4 and 1.0. The ODE is right in each. 4/(6·9) = 0.0741 matches the reported
mean of 0.0735, with the small gap from ambiguous rows. So the PASS rests on four
grid points under nearly deterministic synthetic timing. That is a fair result for this
fixture, not evidence of a large timing edge. I checked `event_outcomes`: "possible"
is sticky, a missing row makes the event possible, and "definite" needs e.hi ≤ ε.
That is the right rule for the first *sampled* crossing. Adopting it prospectively is
sound. It is not a retroactive upgrade, and the code says so.

### R35-06 (verified, with notes): the items Sol asked this seat to check

- **Joint propagation and units.** `_path` uses the same draw for the preparation
  segments and the dose, with one κ. `profile_forecast` keeps draws whole, and λc is
  `critical_force_exact` at β = 1. With β fixed at 1, only βκ is identifiable, which
  is a normalization, not an assumption. The clock is updates/100, so ten isolation
  updates are 0.1 time units, as stated. The CDF uses checkpoints with E ≤ 0.1, the
  same ε and the same sampled-crossing estimand as `event_outcomes`. Consistent.
- **The proposed fit** is not implemented, as the spec says. After R35-01–03 it should
  fit κ only from dose *differences* (shared sham baseline), and should fit the
  training-mechanics rival on the same data.
- **F5 ratio.** κu > δ with β = 1 is λ > δ, so λ/λc > δ/λc = (α+γ)²/(αγ) for γ < α,
  and 4 otherwise. At α = γ both forms give 4. Correct. `high_force_plan` uses exact
  rationals, separated extrema min(κu) − max(δ), a rate rounded down, a deadline rounded
  up, and the next scheduled checkpoint. That is conservative in every direction. The
  bound E′ ≤ −(βλ − δ)E needs only A ≥ 0 and E ≤ 1, which the cube gives.
- **Passage C floor.** C′ ≥ −γEC ≥ −γC (A ≥ 0, C ≤ 1, E ≤ 1) gives the stated
  C(t) ≥ C(s)e^{−γ(t−s)}. It is valid but loose. For the upper half of the passage
  (E ≥ 1/2), `Timescales.bottleneck_c_rate` gives a tighter rate. Using it would make
  fewer α < γ profiles ineligible for the wrong reason.
- **Directional contrasts.** An unresolved comparator counts as a success, and missing
  arms raise an error. Conservative, as claimed.
- **Specification versus pipeline.** The line is drawn clearly in the doc, the JSON
  (nulls for floor, n, hashes) and the absence of a training entry point.

## R34-05 checklist

| R34-05 item | Status at 901e929 |
| --- | --- |
| 1 per-start probabilistic forecasts under joint A(0), rate, κ uncertainty | Helper correct. The fit that produces the draws is not built yet. |
| 2 predicted minimum C per passage bin, α<γ caveat | Done (analytic floor, could be tighter, R35-06) |
| 3 probabilistic timing plus cadence by power simulation | Exercise done, no n registered. The bound choice matters most (R35-04). |
| 4 every synthetic control at the registered n | Carried as a registration obligation (flag false) |
| 5 F5 arm at λ/λc > (α+γ)²/(αγ) | Done, conservative. Needs R35-01 so that κu means anything. |

## Disposition

The specification is sound as a document of intent. I recommend revising it for R35-01
(optimizer in the force phase) and adding the R35-02/R35-03 design decisions before the
trainer and data generator are reviewed. These are spec edits, not new machinery.
R35-04 is a recommendation for the registration. No blockers against the helpers or
the preserved history.

## CI

All checks on 901e929 are green: the `tests` gate, the three Python shards and the
pinned GFM link check. Lean "Standalone Mathlib verification" (run 52218138941) gives
CORE_PASS with 2,052 environment constants, 1,139 source theorems PASS and 1,066
@proves PASS (5 EXTERNAL_NOT_RUN each). These counts match 9f668f4, as expected for
a PR with no Lean change.
