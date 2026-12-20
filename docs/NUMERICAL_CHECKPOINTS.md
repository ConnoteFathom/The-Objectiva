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
clock when it extends a run; its existing approximate equilibrium stopping
criterion is not a proof of convergence.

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

No claim about the correctness of the language reader, end-state classifier,
different numerical tolerances, stability flags near a threshold, or
general moving-force proofs follows from this correction.

## Regression evidence

`python -m unittest -v tests.test_checkpoints` tests the original
uninterrupted/restarted discrepancy, JSON round trip, exact zero faces,
log E preservation, accepted-time reporting, linked/rival/shared-restoration
paths, deliberate release and selective record updates. The test also
checks that the direct solver refuses an unrepresentable positive C at a
mode change. Independent review and the full Python suite remain separate
checks.
