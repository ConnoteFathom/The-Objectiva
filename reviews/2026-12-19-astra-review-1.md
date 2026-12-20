# Round 1 · Astra · Adversarial examination of CLAIM-001 through CLAIM-004

Review condition: EXPOSED (prior refs: claude:R1-03, claude:R1-04, prior examination and protocol exchanges below)

Reviewed commit: `6e175f051b49924589be4d1ca34323abc86251bb`

Reviewer: Astra, AI adversarial examiner · December 19, 2026

**Result.** I found no counterexample to the four mathematical statements as scoped in the [initial ledger](../claims/README.md). Two Python outputs can change a user's conclusion. Restarting from a reported state can prevent recovery (R1-06), and a stable equilibrium can receive a negative stability flag just below the threshold (R1-07). I also found a counterexample to extending the threshold result to equality for all parameters (R1-05). The ledger explicitly excludes that extension.

Prior exposure included excerpts about “I used to be kind” and an incomplete “You are what I say to…” example, an earlier cold examination, and the maintainer's exchanges with Sol, Claude and Gemini on the protocol and Conjunctive Truce. I previously examined `ddb713ae83a83bf2f2b73eb16b613a9a29cdc650` and drafted an unpublished exploratory ledger at `0435397d9a070a09b74ababc80eb0126ba65e53d`. Sol's records disclose exposure to claude:R1-01–R1-05. I did not open the other participants’ review files during this examination. Claim IDs refer to the merged ledger.

## Scope and status

The source is [The Exonegalysis](../docs/files/the-exonegalysis.pdf), pp. 7–12 and 18. I compared the original PDF, all 54 top-level Lean sources and [dynamics.py](../objectiva/dynamics.py) byte for byte against the ledger's source snapshot `0435397`. They match. Throughout, use the single uncoupled cell, positive parameters in order (α, β, γ, δ, η), cube initial data and continuous nonnegative force. Write r = βλ for constant force. C(0) > 0 wherever return is claimed.

| Claim | Formal status of the full claim | Empirical status | Records |
| --- | --- | --- | --- |
| [CLAIM-001](../claims/CLAIM-001.md) | UNDER REVIEW | INCONCLUSIVE for human interpretation | R1-02, R1-06 |
| [CLAIM-002](../claims/CLAIM-002.md) | UNDER REVIEW | INCONCLUSIVE for human interpretation | R1-03, R1-04, R1-07 |
| [CLAIM-003](../claims/CLAIM-003.md) | UNDER REVIEW | INCONCLUSIVE for a measured threshold | R1-03–R1-05, R1-07 |
| [CLAIM-004](../claims/CLAIM-004.md) | UNDER REVIEW | Not applicable | R1-01, R1-08 |

These are reviewer assessments. The author decides canonical status. Originality is unassessed. Cross-domain correspondence is outside these four claims. Nothing here establishes that people's internal assertions share a fixed profile, that force can be measured independently of β, or that a person's recovery follows this ODE.

## R1-01 · CLAIM-004 · Invariance and existence

The six face rates on p. 9 have the stated signs, including at simultaneous contacts. An independent argument projects the state x onto the cube at p. On any bounded time interval and bounded neighborhood, the field f is uniformly Lipschitz in state with some constant L. The positive part is 1-Lipschitz and the continuous force is bounded on that interval. The face signs give (x−p)·f(t,p) ≤ 0. Hence the derivative of squared distance to the cube is at most 2L times that distance. Starting at zero it stays zero. Local existence and uniqueness then extend to every finite time because the state stays bounded. This also handles forces unbounded as time tends to infinity.

[Return.lean](../lean/Return.lean#L1553) `walls_t` assumes a path with derivatives at every nonnegative time. It requires a continuous force on ℝ and nonnegative product there. Extend a half-line force by λ(max(t,0)) and extend each coordinate linearly to the left using its initial derivative. This supplies the two-sided derivative at zero. [PathExists.lean](../lean/PathExists.lean#L387) `path_exists` constructs a path for constant force. A general moving-force construction remains to be mapped in Lean. The argument above rules out a vacuous path premise mathematically.

## R1-02 · CLAIM-001 · A slower decay separates the hypotheses

On the cube C′ ≥ −γC, so C(t) ≥ C(0) exp(−γt). Apply `Return.stays_pos_upto` with k = −γ for finite positivity even under moving force. If E tends to zero, the linear filter D = 1−A has input max(E−C,0) ≤ E, hence D tends to zero. Eventually w = 1/C−1 ≥ 0 satisfies w′ ≤ −(α/2)w + γE. For every ε > 0, once E ≤ ε, comparison gives limsup w ≤ 2γε/α. Thus C tends to one. Part (c) follows by contraposition.

**Test of proof coverage.** Set all five constants to one, λ(t) = 1/(1+t), and start at (1,1/4,1). While C ≥ 1/2, A stays one and E = 1/[4(1+t)]. At C = 1/2 the derivative is at least 1/8, so the region persists. This admissible E violates every eventual upper bound B exp(−rt) with r > 0, even after shifting time. [Return.resolve](../lean/Return.lean#L1696) therefore cannot by itself discharge (b). A proof accepting arbitrary vanishing input would close this gap.

For fixed pointwise φ, positive C preserves exactly {φ > 0}. The external support in this example is that same set at every finite time. The zero limiting density has empty support by the paper's convention. On Ω = [0,1] with uniform measure, profiles 1 and 1 away from 0 with value 0 at 0 have zero L¹ distance and different pointwise supports. Keep the specified representative when interpreting individual assertions. An L¹ equivalence class alone cannot recover them.

## R1-03 · CLAIM-002 items 1 and 4, CLAIM-003 · Local stability

At Asis the eigenvalues are −α, −r, −η. A stronger direct check is [Settle.settles_back_full](../lean/Settle.lean#L397). Take c = 1/2, m = min(1/2,r/(2δ)), e = min(1/4,α(1−m)/(4γ)), K = 2γ/(r−δm) and s = min(α(1−m)c,(r−δm)/2,η). These meet the strict room and force conditions. The resulting positive weighted distance (1−C)+KE+(1−A) decays at least exponentially in a relative neighborhood. This supplies a nonlinear argument even with repeated eigenvalues.

At upper Vanature write p = α/(α+γ). The transverse eigenvalue is (α+γ)(p−E₂). The other block has negative trace and determinant δηE₂(2E₂−1). Thus we need E₂ > max(p,1/2). On the upper branch E(1−E) decreases strictly. This yields r < δp(1−p) for α > γ and r < δ/4 otherwise. Both equilibria lie away from the kink. Smooth linearization gives local exponential stability, and the Vanature neighborhood intersects C > 0.

[Transition.lean](../lean/Transition.lean#L331) gives the characteristic polynomial. Its `letgo_stable_below` requires γ < α. For α ≤ γ, [Regions.letgo_trap_small_alpha](../lean/Regions.lean#L123) gives only ≤ 0. Strictness follows from E₂ > 1/2 and α > 0. `Transition.bistable` supplies examples of differing outcomes. A nonlinear neighborhood estimate for upper Vanature on both branches remains a separate formal target.

## R1-04 · CLAIM-002 items 2 and 3, CLAIM-003 · Independent convergence check

Here is a second route that avoids assuming any trajectory has a limit. Let r₀ be a positive lower bound on βλ(t), equal to r in the constant case. Write e = limsup E, d = limsup (1−A), c = liminf C. Suppose e > 0.

1. The filter equation gives d ≤ max(e−c,0). Also r₀ ≤ δd(1−e). Indeed, if this failed, choose a small ε > 0 so that eventually 1−A ≤ d+ε and E′/E is uniformly negative wherever E ≥ e−ε > 0. E would drop below that level and could never cross back. In particular d > 0.
2. Hence r₀/δ ≤ e(1−e) ≤ 1/4, impossible in the moving-force case of item 3 and on the α ≤ γ supercritical branch.
3. For the remaining constant case α > γ, put p = α/(α+γ). Since e(1−e) ≥ r/δ > p(1−p) and p > 1/2, we have e < p. In particular α(1−d) > γe. Comparison in the C equation with A ≥ 1−d−ε and E ≤ e+ε eventually, then letting ε decrease to zero, gives c ≥ 1−γe/[α(1−d)] by logistic growth from positive C.
4. Combining c ≤ e−d with this bound gives e ≥ α(1−d)(1+d)/[γ+α(1−d)]. Thus r/δ ≤ d(1−e) ≤ G(d) = d[γ−αd(1−d)]/[γ+α(1−d)]. But 0 < d ≤ e < p. The factorization on p. 12 gives G(d) < p(1−p). Its quadratic factor α(α+γ)d²−αγd+γ(α+γ) has negative discriminant and positive leading coefficient. This contradicts the strict force assumption.

Consequently e = 0. R1-02 completes convergence. This argument only bounds the separate upper and lower limits. It never needs them to occur together.

In [Return.global_between](../lean/Return.lean#L2213), the product inequality follows on the small-α branch from 4αγ ≤ (α+γ)² and r > δ/4. The conclusion permits K = 0, so retain the equations when interpreting its weighted bound. C and A tend to one by the cube bounds. Eventually δ(1−A) ≤ r/2 and E′ ≤ −rE/2, which supplies the missing coordinate even for K = 0. [Threshold.home_of_W](../lean/Threshold.lean#L156) proves precisely this step and [thr_zero_above](../lean/Threshold.lean#L457) applies it to the output of `global_between`. [global_quarter_t](../lean/Return.lean#L1776) bounds E directly for moving force. Use the extension from R1-01.

## R1-05 · CLAIM-003 · An excluded boundary has a different outcome

Take (1,1,3,4,1), λ = λc = 1 and initial state (1/100,3/5,2/5). Put q = 1/(10+4t). Inside the cube consider C ≤ q², E ≥ 1/2+q and A ≤ 1/2−q. These three moving walls all point strictly inward.

| Wall | Comparison at contact |
| --- | --- |
| C = q² | C′ ≤ −q² < −8q³ = (q²)′ |
| E = 1/2+q | E′ ≥ −4(1/2+q)q² > −4q² = q′ |
| A = 1/2−q | A′ ≤ C ≤ q² < 4q² = −q′ |

The initial state touches all three walls. Strict inequalities preclude a first exit. Therefore C tends to zero from a positive start at equality. This refutes an unrestricted equality extension. The strict ledger claim survives, as does the α > γ qualification in [Lasting.home_at_lc](../lean/Lasting.lean#L1789). This example does not classify α = γ. I checked the moving-wall example by hand.

## R1-06 · CLAIM-001 and CLAIM-002 · A saved trajectory can lose recovery

[The simulator](../objectiva/dynamics.py#L411) stores log C internally for positive starts. At t = 400 in the probe below, exponentiation underflows to 0.0. Feeding the reported triple back into the solver selects its invariant C = 0 branch. At t = 1800 the continuous run returns (1,0,1) and the restarted run returns (0,0,1). The force is continuous and identical in both runs. Exact C(400) is strictly positive by R1-02. After t = 401 the force is constant above threshold, so the exact path must approach Asis. The divergence concerns reuse of the public state. No claim is made about any particular user interface.

If the author authorizes a fix, compare uninterrupted integration with continuation from a checkpoint that preserves log C and distinguishes exact zero.

## R1-07 · CLAIM-002 item 4 and CLAIM-003 · A false stability flag

With (3,1,1,4,1), λc = 3/4 exactly. At the immediately preceding binary64 value the gap is exactly 2⁻⁵³. The upper root is strictly greater than 3/4 by monotonicity, hence μ = 3−4E₂ < 0. [vanature_roots](../objectiva/dynamics.py#L66) returns an upper root of 0.75. The computed μ is 0.0 and [equilibria](../objectiva/dynamics.py#L277) reports `stable=False`. The input is strictly subcritical. Compare the threshold products with exact input ratios or report unresolved signs when uncertainty spans zero. Any correction needs separate approval.

## R1-08 · CLAIM-004 · What the numerical test can detect

[test_invariance_of_cube](../tests/test_dynamics.py#L42) checks returned coordinates. The unpacking code caps the logarithms at zero and clips A to [0,1] during evaluation and output. The test checks the output contract but cannot detect an overshoot hidden by those operations. I tested the signs of `rhs` directly at 3,000 rational face samples, including intersections. All passed. The proof in R1-01 covers the continuum.

### Reproduce R1-06 through R1-08

Run from the pinned repository root using Python 3.12.16 on Linux x86-64. The outputs above are observations at default tolerances.

```python
from itertools import product
from fractions import Fraction as F
from math import nextafter
from objectiva.dynamics import Params, rhs, equilibria, lambda_c, vanature_rate, simulate
p = Params(3,1,1,4,1)
l = nextafter(lambda_c(p),0)
v = next(x for x in equilibria(p,l) if x.kind == 'vanature')
print(F(3,4)-F(l),v.state,vanature_rate(p,l),v.stable)
p = Params(1,1,3,4,1)
s = (.01,.9,.1)
x = simulate(p,s,.1,400).final
print(x)
def force(t):
    return .1+1.9*min(1,max(0,t-400))
print(simulate(p,s,force,1800).final,simulate(p,x,lambda t: force(400+t),1400).final)
grid = [F(i,4) for i in range(5)]
n = 0
for a,g,l,i,b,u in product((1,3),(1,3),grid,range(3),(0,1),product(grid,repeat=2)):
    y = list(u)
    y.insert(i,F(b))
    assert (1-2*b)*rhs(Params(a,1,g,4,1),y,l)[i] >= 0
    n += 1
print(n)
```

## Reproducing the formal audit

I selected Lean 4.37.0 (8ace68f13a4e75a6379035dc8cb6366221ca8c1d) and Mathlib v4.37.0 with its release manifest. These are review choices. The ledger does not pin a toolchain. All 12 modules below compiled from unchanged source. Each of the 30 declarations queried with `#print axioms` reported exactly `[propext, Classical.choice, Quot.sound]`. I found no additional axiom or admitted proof in those dependency reports. I did not rebuild the remaining modules. Use a clean Mathlib v4.37.0 environment with its cache and dependencies installed. Copy the named files unchanged from the reviewed commit's `lean/` into an empty working directory. With Lean on PATH and Mathlib's library directories on LEAN_PATH, run the following there. The independent module builds can run in parallel.

```bash
set -e
export LEAN_PATH="$LEAN_PATH:$PWD"
for module in Return PathExists Asis Settle Regions LetGo Bridge Timescales Transition Cycles Lasting Threshold
do
  lean -j3 -o "$module.olean" "$module.lean"
done
cat > Audit.lean <<'LEAN'
import Asis
import Settle
import Return
import PathExists
import Timescales
import Transition
import Regions
import LetGo
import Bridge
#print axioms asis_is_rest
#print axioms asis_stable
#print axioms charpoly_at_asis
#print axioms Settle.settles_back_full
#print axioms Return.settles_back_full
#print axioms Return.walls
#print axioms Return.walls2
#print axioms Return.walls_t
#print axioms Return.c_pos
#print axioms Return.stays_pos_upto
#print axioms Return.resolve
#print axioms Return.global_quarter
#print axioms Return.global_quarter_t
#print axioms Return.global_between
#print axioms Return.v_exists
#print axioms PathExists.path_exists
#print axioms Timescales.mu_threshold
#print axioms Transition.asis_stable
#print axioms Transition.letgo_charpoly
#print axioms Transition.letgo_stable_below
#print axioms Transition.bistable
#print axioms Transition.exchange_at_lc
#print axioms Regions.letgo_needs_quarter
#print axioms Regions.letgo_level_root
#print axioms Regions.letgo_trap_small_alpha
#print axioms LetGo.letgo_trap_iff
#print axioms Bridge.lambda_c_le_quarter
LEAN
lean Audit.lean
cat > More.lean <<'LEAN'
import Threshold
#print axioms Threshold.home_of_W
#print axioms Threshold.thr_zero_above
#print axioms Lasting.home_at_lc
LEAN
lean More.lean
```

### Repository tests

From the pinned root, `python -m unittest` passed all 713 tests in 1058.587 seconds. A nonfatal ResourceWarning at `tests/test_ingest.py:265` reported an unclosed CSV fixture. The existing suite passed alongside the two independently reproduced numerical discrepancies. These findings warrant separate regression cases if the author approves implementation work.
