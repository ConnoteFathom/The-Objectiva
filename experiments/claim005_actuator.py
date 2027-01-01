"""Step 6.7r: pure arithmetic for a prospective prefix-local actuator.

Not a runner. No weights, prompts, observed trajectories, archived outcomes,
training, authorization or plan selection are inputs. The guide states the
exact-real construction and the conditions for using these certificates.
"""
from fractions import Fraction as Q

EXECUTION_AUTHORIZED = False
MAX_EXPOSURE = Q(2)


def _q(x):
    if isinstance(x, bool) or not isinstance(x, (int, Q)):
        raise TypeError("supply exact integers or Fraction values")
    return Q(x)


def _exp_negative(x):
    """Exact alternating-series enclosure on the registered exposure scale."""
    x = _q(x)
    if not 0 <= x <= MAX_EXPOSURE:
        raise ValueError("exposure outside arithmetic contract")
    if x == 0:
        return Q(1), Q(1)
    halves = 0
    while x > 1:
        x /= 2
        halves += 1
    term = total = Q(1)
    for j in range(1, 25):
        term *= -x / j
        total += term
        if j == 23:
            lo = total
    hi = total
    for _ in range(halves):
        lo, hi = lo * lo, hi * hi
    return lo, hi


def _log_small(x):
    """Enclose ln(x) for rational 1 <= x <= 2 by positive atanh series."""
    assert 1 <= x <= 2
    t = (x - 1) / (x + 1)
    term, total = t, Q(0)
    for j in range(24):
        total += 2 * term / (2 * j + 1)
        term *= t * t
    return total, total + 2 * term / (49 * (1 - t * t))


def _log(x):
    x = _q(x)
    if x <= 0:
        raise ValueError("log domain")
    if x < 1:
        lo, hi = _log(1 / x)
        return -hi, -lo
    if x == 1:
        return Q(0), Q(0)
    n = 0
    while x > 2:
        x /= 2
        n += 1
    lo, hi = _log_small(x)
    l2, h2 = _log_small(Q(2))
    return lo + n * l2, hi + n * h2


def target_probability(p, anchor, exposure):
    """Exact-rational interval enclosing a+(p-a) exp(-exposure).

    A single independent anchor and the actuator-prefix probability are
    permitted. The function cannot receive a history identifier or probe.
    Unit dose / clock conventions must be set externally before outcomes.
    """
    p, anchor, exposure = map(_q, (p, anchor, exposure))
    if not 0 <= anchor < p < 1:
        raise ValueError("invalid actuator state")
    lo, hi = _exp_negative(exposure)
    return anchor + (p - anchor) * lo, anchor + (p - anchor) * hi


def gap_shift(p, anchor, exposure):
    """Enclose the exact nonnegative withdrawal gap shift for a rational p.

    For a head, this scalar would be applied along the augmented prefix
    feature direction with opposing half-shifts to the pair rows. This is
    NOT an implementation of a trained-head or finite-precision transition.
    """
    p = _q(p)
    lo, hi = target_probability(p, anchor, exposure)
    # logit(p)-logit(q) is decreasing in q.
    left = _log(p * (1 - hi) / (hi * (1 - p)))[0]
    right = _log(p * (1 - lo) / (lo * (1 - p)))[1]
    return max(Q(0), left), right


def transfer_relative_bound(*, gram_ratio, gap_mismatch, shift_cap,
                            anchor_mismatch, anchor_cap, floor):
    """One sufficient bound on |D_probe / D_command - 1|.

    Requires a positive gram_ratio and external certificates: gap_mismatch
    bounds the sham prefix/probe logit-gap difference, shift_cap bounds the
    prefix gap shift, anchor_mismatch encloses |a-a0|, anchor_cap bounds both
    anchors, and floor bounds p-max(a,a0) throughout BOTH paths and their
    interpolation. No empirical coverage is inferred here.

    Returns None when this conservative logarithmic certificate is trivial.
    All inputs and outputs are rational; no sampled or fitted estimates.
    """
    c, m, d, b, a, l = map(_q, (gram_ratio, gap_mismatch, shift_cap,
                                  anchor_mismatch, anchor_cap, floor))
    if c <= 0 or any(x < 0 for x in (m, d, b, a)) or not 0 <= a < 1 or not 0 < l < 1:
        raise ValueError("invalid transfer domain")
    if b > a:
        raise ValueError("anchor mismatch inconsistent with stated cap")
    # |log(c)| <= |c-1|/min(c,1).
    # d(log f)/dg = -p-a*(1-p)/(p-a); d(log f)/da = 1/(p-a).
    s = abs(c - 1) / min(c, 1) + (1 + a / l) * (m + abs(c - 1) * d) + b / l
    if s >= 1:
        return None
    # exp(s) <= 1/(1-s), exp(-s) >= 1-s, for 0 <= s < 1.
    return s / (1 - s)


def uniform_equivalence_sufficient(epsilon, command_conversion, max_dose):
    """Point-only sufficient FIRST-update E equivalence (not the full gate).

    If every supported exact history/probe/dose value is inside
    k*u*[1-epsilon,1+epsilon], there exist uniform contrast enclosures
    meeting the fixed 10% relative and 0.05 absolute margins in exact
    arithmetic. This is not a verdict from the existing scoring code:
    computed enclosures, rounding and coverage still require verification.
    """
    if epsilon is None:
        return False
    e, k, u = map(_q, (epsilon, command_conversion, max_dose))
    if e < 0 or k <= 0 or u < 1:
        raise ValueError("invalid margin inputs")
    return 2 * e <= (1 - e) / 10 and 2 * e * k * u <= Q(1, 20)
