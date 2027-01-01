"""Step 6.7s: synthetic-only dyadic actuator primitive and hull budgets.

No trainer, runner, archive reader, authorizer, or sample selection. Inputs
have to be certified by a future reviewed instrument; these are not verdicts.
"""
from fractions import Fraction as Q
from itertools import combinations

from experiments.claim005_actuator import (
    _exp_negative, _log, _q, MAX_EXPOSURE, target_probability,
)

X_SCALE = 64
W_SCALE = 1 << 40
P_SCALE = 1 << 80
STEP_ERROR = Q(1, 1 << 38)
MAX_ABS_GAP = Q(32)
EXECUTION_AUTHORIZED = False


def _out(lo, hi):
    """Outward dyadic enclosure, including negative endpoints."""
    return (Q(lo * P_SCALE // 1, P_SCALE),
            Q(-((-hi * P_SCALE) // 1), P_SCALE))


def probability_interval(gap):
    """Enclose sigmoid of an exact rational gap within the arithmetic domain."""
    g = _q(gap)
    if abs(g) > MAX_ABS_GAP:
        raise ValueError("unsupported input gap")
    x, n = abs(g), 0
    while x > 1:
        x /= 2
        n += 1
    lo, hi = _out(*_exp_negative(x))
    for _ in range(n):
        lo, hi = _out(lo * lo, hi * hi)
    if g >= 0:
        return _out(1 / (1 + hi), 1 / (1 + lo))
    return _out(lo / (1 + lo), hi / (1 + hi))


def _shift_at_p(p, anchor, exposure):
    # Dyadic cuts before the log ensure denominators do not grow on every
    # coordinate update. No clipping a failed domain to an interior reading.
    lo, hi = _out(*target_probability(p, anchor, exposure))
    if not 0 < lo <= hi < 1:
        raise ValueError("attenuated probability has no interior enclosure")
    return _out(_log(p * (1 - hi) / (hi * (1 - p)))[0],
                _log(p * (1 - lo) / (lo * (1 - p)))[1])


def gap_shift_interval(gap, anchor, exposure):
    """Local scalar enclosure at the represented dyadic head, not a readout."""
    g, a, v = map(_q, (gap, anchor, exposure))
    lo, hi = probability_interval(g)
    if not 0 <= a < lo <= hi < 1 or not 0 <= v <= MAX_EXPOSURE:
        raise ValueError("actuator domain not certified")
    if v == 0:
        return Q(0), Q(0)
    # delta(s)=s-T(s) is nondecreasing. Monotonicity in p follows from
    # sigmoid monotonicity. Lower bound zero follows from p>a and v>=0.
    return max(Q(0), _shift_at_p(lo, a, v)[0]), _shift_at_p(hi, a, v)[1]


def _int64(x):
    return type(x) is int and -(1 << 63) <= x < (1 << 63)


def rounded_pair_actuation(head, feature, positive, negative, *, anchor, exposure):
    """Pure local primitive; input is a complete int64 dyadic head.

    The caller must supply the *training* prefix and a fixed independent
    anchor. This function never selects features, an anchor, or exposure.
    Returned coordinate error encloses ONE local update relative to the
    represented input state. It does not certify a complete lineage.
    """
    w = tuple(tuple(row) for row in head)
    y = tuple(feature)
    if not 2 <= len(w) <= 72 or len(y) < 2 or any(
        len(row) != len(y) or not all(map(_int64, row)) for row in w
    ):
        raise ValueError("invalid full dyadic head")
    if (any(type(x) is not int for x in y) or y[-1] != X_SCALE
            or sum(map(abs, y[:-1])) > X_SCALE):
        raise ValueError("feature outside frozen envelope")
    if (type(positive) is not int or type(negative) is not int
            or positive == negative or not 0 <= positive < len(w)
            or not 0 <= negative < len(w)):
        raise ValueError("invalid response rows")
    gap = Q(sum((p - n) * x for p, n, x in zip(w[positive], w[negative], y)),
            W_SCALE * X_SCALE)
    dlo, dhi = gap_shift_interval(gap, anchor, exposure)
    norm = sum(x*x for x in y)
    change = []
    err = Q(0)
    for x in y:
        factor = Q(X_SCALE * x, 2 * norm)
        lo, hi = sorted((factor * dlo, factor * dhi))
        inc = round((lo + hi) * W_SCALE / 2)
        e = max(abs(Q(inc, W_SCALE) - lo), abs(Q(inc, W_SCALE) - hi))
        err = max(err, e)
        change.append(inc)
    if err > STEP_ERROR:
        raise ArithmeticError("local actuator error exceeds certificate")
    out = list(w)
    out[positive] = tuple(x - d for x, d in zip(w[positive], change))
    out[negative] = tuple(x + d for x, d in zip(w[negative], change))
    if not all(_int64(x) for k in (positive, negative) for x in out[k]):
        raise ArithmeticError("dyadic row overflow")
    return tuple(out), err


def ruler_excess_bound(*, raw_floor, anchor_width, coefficient_l1, dt,
                       subdivisions=8):
    """Upper bound on extra outward excess of the Step 6.7f tight_ruler.

    Conditional on 0 < raw_floor <= raw-a <= 1 at EVERY coefficient endpoint
    and every ruler point. Use the actual combined coefficient sum and exact
    represented dt. This is an arithmetic bound, not instrument coverage.
    """
    l, w, c, dt = map(_q, (raw_floor, anchor_width, coefficient_l1, dt))
    if (not 0 < l <= 1 or not 0 <= w <= 1 or c < 0 or dt <= 0
            or type(subdivisions) is not int or not 1 <= subdivisions <= 256):
        raise ValueError("invalid excess bound domain")
    h = w / (2 * subdivisions)
    # |f'| <= c/l, |f''| <= c/l^2; Taylor remainder about midpoint.
    taylor = c * (h/l + h*h/(2*l*l))
    # Step 6.7f log_bounds uses a 32-term atanh sum, ratio in [1,2].
    # A log input >= l needs at most n powers of 2 and one reduced log.
    n, x = 0, l
    while x < 1:
        n += 1
        x *= 2
    log_width = Q(2, 3**65) / (65 * (1-Q(1,9)))
    excess = (taylor + c*(n+1)*log_width) / dt
    # A conservative binary64 outward rounding allowance on the complete
    # bound. Restrict magnitude to avoid overflow and extremely wide scores.
    magnitude = c*n/dt + excess
    if magnitude > 1 << 40:
        raise ValueError("unsupported output magnitude")
    return excess + max(Q(1), magnitude) / (1 << 50)


def hull_budget(histories, doses, command_conversion, transfer_errors,
                log_hull_radii, *, dt, scorer_excess):
    """Sufficient first-update E budget for a complete dose prefix.

    For every possible shared ruler, choose center logarithms L[h,u] inside
    the assumed analytical model. For all endpoints of each raw hull,
    abs(log(raw-a)-L[h,u]) <= log_hull_radii[h,u], in log units.
    Center contrasts satisfy |(L[h,0]-L[h,u])/dt - k*u| <= eps[h]*k*u.
    External proof of these premises is required; not inferred from an SD
    or from a small individual-bank transfer error. scorer_excess in rate
    units must bound any further outward excess of EACH computed summary.

    Combine shared sham terms before taking absolute values. No independent
    ruler, mass, floor, C, all-tick or population qualification is asserted.
    """
    hs = tuple(histories)
    ds = tuple(map(_q, doses))
    k, dt, extra = map(_q, (command_conversion, dt, scorer_excess))
    if (len(hs) < 2 or len(set(hs)) != len(hs) or ds != tuple(sorted(set(ds)))
            or not ds or ds[0] != 0 or Q(1) not in ds or k <= 0
            or dt <= 0 or extra < 0):
        raise ValueError("incomplete or invalid budget roster")
    if set(transfer_errors) != set(hs) or set(log_hull_radii) != {
        (h, u) for h in hs for u in ds
    }:
        raise ValueError("incomplete budget inputs")
    eps = {h: _q(transfer_errors[h]) for h in hs}
    radii = {key: _q(v) for key, v in log_hull_radii.items()}
    if any(v < 0 for v in (*eps.values(), *radii.values())):
        raise ValueError("negative uncertainty")
    n = len(hs)

    def bound(coef):
        # coef are coefficients of center contrasts D[h,u] (u>0).
        # The pooled ideal or residual center is exactly k*sum(coef*u).
        raw = {}
        for (h, u), c in coef.items():
            raw[h, 0] = raw.get((h, 0), Q(0)) + c
            raw[h, u] = raw.get((h, u), Q(0)) - c
        error = sum(abs(c) * eps[h] * k * u for (h, u), c in coef.items())
        hull = sum(abs(c) * radii[key] for key, c in raw.items()) / dt
        return error + hull + extra

    pool = {(h, Q(1)): Q(1, n) for h in hs}
    pool_lower = k - bound(pool)
    units = {h: k - bound({(h, Q(1)): Q(1)}) for h in hs}
    pairs = {(h, j): bound({(h, Q(1)): Q(1), (j, Q(1)): Q(-1)})
             for h, j in combinations(hs, 2)}
    residual = {}
    for h in hs:
        for u in ds[1:]:
            coefficients = {key: -c*u for key, c in pool.items()}
            coefficients[h, u] = coefficients.get((h, u), Q(0)) + 1
            residual[h, u] = bound(coefficients)
    rel = max(Q(0), pool_lower) / 10
    sufficient = (pool_lower > 0 and min(units.values()) > 0
                  and all(v <= rel for v in pairs.values())
                  and all(v <= min(Q(1, 20), rel*u)
                          for (h, u), v in residual.items()))
    return {"scope": "CONDITIONAL_FIRST_UPDATE_E_ONLY",
            "pool_lower": pool_lower, "unit_lower": units,
            "pairwise_abs_upper": pairs, "residual_abs_upper": residual,
            "relative_margin_lower": rel, "sufficient": sufficient}
