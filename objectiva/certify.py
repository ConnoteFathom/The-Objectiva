"""Algorithm 1 of The Exonegalysis: Certified Exonegalytic State Transition (EST).

Two enclosures, one below and one above the exact trajectory in the cooperative
order (ln C up, E down, A up), each advanced by an Euler step plus a rigorous
remainder. A verdict is reported only when an enclosure enters a region of
return (R1, R2) or of no return (V), so every verdict holds for the exact flow
(Theorem 4).

The force may change over time (a `force.Schedule`). The system is cooperative and its field
rises in the order as the force rises (more force, faster fall of E), so by Kamke's comparison
theorem a trajectory under lam(t) stays above the one under any constant force below lam(t),
and below the one under any constant force above it. Three tests follow, each the paper's
constant-force test applied to a constant that bounds the force:

  - each step advances the lower enclosure with the lowest force on that step, and the upper
    enclosure with the highest, so Theorem 4 (a) still holds;
  - (R1), (R2) and the lam > lam_c test use the lowest force from now on;
  - (V) uses the highest force from now on.

For a constant force every bound equals lam, and the algorithm is exactly the paper's.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

from .dynamics import Params, State, in_no_return, in_return_r1, in_return_r2, critical_force_exact, pos
from .force import Schedule, as_schedule

ASIS_STATUS = "Asis"
VANATURE_STATUS = "Vanature"
UNDECIDED_STATUS = "Undecided"


@dataclass(frozen=True)
class Certificate:
    status: str
    t_cert: float | None  # time at which the verdict was certified
    t_box: float  # time the eps-box around Asis was certified, inf if not reached
    reason: str
    steps: int


def make_stepper(p: Params, lam: float, h: float, rho: float):
    """Field f and step remainder Delta of Algorithm 1 under the constant force lam, in
    y = (ln C, E, A): F = (alpha + gamma, beta lam + delta/4, eta) bounds the rates,
    L = ((alpha, gamma, alpha), (0, beta lam + delta, delta/4), (eta, eta, eta)) is their
    Lipschitz matrix, G = L F, and Delta_i = h^2/2 sum_j L_ij (|f_j| + h G_j) + rho
    (Certify.lean: Dl, DE, DA)."""
    al, be, ga, de, et = p.alpha, p.beta, p.gamma, p.delta, p.eta
    bl = be * lam

    def field(y: tuple[float, float, float]) -> tuple[float, float, float]:
        ell, E, A = y
        C = math.exp(ell)
        return (
            al * A * (1 - C) - ga * E,
            -bl * E + de * (1 - A) * (1 - E) * E,
            et * (1 - pos(E - C) - A),
        )

    F = (al + ga, bl + de / 4, et)
    L = ((al, ga, al), (0.0, bl + de, de / 4), (et, et, et))
    G = tuple(sum(L[j][k] * F[k] for k in range(3)) for j in range(3))

    def remainder(fy: tuple[float, float, float]) -> tuple[float, float, float]:
        return tuple(
            (h * h / 2) * sum(L[i][j] * (abs(fy[j]) + h * G[j]) for j in range(3)) + rho
            for i in range(3)
        )

    return field, remainder


def step_lo(y, f, d, h: float):
    """One step of the lower enclosure: Euler step less the remainder, in the order
    (ln C up, E down, A up), with E clipped to at most 1 and A to at least 0
    (Soundness.lean: stepLo)."""
    return (y[0] + h * f[0] - d[0], min(1.0, y[1] + h * f[1] + d[1]),
            max(0.0, y[2] + h * f[2] - d[2]))


def step_hi(y, f, d, h: float):
    """One step of the upper enclosure, with ln C clipped to at most 0, E to at least 0
    and A to at most 1 (Soundness.lean: stepHi)."""
    return (min(0.0, y[0] + h * f[0] + d[0]), max(0.0, y[1] + h * f[1] - d[1]),
            min(1.0, y[2] + h * f[2] + d[2]))


def certify(p: Params, s0: State, lam: float | Schedule, eps: float = 1e-3, h: float = 1e-3,
            n_max: int = 200_000, rho: float = 1e-12) -> Certificate:
    C0, E0, A0 = s0
    if not isinstance(lam, Schedule) and not lam > 0:
        raise ValueError("Algorithm 1 needs a constant force lam > 0, or a force schedule")
    if not (0 < C0 <= 1 and 0 <= E0 <= 1 and 0 <= A0 <= 1):
        raise ValueError("Algorithm 1 needs C0 in (0, 1] and E0, A0 in [0, 1]")
    if not 0 < eps < 1:
        raise ValueError("eps must lie in (0, 1)")

    force = as_schedule(lam)
    lc = critical_force_exact(p)
    steppers: dict[float, tuple] = {}

    def stepper(lam: float):
        """Field and step remainder of the system under the constant force lam."""
        if lam not in steppers:
            if len(steppers) > 64:
                steppers.clear()
            steppers[lam] = make_stepper(p, lam, h, rho)
        return steppers[lam]

    def as_state(y: tuple[float, float, float]) -> State:
        return (math.exp(y[0]), y[1], y[2])

    status: str | None = None
    t_cert: float | None = None
    reason = ""
    if force.tail(0.0)[0] > lc:
        status, t_cert = ASIS_STATUS, 0.0
        reason = "lam > lambda_c (Theorem 3)" if isinstance(lam, (int, float)) else "force stays above lambda_c (Theorem 3)"

    lo = (math.log(C0), E0, A0)
    hi = (math.log(C0), E0, A0)
    t, n, t_box = 0.0, 0, math.inf
    while True:
        # The n=0 witness is the supplied point, not a log/exp round trip.
        s_lo, s_hi = (s0, s0) if n == 0 else (as_state(lo), as_state(hi))
        floor, ceil = force.tail(max(0.0, t - 1e-9 * (1 + t))) if status is None else (0.0, 0.0)
        if status is None and floor > lc:
            status, t_cert, reason = ASIS_STATUS, t, "force stays above lambda_c from here on (Theorem 3)"
        # R1 counts only off its edge E = 1, A = 0 (Soundness.lean: verdict_r1); the lower
        # point leaves that edge a step later
        r1 = status is None and s_lo[1] < 1 and s_lo[2] > 0 and in_return_r1(p, s_lo, floor)
        if status is None and (r1 or in_return_r2(p, s_lo, floor)):
            status, t_cert = ASIS_STATUS, t
            reason = "lower enclosure entered region of return (" + ("R1" if r1 else "R2") + ")"
        # Return.v_needs_low_force: V requires a strictly subcritical
        # constant comparison force. Do not accept V at/above lambda_c,
        # even if a numerical enclosure has drifted across a boundary.
        if status is None and ceil < lc and in_no_return(p, s_hi, ceil):
            status, t_cert, reason = VANATURE_STATUS, t, "upper enclosure entered region of no return (V)"
            break
        if status == ASIS_STATUS and lo[1] <= eps and 1 - s_lo[0] <= eps and 1 - lo[2] <= eps:
            t_box = t
            break
        if n == n_max:
            break
        slack = 1e-9 * (1 + t)  # t is a running sum, so widen the step's window past its rounding
        lam_lo, lam_hi = force.bounds(max(0.0, t - slack), t + h + slack)
        (field_lo, rem_lo), (field_hi, rem_hi) = stepper(lam_lo), stepper(lam_hi)
        f_lo, f_hi = field_lo(lo), field_hi(hi)
        d_lo, d_hi = rem_lo(f_lo), rem_hi(f_hi)
        lo, hi = step_lo(lo, f_lo, d_lo, h), step_hi(hi, f_hi, d_hi, h)
        t += h
        n += 1

    if status is None:
        status, reason = UNDECIDED_STATUS, "near a basin boundary, at a persistent Eclipse, or h too large"
        if force.tail(t)[0] < lc < force.tail(t)[1]:
            reason += ", or the force keeps crossing lambda_c"
    return Certificate(status, t_cert, t_box, reason, n)


def certify_outward(p: Params, s0: State, lam: float, h: float = 1e-3, n_max: int = 200_000,
                    rho: float = 1e-12) -> Certificate:
    """Algorithm 1 for a constant force, run in intervals with outward rounding (interval.py).

    The same steps as `certify` (make_stepper, step_lo, step_hi), but each point is a box
    that holds the exact real point of the Lean proof (Soundness.lean: lo, hi), and a
    verdict is given only when the whole box is in R1, R2 or V. So computer decimals can
    never make a verdict wrong. Stops at the first verdict (no eps-box)."""
    from .interval import Iv, iabs, iexp, imax, imin

    if not lam > 0:
        raise ValueError("needs a constant force lam > 0")
    C0, E0, A0 = s0
    if not (0 < C0 <= 1 and 0 <= E0 <= 1 and 0 <= A0 <= 1):
        raise ValueError("needs C0 in (0, 1] and E0, A0 in [0, 1]")
    al, be, ga, de, et = (Iv.of(x) for x in (p.alpha, p.beta, p.gamma, p.delta, p.eta))
    bl = be * lam
    hh = Iv.of(h)
    F = (al + ga, bl + de / 4, et)
    L = ((al, ga, al), (Iv.of(0.0), bl + de, de / 4), (et, et, et))
    G = tuple(L[j][0] * F[0] + L[j][1] * F[1] + L[j][2] * F[2] for j in range(3))
    half_h2 = hh * hh / 2

    def field(y):
        ell, E, A = y
        C = iexp(ell)
        return (al * A * (1 - C) - ga * E,
                -bl * E + de * (1 - A) * (1 - E) * E,
                et * (1 - imax(E - C, 0.0) - A))

    def remainder(f):
        w = tuple(iabs(f[j]) + hh * G[j] for j in range(3))
        return tuple(half_h2 * (L[i][0] * w[0] + L[i][1] * w[1] + L[i][2] * w[2]) + rho
                     for i in range(3))

    def r1(y) -> bool:
        ell, E, A = y
        m = imax(1 - A, E)
        return (de * m).hi < bl.lo and E.hi < 1 and A.lo > 0

    def r2(y) -> bool:
        ell, E, A = y
        C = iexp(ell)
        return (C.lo > 0 and E.hi < C.lo and (al * A * (1 - E)).lo > (ga * E).hi
                and (de * (1 - A) * (1 - E)).hi <= bl.lo)

    def v(y) -> bool:
        ell, E, A = y
        C = iexp(ell)
        if not (C.lo > 0 and E.lo > C.hi):
            return False
        a0 = imax(A, 1 - E + C)
        return (al * a0).hi < (ga * E).lo and (de * (1 - a0) * (1 - E)).lo >= bl.hi

    ell0 = math.log(C0)
    # math.log is correct to within one unit in the last place: widen by two floats each way
    ell_lo = math.nextafter(math.nextafter(ell0, -math.inf), -math.inf)
    ell_hi = math.nextafter(math.nextafter(ell0, math.inf), math.inf)
    start = (Iv(ell_lo, ell_hi), Iv.of(E0), Iv.of(A0))
    lo, hi = start, start
    t = 0.0
    for n in range(n_max + 1):
        if r1(lo) or r2(lo):
            return Certificate(ASIS_STATUS, t, math.inf, "lower box entered region of return "
                               "(" + ("R1" if r1(lo) else "R2") + "), outward rounding", n)
        if v(hi):
            return Certificate(VANATURE_STATUS, t, math.inf,
                               "upper box entered region of no return (V), outward rounding", n)
        if n == n_max or any(x.hi - x.lo > 1 or abs(x.lo) > 50 or abs(x.hi) > 50 for x in lo + hi):
            break  # out of steps, or the boxes have grown too wide to decide anything
        f_lo, f_hi = field(lo), field(hi)
        d_lo, d_hi = remainder(f_lo), remainder(f_hi)
        lo = (lo[0] + hh * f_lo[0] - d_lo[0], imin(lo[1] + hh * f_lo[1] + d_lo[1], 1.0),
              imax(lo[2] + hh * f_lo[2] - d_lo[2], 0.0))
        hi = (imin(hi[0] + hh * f_hi[0] + d_hi[0], 0.0), imax(hi[1] + hh * f_hi[1] - d_hi[1], 0.0),
              imin(hi[2] + hh * f_hi[2] + d_hi[2], 1.0))
        t += h
    return Certificate(UNDECIDED_STATUS, None, math.inf, "no verdict: out of steps or boxes too wide", n)
