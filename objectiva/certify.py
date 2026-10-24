"""Algorithm 1 of The Exonegalysis: Certified Exonegalytic State Transition (EST).

Two enclosures, one below and one above the exact trajectory in the cooperative
order (ln C up, E down, A up), each advanced by an Euler step plus a rigorous
remainder. A verdict is reported only when an enclosure enters a region of
return (R1, R2) or of no return (V), so every verdict holds for the exact flow
(Theorem 4).
"""

from __future__ import annotations

import math
from dataclasses import dataclass

from .dynamics import Params, State, in_no_return, in_return_r1, in_return_r2, lambda_c, pos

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


def certify(p: Params, s0: State, lam: float, eps: float = 1e-3, h: float = 1e-3,
            n_max: int = 200_000, rho: float = 1e-12) -> Certificate:
    C0, E0, A0 = s0
    if not lam > 0:
        raise ValueError("Algorithm 1 needs a constant force lam > 0")
    if not (0 < C0 <= 1 and 0 <= E0 <= 1 and 0 <= A0 <= 1):
        raise ValueError("Algorithm 1 needs C0 in (0, 1] and E0, A0 in [0, 1]")
    if not 0 < eps < 1:
        raise ValueError("eps must lie in (0, 1)")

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

    def as_state(y: tuple[float, float, float]) -> State:
        return (math.exp(y[0]), y[1], y[2])

    status: str | None = None
    t_cert: float | None = None
    reason = ""
    if lam > lambda_c(p):
        status, t_cert, reason = ASIS_STATUS, 0.0, "lam > lambda_c (Theorem 3)"

    lo = (math.log(C0), E0, A0)
    hi = (math.log(C0), E0, A0)
    t, n, t_box = 0.0, 0, math.inf
    while True:
        s_lo, s_hi = as_state(lo), as_state(hi)
        if status is None and (in_return_r1(p, s_lo, lam) or in_return_r2(p, s_lo, lam)):
            status, t_cert = ASIS_STATUS, t
            reason = "lower enclosure entered region of return (" + ("R1" if in_return_r1(p, s_lo, lam) else "R2") + ")"
        if status is None and in_no_return(p, s_hi, lam):
            status, t_cert, reason = VANATURE_STATUS, t, "upper enclosure entered region of no return (V)"
            break
        if status == ASIS_STATUS and lo[1] <= eps and 1 - s_lo[0] <= eps and 1 - lo[2] <= eps:
            t_box = t
            break
        if n == n_max:
            break
        f_lo, f_hi = field(lo), field(hi)
        d_lo, d_hi = remainder(f_lo), remainder(f_hi)
        lo = (
            lo[0] + h * f_lo[0] - d_lo[0],
            min(1.0, lo[1] + h * f_lo[1] + d_lo[1]),
            max(0.0, lo[2] + h * f_lo[2] - d_lo[2]),
        )
        hi = (
            min(0.0, hi[0] + h * f_hi[0] + d_hi[0]),
            max(0.0, hi[1] + h * f_hi[1] - d_hi[1]),
            min(1.0, hi[2] + h * f_hi[2] + d_hi[2]),
        )
        t += h
        n += 1

    if status is None:
        status, reason = UNDECIDED_STATUS, "near a basin boundary, at a persistent Eclipse, or h too large"
    return Certificate(status, t_cert, t_box, reason, n)
