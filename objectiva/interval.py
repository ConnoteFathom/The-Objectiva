"""Intervals with outward rounding, so a computed interval always holds the exact real value.

Each float operation rounds to nearest, off by at most half a unit in the last place, so
moving each end one float outward (math.nextafter) keeps the exact result inside. The
exponential is widened by two floats each way, which covers the platform's exp (correct to
within one unit in the last place).

Used by `certify.certify_outward` to run Algorithm 1 so that computer decimals can never
change a verdict: the exact lower and upper points of the Lean proof (Soundness.lean) stay
inside the computed boxes, and a verdict is given only when the whole box is in the region.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

_INF = math.inf


def _down(x: float) -> float:
    return math.nextafter(x, -_INF)


def _up(x: float) -> float:
    return math.nextafter(x, _INF)


@dataclass(frozen=True)
class Iv:
    lo: float
    hi: float

    def __post_init__(self):
        if not self.lo <= self.hi:
            raise ValueError(f"empty interval [{self.lo}, {self.hi}]")

    @staticmethod
    def of(x: "Iv | float") -> "Iv":
        return x if isinstance(x, Iv) else Iv(float(x), float(x))

    def __add__(self, other):
        o = Iv.of(other)
        return Iv(_down(self.lo + o.lo), _up(self.hi + o.hi))

    __radd__ = __add__

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-Iv.of(other))

    def __rsub__(self, other):
        return Iv.of(other) - self

    def __mul__(self, other):
        o = Iv.of(other)
        ps = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Iv(_down(min(ps)), _up(max(ps)))

    __rmul__ = __mul__

    def __truediv__(self, other):
        o = Iv.of(other)
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError("interval division by an interval holding 0")
        qs = (self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi)
        return Iv(_down(min(qs)), _up(max(qs)))

    def __rtruediv__(self, other):
        return Iv.of(other) / self


def iexp(x: Iv) -> Iv:
    return Iv(max(0.0, _down(_down(math.exp(x.lo)))), _up(_up(math.exp(x.hi))))


def iabs(x: Iv) -> Iv:
    if x.lo >= 0:
        return x
    if x.hi <= 0:
        return -x
    return Iv(0.0, max(-x.lo, x.hi))


def imax(x: Iv, y: Iv | float) -> Iv:
    y = Iv.of(y)
    return Iv(max(x.lo, y.lo), max(x.hi, y.hi))


def imin(x: Iv, y: Iv | float) -> Iv:
    y = Iv.of(y)
    return Iv(min(x.lo, y.lo), min(x.hi, y.hi))
