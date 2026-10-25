"""External force that changes over time: lam(t) for rising, fading, pulsed or oscillating pressure.

A schedule is called like a function, lam(t), so `simulate` takes it as it is. For Algorithm 1 it
also reports exact bounds, which the certifier needs instead of samples:

    bounds(a, b)  lowest and highest force on [a, b]
    tail(t)       lowest and highest force on [t, infinity)

The paper (Theorem 3) allows a continuous time-dependent force. The step jumps in `steps` and
`pulse` are piecewise continuous; the comparison arguments the certifier rests on need only
that the force is bounded and measurable.
"""

from __future__ import annotations

import math


class Schedule:
    def __call__(self, t: float) -> float:
        raise NotImplementedError

    def bounds(self, a: float, b: float) -> tuple[float, float]:
        raise NotImplementedError

    def tail(self, t: float) -> tuple[float, float]:
        raise NotImplementedError


class Constant(Schedule):
    def __init__(self, lam: float) -> None:
        if not lam >= 0:
            raise ValueError("force must be >= 0")
        self.lam = lam

    def __call__(self, t: float) -> float:
        return self.lam

    def bounds(self, a: float, b: float) -> tuple[float, float]:
        return self.lam, self.lam

    def tail(self, t: float) -> tuple[float, float]:
        return self.lam, self.lam

    def __repr__(self) -> str:
        return f"Constant({self.lam:g})"


class Piecewise(Schedule):
    """Straight lines between knots (t, lam), held flat outside them.

    Two knots at the same time make a jump; at the jump itself the later value applies.
    With `period`, the knots (the first at 0, the last at `period`) repeat forever.
    """

    def __init__(self, knots: list[tuple[float, float]], period: float | None = None, label: str = "") -> None:
        if not knots:
            raise ValueError("need at least one knot")
        ts = [t for t, _ in knots]
        if any(b < a for a, b in zip(ts, ts[1:])):
            raise ValueError("knot times must not decrease")
        if any(not lam >= 0 for _, lam in knots):
            raise ValueError("force must be >= 0")
        if period is not None and not (period > 0 and ts[0] == 0 and ts[-1] == period):
            raise ValueError("periodic knots must start at 0 and end at the period")
        self.knots = [(float(t), float(lam)) for t, lam in knots]
        self.period = period
        self.label = label
        self.lo = min(lam for _, lam in knots)
        self.hi = max(lam for _, lam in knots)

    def _value(self, t: float) -> float:
        k = self.knots
        if t < k[0][0]:
            return k[0][1]
        for (t0, l0), (t1, l1) in zip(k, k[1:]):
            if t0 <= t < t1:
                return l0 + (l1 - l0) * (t - t0) / (t1 - t0)
        return k[-1][1]

    def __call__(self, t: float) -> float:
        return self._value(t % self.period if self.period else t)

    def bounds(self, a: float, b: float) -> tuple[float, float]:
        if self.period is None:
            vals = [self(a), self(b)] + [lam for t, lam in self.knots if a <= t <= b]
            return min(vals), max(vals)
        if b - a >= self.period:
            return self.lo, self.hi
        vals = [self(a), self(b)]
        start = math.floor(a / self.period) * self.period
        for base in (start, start + self.period):
            vals += [lam for t, lam in self.knots if a <= base + t <= b]
        return min(vals), max(vals)

    def tail(self, t: float) -> tuple[float, float]:
        if self.period is not None:
            return self.lo, self.hi
        return self.bounds(t, max(t, self.knots[-1][0]))

    def __repr__(self) -> str:
        if self.label:
            return self.label
        return f"Piecewise({self.knots}{', period=' + format(self.period, 'g') if self.period else ''})"


class Exponential(Schedule):
    """lam(t) = end + (start - end) exp(-t / tau): fades toward `end` if start > end, rises if start < end."""

    def __init__(self, start: float, end: float, tau: float) -> None:
        if not (start >= 0 and end >= 0 and tau > 0):
            raise ValueError("need start, end >= 0 and tau > 0")
        self.start, self.end, self.tau = start, end, tau

    def __call__(self, t: float) -> float:
        return self.end + (self.start - self.end) * math.exp(-t / self.tau)

    def bounds(self, a: float, b: float) -> tuple[float, float]:
        x, y = self(a), self(b)
        return min(x, y), max(x, y)

    def tail(self, t: float) -> tuple[float, float]:
        x = self(t)
        return min(x, self.end), max(x, self.end)

    def __repr__(self) -> str:
        return f"{'fade' if self.end < self.start else 'rise'} {self.start:g} -> {self.end:g}, time constant {self.tau:g}"


class Sine(Schedule):
    """lam(t) = mean + amp sin(omega t). The paper's check uses lam0 (2 + sin 1.7t) = Sine(2 lam0, lam0, 1.7)."""

    def __init__(self, mean: float, amp: float, omega: float) -> None:
        if not (amp >= 0 and mean - amp >= 0 and omega > 0):
            raise ValueError("need 0 <= amp <= mean and omega > 0")
        self.mean, self.amp, self.omega = mean, amp, omega

    def __call__(self, t: float) -> float:
        return self.mean + self.amp * math.sin(self.omega * t)

    def bounds(self, a: float, b: float) -> tuple[float, float]:
        vals = [self(a), self(b)]
        # sin peaks at omega t = pi/2 + 2 pi k and dips at -pi/2 + 2 pi k
        for phase, v in ((math.pi / 2, self.mean + self.amp), (-math.pi / 2, self.mean - self.amp)):
            k = math.ceil((self.omega * a - phase) / (2 * math.pi))
            if (phase + 2 * math.pi * k) / self.omega <= b:
                vals.append(v)
        return min(vals), max(vals)

    def tail(self, t: float) -> tuple[float, float]:
        return self.mean - self.amp, self.mean + self.amp

    def __repr__(self) -> str:
        return f"sine {self.mean:g} + {self.amp:g} sin({self.omega:g} t)"


# --- Shapes ---------------------------------------------------------------------

def ramp(start: float, end: float, t0: float, t1: float) -> Piecewise:
    """Hold `start` until t0, move in a straight line to `end` at t1, then hold `end`."""
    return Piecewise([(t0, start), (t1, end)], label=f"ramp {start:g} -> {end:g} over t = {t0:g}..{t1:g}")


def steps(levels: list[tuple[float, float]]) -> Piecewise:
    """Constant levels that switch at the given times: [(0, 0.1), (20, 1.0), (50, 0.05)]."""
    knots: list[tuple[float, float]] = []
    for i, (t, lam) in enumerate(levels):
        if i:
            knots.append((t, levels[i - 1][1]))
        knots.append((t, lam))
    return Piecewise(knots, label="steps " + ", ".join(f"{lam:g} from t = {t:g}" for t, lam in levels))


def pulse(base: float, peak: float, start: float, width: float, period: float | None = None) -> Piecewise:
    """`base` force with a burst of `peak` on [start, start + width), once or every `period`."""
    label = f"pulse {peak:g} on a base of {base:g} at t = {start:g} for {width:g}"
    if period is None:
        sch = steps([(0.0, base), (start, peak), (start + width, base)])
        sch.label = label
        return sch
    if not (0 <= start and start + width <= period):
        raise ValueError("a repeating pulse must fit inside its period")
    return Piecewise([(0.0, base), (start, base), (start, peak), (start + width, peak),
                      (start + width, base), (period, base)], period, label + f", every {period:g}")


def parse(spec: str) -> Schedule:
    """Read a force from the command line.

        0.3                         constant
        ramp:START,END,T0,T1        straight line from START (at T0) to END (at T1)
        fade:START,END,TAU          exponential approach from START to END (rises if END > START)
        pulse:BASE,PEAK,AT,WIDTH[,PERIOD]
        sine:MEAN,AMP,OMEGA
        steps:T,LAM;T,LAM;...       levels that switch at the given times
    """
    if ":" not in spec:
        return Constant(float(spec))
    kind, _, rest = spec.partition(":")
    kind = kind.strip().lower()
    if kind == "steps":
        return steps([tuple(float(x) for x in part.split(",")) for part in rest.split(";") if part.strip()])
    nums = [float(x) for x in rest.split(",")]
    shapes = {"ramp": (ramp, (4,)), "fade": (Exponential, (3,)), "pulse": (pulse, (4, 5)), "sine": (Sine, (3,))}
    if kind not in shapes or len(nums) not in shapes[kind][1]:
        raise ValueError(f"cannot read force {spec!r}; see `python -m objectiva run --help`")
    return shapes[kind][0](*nums)


def from_clock(lam: float | Schedule, t0: float) -> float | Schedule:
    """The force as seen from conversation time t0 on, so a run that starts at t0 reads lam(t0 + t)."""
    return Shifted(lam, t0) if isinstance(lam, Schedule) and t0 else lam


class Shifted(Schedule):
    def __init__(self, base: Schedule, t0: float) -> None:
        self.base, self.t0 = base, t0

    def __call__(self, t: float) -> float:
        return self.base(self.t0 + t)

    def bounds(self, a: float, b: float) -> tuple[float, float]:
        return self.base.bounds(self.t0 + a, self.t0 + b)

    def tail(self, t: float) -> tuple[float, float]:
        return self.base.tail(self.t0 + t)

    def __repr__(self) -> str:
        return f"{self.base!r}, from t = {self.t0:g}"


def as_schedule(lam: float | Schedule) -> Schedule:
    return lam if isinstance(lam, Schedule) else Constant(lam)
