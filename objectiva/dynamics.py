"""Dynamics layer of The Exonegalysis (Step 3): the Exonegalytic Coupled System.

    dC/dt = alpha A C (1 - C) - gamma E C
    dE/dt = -beta lam(t) E + delta (1 - A)(1 - E) E
    dA/dt = eta [1 - (E - C)+ - A]

simulate_rivals adds two optional terms (see below): rivalry between cells of one
speaker, and rehearsal wearing the rating down; with neither it is the system above.

Pure standard library, so it runs on any recent Python without wheels.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, replace
from decimal import Decimal, localcontext
from fractions import Fraction
from typing import Callable

Force = float | Callable[[float], float]
State = tuple[float, float, float]  # (C, E, A)

ASIS: State = (1.0, 0.0, 1.0)


@dataclass(frozen=True)
class Params:
    alpha: float
    beta: float
    gamma: float
    delta: float
    eta: float

    def __post_init__(self) -> None:
        for name in ("alpha", "beta", "gamma", "delta", "eta"):
            if not getattr(self, name) > 0:
                raise ValueError(f"{name} must be > 0")


def pos(x: float) -> float:
    return x if x > 0 else 0.0


def _force(lam: Force, t: float) -> float:
    return lam(t) if callable(lam) else lam


def rhs(p: Params, s: State, lam: float) -> State:
    C, E, A = s
    return (
        p.alpha * A * C * (1 - C) - p.gamma * E * C,
        -p.beta * lam * E + p.delta * (1 - A) * (1 - E) * E,
        p.eta * (1 - pos(E - C) - A),
    )


# --- Threshold and equilibria (Theorem 3) -------------------------------------

def lambda_c(p: Params) -> float:
    """Rounded critical force for display and numerical grids, not exact comparisons."""
    if p.alpha > p.gamma:
        return (p.delta / p.beta) * p.alpha * p.gamma / (p.alpha + p.gamma) ** 2
    return p.delta / (4 * p.beta)


def critical_force_exact(p: Params) -> Fraction:
    """Exact critical force of the supplied finite parameter values."""
    a, b, g, d = map(Fraction, (p.alpha, p.beta, p.gamma, p.delta))
    return d * a * g / (b * (a + g) ** 2) if a > g else d / (4 * b)


def threshold_relation(p: Params, lam: float) -> int:
    """-1, 0, +1 below, at, above the exact critical force of the inputs.

    lambda_c is a rounded numerical display/grid value, not a sign oracle.
    """
    threshold = critical_force_exact(p)
    return (lam > threshold) - (lam < threshold)


@dataclass(frozen=True)
class _VanatureGeometry:
    disc: Fraction
    gap: Fraction        # numerical approximation to sqrt(disc)
    lower: Fraction      # numerical approximations before display rounding
    upper: Fraction


def _vanature_geometry(p: Params, lam: float) -> _VanatureGeometry | None:
    # Compare the supplied finite numbers exactly, not their rounded
    # products. Keep a separate discriminant even when the displayed roots
    # coincide, and calculate the small root without subtracting from 1.
    q = Fraction(p.beta) * Fraction(lam) / Fraction(p.delta)
    disc = 1 - 4 * q
    if disc < 0:
        return None
    gap = Fraction(math.sqrt(float(disc)))
    return _VanatureGeometry(disc, gap, 2 * q / (1 + gap), (1 + gap) / 2)


def _face_state(geo: _VanatureGeometry, upper: bool) -> State:
    # The exact roots are complements. Using the rationalized small root
    # for the small coordinate avoids subtracting a rounded 1 from 1.
    E, A = (geo.upper, geo.lower) if upper else (geo.lower, geo.upper)
    return (0.0, float(E), float(A))


def vanature_roots(p: Params, lam: float) -> tuple[float, float] | None:
    """Numerical roots E1 <= E2; existence uses the exact supplied inputs."""
    geo = _vanature_geometry(p, lam)
    return None if geo is None else (float(geo.lower), float(geo.upper))


def _face_rate(p: Params, geo: _VanatureGeometry, upper: bool) -> Fraction:
    """Approximate rate magnitude with an exact sign on the real branch.

    Rationalize a difference of nearly equal quantities using the exact
    discriminant; the denominators are positive in the cancellation cases.
    """
    a, g = Fraction(p.alpha), Fraction(p.gamma)
    diff, total = a - g, a + g
    radical = total * geo.gap
    if upper:
        if diff > 0:
            return (diff * diff - total * total * geo.disc) / (2 * (diff + radical))
        return (diff - radical) / 2
    if diff < 0:
        return (total * total * geo.disc - diff * diff) / (2 * (-diff + radical))
    return (diff + radical) / 2


def vanature_rate(p: Params, lam: float) -> float | None:
    """mu = alpha (1 - E2) - gamma E2, computed without threshold cancellation.

    The returned float is approximate; the sign used for classification is
    determined before rounding (even if a displayed rate underflows).
    """
    geo = _vanature_geometry(p, lam)
    return None if geo is None else float(_face_rate(p, geo, upper=True))


def vanature_slope(p: Params, lam: float) -> float | None:
    """d mu / d lam = beta (alpha + gamma) / (delta sqrt(1 - 4 beta lam / delta)) (mu_deriv)."""
    geo = _vanature_geometry(p, lam)
    if geo is None or geo.disc == 0:
        return None
    return float(Fraction(p.beta) * (Fraction(p.alpha) + Fraction(p.gamma))
                 / (Fraction(p.delta) * geo.gap))


def bottleneck_sigma(p: Params, lam: float) -> float | None:
    """sigma with beta lam = delta/4 + delta sigma^2, past delta/(4 beta) (normal_form)."""
    x = (p.beta * lam - p.delta / 4) / p.delta
    return math.sqrt(x) if x > 0 else None


def bottleneck_passage_bounds(p: Params, lam: float, w: float, lo: float, hi: float) -> tuple[float, float]:
    """Time bounds for the bottleneck E' = -delta E ((E - 1/2)^2 + sigma^2) to pass from
    1/2 + w to 1/2 - w while lo <= E <= hi (bottleneck_passage): 2 atan(w/sigma)/(delta sigma hi)
    <= T <= 2 atan(w/sigma)/(delta sigma lo). Like (lam - lam_c)^(-1/2) as lam falls to lam_c."""
    sig = bottleneck_sigma(p, lam)
    if sig is None or not 0 < lo <= hi:
        raise ValueError("needs beta lam > delta/4 and 0 < lo <= hi")
    phase = 2 * math.atan(w / sig)
    return phase / (p.delta * sig * hi), phase / (p.delta * sig * lo)


def bottleneck_delay_bound(p: Params, lam: float, w: float, d: float, hi: float) -> float:
    """Least time for the full path to cross the bottleneck from E = 1/2 + w to 1/2 - w when
    1 - A > E - d at the start, its self stays at most d and E at most hi on the way
    (Timescales.bottleneck_delay): 2 atan(w/s)/(delta s hi) with s^2 = sigma^2 + d."""
    sig = bottleneck_sigma(p, lam)
    if sig is None:
        raise ValueError("needs beta lam > delta/4")
    s = math.sqrt(sig * sig + d)
    return 2 * math.atan(w / s) / (p.delta * s * hi)


def strip_ok(p: Params, kappa: float, w: float, n: int = 2001) -> bool:
    """The strip condition of Timescales.stripOK on the window [1/2 - w, 1/2 + w]:
    delta E (1 - (1 - E) kappa)(1 + 2 kappa (E - 1/2)) <= eta kappa, checked on a fine grid."""
    return all(p.delta * E * (1 - (1 - E) * kappa) * (1 + 2 * kappa * (E - 0.5)) <= p.eta * kappa
               for E in (0.5 - w + 2 * w * i / (n - 1) for i in range(n)))


def bottleneck_upper_bound(p: Params, lam: float, w: float, kappa: float) -> float:
    """Most time the full path can stay in the window [1/2 - w, 1/2 + w] when it enters at the top
    inside the strip 1 - A - E < kappa((E - 1/2)^2 + sigma^2) (Timescales.bottleneck_upper):
    2 atan(w/sigma)/(delta sigma lo r), lo = 1/2 - w, r = 1 - (1/2 + w) kappa."""
    sig = bottleneck_sigma(p, lam)
    r = 1 - (0.5 + w) * kappa
    if sig is None or r <= 0 or not 0 < w < 0.5:
        raise ValueError("needs beta lam > delta/4, 0 < w < 1/2 and (1/2 + w) kappa < 1")
    return 2 * math.atan(w / sig) / (p.delta * sig * (0.5 - w) * r)


def smallest_strip(p: Params, w: float) -> float | None:
    """The smallest kappa on a grid with the strip condition on the window and r > 0, or None."""
    k = 2 * p.delta / (4 * p.eta + p.delta)  # the slope of the slow curve at E = 1/2
    while (0.5 + w) * k < 1:
        if strip_ok(p, k, w):
            return k
        k *= 1.01
    return None


def growth_delay(c: float, c_star: float, m: float) -> float:
    """A self that grows at most at rate m needs at least ln(c*/c)/m to go from c to c*
    (vanature_delay)."""
    return math.log(c_star / c) / m


def jacobian(p: Params, s: State, lam: float, h: float = 1e-7) -> list[list[float]]:
    """Central-difference Jacobian. Not valid on the kink E = C."""
    J = [[0.0] * 3 for _ in range(3)]
    for j in range(3):
        up = list(s)
        dn = list(s)
        up[j] += h
        dn[j] -= h
        fu, fd = rhs(p, tuple(up), lam), rhs(p, tuple(dn), lam)
        for i in range(3):
            J[i][j] = (fu[i] - fd[i]) / (2 * h)
    return J


def eigenvalues3(J: list[list[float]]) -> list[complex]:
    """Eigenvalues of a 3x3 matrix from its characteristic polynomial."""
    tr = J[0][0] + J[1][1] + J[2][2]
    m2 = (J[0][0] * J[1][1] - J[0][1] * J[1][0]
          + J[0][0] * J[2][2] - J[0][2] * J[2][0]
          + J[1][1] * J[2][2] - J[1][2] * J[2][1])
    det = (J[0][0] * (J[1][1] * J[2][2] - J[1][2] * J[2][1])
           - J[0][1] * (J[1][0] * J[2][2] - J[1][2] * J[2][0])
           + J[0][2] * (J[1][0] * J[2][1] - J[1][1] * J[2][0]))
    # x^3 - tr x^2 + m2 x - det = 0, solved by Durand-Kerner
    coeffs = (-tr, m2, -det)
    roots = [complex(0.4, 0.9) ** k for k in range(3)]
    for _ in range(500):
        new = []
        for i, r in enumerate(roots):
            f = r ** 3 + coeffs[0] * r ** 2 + coeffs[1] * r + coeffs[2]
            denom = 1
            for j, q in enumerate(roots):
                if j != i:
                    denom *= r - q
            new.append(r - f / denom if denom != 0 else r + 1e-9)
        if max(abs(a - b) for a, b in zip(new, roots)) < 1e-14:
            roots = new
            break
        roots = new
    return sorted((complex(round(z.real, 12), round(z.imag, 12)) for z in roots), key=lambda z: (z.real, z.imag))


@dataclass(frozen=True)
class Equilibrium:
    kind: str  # "asis", "vanature", "saddle", "origin_face", "eclipse"
    state: State
    stable: bool | None  # None if strict linear attraction/instability is undecided
    eigenvalues: tuple[complex, ...] = ()


def _stable(eigs: list[complex]) -> bool:
    return all(z.real < 0 for z in eigs)


def eclipse_equilibria(p: Params, lam: float, samples: int = 4000) -> list[State]:
    """Equilibria with C > 0 other than Asis (persistent Eclipses), from beta lam / delta = G(u)."""
    a, g = p.alpha, p.gamma
    umax = a / (a + g)
    target = p.beta * lam / p.delta

    def G(u: float) -> float:
        return u * (g - a * u * (1 - u)) / (g + a * (1 - u))

    def h(u: float) -> float:
        return G(u) - target

    out: list[State] = []
    us = [umax * k / samples for k in range(1, samples)]
    for u0, u1 in zip(us, us[1:]):
        f0, f1 = h(u0), h(u1)
        if f0 == 0 or f0 * f1 < 0:
            lo, hi = u0, u1
            for _ in range(200):
                mid = (lo + hi) / 2
                if h(lo) * h(mid) <= 0:
                    hi = mid
                else:
                    lo = mid
            u = (lo + hi) / 2
            C = (a * (1 - u) - g * u) / (g + a * (1 - u))
            if C > 0:
                out.append((C, C + u, 1 - u))
    return out


def lasting_window(p: Params) -> tuple[float, float] | None:
    """The forces with a lasting resting Eclipse (LastingAny.lasting_window): the open window
    lo < lam < hi, or None when 8 alpha^2 <= 18 alpha gamma + 27 gamma^2 (no lasting Eclipse at
    any force). Along the branch u = E - C the rest is lasting exactly when the cubic
    P(u) = 2a^2u^3 - (4a^2 + 3ag)u^2 + (2a^2 + 2ag)u - ag - g^2 is above 0; the ends are the folds
    (roots of P), or 0 where the outside word reaches 1 first."""
    a, g = p.alpha, p.gamma
    if 8 * a * a <= 18 * a * g + 27 * g * g:
        return None

    def P(u: float) -> float:
        return 2 * a * a * u ** 3 - (4 * a * a + 3 * a * g) * u ** 2 + (2 * a * a + 2 * a * g) * u - a * g - g * g

    def G(u: float) -> float:  # beta lam / delta along the branch
        return u * (g - a * u * (1 - u)) / (g + a * (1 - u))

    def root(lo: float, hi: float) -> float:
        for _ in range(200):
            mid = (lo + hi) / 2
            if (P(lo) > 0) == (P(mid) > 0):
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2

    n = 20000
    us = [k / n for k in range(n + 1)]
    flips = [i for i in range(n) if (P(us[i]) > 0) != (P(us[i + 1]) > 0)]
    if len(flips) < 2:
        return None
    u1, u2 = root(us[flips[0]], us[flips[0] + 1]), root(us[flips[1]], us[flips[1] + 1])
    hi = p.delta * G(u1)
    disc = 1 - 4 * g / a
    u_e = (1 - math.sqrt(disc)) / 2 if disc > 0 else None  # where the outside word reaches 1
    lo = 0.0 if u_e is not None and u_e < u2 else p.delta * G(u2)
    return lo / p.beta, hi / p.beta


def _face_block_eigenvalues(p: Params, Er: Fraction, gap: Fraction) -> tuple[float, float]:
    """Numerical E,A-block eigenvalues, avoiding small-root cancellation.

    The determinant is delta*eta*Er*(2*Er-1); use the signed root gap
    directly. The larger-magnitude negative root is evaluated first and
    the other is det/root. Decimal avoids intermediate overflow/underflow
    over the finite binary64 parameter range; this is not an error enclosure.
    """
    delta, eta = Fraction(p.delta), Fraction(p.eta)
    tr = -delta * Er * Er - eta
    det = delta * eta * Er * gap
    # At the upper root gap = 2*Er-1, so the discriminant equals
    # (delta*Er**2 - eta)**2 + 4*delta*eta*Er*(1-Er) >= 0.
    # At the lower root det <= 0, so it is nonnegative there too.
    disc = tr * tr - 4 * det
    def decimal(x: Fraction) -> Decimal:
        return Decimal(x.numerator) / Decimal(x.denominator)
    with localcontext() as ctx:
        ctx.prec = 40
        large = (decimal(tr) - decimal(disc).sqrt()) / 2
        small = decimal(det) / large
        return float(large), float(small)


def equilibria(p: Params, lam: float) -> list[Equilibrium]:
    """Equilibria in the cube for constant force lam > 0, with local stability.

    Vanature/saddle flags use exact signs for the supplied parameters.
    A zero eigenvalue with no positive eigenvalue leaves the strict
    linear test undecided; no nonlinear classification is inferred.
    Displayed states and eigenvalues remain numerical approximations.
    """
    res = [Equilibrium("asis", ASIS, True, tuple(eigenvalues3(jacobian(p, (1 - 1e-9, 0.0, 1.0), lam))))]
    res.append(Equilibrium("origin_face", (0.0, 0.0, 1.0), False))
    geo = _vanature_geometry(p, lam)
    if geo is not None:
        for kind, Er, upper in (("vanature", geo.upper, True), ("saddle", geo.lower, False)):
            if Er <= 0:
                continue
            state = _face_state(geo, upper)
            mu = _face_rate(p, geo, upper)
            signed_gap = geo.gap if upper else -geo.gap
            eigs = tuple(sorted((complex(float(mu)), *(complex(x) for x in _face_block_eigenvalues(p, Er, signed_gap))),
                                key=lambda z: (z.real, z.imag)))
            # tr < 0; det sign is + for the upper root, - for the
            # distinct positive lower root, and zero at collision.
            if mu > 0 or (not upper and geo.disc > 0):
                stable = False
            elif mu < 0 and geo.disc > 0:
                stable = True
            else:
                stable = None
            res.append(Equilibrium(kind, state, stable, eigs))
            if geo.disc == 0:
                break
    for state in eclipse_equilibria(p, lam):
        eigs = eigenvalues3(jacobian(p, state, lam))
        res.append(Equilibrium("eclipse", state, _stable(eigs), tuple(eigs)))
    return res


# --- Regions of return and no return (Proposition 3) ---------------------------

def in_return_r1(p: Params, s: State, lam: float) -> bool:
    """Exact R1 inequality for the finite represented inputs, not an integration-error bound."""
    C, E, A = s
    if not C > 0:
        return False
    e, a = Fraction(E), Fraction(A)
    return Fraction(p.beta) * Fraction(lam) > Fraction(p.delta) * max(1 - a, e)


def in_return_r2(p: Params, s: State, lam: float) -> bool:
    """Exact R2 inequalities for the finite represented inputs."""
    C, E, A = s
    if not (C > 0 and E < C):
        return False
    e, a = Fraction(E), Fraction(A)
    return (Fraction(p.alpha) * a * (1 - e) > Fraction(p.gamma) * e
            and Fraction(p.delta) * (1 - a) * (1 - e) <= Fraction(p.beta) * Fraction(lam))


def in_no_return(p: Params, s: State, lam: float) -> bool:
    """Exact V inequalities, including the positive C in the supporting box."""
    C, E, A = s
    if not (0 < C < E):
        return False
    c, e, a = map(Fraction, (C, E, A))
    a0 = max(a, 1 - e + c)
    return (Fraction(p.alpha) * a0 < Fraction(p.gamma) * e
            and Fraction(p.delta) * (1 - a0) * (1 - e) >= Fraction(p.beta) * Fraction(lam))


def kick_absorbed(p: Params, E_kick: float) -> bool:
    """A kick from Asis to (1, E_kick, 1) is absorbed for every lam > 0 when E_kick < alpha/(alpha+gamma)."""
    a, g = Fraction(p.alpha), Fraction(p.gamma)
    return Fraction(E_kick) * (a + g) < a


# --- Contradiction entropy and finite-tolerance bounds --------------------------

def contradiction_entropy(s: State) -> float:
    """H = Shannon entropy (bits) of the told-true / told-false split p = C/(C+E)."""
    C, E, _ = s
    if C + E <= 0:
        raise ValueError("contradiction entropy is undefined when C + E = 0")
    q = C / (C + E)
    return max(0.0, -sum(x * math.log2(x) for x in (q, 1 - q) if x > 0))


def t_eps_a_priori(p: Params, lam: float, E0: float, A0: float, eps: float) -> float | None:
    """Upper bound on T_eps when beta lam > delta max(1 - A0, E0); None when the condition fails."""
    r = p.beta * lam - p.delta * max(1 - A0, E0)
    if r <= 0:
        return None
    return max(0.0, math.log(E0 / eps)) / r if E0 > 0 else 0.0


def t_eps_a_posteriori(p: Params, lam: float, E0: float, A_min: float, eps: float) -> float | None:
    """Upper bound on T_eps from the lowest A seen on [0, T_eps]; None when the condition fails."""
    r = p.beta * lam - p.delta * (1 - A_min)
    if r <= 0:
        return None
    return max(0.0, math.log(E0 / eps)) / r if E0 > 0 else 0.0


# --- Reference integrator ------------------------------------------------------

# Dormand-Prince 5(4) tableau
_C = (0, 1 / 5, 3 / 10, 4 / 5, 8 / 9, 1, 1)
_A = (
    (),
    (1 / 5,),
    (3 / 40, 9 / 40),
    (44 / 45, -56 / 15, 32 / 9),
    (19372 / 6561, -25360 / 2187, 64448 / 6561, -212 / 729),
    (9017 / 3168, -355 / 33, 46732 / 5247, 49 / 176, -5103 / 18656),
    (35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84),
)
_B5 = (35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84, 0)
_B4 = (5179 / 57600, 0, 7571 / 16695, 393 / 640, -92097 / 339200, 187 / 2100, 1 / 40)


def _log_or_zero(value: float) -> float | None:
    return None if value == 0 else math.log(value)


def _unit(value: float) -> float:
    return min(max(value, 0.0), 1.0)


@dataclass(frozen=True)
class Checkpoint:
    """Continuation state, not a displayed (C, E, A) triple.

    For logarithmically integrated coordinates, None means the zero face;
    every finite nonpositive logarithm represents a positive component, even
    if exp rounds to zero. Restoration integrates C directly: in that mode
    linear_c holds the represented C and log_c is None. It does not certify
    an exact zero of the mathematical restored system. c_from_direct marks
    C carried from a direct integration or reconstructed from a direct C
    since the last explicit C edit; it is not an error bound.
    """
    log_c: float | None
    log_e: float | None
    a: float
    linear_c: float | None = None
    c_from_direct: bool = False

    def __post_init__(self) -> None:
        if not isinstance(self.c_from_direct, bool):
            raise ValueError("c_from_direct must be a boolean")
        def valid(value, lo, hi) -> bool:
            return (isinstance(value, (int, float)) and not isinstance(value, bool)
                    and math.isfinite(value) and lo <= value <= hi)

        for name in ("log_c", "log_e"):
            value = getattr(self, name)
            if value is not None and not valid(value, -math.inf, 0):
                raise ValueError(f"{name} must be None or a finite nonpositive logarithm")
        if not valid(self.a, 0, 1):
            raise ValueError("checkpoint A must lie in [0, 1]")
        if self.linear_c is not None:
            if self.log_c is not None or not valid(self.linear_c, 0, 1):
                raise ValueError("linear C must lie in [0, 1] and have no separate log C")

    @classmethod
    def from_state(cls, state: State, *, linear: bool = False) -> Checkpoint:
        C, E, A = state
        if not all(0 <= x <= 1 for x in state):
            raise ValueError("initial state must lie in [0, 1]^3")
        return cls(None if linear else _log_or_zero(C), _log_or_zero(E), A,
                   C if linear else None)

    @property
    def state(self) -> State:
        """The rounded triple for display and ordinary numerical comparisons."""
        C = (self.linear_c if self.linear_c is not None else
             0.0 if self.log_c is None else math.exp(self.log_c))
        return C, 0.0 if self.log_e is None else math.exp(self.log_e), self.a

    @property
    def has_c(self) -> bool:
        return self.linear_c > 0 if self.linear_c is not None else self.log_c is not None

    @property
    def c_exceeds_e(self) -> bool:
        """Strict C > E; a direct or reconstructed C cannot break a displayed tie."""
        if self.linear_c is not None or self.c_from_direct:
            # Astra:S3-02a/b: conversion may have rounded away the original
            # log C. Continuing in log mode does not recover that ordering.
            c, e, _ = self.state
            return c > e
        if self.log_c is None:
            return False
        return self.log_e is None or self.log_c > self.log_e

    @property
    def c_underflows(self) -> bool:
        """A positive logarithmic C that cannot be represented directly."""
        return self.log_c is not None and self.state[0] == 0.0

    def with_updates(self, *, c: float | None = None, e: float | None = None,
                     a: float | None = None) -> Checkpoint:
        """An intentional coordinate edit; retain unedited logarithms."""
        if not all(0 <= x <= 1 for x in (c, e, a) if x is not None):
            raise ValueError("updated coordinates must lie in [0, 1]")
        changes = {}
        if c is not None:
            # A deliberate replacement is a new C, not continuation of the
            # old one. In direct mode, a later log conversion still needs
            # the provenance restriction, even for an explicitly set C.
            changes["c_from_direct"] = False
            if self.linear_c is not None:
                changes["linear_c"] = c
            else:
                changes["log_c"] = _log_or_zero(c)
        if e is not None:
            changes["log_e"] = _log_or_zero(e)
        if a is not None:
            changes["a"] = a
        return replace(self, **changes)


@dataclass
class Trajectory:
    t: list[float]
    states: list[State]
    checkpoint: Checkpoint | None = None

    @property
    def final(self) -> State:
        """Rounded final triple; use checkpoint, not final, to resume a run."""
        return self.states[-1]


def _stationary(s0: State | Checkpoint, *, linear: bool = False) -> Trajectory:
    """With no accepted advance, keep the existing checkpoint in its own mode."""
    cp = s0 if isinstance(s0, Checkpoint) else Checkpoint.from_state(s0, linear=linear)
    return Trajectory([0.], [cp.state], cp)


def _c_from_direct(s0: State | Checkpoint) -> bool:
    return isinstance(s0, Checkpoint) and (s0.linear_c is not None or s0.c_from_direct)


def _dopri(f: Callable[[float, list[float]], list[float]], y: list[float], t_end: float, rtol: float,
           atol: float, max_steps: int) -> tuple[list[float], list[list[float]]]:
    """Adaptive Dormand-Prince 5(4) from t = 0 to t_end; returns the accepted times and points."""
    n = len(y)
    t, h = 0.0, 1e-3
    ts, ys = [0.0], [y]
    k1 = f(t, y)
    for _ in range(max_steps):
        if t >= t_end:
            break
        h = min(h, t_end - t)
        ks = [k1]
        for i in range(1, 7):
            yi = [y[m] + h * sum(_A[i][j] * ks[j][m] for j in range(i)) for m in range(n)]
            ks.append(f(t + _C[i] * h, yi))
        y5 = [y[m] + h * sum(_B5[j] * ks[j][m] for j in range(7)) for m in range(n)]
        y4 = [y[m] + h * sum(_B4[j] * ks[j][m] for j in range(7)) for m in range(n)]
        err = max(abs(y5[m] - y4[m]) / (atol + rtol * max(abs(y[m]), abs(y5[m]))) for m in range(n))
        if err <= 1:
            t += h
            y = y5
            k1 = ks[6]
            ts.append(t)
            ys.append(y)
        h *= min(5.0, max(0.2, 0.9 * (err if err > 0 else 1e-10) ** -0.2))
    return ts, ys


def _log_vars(s0: State | Checkpoint) -> tuple[list[float], Callable[[list[float]], State], bool, bool]:
    cp = s0 if isinstance(s0, Checkpoint) else Checkpoint.from_state(s0)
    lc = _log_or_zero(cp.linear_c) if cp.linear_c is not None else cp.log_c
    le = cp.log_e
    zc, ze = lc is None, le is None
    y = [0.0 if zc else lc, 0.0 if ze else le, cp.a]

    def unpack(y: list[float]) -> State:
        return (0.0 if zc else math.exp(min(y[0], 0.0)),
                0.0 if ze else math.exp(min(y[1], 0.0)),
                _unit(y[2]))

    return y, unpack, zc, ze


def _linear_vars(s0: State | Checkpoint) -> tuple[list[float], bool]:
    """C is represented directly when restoration can revive the zero face."""
    cp = s0 if isinstance(s0, Checkpoint) else Checkpoint.from_state(s0, linear=True)
    C = cp.state[0]
    if cp.c_underflows:
        raise ValueError("positive checkpoint C underflows in the direct-C restoration solver")
    ze = cp.log_e is None
    return [C, 0.0 if ze else cp.log_e, cp.a], ze


def _checkpoint(y: list[float], zc: bool, ze: bool, *, linear: bool = False,
                c_from_direct: bool = False) -> Checkpoint:
    # Use the same cube projection as the displayed output, but do not
    # exponentiate the logarithms. The checkpoint belongs to t[-1].
    if not all(math.isfinite(x) for x in y):
        raise ValueError("cannot checkpoint a nonfinite integration state")
    return Checkpoint(None if linear or zc else min(y[0], 0.0),
                      None if ze else min(y[1], 0.0), _unit(y[2]),
                      _unit(y[0]) if linear else None,
                      c_from_direct=linear or c_from_direct)


def simulate(p: Params, s0: State | Checkpoint, lam: Force, t_end: float, rtol: float = 1e-10,
             atol: float = 1e-12, max_steps: int = 2_000_000) -> Trajectory:
    """Adaptive RK in the variables (ln C, ln E, A), as in the paper's numerical checks.

    The faces C = 0 and E = 0 are invariant, so a zero component stays exactly zero.
    Pass a previous trajectory's checkpoint to continue without rounding its
    logarithms. Force callbacks are still evaluated in local time from zero;
    shift a moving force by the elapsed time when continuing that schedule.
    """
    if t_end == 0.:
        return _stationary(s0)
    y, unpack, zc, ze = _log_vars(s0)

    def f(t: float, y: list[float]) -> list[float]:
        C, E, A = unpack(y)
        lt = _force(lam, t)
        return [
            0.0 if zc else p.alpha * A * (1 - C) - p.gamma * E,
            0.0 if ze else -p.beta * lt + p.delta * (1 - A) * (1 - E),
            p.eta * (1 - pos(E - C) - A),
        ]

    ts, ys = _dopri(f, y, t_end, rtol, atol, max_steps)
    if ts[-1] == 0.:
        return _stationary(s0)
    return Trajectory(ts, [unpack(y) for y in ys],
                      _checkpoint(ys[-1], zc, ze, c_from_direct=_c_from_direct(s0)))


# --- Rivals and rehearsal (optional extensions, not in the paper) --------------
#
# Rivals are self-descriptions of one speaker that compete for the same place, so
# the C of each one also falls with the C of its rivals. A self that keeps
# restating what it is also wears the outside word down, the faster the more
# firmly it holds itself (rehearsal, strength rho):
#
#     dC_i/dt = alpha A_i C_i (1 - C_i - kappa sum_j C_j) - gamma E_i C_i
#     dE_i/dt = -(beta lam + rho C_i) E_i + delta (1 - A_i)(1 - E_i) E_i
#
# where j runs over the rivals of cell i. A is the paper's. With no rivals (or
# kappa = 0) and rho = 0, this is the paper's system exactly. With kappa > 1 the competition is
# winner-take-all: whichever rival is ahead once the rating fades takes C = 1 and the
# others go to 0, and a cell at Asis cannot be displaced by a rival that is not yet
# there. The owner chose (2026-10-25) that only rivals named by the user compete,
# and that rehearsal wears the rating down steadily, in proportion to C.

KAPPA = 2.0  # rivalry strength; any value above 1 is winner-take-all
RHO = 0.0  # rehearsal strength; 0 is the paper
OMEGA = 0.0  # "we" coupling strength: linked speakers share wholeness A; 0 is the paper
KAPPA_R = 0.0  # restoration strength: linked speakers share their hold C (Confinite); 0 is the paper


def we_share(states: list[State], links: list[list[int]], omega: float, i: int) -> float:
    """The "we" coupling's pull on cell i's wholeness: omega * sum over linked j of (A_j - A_i)."""
    return omega * sum(states[j][2] - states[i][2] for j in links[i])


def rhs_linked(p: Params, states: list[State], lam: float, links: list[list[int]], omega: float) -> list[State]:
    """Right-hand side for cells linked by "we" (no rivals, no rehearsal): the paper's
    system for each cell, with the coupling added to dA/dt."""
    out = []
    for i, s in enumerate(states):
        dC, dE, dA = rhs(p, s, lam)
        out.append((dC, dE, dA + we_share(states, links, omega, i)))
    return out


def rhs_rivals(p: Params, states: list[State], lam: float, rivals: list[list[int]],
               kappa: float = KAPPA, rho: float = RHO, links: list[list[int]] | None = None,
               omega: float = OMEGA, kappa_r: float = KAPPA_R) -> list[State]:
    """Right-hand side of the whole system simulate_rivals runs: rivalry (rivals[i] lists
    the rivals of cell i), rehearsal, the "we" coupling, and the shared hold kappa_r along
    the same links. It is rivC, rivE and rivA of lean/Rivals.lean, and with kappa_r > 0
    srC of lean/SharedRivals.lean."""
    links = links or [[] for _ in states]
    m = [[1.0 if j in links[i] else 0.0 for j in range(len(states))] for i in range(len(states))]
    out = []
    for i, (C, E, A) in enumerate(states):
        crowd = kappa * sum(states[j][0] for j in rivals[i])
        out.append((
            p.alpha * A * C * (1 - C - crowd) - p.gamma * E * C + restore(states, m, kappa_r, i),
            -(p.beta * lam + rho * C) * E + p.delta * (1 - A) * (1 - E) * E,
            p.eta * (1 - pos(E - C) - A) + we_share(states, links, omega, i),
        ))
    return out


def simulate_rivals(p: Params, states: list[State | Checkpoint], lam: Force, t_end: float, rivals: list[list[int]],
                    kappa: float = KAPPA, rho: float = RHO, rtol: float = 1e-10, atol: float = 1e-12,
                    max_steps: int = 2_000_000, links: list[list[int]] | None = None,
                    omega: float = OMEGA, kappa_r: float = KAPPA_R) -> list[Trajectory]:
    """Run cells that compete as rivals together, with rehearsal at strength rho; one
    trajectory per cell, on shared times.

    Same variables and integrator as simulate, so a cell with no rivals and rho = 0
    follows the paper's system, and the faces C = 0 and E = 0 stay invariant.

    links (optional, the "we" coupling): for each cell, the cells it is linked to by a
    "we" (Ambiture). Linked cells share wholeness: each one's A is drawn toward the
    others' at rate omega, dA_i/dt gains omega * sum over linked j of (A_j - A_i).
    With omega = 0 (the default) links change nothing. Proved in lean/WeLink.lean:
    the coupling leaves Asis a resting point and never slows the return of wholeness.

    kappa_r (optional, the Confinite Theory's restoration): linked cells also share their
    hold, dC_i/dt gains kappa_r * sum over linked j of (C_j - C_i) (shares m_ij = 1 along the
    same links). With kappa_r = 0 (the default) nothing changes. C is then integrated as it
    is, not in ln C, because a linked hold at 0 is revived by a living one (lean/Confinite.lean,
    NetFates.lean). Restoration alone keeps Kamke's order; with rivals the combination is
    proved in lean/SharedRivals.lean."""
    if kappa < 0 or rho < 0 or omega < 0 or kappa_r < 0:
        raise ValueError("kappa, rho, omega and kappa_r must be 0 or more")
    if len(rivals) != len(states) or any(j == i or not 0 <= j < len(states) for i, r in enumerate(rivals) for j in r):
        raise ValueError("rivals must list, for each cell, the other cells it competes with")
    links = links or [[] for _ in states]
    if len(links) != len(states) or any(j == i or not 0 <= j < len(states) or i not in links[j]
                                        for i, r in enumerate(links) for j in r):
        raise ValueError("links must list, for each cell, the other cells it is linked to, both ways")
    if t_end == 0.:
        return [_stationary(s, linear=kappa_r > 0 and any(links)) for s in states]
    if kappa_r > 0 and any(links):
        return _simulate_shared(p, states, lam, t_end, rivals, kappa, rho, links, omega, kappa_r,
                                rtol, atol, max_steps)

    packed = [_log_vars(s) for s in states]
    y0 = [x for y, *_ in packed for x in y]

    def cells(y: list[float]) -> list[State]:
        return [unpack(y[3 * k:3 * k + 3]) for k, (_, unpack, _, _) in enumerate(packed)]

    def f(t: float, y: list[float]) -> list[float]:
        ss = cells(y)
        lt = _force(lam, t)
        out: list[float] = []
        for i, ((C, E, A), (_, _, zc, ze)) in enumerate(zip(ss, packed)):
            crowd = kappa * sum(ss[j][0] for j in rivals[i])
            share = we_share(ss, links, omega, i)
            out += [
                0.0 if zc else p.alpha * A * (1 - C - crowd) - p.gamma * E,
                0.0 if ze else -p.beta * lt - rho * C + p.delta * (1 - A) * (1 - E),
                p.eta * (1 - pos(E - C) - A) + share,
            ]
        return out

    ts, ys = _dopri(f, y0, t_end, rtol, atol, max_steps)
    if ts[-1] == 0.:
        return [_stationary(s) for s in states]
    per_time = [cells(y) for y in ys]
    return [Trajectory(ts, [row[k] for row in per_time],
                       _checkpoint(ys[-1][3 * k:3 * k + 3], packed[k][2], packed[k][3],
                                   c_from_direct=_c_from_direct(states[k])))
            for k in range(len(states))]



# --- Restoration (The Confinite Theory of Infinity; optional, not in the app) --
#
# Respectives that share information restore each other's hold:
#
#     dC_i/dt = alpha A_i C_i (1 - C_i) - gamma E_i C_i + kappa_r sum_j m_ij (C_j - C_i)
#
# with m_ij >= 0 how much i and j share (normalized mutual information in the paper,
# so m_ij = m_ji), and E_i, A_i following the paper. kappa_r is not the rival kappa:
# restoration helps, rivals compete. With kappa_r = 0 each cell is the paper's.
# Proved in lean/Confinite.lean.

def _simulate_shared(p: Params, states: list[State | Checkpoint], lam: Force, t_end: float, rivals: list[list[int]],
                     kappa: float, rho: float, links: list[list[int]], omega: float, kappa_r: float,
                     rtol: float, atol: float, max_steps: int) -> list[Trajectory]:
    """simulate_rivals with restoration on the links: C as it is (clamped to [0, 1]), E in ln E."""
    m = [[1.0 if j in links[i] else 0.0 for j in range(len(states))] for i in range(len(states))]
    packed = [_linear_vars(s) for s in states]
    zero_e = [ze for _, ze in packed]
    y0 = [x for y, _ in packed for x in y]

    def cells(y: list[float]) -> list[State]:
        return [(min(max(y[3 * k], 0.0), 1.0), 0.0 if ze else math.exp(min(y[3 * k + 1], 0.0)),
                 min(max(y[3 * k + 2], 0.0), 1.0)) for k, ze in enumerate(zero_e)]

    def f(t: float, y: list[float]) -> list[float]:
        ss = cells(y)
        lt = _force(lam, t)
        out: list[float] = []
        for i, ((C, E, A), ze) in enumerate(zip(ss, zero_e)):
            crowd = kappa * sum(ss[j][0] for j in rivals[i])
            out += [
                p.alpha * A * C * (1 - C - crowd) - p.gamma * E * C + restore(ss, m, kappa_r, i),
                0.0 if ze else -p.beta * lt - rho * C + p.delta * (1 - A) * (1 - E),
                p.eta * (1 - pos(E - C) - A) + we_share(ss, links, omega, i),
            ]
        return out

    ts, ys = _dopri(f, y0, t_end, rtol, atol, max_steps)
    if ts[-1] == 0.:
        return [_stationary(s, linear=True) for s in states]
    per_time = [cells(y) for y in ys]
    return [Trajectory(ts, [row[k] for row in per_time],
                       _checkpoint(ys[-1][3 * k:3 * k + 3], False, zero_e[k], linear=True))
            for k in range(len(states))]


def restore(states: list[State], m: list[list[float]], kappa_r: float, i: int) -> float:
    """Restoration's pull on cell i's hold: kappa_r * sum over j of m[i][j] * (C_j - C_i)."""
    return kappa_r * sum(m[i][j] * (states[j][0] - states[i][0]) for j in range(len(states)))


def rhs_restored(p: Params, states: list[State], lam: float, m: list[list[float]],
                 kappa_r: float) -> list[State]:
    """Right-hand side of the network of respectives: the paper's system for each cell,
    with restoration added to dC/dt (netC, exoE, exoA of lean/Confinite.lean)."""
    out = []
    for i, s in enumerate(states):
        dC, dE, dA = rhs(p, s, lam)
        out.append((dC + restore(states, m, kappa_r, i), dE, dA))
    return out


def simulate_restored(p: Params, states: list[State | Checkpoint], lam: Force, t_end: float,
                      m: list[list[float]], kappa_r: float, rtol: float = 1e-10,
                      atol: float = 1e-12, max_steps: int = 2_000_000) -> list[Trajectory]:
    """Run a network of respectives with restoration; one trajectory per cell, on shared
    times. C and A are integrated as they are (restoration can lift a hold off 0, so
    C = 0 is not a resting face here); E in ln E, so E = 0 stays exactly 0."""
    if kappa_r < 0 or any(x < 0 for row in m for x in row):
        raise ValueError("kappa_r and every m[i][j] must be 0 or more")
    if len(m) != len(states) or any(len(row) != len(states) for row in m):
        raise ValueError("m must give a share for every pair of cells")
    if t_end == 0.:
        return [_stationary(s, linear=True) for s in states]
    packed = [_linear_vars(s) for s in states]
    zero_e = [ze for _, ze in packed]
    y0 = [x for y, _ in packed for x in y]

    def cells(y: list[float]) -> list[State]:
        return [(min(max(y[3 * k], 0.0), 1.0), 0.0 if ze else math.exp(min(y[3 * k + 1], 0.0)),
                 min(max(y[3 * k + 2], 0.0), 1.0)) for k, ze in enumerate(zero_e)]

    def f(t: float, y: list[float]) -> list[float]:
        ss = cells(y)
        lt = _force(lam, t)
        out: list[float] = []
        for i, ((C, E, A), ze) in enumerate(zip(ss, zero_e)):
            out += [
                p.alpha * A * C * (1 - C) - p.gamma * E * C + restore(ss, m, kappa_r, i),
                0.0 if ze else -p.beta * lt + p.delta * (1 - A) * (1 - E),
                p.eta * (1 - pos(E - C) - A),
            ]
        return out

    ts, ys = _dopri(f, y0, t_end, rtol, atol, max_steps)
    if ts[-1] == 0.:
        return [_stationary(s, linear=True) for s in states]
    per_time = [cells(y) for y in ys]
    return [Trajectory(ts, [row[k] for row in per_time],
                       _checkpoint(ys[-1][3 * k:3 * k + 3], False, zero_e[k], linear=True))
            for k in range(len(states))]

def net_fates(states: list[State], m: list[list[float]], kappa_r: float = 1.0) -> list[str]:
    """The three fates of lean/NetFates.lean, read off the links and the starting holds.

    Restoration pulls cell i toward j when m[i][j] > 0, so a chain follows those links.
    A cell is "lost" when no chain leads from it to a cell holding something at the
    start (its hold stays exactly 0 for good), "home" when every cell it has a chain to
    is reached (it comes home under any force where one self does: above lambda_c, and at
    lambda_c when alpha > gamma), and "held" when it is reached but has a chain to a lost
    cell (alive after the start, held below a fixed level below 1 for good). With shares
    that go both ways no cell is "held". With kappa_r = 0 there are no chains."""
    k = len(states)
    linked = [[kappa_r > 0 and m[i][j] > 0 for j in range(k)] for i in range(k)]
    reach = []
    for i in range(k):
        seen, todo = {i}, [i]
        while todo:
            a = todo.pop()
            for b in range(k):
                if linked[a][b] and b not in seen:
                    seen.add(b)
                    todo.append(b)
        reach.append(seen)
    reached = [any(states[j][0] > 0 for j in reach[i]) for i in range(k)]
    return ["lost" if not reached[i] else "home" if all(reached[j] for j in reach[i]) else "held"
            for i in range(k)]



# Groups below lambda_c: the group threshold and let-go surface (lean/NetCurve.lean) and
# lasting Eclipse for groups (lean/NetLasting.lean).

def group_comes_home(p: Params, states: list[State], lam: float, m: list[list[float]],
                     kappa_r: float, t_end: float = 2000.0) -> bool:
    """Whether every cell of the group ends at Asis (NetCurve.NHome)."""
    trs = simulate_restored(p, states, lam, t_end, m, kappa_r)
    return all(classify(tr.final) == "asis" for tr in trs)


def group_lets_go(p: Params, states: list[State], lam: float, m: list[list[float]],
                  kappa_r: float, t_end: float = 2000.0, tol: float = 1e-3) -> bool:
    """Whether every cell of the group ends at the let-go rest V (NetCurve.NLetGo)."""
    V = letgo_rest(p, lam)
    if V is None:
        return False
    trs = simulate_restored(p, states, lam, t_end, m, kappa_r)
    return all(all(abs(x - y) < tol for x, y in zip(tr.final, V)) for tr in trs)


def group_home_threshold(p: Params, lam: float, E0s: list[float], A0s: list[float],
                         m: list[list[float]], kappa_r: float, t_end: float = 2000.0,
                         iters: int = 30) -> float:
    """The group threshold (NetCurve.thrN): the smallest self C0, the same for every cell,
    from which the group with outside words E0s and wholeness A0s comes home, by halving.
    It lies between one self's thresholds at the group's extremes (NetCurve.le_thrN,
    thrN_le) and equals one self's for a group whose cells start alike (thrN_alike)."""
    def home(c: float) -> bool:
        return group_comes_home(p, [(c, e, a) for e, a in zip(E0s, A0s)], lam, m, kappa_r, t_end)
    if not home(1.0):
        return 1.0
    lo, hi = 0.0, 1.0
    for _ in range(iters):
        mid = (lo + hi) / 2
        if home(mid):
            hi = mid
        else:
            lo = mid
    return hi


def group_letgo_threshold(p: Params, lam: float, E0s: list[float], A0s: list[float],
                          m: list[list[float]], kappa_r: float, t_end: float = 2000.0,
                          iters: int = 30) -> float:
    """The group let-go surface (NetCurve.lgN): the largest common self C0 from which the
    group lets go, by halving. Never above group_home_threshold (NetCurve.lgN_le_thrN)."""
    def letgo(c: float) -> bool:
        return group_lets_go(p, [(c, e, a) for e, a in zip(E0s, A0s)], lam, m, kappa_r, t_end)
    if letgo(1.0):
        return 1.0
    if not letgo(0.0):
        return 0.0
    lo, hi = 0.0, 1.0
    for _ in range(iters):
        mid = (lo + hi) / 2
        if letgo(mid):
            lo = mid
        else:
            hi = mid
    return lo


def group_lasting(p: Params, lam: float, states: list[State], m: list[list[float]],
                  kappa_r: float, t_end: float = 3000.0, tol: float = 1e-4) -> State | None:
    """The lasting resting Eclipse every cell of the group settles at, if they all settle at
    the same one (NetLasting.n_lasting_attracts); None otherwise."""
    trs = simulate_restored(p, states, lam, t_end, m, kappa_r)
    ends = [tr.final for tr in trs]
    for rest in eclipse_equilibria(p, lam):
        if all(max(abs(x - y) for x, y in zip(end, rest)) < tol for end in ends):
            return rest
    return None


def classify(s: State, tol: float = 1e-4) -> str:
    """Name the end state a trajectory sits at: asis, vanature, eclipse or unresolved."""
    C, E, A = s
    if abs(C - 1) < tol and E < tol and abs(A - 1) < tol:
        return "asis"
    if C < tol:
        return "vanature"
    if E > C:
        return "eclipse"
    return "unresolved"


def comes_home(p: Params, s0: State, lam: float, t_end: float = 2000.0) -> bool:
    """Whether the path from s0 ends at Asis (Threshold.Home in lean/Threshold.lean)."""
    return classify(simulate(p, s0, lam, t_end).final) == "asis"


def home_threshold(p: Params, lam: float, E0: float, A0: float, t_end: float = 2000.0,
                   iters: int = 30) -> float:
    """The threshold curve (Threshold.thr in lean/Threshold.lean): the smallest self C0 from
    which (C0, E0, A0) comes home, found by halving. A start in the cube comes home exactly when
    its C0 is above this number (Threshold.home_iff). 1.0 means no start with this E0, A0 does."""
    if not comes_home(p, (1.0, E0, A0), lam, t_end):
        return 1.0
    lo, hi = 0.0, 1.0
    for _ in range(iters):
        mid = (lo + hi) / 2
        if comes_home(p, (mid, E0, A0), lam, t_end):
            hi = mid
        else:
            lo = mid
    return hi


def graph_boxes(f: Callable[[float, float], float], n: int, samples: int = 3) -> set[tuple[int, int, int]]:
    """The boxes of side 1/n that the graph of f over the unit square meets (NoFractal.boxes in
    lean/NoFractal.lean), read off a samples x samples lattice in each grid cell, corners included:
    (i, j, k) when some sampled (e, a) in cell (i, j) has floor(n f(e, a)) = k."""
    out = set()
    pts = [k / (n * samples) for k in range(n * samples + 1)]
    vals = {(x, y): f(x, y) for x in pts for y in pts}
    for i in range(n):
        for j in range(n):
            for u in range(samples + 1):
                for v in range(samples + 1):
                    x, y = pts[i * samples + u], pts[j * samples + v]
                    out.add((i, j, min(int(math.floor(n * vals[(x, y)])), n)))
    return out


def threshold_boxes(p: Params, lam: float, n: int, samples: int = 2, iters: int = 14) -> set[tuple[int, int, int]]:
    """The boxes of side 1/n that one self's home edge c = thr(e, a) meets. NoFractal.thr_boxes:
    always between n^2 and 4 n^2, so the edge is an ordinary surface, not a fractal."""
    return graph_boxes(lambda e, a: home_threshold(p, lam, e, a, iters=iters), n, samples)


def letgo_rest(p: Params, lam: float) -> State | None:
    """The let-go rest V = (0, v, 1 - v) when it is a trap (lean/Split.lean): v is the larger root
    of delta v (1 - v) = beta lam, with 1/2 < v < 1 and alpha (1 - v) < gamma v. Split.v_exists:
    there is one for every 0 < lam < lambda_c. None when there is no such trap."""
    if not lam > 0:
        return None
    geo = _vanature_geometry(p, lam)
    # For positive force the upper root is strictly below 1; positive
    # discriminant means it is strictly above 1/2. Check the same exact
    # sign used by equilibria, not the displayed coordinates.
    if geo is None or geo.disc <= 0 or _face_rate(p, geo, upper=True) >= 0:
        return None
    return _face_state(geo, upper=True)


def lets_go(p: Params, s0: State, lam: float, t_end: float = 2000.0, tol: float = 1e-3) -> bool:
    """Whether the path from s0 ends at the let-go rest V (Split.LetGo in lean/Split.lean)."""
    V = letgo_rest(p, lam)
    if V is None:
        return False
    end = simulate(p, s0, lam, t_end).final
    return all(abs(x - y) < tol for x, y in zip(end, V))


def letgo_threshold(p: Params, lam: float, E0: float, A0: float, t_end: float = 2000.0,
                    iters: int = 30) -> float:
    """The let-go surface (Split.lg in lean/Split.lean): the largest self C0 from which
    (C0, E0, A0) lets go, found by halving. A start with C0 < 1 lets go exactly when C0 is below
    this number (Split.letgo_iff); it is never above home_threshold (Split.lg_le_thr). Between
    the two the start neither lets go nor comes home (Split.three_bands): a lasting Eclipse, or the
    saddle's surface. 0.0 means no start with this E0, A0 lets go."""
    if lets_go(p, (1.0, E0, A0), lam, t_end):
        return 1.0
    if not lets_go(p, (0.0, E0, A0), lam, t_end):
        return 0.0
    lo, hi = 0.0, 1.0
    for _ in range(iters):
        mid = (lo + hi) / 2
        if lets_go(p, (mid, E0, A0), lam, t_end):
            lo = mid
        else:
            hi = mid
    return lo
