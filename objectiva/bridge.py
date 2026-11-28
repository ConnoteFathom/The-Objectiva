"""The bridge to the Riemann Hypothesis (lean/Bridge.lean), in the engine's own numbers.

One map is shared: the mirror s -> 1 - conj(s), whose resting points are exactly the
critical line Re s = 1/2. The Riemann Hypothesis says every zero of zeta that is not
trivial rests under it. The let-go level delta E (1 - E) = beta lam keeps the same
reflection, and past lam = delta/(4 beta) its two roots rest under it too.

Built-in maths only (no outside libraries): zeta by Borwein's alternating-series method.
"""

import cmath
import math

from .dynamics import Params


def mirror(s: complex) -> complex:
    """Reflect s across the critical line Re s = 1/2."""
    s = complex(s)
    return 1 - s.conjugate()


def level(p: Params, lam: float, E: complex) -> complex:
    """The let-go level, delta E (1 - E) - beta lam: zero where let go rests."""
    return p.delta * E * (1 - E) - p.beta * lam


def letgo_levels(p: Params, lam: float) -> tuple[complex, complex]:
    """Both roots of delta E (1 - E) = beta lam, real or not (lower first)."""
    d = cmath.sqrt(1 - 4 * p.beta * lam / p.delta)
    return (1 - d) / 2, (1 + d) / 2


def line_force(p: Params) -> float:
    """The force delta/(4 beta) past which the let-go levels leave the real line for the critical line."""
    return p.delta / (4 * p.beta)


def _borwein(n: int) -> list[float]:
    d, acc = [], 0.0
    for i in range(n + 1):
        acc += n * math.factorial(n + i - 1) * 4 ** i / (math.factorial(n - i) * math.factorial(2 * i))
        d.append(acc)
    return d


_D = _borwein(60)


def riemann_zeta(s: complex) -> complex:
    """Zeta for Re s > -2 or so and |Im s| up to about 40 (good to ~1e-12 there); not at s = 1."""
    s = complex(s)
    n = len(_D) - 1
    tot = sum((-1) ** k * (_D[k] - _D[n]) / (k + 1) ** s for k in range(n))
    return -tot / (_D[n] * (1 - 2 ** (1 - s)))


# The first zeros of zeta above the real line (imaginary parts; real part 1/2).
FIRST_ZEROS = (14.134725141734693, 21.022039638771555, 25.010857580145688,
               30.424876125859513, 32.935061587739189, 37.586178158825671)


def dirichlet_beta(s: complex) -> complex:
    """L(s, chi_4) = 1 - 3^-s + 5^-s - ..., the Dirichlet L-function of the character mod 4
    that is not trivial, by the same alternating-series method; good near the strip for |Im s| < 40."""
    s = complex(s)
    n = len(_D) - 1
    return -sum((-1) ** k * (_D[k] - _D[n]) / (2 * k + 1) ** s for k in range(n)) / _D[n]


# The first zeros of L(s, chi_4) above the real line (imaginary parts; real part 1/2).
FIRST_BETA_ZEROS = (6.020948904697597, 10.243770304166555, 12.988098012312424)
