"""Step 4 of The Exonegalysis: the exact parts of its three outside mappings.

Mirrors lean/Synthesis.lean, so tests/test_lean.py can check each theorem on the engine's
own numbers. Nothing here runs in the app: the app has no attention heads and no generative
model, so these are guarantees about the paper's outside links, not features.

- Masked attention: withdraw the positions told false and not told true (E minus C) by
  adding -beta*lambda to their logits.
- Free energy: a Gaussian error's free energy as a function of precision, and the posterior
  weight of the self link under steady evidence against it.
- Description length: counting states (C, E) as finite sets, the finite part of the paper's
  Kolmogorov accounting (K itself is not computable).
"""

from __future__ import annotations

import math
from collections.abc import Iterable, Sequence

from objectiva.logic import Verdict


# I. Masked attention

def withdrawn(C: set, E: set) -> set:
    """The positions the mask withdraws: told false and not told true."""
    return set(E) - set(C)


def mask(j, W: set, b: float) -> float:
    return math.exp(-b) if j in W else 1.0


def logit(s: Sequence[float], W: set, b: float, j: int) -> float:
    return s[j] + (-b if j in W else 0.0)


def soft(s: Sequence[float]) -> list[float]:
    m = max(s)
    e = [math.exp(x - m) for x in s]
    z = sum(e)
    return [x / z for x in e]


def weights(s: Sequence[float], W: set, b: float) -> list[float]:
    """Masked attention weights: softmax of score + log(mask)."""
    return soft([logit(s, W, b, j) for j in range(len(s))])


def renormalized(s: Sequence[float], W: set, b: float) -> list[float]:
    """The same weights another way: plain weights times the mask, each row renormalized."""
    p = soft(s)
    q = [mask(j, W, b) * p[j] for j in range(len(s))]
    z = sum(q)
    return [x / z for x in q]


def withdrawn_bound(s: Sequence[float], W: set, b: float) -> float:
    """The paper's bound on the total weight left on the withdrawn positions."""
    sw = sum(math.exp(s[j]) for j in range(len(s)) if j in W)
    sk = sum(math.exp(s[j]) for j in range(len(s)) if j not in W)
    return math.exp(-b) * sw / sk


def limit(s: Sequence[float], W: set) -> list[float]:
    """Where the weights go as beta*lambda grows: softmax over the kept positions alone."""
    sk = sum(math.exp(s[j]) for j in range(len(s)) if j not in W)
    return [0.0 if j in W else math.exp(s[j]) / sk for j in range(len(s))]


def output(s: Sequence[float], W: set, b: float, v: Sequence[float]) -> float:
    return sum(w * x for w, x in zip(weights(s, W, b), v))


# II. Free energy

def gauss_f(m: float, p: float) -> float:
    """Free energy of a Gaussian error with mean square m at precision p (constants dropped)."""
    return p * m / 2 - math.log(p) / 2


def post_w(L0: float, r: float, t: float) -> float:
    """Posterior weight of the self link: log odds start at L0 and fall at rate r."""
    return 1.0 / (1.0 + math.exp(r * t - L0))


# III. Description length (finite part)

def reading(C: set, E: set, j) -> Verdict:
    """The verdict at one position: told true if in C, told false if in E."""
    return Verdict(int(j in C), int(j in E))


def with_knot(C: frozenset, E: frozenset, universe: Iterable):
    return (C, E, tuple(reading(C, E, j) for j in universe))
