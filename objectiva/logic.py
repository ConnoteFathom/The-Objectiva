"""Logic layer of The Exonegalysis (Step 1, Sections 1-2; Step 2, Theorem 1).

Verdicts are Belnap-Dunn pairs (told_true, told_false). Sets live in a finite
universe here: the engine represents Omega by the elements it is given.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from typing import Hashable, Iterable, Mapping


@dataclass(frozen=True, order=False)
class Verdict:
    """A verdict (a, d): a = told true, d = told false, each 0 or 1."""

    a: int
    d: int

    def __post_init__(self) -> None:
        if self.a not in (0, 1) or self.d not in (0, 1):
            raise ValueError(f"verdict records must be 0 or 1, got {(self.a, self.d)}")

    # Knot negation ~(a, d) = (d, a)
    def __invert__(self) -> "Verdict":
        return Verdict(self.d, self.a)

    # Conjunction (min a, max d)
    def __and__(self, other: "Verdict") -> "Verdict":
        return Verdict(min(self.a, other.a), max(self.d, other.d))

    # Disjunction (max a, min d)
    def __or__(self, other: "Verdict") -> "Verdict":
        return Verdict(max(self.a, other.a), min(self.d, other.d))

    # Information order: self <= other when other tells everything self tells
    def __le__(self, other: "Verdict") -> bool:
        return self.a <= other.a and self.d <= other.d

    @property
    def designated(self) -> bool:
        """Told true, i.e. t or b."""
        return self.a == 1

    @property
    def is_knot(self) -> bool:
        return self.a == 1 and self.d == 1

    def __repr__(self) -> str:
        return _NAMES[(self.a, self.d)]


N = Verdict(0, 0)  # neither
T = Verdict(1, 0)  # true only
F = Verdict(0, 1)  # false only
B = Verdict(1, 1)  # both: a knot
VERDICTS = (N, T, F, B)
_NAMES = {(0, 0): "n", (1, 0): "t", (0, 1): "f", (1, 1): "b"}


def entangle(u: Verdict, w: Verdict) -> Verdict:
    """Recursive entanglement u (x) w = (max a, max d)."""
    return Verdict(max(u.a, w.a), max(u.d, w.d))


def withdraw(u: Verdict) -> Verdict:
    """Withdrawal W(a, d) = (a, 0): drop the told-false record, keep the told-true one."""
    return Verdict(u.a, 0)


def ambiture(u: Verdict, w: Verdict) -> Verdict:
    """The Ambiture operator A(u, w) = u (x) w. Fixed; idempotent."""
    return entangle(u, w)


class Valuation:
    """A verdict for each element of a finite universe; absent elements are n."""

    def __init__(self, verdicts: Mapping[Hashable, Verdict] | None = None):
        self._v = {x: v for x, v in (verdicts or {}).items() if v != N}

    def __getitem__(self, x: Hashable) -> Verdict:
        return self._v.get(x, N)

    def support(self) -> set:
        return set(self._v)

    def told_true(self) -> set:
        return {x for x, v in self._v.items() if v.a}

    def told_false(self) -> set:
        return {x for x, v in self._v.items() if v.d}

    def knot_set(self) -> set:
        """M_K: where the verdict is b."""
        return {x for x, v in self._v.items() if v.is_knot}

    def entangle(self, other: "Valuation") -> "Valuation":
        keys = self.support() | other.support()
        return Valuation({x: entangle(self[x], other[x]) for x in keys})

    def withdraw(self) -> "Valuation":
        return Valuation({x: withdraw(v) for x, v in self._v.items()})

    def __le__(self, other: "Valuation") -> bool:
        return all(self[x] <= other[x] for x in self.support() | other.support())

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Valuation) and self._v == other._v

    def __repr__(self) -> str:
        items = ", ".join(f"{x!r}: {v!r}" for x, v in sorted(self._v.items(), key=lambda kv: repr(kv[0])))
        return f"Valuation({{{items}}})"


def asserted(X: Iterable[Hashable]) -> Valuation:
    """[X]: t on X, n elsewhere."""
    return Valuation({x: T for x in X})


def negated(X: Iterable[Hashable]) -> Valuation:
    """~[X]: f on X, n elsewhere."""
    return Valuation({x: F for x in X})


def knot_operator(S: Iterable[Hashable], Bset: Iterable[Hashable]) -> Valuation:
    """K_B(S) = [S] (x) ~[B]: b on S&B, t on S-B, f on B-S, n elsewhere."""
    return asserted(S).entangle(negated(Bset))


def state_valuation(C: Iterable[Hashable], E: Iterable[Hashable]) -> Valuation:
    """v_Psi = A([C], ~[E]) = K_E(C)."""
    return knot_operator(C, E)


def is_eclipse(C: Iterable[Hashable], E: Iterable[Hashable]) -> bool:
    """Set form of the Eclipse: C is a subset of E."""
    return set(C) <= set(E)


def is_vanature(C: Iterable[Hashable]) -> bool:
    return not set(C)


def exonegalysis_limit(C: Iterable[Hashable], E: Iterable[Hashable]) -> tuple[set, set, Valuation]:
    """Set-level limit of Phi_Exo when E(t) -> empty: the state (C, {}) with verdict [C]."""
    C = set(C)
    return C, set(), state_valuation(C, E).withdraw()


# --- Formulas (Step 2, Theorem 1 setting) -------------------------------------

@dataclass(frozen=True)
class Atom:
    x: Hashable


@dataclass(frozen=True)
class Not:
    f: "Formula"


@dataclass(frozen=True)
class And:
    l: "Formula"
    r: "Formula"


@dataclass(frozen=True)
class Or:
    l: "Formula"
    r: "Formula"


Formula = Atom | Not | And | Or


def evaluate(f: Formula, v: Valuation) -> Verdict:
    match f:
        case Atom(x):
            return v[x]
        case Not(g):
            return ~evaluate(g, v)
        case And(l, r):
            return evaluate(l, v) & evaluate(r, v)
        case Or(l, r):
            return evaluate(l, v) | evaluate(r, v)
    raise TypeError(f"not a formula: {f!r}")


def atoms(f: Formula) -> set:
    match f:
        case Atom(x):
            return {x}
        case Not(g):
            return atoms(g)
        case And(l, r) | Or(l, r):
            return atoms(l) | atoms(r)
    raise TypeError(f"not a formula: {f!r}")


def entails(premises: Iterable[Formula], conclusion: Formula) -> bool:
    """Gamma |= rho in first-degree entailment, by checking all 4^n valuations of the atoms."""
    premises = list(premises)
    xs = sorted(set().union(atoms(conclusion), *(atoms(p) for p in premises)), key=repr)
    for vs in product(VERDICTS, repeat=len(xs)):
        v = Valuation(dict(zip(xs, vs)))
        if all(evaluate(p, v).designated for p in premises) and not evaluate(conclusion, v).designated:
            return False
    return True
