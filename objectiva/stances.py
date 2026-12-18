"""Logic stances: which of the four verdicts a self can take as its own.

The owner's idea (2026-12-13): the reality a self perceives and communicates depends on which of
the four verdicts (true, false, both, neither) it can identify with, as, from or by. Any set of
the four is a stance, so there are 16. Same rules as lean/Stances.lean.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import product

from objectiva.logic import B, F, N, T, VERDICTS, Verdict, entangle


@dataclass(frozen=True)
class Stance:
    """Which verdicts the stance holds: neither, true only, false only, both."""

    n: bool
    t: bool
    f: bool
    b: bool

    def admits(self, v: Verdict) -> bool:
        return {N: self.n, T: self.t, F: self.f, B: self.b}[v]

    def neg_closed(self) -> bool:
        return all(self.admits(~v) for v in VERDICTS if self.admits(v))

    def ent_closed(self) -> bool:
        held = [v for v in VERDICTS if self.admits(v)]
        return all(self.admits(entangle(u, w)) for u in held for w in held)

    def and_or_closed(self) -> bool:
        held = [v for v in VERDICTS if self.admits(v)]
        return all(self.admits(u & w) and self.admits(u | w) for u in held for w in held)

    def homecoming(self) -> bool:
        """Lives a wounded self's way home (both) and takes home as its own (true)."""
        return self.b and self.t

    def __repr__(self) -> str:
        held = [name for name, on in zip("ntfb", (self.n, self.t, self.f, self.b)) if on]
        return "{" + ", ".join(held) + "}"


ALL = tuple(Stance(*bits) for bits in product((False, True), repeat=4))
CLASSICAL = Stance(False, True, True, False)
KLEENE = Stance(True, True, True, False)
LP = Stance(False, True, True, True)
FDE = Stance(True, True, True, True)
EMPTY = Stance(False, False, False, False)
NAMED = {"classical": CLASSICAL, "Kleene": KLEENE, "LP": LP, "FDE": FDE, "none": EMPTY}


def reading(c: float, e: float) -> Verdict:
    """A state reads told true when the self has a hold (C > 0), told false when there is a
    "not" (E > 0): the reader's rule for words (text.py)."""
    return Verdict(int(c > 0), int(e > 0))


# With, as, from, by (lean/Prepositions.lean): each word its own relation.
# As = reading(c, e) above. From = which side told it. With = a group heard together.
# By = the reader's rule on the words said.


def from_self(c: float) -> Verdict:
    """The part of a state told by the self: its hold."""
    return Verdict(int(c > 0), 0)


def from_other(e: float) -> Verdict:
    """The part told by others: the outside "not"."""
    return Verdict(0, int(e > 0))


def with_verdict(verdicts) -> Verdict:
    """The verdict of a "we": every member's verdict heard together (entangled)."""
    out = N
    for v in reversed(list(verdicts)):
        out = entangle(v, out)
    return out


def by_words(told_true: int, told_false: int) -> Verdict:
    """The words' verdict by the reader's rule: any told-true record, any told-false record."""
    return Verdict(int(told_true > 0), int(told_false > 0))


def from_self_home(S: Stance) -> bool:
    """Lives a wounded way from the self (true) and takes home from the self (true)."""
    return S.t


def from_other_home(S: Stance) -> bool:
    """Lives a wounded way from others (false) and takes home, which others tell as neither."""
    return S.f and S.n
