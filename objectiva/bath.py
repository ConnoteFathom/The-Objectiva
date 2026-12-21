"""Bath: several Lexomorphs in one room, hearing each other.

A speaker says a text, optionally to one other speaker. Each clause is read once,
in the speaker's context, and goes to whoever it is about:

    about "I"   ("I am kind", "they say I am not")  -> the speaker
    about "you" ("you are not kind", "I think you are") -> the one addressed
    about "we"  ("we are kind")                     -> the speaker and the one
                                                       addressed (everyone, if no one
                                                       is addressed), and links them
    about everything ("nothing is certain")         -> everyone in the Bath

A clause is about the first person named after its last reporting verb ("they say
I ...", "I think you ..."), or the first person named when it has none. Identity
patterns are about their subject ("you are what I say to be" is about you).

What one speaker says about another reaches that other as an outside word, so it is
Exature there, exactly as the text bridge reads "you" clauses for a single speaker.

God and Demon are outside forces acting on a Bath, never speakers in it (owner's
reading, 2026-10-25). Invoking God restates every member's held self-descriptions
(C > E): the source that keeps a self-description alive past its referent. Invoking
Demon tells every member "you are not" about each attribute they hold: the externally
applied negating will of Exonegalysis. Neither one is linked to anyone, and neither
holds cells. The owner chose this reading ("sustain and negate") on 2026-10-25.

Ambiture links are permanent once said (owner's reading, 2026-10-25): from then on,
every clause either linked speaker hears about that attribute is heard by both.
With no one addressed, a speaker on its own behaves exactly like a lone Lexomorph.
Rivals named on the Bath are the same for every speaker, now and later, but each
speaker's rivals compete only inside that speaker.

Shared not (an optional extension, owner's choice 2026-10-27, off by default): when two
different speakers have both said a "not" about the same person and word ("I am not kind"
and "you are not kind", or both "we are not kind"), that person lets go of the word: its
hold (C) drops to 0 at once, so it ends Let go (Vanature) however firmly it was held. Said
again afterwards, the word can be taken up anew. "No longer" lines are not a plain "not"
and keep their Eclipse.

Shared hold (an optional extension, off by default): the Confinite Theory's restoration. Speakers
linked by "we" on a word also share their hold on it: each one's C is drawn toward the others' at
rate kappa_r, so a linked speaker who has let go is revived by a living one, and a linked group
where nobody holds the word any more stays let go (lean/Confinite.lean, NetHome.lean, NetFates.lean).
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace

from .dynamics import KAPPA, KAPPA_R, OMEGA, RHO, Checkpoint, Params, simulate_rivals
from .force import Schedule, from_clock
from .lexicon import tokenize
from .lexomorph import Lexomorph, _at
from .text import COLLECTIVE, DEFAULT_LAMBDA, DEFAULT_PARAMS, INTERNAL, REPORTING, ClauseReading, read_clauses

YOU = {"you", "your", "yours", "yourself"}


def agreed(sayers) -> bool:
    """A shared "not" lets go once two different speakers have said it (lean/SharedNot.lean)."""
    return len(set(sayers)) > 1


def about(r: ClauseReading) -> str:
    """Who a clause is about: i, you, we, or all (Omniture)."""
    if r.pattern == "universal":
        return "all"
    toks = tokenize(r.text)
    persons = INTERNAL | YOU | COLLECTIVE
    if r.pattern in ("reflexive", "imposed", "shared"):
        start = 0
    else:
        start = max((i + 1 for i, t in enumerate(toks) if t in REPORTING), default=0)
    first = next((t for t in toks[start:] if t in persons), None)
    if first in YOU:
        return "you"
    if first in COLLECTIVE:
        return "we"
    return "i"


class SharedHoldUnderflowError(ValueError):
    """The room cannot enter direct-C restoration without losing a positive hold."""

    def __init__(self, clock: float, blocked: list[tuple[str, str]]):
        self.clock = clock
        self.blocked = tuple(blocked)
        affected = ", ".join(f"{n!r} ({a!r})" for n, a in blocked)
        self.reason = (
            f"Shared hold cannot start at time {clock:g}: positive C underflows "
            f"in the direct-C solver for {affected}. This advance changed no cell or clock."
        )
        super().__init__(self.reason + " To continue this room with restoration disabled, "
                         "explicitly set bath.kappa_r = 0 and retry live; "
                         "this changes the model, not the saved state.")


@dataclass
class Bath:
    params: Params = field(default_factory=lambda: Params(*DEFAULT_PARAMS))
    lam: float | Schedule = DEFAULT_LAMBDA  # a schedule is read in the room's time (the clock)
    speakers: dict[str, Lexomorph] = field(default_factory=dict)
    links: dict[str, set[frozenset[str]]] = field(default_factory=dict)  # attribute -> linked pairs
    log: list[tuple[str, str | None, str]] = field(default_factory=list)
    clock: float = 0.0
    rivals: list[frozenset[str]] = field(default_factory=list)  # rival words, the same for every speaker
    kappa: float = KAPPA
    rho: float = RHO  # rehearsal strength, the same for every speaker
    shared_not: bool = False  # two speakers agreeing on a "not" make it let go (off = paper)
    nots: dict[tuple[str, str], set[str]] = field(default_factory=dict)  # (who, word) -> who said "not"
    let_go: list[tuple[str, str]] = field(default_factory=list)  # (who, word), each time a shared not let go
    omega: float = OMEGA  # "we" coupling: linked speakers share wholeness on the linked word (0 = paper)
    kappa_r: float = KAPPA_R  # shared hold: linked speakers share their hold on the linked word (0 = paper)

    def speaker(self, name: str) -> Lexomorph:
        if name not in self.speakers:
            self.speakers[name] = Lexomorph(name, self.params, self.lam, clock=self.clock,
                                            rivals=list(self.rivals), kappa=self.kappa, rho=self.rho)
        return self.speakers[name]

    def name_rivals(self, *attributes: str) -> None:
        """Make these words rivals for every speaker, now and later."""
        probe = Lexomorph("")
        probe.name_rivals(*attributes)
        group = probe.rivals[0]
        if group not in self.rivals:
            self.rivals.append(group)
        for sp in self.speakers.values():
            sp.name_rivals(*group)

    def say(self, name: str, text: str, to: str | None = None) -> dict[str, list[ClauseReading]]:
        """name says text (to one other speaker, or to the room); returns what each one heard."""
        sp = self.speaker(name)
        if to is not None:
            self.speaker(to)
        sp.said.append(text)
        self.log.append((name, to, text))
        heard: dict[str, list[ClauseReading]] = {n: [] for n in self.speakers}
        for r in read_clauses(text, sp.topic):
            who = about(r)
            if who == "all":
                hearers = set(self.speakers)
            elif who == "you" and to is not None:
                hearers = {to}
                if r.pattern != "shared":  # a shared form passed on stays a "we"
                    r = replace(r, source="external")  # another's word, however it is framed
            elif who == "we":
                hearers = {name, to} if to is not None else set(self.speakers)
                if r.attribute and not r.negated and len(hearers) > 1:
                    self._link(r.attribute, hearers)
            else:
                hearers = {name}
            for n in self._closure(hearers, r.attribute):
                heard[n].append(r)
            if self.shared_not and r.negated and r.record == "told_false" and r.attribute:
                for n in hearers if who != "all" else ():
                    self.nots.setdefault((n, r.attribute), set()).add(name)
        for n, trace in heard.items():
            if trace:
                self.speakers[n].hear(trace)
        if self.shared_not:
            for (n, attr), sayers in list(self.nots.items()):
                if agreed(sayers):  # let go now, and start counting afresh
                    del self.nots[(n, attr)]
                    if self.speakers[n].release(attr):
                        self.let_go.append((n, attr))
        return {n: t for n, t in heard.items() if t}

    def _link(self, attribute: str, names: set[str]) -> None:
        pairs = self.links.setdefault(attribute, set())
        ordered = sorted(names)
        for i, a in enumerate(ordered):
            for b in ordered[i + 1:]:
                pairs.add(frozenset((a, b)))

    def _closure(self, names: set[str], attribute: str | None) -> set[str]:
        """Everyone linked, directly or through others, to the hearers on this attribute."""
        out = set(names)
        pairs = self.links.get(attribute, set()) if attribute else set()
        grew = True
        while grew:
            grew = False
            for pair in pairs:
                if pair & out and not pair <= out:
                    out |= pair
                    grew = True
        return out

    def linked(self, attribute: str) -> list[tuple[str, str]]:
        return sorted(tuple(sorted(p)) for p in self.links.get(attribute, set()))

    def invoke_god(self) -> dict[str, list[str]]:
        """God: every member hears each self-description it holds restated once."""
        return {n: sp.rehearse() for n, sp in self.speakers.items()}

    def invoke_demon(self) -> dict[str, list[str]]:
        """Demon: every member is told "you are not" about each attribute it holds."""
        out = {}
        for n, sp in self.speakers.items():
            attrs = list(sp.cells)
            sp.hear([ClauseReading(f"you are not {a}", "external", True, a, "told_false") for a in attrs])
            out[n] = attrs
        return out

    def live(self, duration: float, at: list[float] | None = None) -> dict[str, dict[str, list]]:
        """Let the room run on; with `at`, also every cell's state at those times (see Lexomorph.live)."""
        if duration == 0.:
            # No elapsed time means no solver mode change, even with links.
            return {n: sp.live(0., at) for n, sp in self.speakers.items()}
        if (self.omega > 0 or self.kappa_r > 0) and self._we_pairs():
            seen = self._live_linked(duration, at)
        else:
            seen = {n: sp.live(duration, at) for n, sp in self.speakers.items()}
        self.clock += duration
        return seen

    def _we_pairs(self) -> list[tuple[tuple[str, str], tuple[str, str]]]:
        """Linked cells that both exist: ((speaker, word), (speaker, word))."""
        out = []
        for attr, pairs in self.links.items():
            for pair in pairs:
                a, b = sorted(pair)
                if attr in self.speakers[a].cells and attr in self.speakers[b].cells:
                    out.append(((a, attr), (b, attr)))
        return out

    def _live_linked(self, duration: float, at: list[float] | None) -> dict[str, dict[str, list]]:
        """The whole room as one system, so linked cells can share wholeness and hold."""
        keys = [(n, a) for n, sp in self.speakers.items() for a in sp.cells]
        index = {k: i for i, k in enumerate(keys)}
        rivals = [[index[(n, b)] for b in self.speakers[n].rivals_of(a)] for n, a in keys]
        links: list[list[int]] = [[] for _ in keys]
        for x, y in self._we_pairs():
            links[index[x]].append(index[y])
            links[index[y]].append(index[x])
        states = [self.speakers[n].cells[a].continuation for n, a in keys]
        if self.kappa_r > 0 and any(links):
            # The shared solver integrates every C directly, even for cells
            # not on a link. Reject before advancing any clock or cell.
            blocked = [(n, a) for (n, a), state in zip(keys, states)
                       if isinstance(state, Checkpoint) and state.c_underflows]
            if blocked:
                raise SharedHoldUnderflowError(self.clock, blocked)
        lam = from_clock(self.lam, self.clock)
        trs = simulate_rivals(self.params, states, lam, duration,
                              rivals, self.kappa, self.rho, links=links, omega=self.omega, kappa_r=self.kappa_r)
        seen: dict[str, dict[str, list]] = {n: {} for n in self.speakers}
        for (n, a), traj in zip(keys, trs):
            self.speakers[n].cells[a].finish(traj)
            if at:
                seen[n][a] = [_at(traj.t, traj.states, t) for t in at]
        for sp in self.speakers.values():
            sp.clock += duration
        return seen

    def outcomes(self) -> dict[str, dict[str, str]]:
        return {n: sp.outcomes() for n, sp in self.speakers.items()}
