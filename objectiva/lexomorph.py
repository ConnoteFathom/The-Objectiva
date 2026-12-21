"""Lexomorph: one speaker holding many cells, who hears its own words.

A Lexomorph is a speaker (owner's reading, 2026-10-25). It holds one cell per
attribute it has spoken or been told about, each with its own (C, E, A), and it
keeps every utterance it has made.

What the speaker says is read clause by clause with the option B bridge
(objectiva.text), and every record moves the cell it names:

    told true  -> C moves 1/(n+2) of the way to 1, n = told-true records so far
    told false -> E moves the same way, by its own count
    "we"       -> A moves the same way, by its own count

From a fresh cell this is the bridge's saturation n/(n+1) exactly, so a new
speaker who says one text holds the same cells text_to_state gives for it. A cell
the speaker already holds is moved from where the dynamics have left it.

Between utterances the cells evolve under the Exonegalytic Coupled System
(live). The calibration runs showed that a self-description survives only when
the system keeps restating it, so rehearse() lets the speaker hear itself say
each self-description it currently holds (C > E) once more.

Each clause is sorted into one of the five axioms (ClauseReading.axiom). The axiom
decides where the record goes: Candature and Exature move the cell the clause names,
Ambiture also moves its A, Vanature's Object/Subject roles hold the Subject's C at 0,
and Omniture moves every cell the speaker holds at that point.

Cells act on each other only when the user names them as rivals (an optional
extension, owner's choice 2026-10-25): rivals compete for the same place, so one
rising pushes the others down (dynamics.simulate_rivals). With none named, every
cell runs the paper's system on its own. With a rehearsal strength rho above 0
(owner's choice 2026-10-25, off by default), a cell that holds itself also wears its
outside rating down at rate rho C. Links between speakers ("we", Ambiture) come with
Baths.
"""

from __future__ import annotations

from bisect import bisect_left
from dataclasses import dataclass, field

from .dynamics import Checkpoint, KAPPA, RHO, Params, State, Trajectory, classify, pos, simulate, simulate_rivals
from .force import Schedule, from_clock
from .lexicon import AXIOMS
from .logic import Verdict
from .text import DEFAULT_LAMBDA, DEFAULT_PARAMS, ClauseReading, read_clauses, state_from


@dataclass
class Cell:
    state: State
    told_true: int = 0
    told_false: int = 0
    collective: int = 0
    _checkpoint: Checkpoint | None = field(default=None, init=False, repr=False, compare=False)

    def __setattr__(self, name, value):
        # A caller explicitly assigning even the same rounded triple intends
        # those numbers as a new state, not the prior hidden continuation.
        if name == "state":
            object.__setattr__(self, "_checkpoint", None)
        object.__setattr__(self, name, value)

    @property
    def continuation(self) -> State | Checkpoint:
        return self._checkpoint if self._checkpoint is not None else self.state

    @property
    def has_hold(self) -> bool:
        return self._checkpoint.has_c if self._checkpoint is not None else self.state[0] > 0

    @property
    def c_exceeds_e(self) -> bool:
        return (self._checkpoint.c_exceeds_e if self._checkpoint is not None
                else self.state[0] > self.state[1])

    def finish(self, trajectory: Trajectory) -> None:
        self.state = trajectory.final
        self._checkpoint = trajectory.checkpoint

    def update_coordinates(self, state: State, *, c: bool = False,
                           e: bool = False, a: bool = False) -> None:
        """Apply a record or explicit release; unedited coordinates keep their logs."""
        previous = self._checkpoint
        self.state = state
        if previous is not None:
            self._checkpoint = previous.with_updates(c=state[0] if c else None,
                                                     e=state[1] if e else None,
                                                     a=state[2] if a else None)

    @property
    def verdict(self) -> Verdict:
        return Verdict(int(self.told_true > 0), int(self.told_false > 0))


def parse_rivals(text: str) -> list[list[str]]:
    """Groups of rival words as a person types them: "kind, calm; strong / weak"."""
    groups = []
    for part in text.replace("\n", ";").split(";"):
        words = [w.strip().lower() for w in part.replace("/", ",").replace(" ", ",").split(",") if w.strip()]
        if not words:
            continue
        if len(set(words)) < 2:
            raise ValueError(f"name at least two different words as rivals, got {part.strip()!r}")
        groups.append(words)
    return groups


def _at(ts: list[float], states: list[State], t: float) -> State:
    """The state at time t, by straight-line reading between the run's own steps."""
    i = bisect_left(ts, t)
    if i == 0:
        return states[0]
    if i >= len(ts):
        return states[-1]
    t0, t1 = ts[i - 1], ts[i]
    w = (t - t0) / (t1 - t0) if t1 > t0 else 1.0
    return tuple(a + w * (b - a) for a, b in zip(states[i - 1], states[i]))


def _step(x: float, n: int) -> float:
    """Move x toward 1 by the share that takes saturate(n) to saturate(n + 1) from 0."""
    return x + (1 - x) / (n + 2)


@dataclass
class Lexomorph:
    name: str
    params: Params = field(default_factory=lambda: Params(*DEFAULT_PARAMS))
    lam: float | Schedule = DEFAULT_LAMBDA  # a schedule is read in conversation time (the clock)
    cells: dict[str, Cell] = field(default_factory=dict)
    said: list[str] = field(default_factory=list)
    trace: list[ClauseReading] = field(default_factory=list)
    clock: float = 0.0
    topic: str | None = None  # the attribute last talked about
    rivals: list[frozenset[str]] = field(default_factory=list)  # groups of attributes that compete
    kappa: float = KAPPA  # rivalry strength, used only when rivals are named
    rho: float = RHO  # rehearsal strength: how fast holding itself wears the rating down (0 = paper)

    def say(self, text: str) -> list[ClauseReading]:
        """Speak a text and hear it: every clause updates the cell it names."""
        self.said.append(text)
        return self.hear(read_clauses(text, self.topic))

    def hear(self, trace: list[ClauseReading]) -> list[ClauseReading]:
        """Take in clauses already read, from this speaker or from another."""
        ts = state_from(trace)
        self.trace.extend(ts.trace)
        # A new cell starts where the bridge puts it, which already counts this utterance.
        new = [a for a in ts.cells if a not in self.cells]  # in the order they were said, not set order
        for attr in new:
            self.cells[attr] = Cell(ts.cells[attr])
        seen = [a for a in self.cells if a not in new]
        for r in ts.trace:
            if r.pattern == "universal":
                targets = list(seen)  # Omniture: every attribute held so far
            elif r.attribute is not None:
                targets = [r.attribute]
                if r.attribute not in seen:
                    seen.append(r.attribute)
            else:
                continue
            tt = 1 if r.record in ("told_true", "left_behind") or r.record.startswith("imposed") else 0
            tf = {"told_false": 1, "imposed": 1, "imposed_modal": 2, "left_behind": 2}.get(r.record, 0)
            co = 1 if r.source == "collective" and not r.negated else 0
            for attr in targets:
                cell = self.cells[attr]
                if attr not in new:
                    self._move(cell, tt, tf, co)
                cell.told_true += tt
                cell.told_false += tf
                cell.collective += co
        self.topic = next((r.attribute for r in reversed(ts.trace) if r.attribute), self.topic)
        return ts.trace

    def profile(self) -> dict[str, int]:
        """How many of the speaker's clauses so far spoke in each axiom."""
        counts = {a: 0 for a in AXIOMS}
        for r in self.trace:
            counts[r.axiom] += 1
        return counts

    def _move(self, cell: Cell, tt: int, tf: int, co: int) -> None:
        C, E, A = cell.state
        for i in range(tt):
            C = _step(C, cell.told_true + i)
        for i in range(tf):
            E = _step(E, cell.told_false + i)
        for i in range(co):
            A = _step(A, cell.collective + i)
        cell.update_coordinates((C, E, A), c=tt > 0, e=tf > 0, a=co > 0)

    def rehearse(self) -> list[str]:
        """Hear each self-description the speaker holds (C > E) restated once."""
        held = [a for a, c in self.cells.items() if c.c_exceeds_e]
        for a in held:
            cell = self.cells[a]
            self._move(cell, 1, 0, 0)
            cell.told_true += 1
        return held

    def release(self, attribute: str) -> bool:
        """Let go of a self-description at once (C to 0), as a shared "not" does in a Bath.

        Returns whether there was a hold to let go of."""
        cell = self.cells.get(attribute)
        if cell is None or not cell.has_hold:
            return False
        cell.update_coordinates((0.0, *cell.state[1:]), c=True)
        return True

    def name_rivals(self, *attributes: str) -> None:
        """Make these self-descriptions compete: each one's rise pushes the others down."""
        group = frozenset(a.strip().lower() for a in attributes if a.strip())
        if len(group) < 2:
            raise ValueError("name at least two different words as rivals")
        if group not in self.rivals:
            self.rivals.append(group)

    def rivals_of(self, attribute: str) -> set[str]:
        """The held cells that compete with this one."""
        return {b for g in self.rivals if attribute in g for b in g if b != attribute and b in self.cells}

    def live(self, duration: float, at: list[float] | None = None) -> dict[str, list[State]]:
        """Let every cell evolve under the coupled system for a span of time.

        Cells with no held rival run on their own; rivals run together. With `at` (times
        from 0 to duration), also returns each cell's state at those times, read off the
        same run, so watching a span never changes where it ends. With zero
        duration, return the current display without converting checkpoints."""
        if duration == 0.:
            return {a: [c.state for _ in at] for a, c in self.cells.items()} if at else {}
        lam = from_clock(self.lam, self.clock)
        seen = {}
        done: set[str] = set()
        for attr in list(self.cells):
            if attr in done:
                continue
            group, todo = [], [attr]
            while todo:  # every cell connected to this one through rivalry
                a = todo.pop()
                if a not in group:
                    group.append(a)
                    todo.extend(self.rivals_of(a))
            done.update(group)
            if len(group) == 1 and self.rho == 0:
                trs = [simulate(self.params, self.cells[attr].continuation, lam, duration)]
            else:
                index = {a: k for k, a in enumerate(group)}
                trs = simulate_rivals(self.params, [self.cells[a].continuation for a in group], lam, duration,
                                      [[index[b] for b in self.rivals_of(a)] for a in group], self.kappa, self.rho)
            for a, traj in zip(group, trs):
                self.cells[a].finish(traj)
                if at:
                    seen[a] = [_at(traj.t, traj.states, t) for t in at]
        seen = {a: seen[a] for a in self.cells if a in seen}  # in the order the cells are held
        self.clock += duration
        return seen

    def outcomes(self, states: dict[str, State] | None = None) -> dict[str, str]:
        """Each cell's end state (or that of `states`, e.g. a moment of playback); a cell a
        rival has pushed out is "displaced"."""
        states = states or {a: c.state for a, c in self.cells.items()}
        lost = set(self.displaced(states))
        return {a: "displaced" if a in lost else classify(s) for a, s in states.items()}

    def displaced(self, states: dict[str, State] | None = None, tol: float = 1e-4) -> list[str]:
        """Attributes with no self left and no rating, because a rival holds the place."""
        states = states or {a: c.state for a, c in self.cells.items()}
        return [a for a, s in states.items()
                if s[0] < tol and s[1] < tol
                and any(states[b][0] > s[0] for b in self.rivals_of(a) if b in states)]

    def self_unaware(self) -> list[str]:
        """Attributes held with no self-rating and a standing outside rating ("I am not real")."""
        return [a for a, c in self.cells.items() if c.state[0] < 1e-4 and c.state[1] > 1e-4]

    def contradiction(self) -> float:
        """Mean unresolved contradiction (E - C)+ over the speaker's cells."""
        if not self.cells:
            return 0.0
        return sum(pos(c.state[1] - c.state[0]) for c in self.cells.values()) / len(self.cells)

