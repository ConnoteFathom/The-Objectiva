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

Cells do not yet act on each other; links between speakers ("we", Ambiture)
come with Baths.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from .dynamics import Params, State, classify, pos, simulate
from .logic import Verdict
from .text import DEFAULT_LAMBDA, DEFAULT_PARAMS, ClauseReading, saturate, text_to_state


@dataclass
class Cell:
    state: State
    told_true: int = 0
    told_false: int = 0
    collective: int = 0

    @property
    def verdict(self) -> Verdict:
        return Verdict(int(self.told_true > 0), int(self.told_false > 0))


def _step(x: float, n: int) -> float:
    """Move x toward 1 by the share that takes saturate(n) to saturate(n + 1) from 0."""
    return x + (1 - x) / (n + 2)


@dataclass
class Lexomorph:
    name: str
    params: Params = field(default_factory=lambda: Params(*DEFAULT_PARAMS))
    lam: float = DEFAULT_LAMBDA
    cells: dict[str, Cell] = field(default_factory=dict)
    said: list[str] = field(default_factory=list)
    trace: list[ClauseReading] = field(default_factory=list)
    clock: float = 0.0
    topic: str | None = None  # the attribute last talked about


    def say(self, text: str) -> list[ClauseReading]:
        """Speak a text and hear it: every clause updates the cell it names."""
        ts = text_to_state(text, self.topic)
        self.said.append(text)
        self.trace.extend(ts.trace)
        # A new cell starts where the bridge puts it, which already counts this utterance.
        new = set(ts.cells) - set(self.cells)
        for attr in new:
            self.cells[attr] = Cell(ts.cells[attr])
        for r in ts.trace:
            if r.attribute is None:
                continue
            cell = self.cells[r.attribute]
            tt = 1 if r.record == "told_true" or r.record.startswith("imposed") else 0
            tf = {"told_false": 1, "imposed": 1, "imposed_modal": 2}.get(r.record, 0)
            co = 1 if r.source == "collective" and not r.negated else 0
            if r.attribute not in new:
                self._move(cell, tt, tf, co)
            cell.told_true += tt
            cell.told_false += tf
            cell.collective += co
        self.topic = next((r.attribute for r in reversed(ts.trace) if r.attribute), self.topic)
        return ts.trace

    def _move(self, cell: Cell, tt: int, tf: int, co: int) -> None:
        C, E, A = cell.state
        for i in range(tt):
            C = _step(C, cell.told_true + i)
        for i in range(tf):
            E = _step(E, cell.told_false + i)
        for i in range(co):
            A = _step(A, cell.collective + i)
        cell.state = (C, E, A)

    def rehearse(self) -> list[str]:
        """Hear each self-description the speaker holds (C > E) restated once."""
        held = [a for a, c in self.cells.items() if c.state[0] > c.state[1]]
        for a in held:
            cell = self.cells[a]
            self._move(cell, 1, 0, 0)
            cell.told_true += 1
        return held

    def live(self, duration: float) -> None:
        """Let every cell evolve under the coupled system for a span of time."""
        for cell in self.cells.values():
            cell.state = simulate(self.params, cell.state, self.lam, duration).final
        self.clock += duration

    def outcomes(self) -> dict[str, str]:
        return {a: classify(c.state) for a, c in self.cells.items()}

    def self_unaware(self) -> list[str]:
        """Attributes held with no self-rating and a standing outside rating ("I am not real")."""
        return [a for a, c in self.cells.items() if c.state[0] < 1e-4 and c.state[1] > 1e-4]

    def contradiction(self) -> float:
        """Mean unresolved contradiction (E - C)+ over the speaker's cells."""
        if not self.cells:
            return 0.0
        return sum(pos(c.state[1] - c.state[0]) for c in self.cells.values()) / len(self.cells)

