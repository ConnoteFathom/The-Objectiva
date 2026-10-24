"""Text-to-state bridge: clause subject and negation give per-attribute verdicts.

Each clause says something about one attribute of the identity (the narrator,
"I", or the one addressed, "you"). Who says it and whether it is negated decide
the record:

    internal source, affirmed        -> told true  (Candature)
    any source, negated              -> told false (Exature: "I am not what that is")
    external source, affirmed        -> told true  (a contradiction, Hypothesis 1 (a))
    "we" clause, affirmed            -> told true, and counts toward Ambiture

Every attribute becomes one cell of the multi-cell realization (Step 1, Section 4)
with its own scalar triple. A clause with no attribute of its own ("they say I am
not") takes the attribute of the clause before it.

These are modelling choices, not rules from the source texts; each is recorded in
the trace so the reading of a sentence can be checked.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field

from .dynamics import State, pos
from .lexicon import AXIOMS, tokenize
from .logic import Valuation, Verdict

INTERNAL = {"i", "me", "my", "mine", "myself"}
EXTERNAL = {"you", "your", "yours", "they", "them", "their", "he", "she", "him", "her", "people", "everyone", "others"}
COLLECTIVE = {"we", "us", "our", "ours"}
NEGATIONS = {"not", "no", "never", "nothing", "nobody", "none", "cannot", "can't", "won't", "isn't", "aren't",
             "wasn't", "weren't", "don't", "doesn't", "didn't", "ain't", "neither", "nor"}
REPORTING = {"say", "says", "said", "tell", "tells", "told", "think", "thinks", "thought", "call", "calls",
             "called", "believe", "believes", "claim", "claims", "insist", "insists"}
FUNCTION = {"a", "an", "and", "be", "been", "being", "is", "am", "are", "was", "were", "will", "would", "can",
            "could", "should", "shall", "do", "does", "did", "to", "so", "too", "very", "just", "really", "also",
            "still", "but", "or", "yet", "then", "than", "at", "on", "from", "about", "really", "always", "ever"}
_LEXICON = {w for a in AXIOMS.values() for w in a["words"] if " " not in w}
_SPLIT = re.compile(r"[.;!?]+|,\s*|\b(?:but|and|yet|although|though|while|whereas)\b", re.I)


@dataclass
class ClauseReading:
    text: str
    source: str  # internal, external or collective
    negated: bool
    attribute: str | None
    record: str  # told_true, told_false, or none


@dataclass
class TextState:
    cells: dict[str, State]
    valuation: Valuation
    trace: list[ClauseReading] = field(default_factory=list)

    @property
    def weights(self) -> dict[str, float]:
        n = len(self.cells)
        return {k: 1 / n for k in self.cells} if n else {}


def saturate(count: int) -> float:
    """Map a number of records to an activation in [0, 1): 0 -> 0, 1 -> 0.5, 2 -> 0.667, ..."""
    return count / (count + 1)


def _read_clause(clause: str, prev_attr: str | None) -> ClauseReading | None:
    toks = tokenize(clause)
    if not toks:
        return None
    negated = any(t in NEGATIONS or t.endswith("n't") for t in toks)
    first_person = next((t for t in toks if t in INTERNAL | EXTERNAL | COLLECTIVE), None)
    if first_person in COLLECTIVE:
        source = "collective"
    elif first_person in EXTERNAL:
        source = "external"
    else:
        source = "internal"
    content = [t for t in toks if t not in _LEXICON | INTERNAL | EXTERNAL | COLLECTIVE | NEGATIONS
               | REPORTING | FUNCTION and not t.endswith("n't")]
    attribute = " ".join(content) if content else prev_attr
    if attribute is None:
        return ClauseReading(clause.strip(), source, negated, None, "none")
    return ClauseReading(clause.strip(), source, negated, attribute, "told_false" if negated else "told_true")


def text_to_state(text: str) -> TextState:
    """Read a text into one cell per attribute, each with a starting (C, E, A)."""
    trace: list[ClauseReading] = []
    prev: str | None = None
    for raw in _SPLIT.split(text):
        if raw is None or not raw.strip():
            continue
        r = _read_clause(raw, prev)
        if r is None:
            continue
        trace.append(r)
        if r.attribute:
            prev = r.attribute

    told_true: dict[str, int] = {}
    told_false: dict[str, int] = {}
    collective: dict[str, int] = {}
    for r in trace:
        if r.attribute is None:
            continue
        told_true.setdefault(r.attribute, 0)
        told_false.setdefault(r.attribute, 0)
        collective.setdefault(r.attribute, 0)
        if r.record == "told_true":
            told_true[r.attribute] += 1
        elif r.record == "told_false":
            told_false[r.attribute] += 1
        if r.source == "collective" and not r.negated:
            collective[r.attribute] += 1

    cells: dict[str, State] = {}
    verdicts: dict[str, Verdict] = {}
    for attr in told_true:
        C, E = saturate(told_true[attr]), saturate(told_false[attr])
        # Coherence starts at the level its own equation relaxes toward (Section 4 (iv)),
        # raised by collective "we" clauses, which the framework reads as integration.
        rest = 1 - pos(E - C)
        A = rest + (1 - rest) * saturate(collective[attr])
        cells[attr] = (C, E, A)
        verdicts[attr] = Verdict(int(told_true[attr] > 0), int(told_false[attr] > 0))
    return TextState(cells, Valuation(verdicts), trace)


# Placeholder constants until the framework fixes defaults: the worked example of Step 3, Section III.
DEFAULT_PARAMS = (3.0, 1.0, 1.0, 4.0, 1.0)


@dataclass
class CellOutcome:
    attribute: str
    start: State
    verdict: str  # n, t, f or b
    end: State
    end_state: str  # asis, vanature, eclipse, unresolved
    certified: str | None  # Algorithm 1 status, None when C starts at 0


def run_text(text: str, params=None, lam: float = 0.5, t_end: float = 400.0) -> tuple[TextState, list[CellOutcome]]:
    """Read a text and run every cell through the Exonegalytic Coupled System under force lam."""
    from .certify import certify
    from .dynamics import Params, classify, simulate

    p = params if isinstance(params, Params) else Params(*(params or DEFAULT_PARAMS))
    ts = text_to_state(text)
    out = []
    for attr, s0 in ts.cells.items():
        end = simulate(p, s0, lam, t_end).final
        cert = certify(p, s0, lam).status if s0[0] > 0 and lam > 0 else None
        out.append(CellOutcome(attr, s0, repr(ts.valuation[attr]), end, classify(end), cert))
    return ts, out
