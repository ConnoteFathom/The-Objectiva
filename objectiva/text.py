"""Text-to-state bridge: clause subject and negation give per-attribute verdicts.

Each clause says something about one attribute of the identity (the narrator,
"I", or the one addressed, "you"). Who says it and whether it is negated decide
the record:

    internal source, affirmed        -> told true  (Candature)
    any source, negated              -> told false (Exature: "I am not what that is")
    external source, affirmed        -> told true  (a contradiction, Hypothesis 1 (a))
    "we" clause, affirmed            -> told true, and counts toward Ambiture

Three identity patterns are read before any attribute, all about the self as a whole
(attribute "self"):

    reflexive, "X be what X is"      -> told true: Asis, A(x, x) = x
                                        ("I will be what I am", "it is what it is")
    imposed, "X be what Y is", X != Y -> told true and told false, with one more
                                        told-false record for a declaration ("say",
                                        "call", ...): the self is bounded by what
                                        another says it is, the Eclipse C <= E
                                        ("You are what I say to be", the Eclipse
                                        anchor)
    shared, "X must be what Y is"    -> a modal ("must", "should", ...) with no
                                        declaration passes on a shared form: told
                                        true, as a "we" (Ambiture), so it holds
                                        ("You must be what I am", owner's reading,
                                        2026-12-12)

A clause whose subject is everything ("all is ...", "nothing is real") names no
attribute of its own: Omniture. Its record goes to every attribute talked about so far.

A third pattern reads roles: in "God Object, Man Subject" the noun marked Subject is
held as subject to the noun marked Object. The Object (here God, Lexomorphia's
unknowable placeholder) is the source of the verdict, not a cell; the Subject gets
a told-false record only, so it starts with no Candature (C = 0) and, because the
face C = 0 is invariant, stays there through every later instance of the same
Object: Vanature.

Every attribute becomes one cell of the multi-cell realization (Step 1, Section 4)
with its own scalar triple. A clause with no attribute of its own ("they say I am
not") takes the attribute of the clause before it.

These are modeling choices, not rules from the source texts; each is recorded in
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
UNIVERSAL = {"all", "every", "everything", "anything", "any", "nothing", "none"}
MODALS = {"must", "should", "shall", "have", "has", "need", "needs", "ought", "got"}
# A declaration inside the identity pattern ("you are what I say to be", "what they call me"):
# one self's description replaces another's, and weighs like a modal (the Eclipse sentence of
# The Confinite Theory of Infinity, owner's choice 2026-12-05).
DECLARES = {"say", "says", "said", "call", "calls", "called", "name", "names", "named",
            "declare", "declares", "declared", "decide", "decides", "decided"}
SELF = "self"
_PERSON = {**{w: "i" for w in INTERNAL}, **{w: "we" for w in COLLECTIVE}, "you": "you", "your": "you",
           "yours": "you", "it": "it", **{w: "they" for w in EXTERNAL - {"you", "your", "yours"}}}
_LEXICON = {w for a in AXIOMS.values() for w in a["words"] if " " not in w}
# Contractions of a person and a verb, read as the two words they stand for ("you're" is "you are"),
# so a contraction keeps its speaker and never ends up inside the attribute ("you're kind" was read
# as the speaker's own "you're kind" before 2026-12-10; found by the shadow reconstruction test).
_CONTRACTED = {"m": "am", "re": "are", "ve": "have", "ll": "will", "d": "would", "s": "is"}


def expand(toks: list[str]) -> list[str]:
    """Split "i'm", "you're", "we've", "they'll", "he's" and the like into their two words."""
    out: list[str] = []
    for t in toks:
        head, _, tail = t.partition("'")
        if tail in _CONTRACTED and head in _PERSON:
            out += [head, _CONTRACTED[tail]]
        else:
            out.append(t)
    return out


_SPLIT = re.compile(r"[.;!?]+|,\s*|\b(?:but|and|yet|although|though|while|whereas)\b", re.I)


@dataclass
class ClauseReading:
    text: str
    source: str  # internal, external or collective
    negated: bool
    attribute: str | None
    record: str  # told_true, told_false, left_behind, imposed, imposed_modal (a declaration), or none
    pattern: str = "attribute"  # attribute, reflexive, imposed, shared, subjected, object or universal

    @property
    def fold(self) -> int:
        """Observer Fold: how many layers of reported speech the clause is spoken from.

        "I am kind" is 0, "they say I am kind" is 1, "she said he thinks I am kind" is 2.
        The fold only marks the clause (owner's reading, 2026-10-25): it never changes
        the record or its force.
        """
        return sum(t in REPORTING for t in tokenize(self.text))

    @property
    def axiom(self) -> str:
        """Which of the five axioms the clause speaks in.

        Object/Subject roles are Vanature, a clause about everything is Omniture, "we" is
        Ambiture, a negation or another's word is Exature ("I am not what that is"), and
        the speaker's own affirmation is Candature ("I will be what this is").
        """
        if self.pattern in ("subjected", "object"):
            return "vanature"
        if self.pattern == "universal":
            return "omniture"
        if self.source == "collective":
            return "ambiture"
        if self.negated or self.source == "external":
            return "exature"
        return "candature"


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


def negations(toks: list[str]) -> int:
    """How many times a clause says "not". Two cancel, as the logic's double "not" does
    (lean/Knot.lean, not_not; owner's choice 2026-11-27): "I am not not kind" is told true.
    "neither ... nor" is one "not", and "no longer" is read on its own (left behind)."""
    n = sum(1 for t in toks if t in NEGATIONS or t.endswith("n't"))
    if "neither" in toks and "nor" in toks:
        n -= toks.count("nor")
    return n + (_litotes(toks) is not None)


# "It's not unlike you": the "un" of "unlike" is a second "not", so the two cancel and the line
# says "like you", a likeness (Ambiture's "like"), not a "not" (found on Tool's 7empest, 2026-12-17).
_DETERMINERS = {"a", "an", "the", "my", "your", "his", "her", "their", "our", "its", "this", "that"}


def _litotes(toks: list[str]) -> int | None:
    """Where "unlike" stands right after a "not" ("not unlike", "isn't unlike"), its index; else None."""
    for i in range(1, len(toks)):
        if toks[i] == "unlike" and (toks[i - 1] in NEGATIONS or toks[i - 1].endswith("n't")):
            return i
    return None


def _likeness(toks: list[str], i: int) -> str | None:
    """What "not unlike" (at index i) compares to, kept with its "like": "like you", "like a storm"."""
    rest = toks[i + 1:]
    k = 1 if rest[:1] and rest[0] in _DETERMINERS and len(rest) > 1 else 0
    return " ".join(["like", *rest[:k + 1]]) if rest else None


def _read_clause(clause: str, prev_attr: str | None) -> ClauseReading | None:
    toks = expand(tokenize(clause))
    if not toks:
        return None
    negated = negations(toks) % 2 == 1
    first_person = next((t for t in toks if t in INTERNAL | EXTERNAL | COLLECTIVE), None)
    if first_person in COLLECTIVE:
        source = "collective"
    elif first_person in EXTERNAL:
        source = "external"
    else:
        source = "internal"
    if toks[-1] == "subject" and len(toks) > 1:
        return ClauseReading(clause.strip(), "external", True, " ".join(toks[:-1]), "told_false", "subjected")
    if toks[-1] == "object" and len(toks) > 1:
        return ClauseReading(clause.strip(), "external", False, None, "none", "object")
    identity = _identity_pattern(toks)
    if identity is not None:
        pattern, subject = identity
        if pattern == "reflexive":
            src = "collective" if subject == "we" else "external" if subject in {"you", "they"} else "internal"
            return ClauseReading(clause.strip(), src, negated, SELF, "told_false" if negated else "told_true", pattern)
        after = toks[toks.index("what") + 1:]
        if any(t in DECLARES for t in after):  # one self's description replaces another's: the Eclipse
            return ClauseReading(clause.strip(), "external", negated, SELF, "imposed_modal", pattern)
        if any(t in MODALS for t in toks):  # a form passed on and shared: told true, as a "we"
            return ClauseReading(clause.strip(), "collective", negated, SELF,
                                 "told_false" if negated else "told_true", "shared")
        return ClauseReading(clause.strip(), "external", negated, SELF, "imposed", pattern)
    if toks[0] in UNIVERSAL and not any(t in INTERNAL | EXTERNAL | COLLECTIVE for t in toks):
        return ClauseReading(clause.strip(), "internal", negated, None, "told_false" if negated else "told_true",
                             "universal")
    # a modal says how a form is held, never what it is ("a tempest must be just that" is about
    # "tempest", not "tempest must"; found on Tool's 7empest, 2026-12-17)
    content = [t for t in toks if t not in _LEXICON | INTERNAL | EXTERNAL | COLLECTIVE | NEGATIONS
               | REPORTING | FUNCTION | MODALS and not t.endswith("n't")]
    # "I am no longer empty" (from "I used to be empty"): a self left behind, which still marks the speaker
    # ("we are no longer stronger" marks the speaker and the one spoken to)
    left = source in ("internal", "collective") and any(a == "no" and b == "longer" for a, b in zip(toks, toks[1:]))
    if left:
        content = [t for t in content if t != "longer"]
    attribute = " ".join(content) if content else prev_attr
    litotes = _litotes(toks)
    if litotes is not None and not left:
        attribute = _likeness(toks, litotes) or attribute
    if attribute is None:
        return ClauseReading(clause.strip(), source, negated, None, "none")
    if left:
        return ClauseReading(clause.strip(), source, True, attribute, "left_behind")
    return ClauseReading(clause.strip(), source, negated, attribute, "told_false" if negated else "told_true")


def _identity_pattern(toks: list[str]) -> tuple[str, str] | None:
    """Find "X ... what Y ...": reflexive when X and Y are the same person, imposed when they differ."""
    for i, t in enumerate(toks):
        if t == "what" and i + 1 < len(toks) and toks[i + 1] in _PERSON:
            subject = next((_PERSON[w] for w in toks[:i] if w in _PERSON), None)
            if subject is None:
                return None
            return ("reflexive" if subject == _PERSON[toks[i + 1]] else "imposed"), subject
    return None


def read_clauses(text: str, prev: str | None = None) -> list[ClauseReading]:
    """Read a text clause by clause.

    prev is the attribute talked about just before this text, which a first clause
    with no attribute of its own ("they say I am not") takes.
    """
    trace: list[ClauseReading] = []
    for raw in _SPLIT.split(text):
        if raw is None or not raw.strip():
            continue
        r = _read_clause(raw, prev)
        if r is None:
            continue
        trace.append(r)
        if r.attribute:
            prev = r.attribute
    return trace


def text_to_state(text: str, prev: str | None = None) -> TextState:
    """Read a text into one cell per attribute, each with a starting (C, E, A)."""
    return state_from(read_clauses(text, prev))


def state_from(trace: list[ClauseReading]) -> TextState:
    """Count the records of read clauses into one cell per attribute."""
    told_true: dict[str, int] = {}
    told_false: dict[str, int] = {}
    collective: dict[str, int] = {}
    for r in trace:
        if r.pattern == "universal":
            for attr in told_true:
                told_true[attr] += r.record == "told_true"
                told_false[attr] += r.record == "told_false"
            continue
        if r.attribute is None:
            continue
        told_true.setdefault(r.attribute, 0)
        told_false.setdefault(r.attribute, 0)
        collective.setdefault(r.attribute, 0)
        if r.record == "told_true":
            told_true[r.attribute] += 1
        elif r.record == "told_false":
            told_false[r.attribute] += 1
        elif r.record.startswith("imposed"):
            told_true[r.attribute] += 1
            told_false[r.attribute] += 2 if r.record == "imposed_modal" else 1
        elif r.record == "left_behind":
            # Defined by what it is not (the owner's Eclipse, 2026-10-26): the self is still held,
            # through the "not", and the "not" outweighs it, as in "you are what I say to be"
            told_true[r.attribute] += 1
            told_false[r.attribute] += 2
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


# Defaults chosen so the owner's three anchor sentences land where the owner placed them:
# "I will be what I am" -> Asis, "God Object, Man Subject" -> Vanature,
# "You are what I say to be" -> persistent Eclipse (anchor since 2026-12-05; "You must be
# what I am" reads the same way). The Eclipse persists only for a weak
# force (lam below about 0.03 here, against lambda_c = 0.97); a stronger one resolves it.
DEFAULT_PARAMS = (5.0, 1.0, 1.0, 7.0, 1.0)
DEFAULT_LAMBDA = 0.01


@dataclass
class CellOutcome:
    attribute: str
    start: State
    verdict: str  # n, t, f or b
    end: State
    end_state: str  # asis, vanature, eclipse, unresolved
    certified: str | None  # Algorithm 1 status, None when C starts at 0


def run_text(text: str, params=None, lam=DEFAULT_LAMBDA, t_end: float = 400.0) -> tuple[TextState, list[CellOutcome]]:
    """Read a text and run every cell through the Exonegalytic Coupled System under force lam (a number or a schedule)."""
    from .certify import certify
    from .dynamics import Params, classify, simulate

    p = params if isinstance(params, Params) else Params(*(params or DEFAULT_PARAMS))
    ts = text_to_state(text)
    out = []
    for attr, s0 in ts.cells.items():
        end = simulate(p, s0, lam, t_end).final
        cert = certify(p, s0, lam).status if s0[0] > 0 and (callable(lam) or lam > 0) else None
        out.append(CellOutcome(attr, s0, repr(ts.valuation[attr]), end, classify(end), cert))
    return ts, out
