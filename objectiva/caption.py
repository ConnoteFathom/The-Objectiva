"""Captions: a reading, beside the words, of what the words are doing.

From the appendix of "An Existential Theory of What We Are" (owner, 2026-12-07): a caption
layer that reads speech and shows, beside each clause, what it does. Five rules shape it:

    A reading, never a verdict   every caption is labeled a reading, never a fact about the speaker
    Intent is surmisable         each reading carries a confidence and one other way to read it
    The speaker has the last word  the speaker can confirm, correct or reject it (the page keeps that)
    What, not who               captions describe what words do, never who the speaker is at root
    Felt before known           nothing here reads tone or pauses, and the caption says so

Each clause passes through six stages, built on the reader the engine already uses
(objectiva.text.read_clauses), so a caption never disagrees with how the engine counts:

    loci      each word tagged with its axiom (Vanature, Omniture, Candature, Exature, Ambiture)
    whose I   asserting (the speaker's own), quoting (reported or in quotation marks), or none
    exact     exact, or loose for a sound-alike ("knot" for "not" and "know")
    verdict   n asking, t confirming, f refusing, b holding both (Belnap, lean/Logic.lean)
    function  conveys, binds, confirms, refuses, invites or overwrites
    caption   a short gloss, one other reading, and a confidence (high, moderate, low)

These are modeling choices, recorded here so a reading can be checked, like text.py's.
"""

from __future__ import annotations

import re
from dataclasses import asdict, dataclass

from .ingest import statements
from .lexicon import AXIOMS, tokenize
from .text import DECLARES, INTERNAL, MODALS, REPORTING, ClauseReading, expand, read_clauses

# Words read by sound as well as spelling. "knot" sounds like "not" (Vanature) and "know":
# a negation that binds instead of cutting ("I knot you", the Knot Principle).
SOUNDALIKES = {"knot": ("vanature", "sounds like “not” and “know”"),
               "knots": ("vanature", "sounds like “nots” and “knows”")}
NOTE_TONE = "Tone, pauses and irony are not read."
_SENTENCE = re.compile(r"[^.!?\n]+[.!?]*")
_QUOTED = re.compile(r"[\"“”]")
_WORD = re.compile(r"[A-Za-z]+(?:['’][A-Za-z]+)?")
_TURN = re.compile(r"^\s*([^:\n]{1,30}):\s+(.*)$")


@dataclass
class Caption:
    text: str
    loci: list[tuple[str, str | None]]  # (word as typed, axiom or None)
    whose_i: str  # asserting, quoting or none
    exact: str  # exact or loose
    verdict: str  # n, t, f or b
    function: str  # conveys, binds, confirms, refuses, invites or overwrites
    gloss: str
    also: str
    confidence: str  # high, moderate or low
    notes: list[str]
    speaker: str | None = None

    def as_dict(self) -> dict:
        return asdict(self)


def loci(text: str) -> list[tuple[str, str | None]]:
    """Tag each word with the axiom whose list holds it. Two-word entries ("will be", "won't be")
    tag both words; a sound-alike takes the axiom it sounds like."""
    toks = tokenize(text)
    shown = _WORD.findall(text)  # the same words as typed, for display
    if len(shown) != len(toks):
        shown = toks
    out: list[tuple[str, str | None]] = []
    i = 0
    while i < len(toks):
        pair = " ".join(toks[i:i + 2])
        hit = next((n for n, a in AXIOMS.items() if pair in a["words"]), None) if i + 1 < len(toks) else None
        if hit:
            out += [(shown[i], hit), (shown[i + 1], hit)]
            i += 2
            continue
        word = toks[i]
        hit = next((n for n, a in AXIOMS.items() if word in a["words"]), None)
        if hit is None and word in SOUNDALIKES:
            hit = SOUNDALIKES[word][0]
        out.append((shown[i], hit))
        i += 1
    return out


def _whose(r: ClauseReading, quoted: bool) -> str:
    toks = expand(tokenize(r.text))
    # a declaration after "what" ("what I say to be") is the Eclipse's own verb, not a report
    head = toks[:toks.index("what")] if r.pattern in ("imposed", "shared") and "what" in toks else toks
    if quoted or any(t in REPORTING for t in head):
        return "quoting"
    if any(t in INTERNAL or t in ("we", "us", "our") for t in toks):
        return "asserting"
    return "none"


def _read(r: ClauseReading, question: bool, quoted: bool) -> Caption:
    toks = expand(tokenize(r.text))
    sounds = [w for w in toks if w in SOUNDALIKES]
    whose = _whose(r, quoted)
    notes = [f"“{w}” {SOUNDALIKES[w][1]}" for w in sounds]
    attr = r.attribute if r.attribute and r.attribute != "self" else None
    about = f"“{attr}”" if attr else "the self"
    after = toks[toks.index("what") + 1:] if "what" in toks else []

    if question:
        verdict, function = "n", "invites"
        gloss, also = (("The self, open and not yet judged", "A doubt about one role")
                       if r.pattern == "reflexive" or not attr or "what" in toks
                       else (f"Asks, without yet saying, about {about}", "A question that already expects an answer"))
        conf = "high"
    elif sounds and r.source != "collective":
        verdict, function = "b", "binds"
        gloss, also = "Two selves held together, still distinct", "Heard aloud: “I know you” or “I not you”"
        conf = "moderate"
    elif r.pattern == "reflexive":
        verdict = "f" if r.negated else "t"
        function = "refuses" if r.negated else ("binds" if r.source == "collective" else "confirms")
        if r.negated:
            gloss, also = "Refuses to be what it is", "Refuses one role it was given"
        elif r.source == "collective":
            gloss, also = "Many selves held together without absorption", "Acceptance of a shared limit"
        else:
            gloss, also = "Being, intending itself", "A call to be the shared “what”"
        conf = "moderate" if whose == "quoting" or "will" in toks else "high"
    elif r.pattern == "imposed":
        verdict = "b"
        if r.record == "imposed_modal" and any(t in DECLARES for t in after):
            function = "overwrites"
            gloss, also = "One self's description replacing another's", "Playful exaggeration, if the tone is light"
            conf = "high"
        else:
            function = "conveys"
            gloss, also = "Names a likeness between two selves", "One self measured by another"
            conf = "moderate"
    elif r.pattern == "shared":
        verdict, function = ("f" if r.negated else "t"), "conveys"
        gloss, also = "Points to a shared form beneath both", "A demand that the other give up being themselves"
        conf = "moderate"
    elif r.pattern == "subjected":
        verdict, function = "f", "refuses"
        gloss, also = f"{about} held subject, its own hold let go", "Devotion, chosen freely"
        conf = "moderate"
    elif r.pattern == "object":
        verdict, function = "n", "conveys"
        gloss, also = "Names a source no word reaches", "A title, not a claim"
        conf = "low"
    elif r.pattern == "universal":
        verdict = "f" if r.negated else "t"
        function = "refuses" if r.negated else "confirms"
        gloss = "Says something of everything at once" if not r.negated else "Denies something of everything at once"
        also, conf = "A mood more than a claim", "moderate"
    elif r.record == "left_behind":
        verdict, function = "f", "refuses"
        gloss, also = f"A past self, {about}, still marked", "Growth: a shape learned by its edge"
        conf = "high"
    elif r.source == "collective":
        verdict = "f" if r.negated else "t"
        function = "binds"
        gloss = f"Holds {about} in common" if not r.negated else f"Refuses {about} together"
        also, conf = "Speaks for others without asking", "moderate"
    elif r.record == "none":
        verdict, function = "n", "conveys"
        gloss, also = "Says no attribute of a self", "Context for the line around it"
        conf = "low"
    elif r.source == "external":
        verdict = "f" if r.negated else "t"
        function = "refuses" if r.negated else "confirms"
        gloss = (f"A word against another's {about}" if r.negated else f"A word on another: {about}")
        also, conf = "Overwrites, if said in place of their own word", "moderate"
        if whose == "quoting":
            gloss = f"Reports another's word on {about}"
    else:
        verdict = "f" if r.negated else "t"
        function = "refuses" if r.negated else "confirms"
        if r.negated:
            gloss, also = f"Draws its own edge: not {attr or 'that'}", "Refuses a role another gave it"
        else:
            gloss, also = f"Holds {about} as its own", "Tries a word on, not yet settled"
        conf = "high" if whose == "asserting" else "moderate"

    if whose == "quoting":
        notes.append("Quoted or reported: the I may be someone else's")
        if conf == "high":
            conf = "moderate"
    if any(t in MODALS for t in toks) and function not in ("overwrites", "conveys"):
        notes.append("A modal (“must”, “should”) can press as well as describe")
    return Caption(r.text, loci(r.text), whose, "loose" if sounds else "exact", verdict, function,
                   gloss, also, conf, notes)


def captions(text: str) -> list[Caption]:
    """Read a text and caption every clause the engine reads in it, in order. A line written
    "Name: words" is a turn, and its captions carry the speaker's name."""
    out: list[Caption] = []
    prev = None
    for line in text.splitlines():
        turn = _TURN.match(line)
        speaker, words = (turn.group(1).strip(), turn.group(2)) if turn else (None, line)
        for m in _SENTENCE.finditer(words):
            sentence = m.group(0)
            if not sentence.strip():
                continue
            question = sentence.rstrip().endswith("?")
            quoted = bool(_QUOTED.search(sentence))
            plain = None if question else _plain(sentence, speaker, prev)
            if plain:  # read the way a Conversation is read in step 1, shown on the words as they were said
                for line, source in plain:
                    for r in read_clauses(line, prev):
                        if r.attribute:
                            prev = r.attribute
                        c = _read(r, question, quoted)
                        c.text, c.loci, c.speaker = source, loci(source), speaker
                        out.append(c)
                continue
            for r in read_clauses(sentence, prev):
                if r.attribute:
                    prev = r.attribute
                c = _read(r, question, quoted)
                c.speaker = speaker
                out.append(c)
    return out


def _plain(sentence: str, speaker: str | None, prev: str | None) -> list[tuple[str, str]] | None:
    """The sentence's self-descriptions as plain clauses, the way step 1 reads a Conversation: lead-ins
    and hedges dropped ("Honestly I think I am ..."), "I used to be X" read as "I am no longer X", and
    words around a claim that claim nothing ("No offense, but ...") left out. Returns (clause, words
    as said) pairs, or None when the sentence holds an anchor, a line about everything or no plain
    claim, which are read as written."""
    found = statements(sentence, [speaker] if speaker else [], prev)
    if not found or any(s["subject"] not in ("i", "you", "we") for s in found):
        return None
    out = []
    for s in found:
        neg = " no longer" if s.get("left") else " not" if s["negated"] else ""
        head = {"i": "I am", "you": "You are", "we": "We are"}[s["subject"]]
        out.append((f"{head}{neg} {s['what']}.", s["source"]))
    return out


def caption_request(body: dict) -> dict:
    """POST /caption: {"text": ...} -> every clause's caption, labeled as readings."""
    text = body.get("text")
    if not isinstance(text, str) or not text.strip():
        raise ValueError("paste some words to read")
    if len(text) > 200_000:
        raise ValueError("that is too long to caption at once; try a part of it")
    return {"captions": [c.as_dict() for c in captions(text)], "note": NOTE_TONE}
