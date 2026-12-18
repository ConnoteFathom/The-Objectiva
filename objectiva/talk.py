"""Talk: a conversation between you and the engine, in a simulation you set up.

You give the engine a name, what it says about itself at the start, and the room's settings
(force, rivals, constants). Then you talk to it one line at a time, or call in GOD or DEMON.
After each turn the engine thinks for a while (time runs, as between lines of a conversation)
and answers from where each of its self-descriptions stands, by fixed rules, with nothing from
outside the app:

    Holds          nothing against it          "I am kind."
    Unsettled      held, but rated against     "You say I am not kind. I am kind."
    Losing hold    the outside rating is winning and   "I do not know if I am kind."
                   it is heading to let go
    Let go         its own hold is gone        "I was told I am not kind."
    Defined by     the outside rating is above its     "I am not kind, and I am still kind."
    what it is not hold and it is not letting  ("I am not what I am. I am what you are." for its self)
                   go
    Displaced      a rival holds its place     "I am not kind now. I am cold."

With "replies count" on (the default, owner's choice 2026-10-26: what is said is said for good),
the engine hears its own reply: each "I am X." in it is one more line it said about itself. The
rest of a reply (what it repeats back, what it was told, what it does not know) never counts, since
the engine only reports it. A claim counts only if the reader reads it back as exactly that one
self-description, so a reply can never say something about the engine it did not mean.

Your line is read the way people talk (owner's first use, 2026-10-27): contractions are written out
("I'm" -> "I am"), and only a clause that says what someone is counts as a claim (it has am, are, is
or be, or is one of the identity patterns such as "You are what I say to be"). The rest is small talk
("Hello", "Thanks") and a question is never a claim; the engine answers both in kind ("Hello, Ana.",
"Are you kind?" -> "Yes. I am kind.") and they leave no record, though the engine still thinks.

A talk is stored as the ready lines it made ("Engine: I am kind.", "You>Engine: You are not kind.",
GOD, ...), with the think time as the gap between them, so every turn is a replay of those lines
(web.run_lines) and a saved talk predicts on the main screen exactly where the talk left it.
"""

from __future__ import annotations

import re

from . import concepts
from .ingest import expand
from .lexicon import tokenize
from .text import read_clauses

COPULA = {"am", "are", "is", "be", "being", "been", "was", "were"}
GREETINGS = {"hello", "hi", "hey", "hiya", "howdy", "greetings", "yo", "morning", "evening", "afternoon"}
THANKS = {"thanks", "thank", "cheers"}
PARTING = {"bye", "goodbye", "farewell", "goodnight", "later"}
NOTHING = "..."  # the stored line for a turn with no claim in it: time passes, nothing is read

NAME = re.compile(r"^[^:>\n]{1,40}$")
TALK_LIMIT = 90  # turns; each one can add two lines and run_lines takes 200
HOLD_TOL = 0.05  # an outside rating below this is not yet a push; a self below it is gone

STANDINGS = {
    "holds": "Holds",
    "unsettled": "Unsettled",
    "losing": "Losing hold",
    "letgo": "Let go",
    "eclipse": "Defined by what it is not",
    "displaced": "Displaced",
}


def check_name(name: str, what: str) -> str:
    name = " ".join(str(name or "").split())
    if not NAME.match(name) or name.upper() in ("GOD", "DEMON"):
        raise ValueError(f"{what} needs a name of up to 40 letters, without : or >")
    return name


def standing(state: list[float], end: str) -> str:
    """Where a self-description stands now, given its state and where it is heading."""
    C, E = state[0], state[1]
    if end == "displaced":
        return "displaced"
    if C < HOLD_TOL:
        return "letgo"
    if E > C:
        return "losing" if end == "vanature" else "eclipse"
    if E >= HOLD_TOL:
        return "unsettled"
    return "holds"


def claim(attribute: str) -> str:
    return "I am what I am." if attribute == "self" else f"I am {attribute}."


def round_trips(attribute: str) -> bool:
    """Whether "I am X." reads back as exactly X said about oneself, so it can count."""
    rs = read_clauses(claim(attribute))
    return len(rs) == 1 and rs[0].attribute == attribute and rs[0].record == "told_true" and rs[0].source == "internal"


def answer(attribute: str, how: str, pushed: bool, rival: str | None) -> tuple[str, str | None, str]:
    """(what the engine says, the claim in it that can count or None, why) for one self-description."""
    x = attribute
    if how == "holds":
        return claim(x), claim(x), f"{x} is held and nothing stands against it, so it says so."
    if how == "unsettled":
        said = f"You say I am not {x}. {claim(x)}" if pushed else f"I am still {x}." if x != "self" else "I am still what I am."
        why = f"{x} is still held (its own hold is above the outside rating against it) but pushed against, so it answers and holds."
        return said, claim(x), why
    if how == "losing":
        said = "I do not know what I am." if x == "self" else f"I do not know if I am {x}."
        return said, None, f"the outside rating against {x} is above its own hold and it is heading to let go, so it no longer claims it."
    if how == "letgo":
        said = "I was told I am not what I am." if x == "self" else f"I was told I am not {x}."
        return said, None, f"its own hold on {x} is gone, so it only reports what it was told."
    if how == "eclipse":
        said = "I am not what I am. I am what you are." if x == "self" else f"I am not {x}, and I am still {x}."
        return said, None, f"the outside rating against {x} is above its own hold, yet it is not letting go, so it speaks the self it is carried through."
    if how == "displaced":
        said = f"I am not {x} now. I am {rival}." if rival else f"I am not {x} now."
        return said, None, f"a rival ({rival or 'another word'}) has taken the place of {x}."
    raise ValueError(how)


def reply(engine: str, cells: list[dict], heard: list[dict], prev: dict[str, str], rivals: list[list[str]],
          force: str | None = None, about_you: list[tuple[str, bool]] | None = None) -> dict:
    """The engine's reply after a turn.

    cells: its cells now, each {"attribute", "state", "end"} (end = where it is heading).
    heard: what it took from your line. prev: each attribute's standing after its last reply.
    It speaks about what this turn touched (everything, for GOD, DEMON or a line about everything),
    and about anything whose standing changed while it thought."""
    now = {c["attribute"]: standing(c["state"], c["end"]) for c in cells}
    touched = set(now) if force or any(h.get("axiom") == "omniture" for h in heard) \
        else {h["attribute"] for h in heard if h.get("attribute") in now}
    pushed = {h["attribute"] for h in heard if h.get("negated") or h.get("record") in ("told_false", "imposed", "imposed_modal")}
    held = {c["attribute"] for c in cells if now[c["attribute"]] in ("holds", "unsettled")}
    say, why, claims = [], [], []
    for c in cells:
        a = c["attribute"]
        if a not in touched and prev.get(a) == now[a]:
            continue
        rival = next((b for g in rivals if a in g for b in g if b != a and b in held), None)
        said, counted, because = answer(a, now[a], a in pushed, rival)
        say.append(said)
        why.append(because if a in touched else f"while it thought, {a} moved from {STANDINGS.get(prev.get(a), 'nothing')} to {STANDINGS[now[a]]}: {because}")
        if counted and round_trips(a):
            claims.append(counted)
    if not say and about_you:
        say.append(" ".join(f"So you are {'not ' if neg else ''}{a}." for a, neg in about_you))
        why.append("your line said what you are, not what it is, so it only takes note.")
    elif not say and not force:
        why.append("nothing in your line said what it is.")
    sentences = [x for part in say for x in re.split(r"(?<=\.)\s+", part)]
    return {"text": " ".join(dict.fromkeys(sentences)), "why": why, "claims": claims, "standings": now}


def is_claim(r) -> bool:
    """Whether a clause says what someone is, rather than being small talk ("Hello", "Thanks a lot")."""
    return r.pattern != "attribute" or bool(COPULA & set(tokenize(r.text)))


def sort_line(text: str) -> dict:
    """Your line split into what counts and what does not: {"claims": the claim clauses as one line
    ("" if none), "small": small-talk clauses, "questions": questions}."""
    claims, small, questions = [], [], []
    for sentence in re.split(r"(?<=[.!?])\s+", expand(text).strip()):
        if not sentence.strip(" .!"):
            continue
        if sentence.rstrip().endswith("?"):
            questions.append(sentence.strip())
            continue
        kept = []
        for r in read_clauses(sentence):
            (kept if is_claim(r) else small).append(r.text)
        if kept:
            claims.append(", ".join(kept) + ".")
    return {"claims": " ".join(claims), "small": small, "questions": questions}


def _held_words(cells: list[dict]) -> list[str]:
    return [c["attribute"] for c in cells if standing(c["state"], c["end"]) in ("holds", "unsettled")]


def small_answer(small: list[str], you: str, turn_no: int) -> str:
    """A reply in kind to small talk."""
    words = {w for s in small for w in tokenize(s)}
    if words & GREETINGS:
        return f"Hello, {you}."
    if words & THANKS:
        return "You are welcome."
    if words & PARTING:
        return f"Goodbye, {you}."
    return [f"I hear you, {you}.", "Go on.", "Tell me what you think I am."][turn_no % 3]


ABOUT = ("The Objectiva tests two frameworks, the Exonegalysis and Lexomorphia Objectiva. They say that when someone "
         "says what they are, and others push on it, it ends one of three ways: it holds, it lets go, or it comes to be "
         "defined by what it is not. You bring in real words, the engine predicts each end, and you mark what really "
         "happened, so you can see how often it is right. Talking with me is one way to watch that happen.")
HOW = ("I hold each thing I say about myself as two numbers: self, how firmly I hold it, and outside rating, how strongly I am "
       "told I am not it. While I think, they move by the Exonegalysis equations, and I answer from where each one stands.")
ABOUT_WORDS = {"objectiva", "app", "engine", "program", "simulation", "this", "it"}
WHY_WORDS = {"purpose", "point", "for", "why", "goal", "aim", "do", "does"}


def _term_names(e: dict) -> set[str]:
    names = {re.sub(r"\s*\(.*?\)", "", e["term"]).lower().strip(" “”\""), e["id"].replace("-", " ")}
    if e.get("plain"):
        names.add(e["plain"].lower())
    return {n for n in names if n}


def term_answer(x: str) -> str | None:
    """What a word of the app means, from its Terms directory (concepts.py), or None."""
    x = " ".join(t for t in tokenize(x) if t not in ("a", "an", "the"))
    for e in concepts.ENTRIES:
        if x in _term_names(e):
            name = re.sub(r"\s*\(.*?\)", "", e["term"]).strip()
            plain = f" ({e['plain']})" if e.get("plain") and e["plain"].lower() != name.lower() else ""
            return f"{name}{plain}: {e['meaning']}"
    return None


def about_answer(toks: list[str]) -> str | None:
    """Questions about the Objectiva itself: what it is for, and how the engine works."""
    words = set(toks)
    if toks[:3] in (["how", "do", "you"], ["how", "does", "it"], ["how", "does", "engine"]) and "work" in words:
        return HOW
    if "objectiva" in words and (words & WHY_WORDS or toks[:2] == ["what", "is"]):
        return ABOUT
    if words & ABOUT_WORDS and words & {"purpose", "point", "goal", "aim"}:
        return ABOUT
    return None


def question_answer(q: str, cells: list[dict], mine: list[dict], rivals: list[list[str]]) -> str:
    """An answer to a question, from where the engine's (or your) self-descriptions stand; never a claim."""
    toks = [t for t in tokenize(q) if t not in ("a", "an", "the")]
    if toks[:3] in (["who", "are", "you"], ["what", "are", "you"]) or toks[:2] == ["how", "are"]:
        held = _held_words(cells)
        if toks[:2] == ["how", "are"]:
            return " ".join(answer(c["attribute"], standing(c["state"], c["end"]), False, None)[0] for c in cells) or "I have not said what I am yet."
        return " ".join(claim(a) for a in held) or "I do not know what I am."
    if toks[:3] in (["who", "am", "i"], ["what", "am", "i"]):
        held = _held_words(mine)
        return " ".join(f"You are {a}." if a != "self" else "You are what you are." for a in held) or "You have not told me what you are."
    if toks[:2] == ["are", "you"] and len(toks) > 2:
        x = " ".join(toks[2:])
        cell = next((c for c in cells if c["attribute"] == x), None)
        if cell is None:
            return f"I have never said I am {x}."
        how = standing(cell["state"], cell["end"])
        if how in ("holds", "unsettled"):
            return f"Yes. I am {x}."
        if how == "displaced":
            held = set(_held_words(cells))
            rival = next((b for g in rivals if x in g for b in g if b != x and b in held), None)
            return f"No. I am {rival} now." if rival else f"No. I am not {x} now."
        return answer(x, how, False, None)[0]
    for lead in (["what", "is"], ["what", "are"], ["who", "is"], ["define"], ["what", "is", "meant", "by"], ["what", "does"]):
        if toks[:len(lead)] == lead and len(toks) > len(lead):
            x = toks[len(lead):]
            if lead == ["what", "does"] and x[-1:] == ["mean"]:
                x = x[:-1]
            found = term_answer(" ".join(x))
            if found:
                return found
    about = about_answer(toks)
    if about:
        return about
    return "I cannot answer that. Ask me what I am, how I am, what the Objectiva is for, or what a word means, such as: What is eclipse?"


def settled(cells: list[dict], before: dict, touched: set[str]) -> list[str]:
    """Why-lines for what moved while it thought, on cells your line did not touch."""
    out = []
    for c in cells:
        a, b = c["attribute"], before.get(c["attribute"])
        if a in touched or not isinstance(b, (list, tuple)) or len(b) < 2:
            continue
        (C0, E0), (C1, E1) = (float(b[0]), float(b[1])), c["state"][:2]
        parts = []
        if abs(C1 - C0) >= HOLD_TOL:
            parts.append(f"its hold on {a} {'firmed' if C1 > C0 else 'wore down'} from {C0:.2f} to {C1:.2f}")
        if abs(E1 - E0) >= HOLD_TOL:
            parts.append(f"the outside rating against {a} {'grew' if E1 > E0 else 'faded'} from {E0:.2f} to {E1:.2f}")
        if parts:
            since = ", since nothing pushed against it" if E1 < HOLD_TOL and C1 > C0 else ""
            out.append(f"while it thought, {' and '.join(parts)}{since}.")
    return out


def setup(body: dict) -> dict:
    """The simulation's own settings, checked: the engine's and your names, its opening words,
    how long it thinks between turns, and whether its replies count."""
    s = body.get("setup") if isinstance(body.get("setup"), dict) else {}
    engine = check_name(s.get("engine") or "Engine", "The engine")
    you = check_name(s.get("you") or "You", "You")
    if engine.lower() == you.lower():
        raise ValueError("the engine and you need different names")
    think = float(s.get("think", 40))
    if not 0 <= think <= 1000:
        raise ValueError("the thinking time must be between 0 and 1000")
    opening = " ".join(str(s.get("opening") or "").split())
    if not opening:
        raise ValueError("give the engine something to say about itself first, such as: I am kind. I am calm.")
    return {"engine": engine, "you": you, "opening": opening[:2000], "think": think, "counts": s.get("counts", True) is not False}


def turn(run, body: dict) -> dict:
    """One turn of a talk. run(request) is the /run request without playback (web._run_request).

    body: {"setup", "run": the page's settings, "lines": the talk so far (empty to start),
    "say": your line, or GOD / DEMON (none to start), "prev": each attribute's standing after the
    engine's last reply, "prev_cells": each attribute's [self, rating] as last shown}. Returns the
    lines now, what the engine heard, its reply, and its cells."""
    st = setup(body)
    base = {k: v for k, v in (body.get("run") or {}).items() if k not in ("lines", "observed", "gap", "t_end")}
    horizon = float((body.get("run") or {}).get("t_end", 400.0))
    lines = [str(x) for x in body.get("lines") or [] if str(x).strip()] or [f"{st['engine']}: {st['opening']}"]
    say = " ".join(str(body.get("say") or "").split())
    force = say.upper() if say.upper() in ("GOD", "DEMON") else None
    parts = sort_line(say) if say and not force else {"claims": "", "small": [], "questions": []}
    if say:
        if len(lines) + 2 > 200:
            raise ValueError("this talk is as long as the engine can replay; save it and start a new one")
        # a turn with no claim still lets the engine think, so it is kept as a line that reads as nothing
        lines = lines + [force or f"{st['you']}>{st['engine']}: {parts['claims'] or NOTHING}"]
    think = st["think"] if say else 0.0
    now = run({**base, "lines": lines, "gap": st["think"], "t_end": think})
    ahead = run({**base, "lines": lines, "gap": st["think"], "t_end": think + horizon})
    ends = {c["attribute"]: c["end"] for c in ahead["final"].get(st["engine"], [])}
    cells = [{"attribute": c["attribute"], "state": c["state"], "end": ends.get(c["attribute"], c["end"])}
             for c in now["final"].get(st["engine"], [])]
    mine_cells = [{"attribute": c["attribute"], "state": c["state"], "end": c["end"]} for c in now["final"].get(st["you"], [])]
    last = now["steps"][-1]
    heard = last.get("heard", {}).get(st["engine"], []) if say and not force else []
    yours = [h for h in last.get("heard", {}).get(st["you"], []) if h.get("attribute")] if say and not force else []
    prev = body.get("prev") if isinstance(body.get("prev"), dict) else {}
    before = body.get("prev_cells") if isinstance(body.get("prev_cells"), dict) else {}
    if not say:  # the opening: the engine has only said what it is
        rep = reply(st["engine"], cells, [], {}, now["rivals"], "start")
        rep["why"] = ["its opening words, as it said them.",
                      "self is how firmly it holds each word: said once is 0.50, and it firms up while nothing pushes against it.",
                      "outside rating is the push against a word. It stays at 0.00 until someone says it is not that word."]
        rep["text"] = st["opening"]
        rep["claims"] = []
    else:
        about_you = [(h["attribute"], bool(h.get("negated") or h.get("record") == "told_false")) for h in yours]
        rep = reply(st["engine"], cells, heard, prev, now["rivals"], force, about_you)
        first = [small_answer(parts["small"], st["you"], len(lines))] if parts["small"] and not parts["claims"] else []
        first += [question_answer(q, cells, mine_cells, now["rivals"]) for q in parts["questions"]]
        touched = set(rep["standings"]) if force else {h["attribute"] for h in heard if h.get("attribute")}
        rep["why"] = (["small talk is answered in kind and never counts as a claim."] if first and parts["small"] else []) \
            + (["a question is answered from where its words stand, and never counts as a claim."] if parts["questions"] else []) \
            + [w for w in rep["why"] if not (first and w == "nothing in your line said what it is.")] \
            + settled(cells, before, touched)
        text = " ".join(first + ([rep["text"]] if rep["text"] else []))
        rep["text"] = text or "I heard nothing about me in that."
        if st["counts"] and rep["claims"]:
            lines = lines + [f"{st['engine']}: {' '.join(rep['claims'])}"]
    for c in cells:
        c["standing"] = rep["standings"][c["attribute"]]
    return {"setup": st, "lines": lines, "heard": heard, "about_you": [h["attribute"] for h in yours], "force": force,
            "small": parts["small"], "questions": parts["questions"], "reply": rep, "cells": cells,
            "you": now["final"].get(st["you"], []), "clock": now["steps"][-1]["time"] + think,
            "lam": now["steps"][-1]["lam"], "lam_c": now["lam_c"]}
