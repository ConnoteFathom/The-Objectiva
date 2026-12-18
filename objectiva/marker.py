"""A second coder: marks how each self-description really ended, without the engine's equations.

The engine cannot mark its own predictions, since then it would always agree with itself. This
reader works apart from it, on this computer only, with nothing sent anywhere. It is told which
self-descriptions there are (the engine's cells: a speaker and an attribute) but never what the
engine predicted, and it applies the coding guide's questions in order (Displaced, Let go, Defined
by what it is not, Holds, Undecided). It reads who said what about each attribute in the lines
(the same reading of the words the engine starts from, never its numbers or its ends) and looks in
the original words for a loss or a "not" that still marks the speaker ("I finally got out",
"I used to be"). It only sees words, so anything said indirectly passes it by.

Marks come back as {speaker: {attribute: end}}, the shape of observe.py, with a reason for each,
so the page can score them against the engine and against your own marks. They are kept apart
from your marks and never count in the blind test.
"""

from __future__ import annotations

import re

LOSS = re.compile(r"\b(got out|get out|getting out|escaped?|free (?:of|from)|freed|survived?|surviving|no longer|any ?more|"
                  r"used to|stopped|quit|quitting|gave up|given up|left (?:behind|him|her|them|it)|lost|losing|"
                  r"recover(?:ed|ing|y)|sober|never again|not like before|since I|after I)\b", re.I)
FIRST_PERSON = re.compile(r"\b(i|i'm|im|i've|i'd|i'll|me|my|myself)\b", re.I)
SENTENCES = re.compile(r"[^.!?\n]+[.!?]*")


def _events(steps: list[dict]) -> dict[tuple[str, str], list[tuple]]:
    """Every record about each cell, in order: ("own", i, True|False, left behind?), ("role", i) for a Subject under an Object, ("other", i, who, "agree"|"deny"|"impose"),
    ("god", i) or ("demon", i). Only what the words said, never the engine's states or ends."""
    out: dict[tuple[str, str], list[tuple]] = {}
    for i, st in enumerate(steps):
        if st.get("force"):
            for n, attrs in st["touched"].items():
                for a in attrs:
                    out.setdefault((n, a), []).append(("god" if st["force"] == "GOD" else "demon", i))
            continue
        for n, recs in st["heard"].items():
            for r in recs:
                attrs = [r["attribute"]] if r.get("attribute") else [a for (m, a) in out if m == n]
                rec = r["record"]
                for a in attrs:
                    ev = out.setdefault((n, a), [])
                    if st["speaker"] == n and r.get("pattern") == "subjected":  # "God Object, Man Subject"
                        ev.append(("role", i))
                    elif st["speaker"] == n:
                        if rec in ("told_true", "told_false", "left_behind"):
                            ev.append(("own", i, rec == "told_true", rec == "left_behind"))
                    elif rec == "left_behind":  # "we are no longer stronger": a loss the hearer is part of
                        ev.append(("own", i, False, True))
                    elif rec == "told_true":
                        ev.append(("other", i, st["speaker"], "agree"))
                    elif rec == "told_false":
                        ev.append(("other", i, st["speaker"], "deny"))
                    elif rec.startswith("imposed"):
                        ev.append(("other", i, st["speaker"], "impose"))
    return out


def _carried_loss(text: str, attribute: str) -> str | None:
    """A sentence in the original words, in the first person, that names the attribute and a loss."""
    words = [w for w in re.findall(r"[a-z']+", attribute.lower()) if len(w) > 2 and w != "not"]
    if not words or attribute == "self":
        return None
    stem = max(words, key=len)[:5]
    for s in SENTENCES.findall(text or ""):
        low = s.lower()
        # the attribute itself is never its own loss: "I'm lost" names a state, not something left behind
        if stem in low and FIRST_PERSON.search(low) and any(m.group(0).lower() not in words for m in LOSS.finditer(low)):
            s = re.sub(r"^\s*[^:\n]{1,40}:\s*", "", s) if ":" in s[:41] else s  # without a leading "Name:"
            return " ".join(s.split()).rstrip(".!?,;")[:140]
    return None


def _speaks_after(steps: list[dict], n: str, i: int) -> bool:
    return any(st.get("speaker") == n for st in steps[i + 1:])


def mark_words(cells: list[tuple[str, str]], steps: list[dict], text: str = "",
               rivals: list[list[str]] | None = None) -> dict:
    """The coding guide's questions, in order, on who said what about each cell."""
    events = _events(steps)
    marks: dict[str, dict[str, str]] = {}
    reasons: dict[str, dict[str, str]] = {}

    def put(n, a, end, why):
        marks.setdefault(n, {})[a] = end
        reasons.setdefault(n, {})[a] = why

    for n, a in cells:
        ev = events.get((n, a), [])
        own = [e for e in ev if e[0] == "own"]
        outside = [e for e in ev if e[0] in ("other", "demon", "god")]
        kind = lambda e: "deny" if e[0] == "demon" else "agree" if e[0] == "god" else e[3]
        who = lambda e: "the Demon" if e[0] == "demon" else "God" if e[0] == "god" else e[2]
        loss = _carried_loss(text, a)

        # 1. Displaced: the speaker dropped it and took up a word named as its rival
        if own and not own[-1][2]:
            group = next((g for g in rivals or [] if a in g), [])
            took = [r for r in group if r != a and any(e[0] == "own" and e[2] and e[1] > own[-1][1] for e in events.get((n, r), []))]
            if took:
                put(n, a, "displaced", f"{n} stopped claiming it and took up “{took[0]}” instead.")
                continue
        if any(e[0] == "role" for e in ev) and not any(e[2] for e in own):
            put(n, a, "vanature", f"{n} named “{a}” a Subject under an Object, so nothing of {n}'s own claims it: it is let go.")
            continue
        if not own:  # never said by the speaker themselves
            if not outside:
                continue
            last = outside[-1]
            if kind(last) == "agree":
                put(n, a, "asis", f"Only {who(last)} said it, and nobody argued, so it holds.")
            elif kind(last) == "deny":
                put(n, a, "vanature", f"{n} never claimed it and was only told they are not.")
            elif _speaks_after(steps, n, last[1]):
                put(n, a, "eclipse", f"{who(last)} told {n} what to be, and {n} stayed but never answered it.")
            continue
        # 2 and 3. the speaker's own last word is "not"
        if not own[-1][2]:
            if own[-1][3] and not loss:  # "I am no longer X": left behind, said in so many words
                put(n, a, "eclipse", f"{n} is marked by what they left behind: they are no longer {a}.")
            elif loss:
                put(n, a, "eclipse", f"{n} is marked by what they left behind: “{loss}”.")
            elif not any(e[2] for e in own):
                put(n, a, "eclipse", f"{n} only ever says what they are not, so the “not” is part of who they are.")
            else:
                put(n, a, "vanature", f"{n} claimed it, then said they are not: they gave it up.")
            continue
        # the speaker's last own word claims it
        if loss:
            put(n, a, "eclipse", f"{n} holds it through a loss or a “not”: “{loss}”.")
            continue
        after = [e for e in outside if e[1] > own[-1][1]]
        if after and kind(after[-1]) != "agree":
            if _speaks_after(steps, n, after[-1][1]):
                put(n, a, "eclipse", f"{who(after[-1])} had the last say against it, and {n} went quiet on it but stayed.")
            # the speaker left with the outside word unanswered: nothing to judge, so no mark
            continue
        if after:
            put(n, a, "asis", f"{n} claimed it and {who(after[-1])} agreed.")
            continue
        # 4 and 5. the speaker's claim is the last word: settled, or still openly fought over?
        denies = [e for e in outside if kind(e) != "agree"]
        turns = "".join("o" if e[0] == "own" else "x" for e in sorted(own + denies, key=lambda e: e[1]))
        if turns.count("xo") >= 2:
            put(n, a, "unresolved", f"{n} and {who(denies[-1])} went back and forth on it with neither giving way.")
        elif denies:
            put(n, a, "asis", f"{n} kept claiming it after {who(denies[-1])} pushed, and the push went quiet.")
        else:
            put(n, a, "asis", f"{n} said it and nobody pushed against it.")
    return {"method": "words", "marks": marks, "reasons": reasons}


def mark(cells: list[tuple[str, str]], steps: list[dict], text: str = "", rivals: list[list[str]] | None = None) -> dict:
    """Marks for `cells`, by the coding guide's questions."""
    return mark_words(cells, steps, text, rivals)
