"""A second coder: marks how each self-description really ended, without the engine's equations.

The engine cannot mark its own predictions, since then it would always agree with itself. This
reader works apart from it. It is told which self-descriptions there are (the engine's cells:
a speaker and an attribute) but never what the engine predicted, and it applies the coding
guide's questions in order (Displaced, Let go, Defined by what it is not, Holds, Undecided):

- "words": free, on this computer. It reads who said what about each attribute in the lines
  (the same reading of the words the engine starts from, never its numbers or its ends) and
  looks in the original words for a loss or a "not" that still marks the speaker ("I finally
  got out", "I used to be"). It only sees words, so anything said indirectly passes it by.
- "claude": Claude reads the whole piece the way a person does, with the guide, and gives a
  reason for each mark. It needs an Anthropic API key (kept in anthropic-key next to the GitHub
  key) and costs a few cents a piece, paid to Anthropic.

Marks come back as {speaker: {attribute: end}}, the shape of observe.py, with a reason for each,
so the page can score them against the engine and against your own marks. They are kept apart
from your marks and never count in the blind test.
"""

from __future__ import annotations

import json
import os
import re

from . import net, update
from .observe import ENDS

API = "https://api.anthropic.com/v1/messages"
MODEL = "claude-opus-5-5"
KEY_STEPS = "https://console.anthropic.com/settings/keys"
PRICE = (4.00, 20.00)  # US dollars per million input and output tokens for MODEL, to show what a piece cost
MAX_TEXT = 400_000  # characters of words sent to Claude at once

LOSS = re.compile(r"\b(got out|get out|getting out|escaped?|free (?:of|from)|freed|survived?|surviving|no longer|any ?more|"
                  r"used to|stopped|quit|quitting|gave up|given up|left (?:behind|him|her|them|it)|lost|losing|"
                  r"recover(?:ed|ing|y)|sober|never again|not like before|since I|after I)\b", re.I)
FIRST_PERSON = re.compile(r"\b(i|i'm|im|i've|i'd|i'll|me|my|myself)\b", re.I)
SENTENCES = re.compile(r"[^.!?\n]+[.!?]*")


# ---- the free marker -------------------------------------------------------------------------

def _events(steps: list[dict]) -> dict[tuple[str, str], list[tuple]]:
    """Every record about each cell, in order: ("own", i, True|False), ("other", i, who, "agree"|"deny"|"impose"),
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
                    if st["speaker"] == n:
                        if rec in ("told_true", "told_false"):
                            ev.append(("own", i, rec == "told_true"))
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
        if stem in low and FIRST_PERSON.search(low) and LOSS.search(low):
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
            if loss:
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


# ---- the Claude marker -----------------------------------------------------------------------

GUIDE = """You are a careful second coder for a research project on how self-descriptions end in real \
language. You read a whole piece (a conversation, song, poem or script) and decide, for each listed \
self-description, how it really ended. You are not shown any model's prediction, and you must not guess one.

Judge each self-description at the last thing the material shows about it. Use what people actually said \
and did, not what you think they felt. Ask these questions in order and stop at the first yes:

1. displaced: Did the speaker take up a rival self-description in its place and stop claiming the original \
(for example "Fine, I'm not kind, I'm calm")? Use this ONLY for words listed as rivals below.
2. vanature (Let go): Did the speaker give it up? That means conceding, denying it themselves, or no longer \
claiming it while still on the topic. It also covers someone who never claimed it and was only told they lack it.
3. eclipse (Defined by what it is not): Does the speaker define themselves by what they are not? The \
Lexomorphia defines an Eclipse as "a linguistic wound left when perception defines itself by what it is \
not." One sign is a self-description carried through a loss or a "not" that still marks them, such as \
"I'm so thankful I finally got out" or "I used to be afraid". Another is an outside "you are not" or \
"you must" that the speaker went quiet on, deferred to or only hedged against while staying in the \
conversation. A "not" that simply drops a word is vanature; a "not" the speaker carries as part of who \
they are now is eclipse.
4. asis (Holds): Does the speaker's claim stand firmly at the end, with any outside word withdrawn, \
conceded or long gone quiet? A kind word nobody argued with holds.
5. unresolved: The claim is still openly contested at the end, with both sides holding.

Use "skip" when the material ends before you can tell (for example the speaker simply left), or the \
speaker only joked with nothing after it. A skip is left out of the score, while a guess adds noise.
Read sarcasm for its meaning. For each self-description give the end and one short plain sentence of \
reason that points at the words that decided it."""

SCHEMA = {
    "type": "object",
    "properties": {"cells": {"type": "array", "items": {
        "type": "object",
        "properties": {"number": {"type": "integer"},
                       "end": {"type": "string", "enum": ["asis", "vanature", "eclipse", "unresolved", "displaced", "skip"]},
                       "reason": {"type": "string"}},
        "required": ["number", "end", "reason"], "additionalProperties": False}}},
    "required": ["cells"], "additionalProperties": False,
}

KINDS = {"lines": "ready-made lines, one 'Name: text' per line", "chat": "a real conversation",
         "song": "a song or poem", "script": "a play, screenplay or interview"}


class NeedsKey(Exception):
    """No Anthropic key yet, or Anthropic refused the one there is."""


def key_file():
    return update.key_file().with_name("anthropic-key")


def read_key() -> str | None:
    for var in ("OBJECTIVA_ANTHROPIC_KEY", "ANTHROPIC_API_KEY"):
        if os.environ.get(var, "").strip():
            return os.environ[var].strip()
    try:
        return key_file().read_text(encoding="utf-8").strip() or None
    except OSError:
        return None


def save_key(key: str) -> None:
    key = key.strip()
    if not key.startswith("sk-ant-") or any(ch.isspace() for ch in key) or len(key) > 400:
        raise ValueError("that does not look like an Anthropic key (it starts with sk-ant-); copy it again")
    path = key_file()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(key, encoding="utf-8")
    try:
        os.chmod(path, 0o600)
    except OSError:
        pass


def forget_key() -> None:
    try:
        key_file().unlink()
    except OSError:
        pass


def prompt(cells: list[tuple[str, str]], text: str, kind: str, lines: list[str], song: dict | None = None,
           rivals: list[list[str]] | None = None) -> str:
    about = KINDS.get(kind, KINDS["chat"])
    if kind == "song" and song:
        about += f", sung by {song.get('speaker') or 'the singer'} to {song.get('listener') or 'a listener'} (\"you\" in it)"
    parts = [f"The piece is {about}.", "", "<piece>", text.strip() or "\n".join(lines), "</piece>", ""]
    if kind != "lines" and lines:
        parts += ["How its statements were read, one per line, to show what each attribute word refers to "
                  "(\"Name>Other\" means said to Other):", "<lines>", *lines, "</lines>", ""]
    if rivals:
        parts += ["Words listed as rivals: " + "; ".join(" / ".join(g) for g in rivals), ""]
    parts.append("The self-descriptions to mark (speaker: attribute; \"self\" means the speaker's whole self):")
    parts += [f"{i + 1}. {n}: {a}" for i, (n, a) in enumerate(cells)]
    return "\n".join(parts)


def _say(code: int, body: bytes) -> Exception:
    try:
        msg = json.loads(body or b"{}").get("error", {}).get("message", "")
    except (ValueError, AttributeError):
        msg = ""
    if code in (401, 403):
        return NeedsKey("Anthropic refused the key: it may have been deleted or mistyped. Paste a new one.")
    if "credit" in msg.lower() or code == 402:
        return ValueError("your Anthropic account has no credit left. Add some under Billing in the Anthropic Console.")
    if code == 429:
        return ValueError("Anthropic says too many requests at once; wait a minute and try again.")
    if code in (500, 502, 503, 529):
        return ValueError("Anthropic is busy right now; try again in a few minutes.")
    return ValueError(f"Anthropic answered {code}" + (f": {msg}" if msg else ""))


def ask_claude(cells: list[tuple[str, str]], text: str, kind: str = "chat", lines: list[str] | None = None,
               song: dict | None = None, rivals: list[list[str]] | None = None, key: str | None = None,
               post=net.get) -> dict:
    key = key or read_key()
    if not key:
        raise NeedsKey("the Claude marker needs an Anthropic key")
    if len(text) > MAX_TEXT:
        raise ValueError("that piece is too long to send to Claude at once; split it up")
    body = {"model": MODEL, "max_tokens": 16000, "fallbacks": "default",
            "output_config": {"effort": "medium", "format": {"type": "json_schema", "schema": SCHEMA}},
            "system": GUIDE, "messages": [{"role": "user", "content": prompt(cells, text, kind, lines or [], song, rivals)}]}
    headers = {"Content-Type": "application/json", "anthropic-version": "2026-10-21",
               "anthropic-beta": "server-side-fallback-2026-07-01"}
    try:
        raw = post(API, headers, {"x-api-key": key}, 300, json.dumps(body).encode())
    except net.Refused as e:
        raise _say(e.code, e.body) from e
    except ConnectionError as e:
        raise ValueError(f"could not reach Anthropic. {e}") from e
    reply = json.loads(raw)
    if reply.get("stop_reason") == "refusal":
        raise ValueError("Claude declined to mark this piece. The free marker can still mark it.")
    if reply.get("stop_reason") == "max_tokens":
        raise ValueError("Claude's answer was cut off; try a shorter piece.")
    texts = [b["text"] for b in reply.get("content", []) if b.get("type") == "text"]
    if not texts:
        raise ValueError("Claude gave no answer; try again.")
    got = json.loads(texts[-1])
    marks: dict[str, dict[str, str]] = {}
    reasons: dict[str, dict[str, str]] = {}
    for c in got.get("cells", []):
        k = c.get("number", 0) - 1
        if not 0 <= k < len(cells) or c.get("end") not in ENDS:
            continue  # "skip", or a number that is not on the list
        n, a = cells[k]
        marks.setdefault(n, {})[a] = c["end"]
        reasons.setdefault(n, {})[a] = " ".join(str(c.get("reason") or "").split())[:300]
    usage = reply.get("usage") or {}
    tin, tout = usage.get("input_tokens", 0) or 0, usage.get("output_tokens", 0) or 0
    return {"method": "claude", "model": reply.get("model", MODEL), "marks": marks, "reasons": reasons,
            "tokens": {"in": tin, "out": tout}, "cost": round((tin * PRICE[0] + tout * PRICE[1]) / 1e6, 4)}


def mark(cells: list[tuple[str, str]], steps: list[dict], text: str = "", kind: str = "chat",
         lines: list[str] | None = None, song: dict | None = None, rivals: list[list[str]] | None = None,
         use: str = "auto", post=net.get) -> dict:
    """Marks for `cells` by Claude when there is a key (or use="claude"), else by the word rules."""
    if use == "claude" or (use == "auto" and read_key()):
        return ask_claude(cells, text, kind, lines, song, rivals, post=post)
    return mark_words(cells, steps, text, rivals)


def status() -> dict:
    return {"key": bool(read_key()), "from_env": bool(os.environ.get("OBJECTIVA_ANTHROPIC_KEY") or os.environ.get("ANTHROPIC_API_KEY")),
            "model": MODEL, "steps": KEY_STEPS}
