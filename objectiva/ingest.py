"""Reading real conversations: from raw turns to the lines the engine takes.

Real talk is full of things the engine's reader would turn into noise: "The dialogue is flat"
would become a cell called "dialogue flat", and "I'm" a cell called "i'm good writer". So this
keeps only the identity statements, as the coding guide's Step 1 asks, and rewrites them:

    Sam:   "Honestly I think I'm a decent writer, I've been at it ten years."
        -> Sam: I am a decent writer.
    Riley (replying to Sam): "No offence, but you're not a good writer. The dialogue is flat."
        -> Riley>Sam: You are not a good writer.
    Jo: "Riley's right, Sam isn't a good writer yet."
        -> Jo>Sam: You are not a good writer.

A statement is a clause whose subject is I, you, we or a participant's name, followed by am,
are or is, an optional not, and a short description (four words at most, after fillers such as
"really" or "a" are dropped). "You" goes to whoever the turn replies to (or the one other
person, when there are two); a name goes to that person. Statements about "he", "she" or
"they", in the past tense, or longer than a description are left out, and every line keeps the
text it came from, so it can be checked by eye. The anchor forms ("I will be what I am", "You
must be what I am") are kept as they are.

Synonyms are not merged ("decent writer" and "good writer" stay apart); the page lets you edit
the lines before using them.
"""

from __future__ import annotations

import re

MAX_WORDS = 4
CONTRACTIONS = [
    (r"\b(can)'?t\b", r"\1not"), (r"\bwon't\b", "will not"), (r"\b(\w+)n't\b", r"\1 not"),
    (r"\bi'm\b", "I am"), (r"\bim\b", "I am"), (r"\b(you|we|they)'re\b", r"\1 are"),
    (r"\b(he|she|it|that|there|what|who|everything|nothing|everyone|nobody)'s\b", r"\1 is"),
    (r"\b(i|you|we|they|he|she)'ll\b", r"\1 will"), (r"\b(i|you|we|they)'ve\b", r"\1 have"),
    (r"\b(i|you|we|they|he|she)'d\b", r"\1 would"),
]
ARTICLES = {"a", "an", "the"}
FILLERS = {"really", "just", "actually", "truly", "literally", "totally", "definitely", "still",
           "even", "quite", "pretty", "so", "very", "always", "honestly", "kinda", "sorta", "basically", "simply",
           "completely", "absolutely", "extremely", "super", "genuinely", "fully", "entirely", "utterly", "seriously",
           "incredibly", "somewhat", "rather", "fairly", "too", "way", "also", "perfectly", "only", "damn", "fucking",
           "freaking", "bloody", "such"}
TRAILING = {"yet", "anymore", "though", "either", "too", "lol", "haha", "tbh", "imo", "honestly", "then", "now",
            "here", "really", "ok", "okay", "right"}
NOT_A_DESCRIPTION = {"going", "gonna", "trying", "about", "here", "there", "in", "on", "at", "to", "from", "with",
                     "saying", "done", "back", "out", "off", "sure", "sorry", "not", "that", "this", "it", "talking",
                     "asking", "telling", "being", "getting", "doing", "looking", "like", "all", "also", "who", "what",
                     "where", "how", "why"}
# "a message away", "almost home": where someone is, not who
PLACES = {"away", "home", "around", "outside", "inside", "over", "late", "early"}
# "okay my friend", "alright mate": who is being spoken to, not part of the description
VOCATIVES = {"friend", "mate", "man", "dude", "bro", "buddy", "pal", "sir", "fam", "sis", "brother", "sister"}
# words ending in -ing that describe someone rather than say what they are doing
QUALITIES = {"caring", "loving", "boring", "amazing", "charming", "interesting", "annoying", "outstanding", "willing",
             "daring", "trusting", "forgiving", "understanding", "demanding", "giving", "promising", "striking",
             "easygoing", "outgoing", "hardworking", "uncaring", "unwilling", "disgusting", "inspiring"}
CUT = re.compile(r"\s+(?:because|since|when|if|so that|unless|every|each|until|who|which|that|than|and|or|for|to|at|in|on|with|of|about|by)\b.*",
                 re.I)
SENTENCES = re.compile(r"[^.!?;:\n]+[.!?;:\n]*")
CLAUSES = re.compile(r",\s*(?:but|and|so|though)?\s*|\s+\bbut\b\s+|\s+\bthough\b\s+", re.I)
ANCHOR = re.compile(r"^(i|you)\s+(will|must)\s+be\s+what\s+(i|you)\s+(am|are)$", re.I)
UNIVERSAL = re.compile(r"^(nothing|everything)\s+is\s+(not\s+)?([a-z]+)$", re.I)
WORD = re.compile(r"[a-z][a-z'-]*", re.I)


def expand(text: str) -> str:
    """Contractions written out: "I'm not" -> "I am not", "isn't" -> "is not"."""
    s = text.replace("’", "'").replace("‘", "'")
    for pat, rep in CONTRACTIONS:
        s = re.sub(pat, rep, s, flags=re.I)
    return s


def _description(rest: str) -> str | None:
    """"a really good writer, I think" -> "a good writer"; "" when nothing follows; None when it is not a description."""
    if re.match(r"\s*\d", rest):
        return None  # "I am 5 years older than you", "I am 20": ages and amounts
    full = rest.strip()
    rest = CUT.sub("", full)
    words = [w.lower() for w in WORD.findall(rest)]
    article = words.pop(0) if words and words[0] in ARTICLES else None
    while words and words[0] in FILLERS | ARTICLES:
        words.pop(0)
    while words and words[-1] in TRAILING | FILLERS:
        words.pop()
    if len(words) > 1 and words[-1] in VOCATIVES and (words[-2] == "my" or not article):
        words = words[:-2] if words[-2] == "my" else words[:-1]  # "a good man" keeps its man
    if not words:
        return "" if not rest.strip(" .!?") or not article else None
    if words[0] in NOT_A_DESCRIPTION or len(words) > MAX_WORDS:
        return None
    if article == "the" and rest != full:
        return None  # "the plain version of her sister": only says something with what was cut
    if words[-1] in PLACES:
        return None
    if any(w.endswith(("ing", "in'")) and w not in QUALITIES for w in (words[0], words[-1])):
        return None  # "you are thinking", "I am kidding", "I am going home": doing, not being
    return " ".join([article, *words] if article in ("a", "an") else words)


def statements(text: str, names: list[str], prev: str | None = None) -> list[dict]:
    """The identity statements in one turn: [{"subject", "negated", "what", "source"}].

    subject is "i", "you", "we", a name from `names`, "anchor" (what holds the whole sentence)
    or "universal". `prev` is the description talked about last, which "I am not" on its own takes."""
    out = []
    last = prev
    by_lower = {n.lower(): n for n in names}
    who = "|".join(["i", "you", "we", *map(re.escape, sorted(by_lower, key=len, reverse=True))])
    pattern = re.compile(rf"\b({who})\s+(am|are|is)(\s+not|\s+never|\s+no\s+longer)?\b(.*)$", re.I)
    sentences = SENTENCES.findall(expand(re.sub(r"@[\w.-]+", "", text)))
    clauses = [c for sen in sentences if "?" not in sen for c in CLAUSES.split(sen.rstrip(".!;:\n"))]  # questions ask, they do not state
    for clause in clauses:
        clause = clause.strip(" \t\"'()[]*_~-")
        if not clause:
            continue
        if ANCHOR.match(clause):
            words = clause.lower().split()
            out.append({"subject": "anchor", "negated": False, "source": clause,
                        "what": " ".join(w.capitalize() if k == 0 or w == "i" else w for k, w in enumerate(words))})
            continue
        u = UNIVERSAL.match(clause)
        if u:
            out.append({"subject": "universal", "negated": bool(u.group(2)), "what": u.group(3).lower(),
                        "head": u.group(1).capitalize(), "source": clause})
            continue
        for m in pattern.finditer(clause):
            subj, verb = m.group(1).lower(), m.group(2).lower()
            if (subj == "i") != (verb == "am") or (subj in ("you", "we")) != (verb == "are"):
                continue  # "I is", "you is": not a statement we can trust
            what = _description(m.group(4))
            if what == "" and m.group(3):  # "maybe I am not": about whatever was just being said
                what = last
            if what:
                last = what
                out.append({"subject": by_lower.get(subj, subj), "negated": bool(m.group(3)), "what": what, "source": clause})
                break
    return out


def to_lines(turns: list[dict]) -> dict:
    """Turns [{"speaker", "text", "to"?}] into engine lines, each with where it came from.

    "to" is who the turn replies to; without it "you" means the speaker of the last turn by
    someone else (or the only other person, when there are two)."""
    names = list(dict.fromkeys(t["speaker"] for t in turns))
    lines, problems = [], []
    last_other: dict[str, str] = {}
    previous = last_what = None
    for i, t in enumerate(turns):
        sp = t["speaker"]
        mention = re.findall(r"@([\w.-]+)", t["text"])
        to = t.get("to") or next((n for n in names if mention and n.lower() == mention[0].lower()), None)
        if not to:
            others = [n for n in names if n != sp]
            to = others[0] if len(others) == 1 else previous if previous and previous != sp else last_other.get(sp)
        if to:
            last_other[sp] = to
        found = statements(t["text"], names, last_what)
        if found and found[-1]["subject"] not in ("anchor", "universal"):
            last_what = found[-1]["what"]
        for s in found:
            neg = " not" if s["negated"] else ""
            subj = s["subject"]
            if subj == "anchor":
                target = to if s["what"].lower().startswith("you") else None
                if s["what"].lower().startswith("you") and not target:
                    problems.append(f"turn {i + 1}: could not tell who \"you\" is in \"{s['source']}\"")
                    continue
                line = f"{sp}>{target}: {s['what']}." if target else f"{sp}: {s['what']}."
            elif subj == "universal":
                line = f"{sp}: {s['head']} is{neg} {s['what']}."
            elif subj == "i" or subj == sp:
                line = f"{sp}: I am{neg} {s['what']}."
            elif subj in ("you", "we"):
                if not to:
                    problems.append(f"turn {i + 1}: could not tell who \"{subj}\" is in \"{s['source']}\"")
                    continue
                line = f"{sp}>{to}: {'You' if subj == 'you' else 'We'} are{neg} {s['what']}."
            else:  # a participant by name
                line = f"{sp}>{subj}: You are{neg} {s['what']}."
            lines.append({"line": line, "turn": i, "source": s["source"]})
        previous = sp
    return {"speakers": names, "lines": lines, "turns": len(turns), "problems": problems}


SPEAKER = re.compile(
    r"^\s*(?:\[?[\d/.\-]+,?\s+[\d:]+(?:\s*[AaPp][Mm])?\]?\s*(?:-\s*)?)?"  # WhatsApp-style "[12/01/24, 10:02]" or "12/01/2024, 10:02 - "
    r"(?P<name>[^:>\n]{1,40}?)(?:\s*>\s*(?P<to>[^:\n]{1,40}?))?\s*:\s+(?P<text>.*)$")


def parse_transcript(text: str) -> list[dict]:
    """Turns from pasted text with one "Name: text" per turn (a line without a name continues
    the turn above). "Name>Other: text" names who the turn is to."""
    turns: list[dict] = []
    for raw in text.replace("\r\n", "\n").split("\n"):
        if not raw.strip():
            continue
        m = SPEAKER.match(raw)
        if m and not m.group("name").strip().lower().startswith(("http", "https")):
            turn = {"speaker": m.group("name").strip(), "text": m.group("text").strip()}
            if m.group("to"):
                turn["to"] = m.group("to").strip()
            turns.append(turn)
        elif turns:
            turns[-1]["text"] += " " + raw.strip()
    if not turns:
        raise ValueError('write one turn per line as "Name: what they said"')
    return turns
