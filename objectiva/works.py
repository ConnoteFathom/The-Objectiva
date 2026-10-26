"""Songs, poems and scripts: written works turned into the turns ingest.to_lines reads.

A song or poem is one voice speaking to someone, so each verse or stanza (lines between blank
lines) is one turn by the speaker, and "you" goes to the listener:

    I'm not the girl I used to be          ->  Singer: I am not the girl.
    you are the one who stayed                 Singer>Listener: You are the one.

A chorus or refrain that comes back is the same words sung again, not a new thing said, so by
default a line is read only the first time it appears. With `repeats` every time counts, and a
"[Chorus]" label on its own brings back the chorus's words, as does "(x2)" at the end of a line
or label. Labels such as "[Verse 1]", "Chorus:" or a stanza number are not read as words. A line
that ends on "I am", "you are not", "a" or "the" runs on into the next one, as poems often do.

A script (a play, screenplay or interview transcript) names who speaks each line:

    HAMLET: To be, or not to be.     NAME: text, as in a transcript
    HAMLET. I am but mad north-north-west.    NAME. text, as in many printed plays
    ANA (V.O.)                        a screenplay cue: a name in capitals on its own line,
    I am kind.                        then what that person says until the next blank line

Stage directions are left out: scene headings (INT., ACT II), transitions (CUT TO:), lines in
brackets or parentheses, "Enter" and "Exit" lines, and in a screenplay the action between the
speeches. "(to Ben)" in a speech says who it is to. Names in capitals are written as names
("LADY MACBETH" -> Lady Macbeth), and an interview's Q and A become Interviewer and Interviewee.
"""

from __future__ import annotations

import re

from .ingest import SPEAKER

# --- songs and poems ---------------------------------------------------------------------------

LABEL = re.compile(r"^\s*[\[(]?\s*(?P<name>(?:pre-?\s*)?(?:chorus|refrain|verse|bridge|hook|intro|outro|interlude|"
                   r"stanza|part|post-?\s*chorus|coda|breakdown)\b[^\])\n:]*?)\s*[\])]?\s*:?\s*"
                   r"(?:[\[(]?\s*(?:x\s*(?P<n1>\d+)|(?P<n2>\d+)\s*x)\s*[\])]?)?\s*$", re.I)
NUMBERED = re.compile(r"^\s*(?:[IVXLC]+|\d+)\s*[.)]?\s*$")  # "II", "3.": a stanza number in a poem
TIMES = re.compile(r"\s*[\[(]\s*(?:x\s*(\d+)|(\d+)\s*x)\s*[\])]\s*$|\s+(?:x\s*(\d+)|(\d+)\s*x)\s*$", re.I)
RUNS_ON = re.compile(r"\b(?:am|are|is|not|never|no|longer|a|an|the|my|your|so|and|but)\s*,?$", re.I)


def _key(line: str) -> str:
    """What a line says, without capitals, punctuation or spacing, for spotting a repeat."""
    return " ".join(re.findall(r"[a-z0-9']+", line.lower().replace("’", "'")))


def _times(m: re.Match | None) -> int:
    return int(next((g for g in m.groups() if g), 1)) if m else 1


def parse_song(text: str, speaker: str = "Singer", listener: str = "Listener", repeats: bool = False) -> dict:
    """Turns from a song or poem: one per verse or stanza, all by `speaker` and "to" `listener`.

    Returns {"turns", "stanzas", "repeats_skipped"}: how many verses were read, and how many
    lines were left out because they had been read before (0 when `repeats` is on)."""
    speaker = speaker.strip() or "Singer"
    listener = listener.strip() or "Listener"
    stanzas = [s for s in re.split(r"\n\s*\n", text.replace("\r\n", "\n").replace("\r", "\n")) if s.strip()]
    sections: dict[str, list[str]] = {}
    turns, seen, skipped = [], set(), 0
    for stanza in stanzas:
        rows = [r.strip() for r in stanza.split("\n") if r.strip()]
        label, again = None, 1
        if rows and NUMBERED.match(rows[0]):
            rows = rows[1:]
        if rows and LABEL.match(rows[0]):
            m = LABEL.match(rows[0])
            label = re.sub(r"\s+", " ", m.group("name").lower()).strip()
            label = re.sub(r"\s*\d+$", "", label) if label.startswith(("chorus", "refrain", "hook")) else label
            again = int(m.group("n1") or m.group("n2") or 1)
            rows = rows[1:]
        if not rows and label in sections:  # "[Chorus]" on its own: the chorus again
            rows = sections[label]
        elif label:
            sections[label] = rows
        body: list[str] = []
        for row in rows * (again if repeats else 1):
            m = TIMES.search(row)
            row = TIMES.sub("", row).strip()
            body += [row] * (_times(m) if repeats else 1)
        kept: list[str] = []
        for row in body:
            k = _key(row)
            if not k:
                continue
            if not repeats and k in seen:
                skipped += 1
                continue
            seen.add(k)
            if kept and RUNS_ON.search(kept[-1]):
                kept[-1] += " " + row
            else:
                kept.append(row)
        if kept:
            turns.append({"speaker": speaker, "to": listener, "text": "\n".join(kept)})
    if not turns:
        raise ValueError("there are no words to read; paste the song or poem, with a blank line between verses")
    return {"turns": turns, "stanzas": len(turns), "repeats_skipped": skipped}


# --- scripts ------------------------------------------------------------------------------------

HEADING = re.compile(r"^\s*(?:INT|EXT|INT\.?\s*/\s*EXT|I/E|EST)[.\s]|^\s*(?:ACT|SCENE)\s+[\dIVXLC]+\b"
                     r"|^\s*(?:FADE (?:IN|OUT|TO)|CUT TO|SMASH CUT|MATCH CUT|DISSOLVE TO|BACK TO|THE END|END OF|BLACKOUT|"
                     r"CURTAIN|INTERCUT|CONTINUED|MORE)\b", re.I)
STAGE = re.compile(r"^\s*(?:\[[^\]]*\]|\([^)]*\))\s*$|^\s*(?:enter|exit|exeunt|re-?enter)\b", re.I)
EXTENSION = re.compile(r"\s*\((?:v\.?\s*o\.?|o\.?\s*s\.?|o\.?\s*c\.?|cont'?d|continuing|on phone|filtered|pre-?lap|into phone)\)\s*", re.I)
CUE = re.compile(r"^(?P<name>[A-Z][A-Z0-9'.\- ]{0,30}?)\.?$")  # a name in capitals on its own line
PLAY = re.compile(r"^(?P<name>[A-Z][A-Z'\- ]{1,30}?)\.\s+(?P<text>\S.*)$")  # "HAMLET. To be ..."
TO = re.compile(r"[\[(]\s*(?:to|at|turning to)\s+([A-Za-z][\w'\-]*(?:\s+[A-Z][\w'\-]*)?)\s*[\])]", re.I)
ASIDE = re.compile(r"\[[^\]]*\]|\([^)]*\)")
INTERVIEW = {"q": "Interviewer", "a": "Interviewee"}


def _name(raw: str) -> str:
    name = EXTENSION.sub("", raw).strip(" .")
    if name.lower() in INTERVIEW:
        return INTERVIEW[name.lower()]
    return name.title() if name.isupper() else name


def _speech(text: str) -> tuple[str, str | None]:
    """A speech without its stage directions, and who "(to Ben)" says it is to."""
    to = TO.search(text)
    return re.sub(r"\s+", " ", ASIDE.sub(" ", text)).strip(), (_name(to.group(1)) if to else None)


def parse_script(text: str) -> list[dict]:
    """Turns [{"speaker", "text", "to"?}] from a play, screenplay or interview transcript."""
    rows = text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    is_cue = [bool(CUE.match(EXTENSION.sub("", r).strip())) and not HEADING.match(r) and len(r.split()) <= 5
              and any(c.isalpha() for c in r) for r in rows]
    screenplay = any(c and i + 1 < len(rows) and rows[i + 1].strip() and not is_cue[i + 1] for i, c in enumerate(is_cue))
    turns: list[dict] = []
    open_turn = False  # whether the next row without a name still belongs to the speech above

    def add(speaker: str, said: str) -> None:
        speech, to = _speech(said)
        turn = {"speaker": _name(speaker), "text": speech}
        if to:
            turn["to"] = to
        turns.append(turn)

    for i, raw in enumerate(rows):
        row = raw.strip()
        if not row:
            open_turn = open_turn and not screenplay
            continue
        if open_turn and turns and row.startswith("(") and STAGE.match(row):  # "(beat)", "(to Ben)" inside a speech
            to = TO.search(row)
            if to and "to" not in turns[-1]:
                turns[-1]["to"] = _name(to.group(1))
            continue
        if HEADING.match(row) or STAGE.match(row):
            open_turn = open_turn and not screenplay
            continue
        if screenplay and is_cue[i]:
            add(row, "")
            open_turn = True
            continue
        m = PLAY.match(row)
        if m:
            add(m.group("name"), m.group("text"))
            open_turn = True
            continue
        m = SPEAKER.match(row)
        if m and len(m.group("name").split()) <= 4 and not m.group("name").lower().startswith("http"):
            add(m.group("name"), m.group("text"))
            if m.group("to"):
                turns[-1]["to"] = _name(m.group("to"))
            open_turn = True
            continue
        if open_turn and turns:
            speech, to = _speech(row)
            turns[-1]["text"] = (turns[-1]["text"] + " " + speech).strip()
            if to and "to" not in turns[-1]:
                turns[-1]["to"] = to
    turns = [t for t in turns if t["text"]]
    if not turns:
        raise ValueError('no one speaks in that script; each speech needs a name first, such as "HAMLET: ..." or a name in capitals on its own line')
    return turns
