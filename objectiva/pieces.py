"""My pieces: the words you brought in, how they were read, and your marks of what really happened.

A piece is what the page's three steps hold at one moment: the words in the box and what kind
they are ("lines", "chat", "song" or "script", with a song's singer and listener), the lines the
engine ran on, the settings from Advanced, and the observations (your marks, as in observe.py).
They are kept in one file, pieces.json, next to the GitHub key (update.key_file), so they outlast
the browser and every update. Saving a piece under a name that is already there replaces it.

A piece also keeps its blind tests: marks made before the engine's answers were shown (the Blind
test window on the page). They are kept apart from the ordinary marks and are never replaced by a
save. "seen" says whether the engine's answers for the piece have ever been shown; a test of a piece
nobody had seen predicted is "fresh", the strongest evidence there is. Blind tests can be taken
back (undo_tests, for the set just done) or cleared (reset_tests); either puts "seen" back to what it
was before the piece's first test, so its next test counts again.

"talk" keeps a talk with the engine (talk.py): its setup and every turn as shown, so it can be
opened and carried on. Its lines are the talk's own ready lines, so it predicts like any piece.

"auto" holds the marks of the second coder (marker.py), with its reasons.
They are kept apart from your own marks and never count in a blind test, and they last only until
the app closes: each start clears them (clear_auto), so the app always begins in base mode.
"""

from __future__ import annotations

import json
import os
from datetime import date, datetime, timedelta

from . import update
from .observe import clean as clean_observed

KINDS = ("lines", "chat", "song", "script")
MAX_PIECES = 1000
MAX_TESTS = 200  # blind tests kept per piece


def path():
    return update.key_file().with_name("pieces.json")


def load() -> list[dict]:
    try:
        data = json.loads(path().read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return []
    return [p for p in data if isinstance(p, dict) and p.get("name")] if isinstance(data, list) else []


def _write(pieces: list[dict]) -> None:
    p = path()
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_name("pieces.json.tmp")
    tmp.write_text(json.dumps(pieces, indent=1, ensure_ascii=False), encoding="utf-8")
    os.replace(tmp, p)  # all or nothing, so a crash never leaves half a file


def clean(piece) -> dict:
    """A piece with only the parts the page understands, checked."""
    if not isinstance(piece, dict):
        raise ValueError("a piece must be an object")
    name = " ".join(str(piece.get("name") or "").split())[:80]
    if not name:
        raise ValueError("a piece needs a name")
    kind = piece.get("kind") if piece.get("kind") in KINDS else "lines"
    text = str(piece.get("text") or "")
    if len(text) > 2_000_000:
        raise ValueError("that piece is too long to keep")
    lines = [str(x) for x in piece.get("lines") or [] if str(x).strip()][:5000]
    out = {"name": name, "kind": kind, "text": text, "lines": lines, "observed": clean_observed(piece.get("observed")),
           "saved": str(piece.get("saved") or date.today().isoformat())[:40]}
    if kind == "song":
        out["song"] = {k: (bool(v) if k == "repeats" else str(v)[:80]) for k, v in (piece.get("song") or {}).items()
                       if k in ("speaker", "listener", "repeats")}
    out["seen"] = piece.get("seen", True) is not False  # pieces saved before blind tests existed had all been seen
    out["blind"] = [_clean_test(t) for t in piece.get("blind") or [] if isinstance(t, dict)][-MAX_TESTS:]
    if isinstance(piece.get("auto"), dict) and piece["auto"].get("marks"):
        out["auto"] = clean_auto(piece["auto"])
    if isinstance(piece.get("talk"), dict) and len(json.dumps(piece["talk"])) < 1_000_000:
        out["talk"] = {"setup": piece["talk"].get("setup") or {}, "turns": list(piece["talk"].get("turns") or [])[:400]}
    for k in ("force", "rivals", "settings"):  # Advanced, as the page sent it; /run checks it when the piece runs
        if piece.get(k) not in (None, "", {}):
            out[k] = piece[k]
    return out


def clean_auto(auto: dict) -> dict:
    """The second coder's marks: {"method", "at", "marks", "reasons", "lines"?}."""
    marks = clean_observed(auto.get("marks"))
    reasons = {n: {a: str((auto.get("reasons") or {}).get(n, {}).get(a, ""))[:300] for a in cells}
               for n, cells in marks.items()} if isinstance(auto.get("reasons"), dict) else {}
    out = {"method": "words", "at": str(auto.get("at") or "")[:40], "marks": marks, "reasons": reasons}
    if isinstance(auto.get("lines"), list):  # the lines it marked, so the page can tell when the words have changed
        out["lines"] = [str(x) for x in auto["lines"]][:5000]
    return out


def set_auto(name: str, auto) -> list[dict]:
    """Keep (or with no marks, drop) the second coder's marks of a piece, touching nothing else."""
    pieces = load()
    p = _find(pieces, name)
    if isinstance(auto, dict) and auto.get("marks"):
        p["auto"] = clean_auto({**auto, "at": auto.get("at") or datetime.now().isoformat(timespec="seconds")})
    else:
        p.pop("auto", None)
    _write(pieces)
    return pieces


def clear_auto() -> int:
    """Base mode: take the second coder's marks off every piece, so each start of the app begins
    without them. The marker always gives the same marks for the same words, so nothing is lost:
    Mark every piece for me brings them back."""
    pieces = load()
    n = sum(1 for p in pieces if p.pop("auto", None) is not None)
    if n:
        _write(pieces)
    return n


def upgrade_left_behind(reread) -> int:
    """Pieces saved before the reader kept "I used to be X" as "I am no longer X" hold it as "I am not X".
    `reread(piece)` reads a piece's words again into lines; a saved "I am not X" line that now comes
    out as "I am no longer X" is swapped, and nothing else is touched (lines edited by hand stay)."""
    pieces = load()
    changed = 0
    for p in pieces:
        if p.get("kind") == "lines" or not p.get("text"):
            continue
        try:
            fresh = set(reread(p))
        except (ValueError, KeyError, TypeError):
            continue
        lines = []
        for line in p.get("lines") or []:
            left = line.replace(": I am not ", ": I am no longer ", 1)
            if left != line and left in fresh:
                line, changed = left, changed + 1
            lines.append(line)
        p["lines"] = lines
    if changed:
        _write(pieces)
    return changed


def _clean_test(test: dict) -> dict:
    return {"at": str(test.get("at") or "")[:40], "marks": clean_observed(test.get("marks")), "fresh": bool(test.get("fresh"))}


def _find(pieces: list[dict], name: str) -> dict:
    for p in pieces:
        if p["name"].lower() == str(name).lower():
            return p
    raise ValueError(f"there is no piece called {name!r}")


def save(piece) -> list[dict]:
    """Keep a piece. Its blind tests come from the piece already saved under that name, never from
    the page, so saving from the main screen cannot lose or change them. The marker's marks are kept
    too unless the page sends new ones."""
    piece = clean(piece)
    old = [p for p in load() if p["name"].lower() == piece["name"].lower()]
    piece["blind"] = [_clean_test(t) for t in old[0].get("blind") or []] if old else []
    if "auto" not in piece and old and old[0].get("auto"):  # the page starts without the marker's marks, so keep the saved ones
        piece["auto"] = clean_auto(old[0]["auto"])
    pieces = [p for p in load() if p["name"].lower() != piece["name"].lower()]
    if len(pieces) >= MAX_PIECES:
        raise ValueError(f"you have {MAX_PIECES} pieces already; delete some first")
    pieces.append(piece)
    _write(pieces)
    return pieces


def delete(name: str) -> list[dict]:
    pieces = [p for p in load() if p["name"].lower() != str(name).lower()]
    _write(pieces)
    return pieces


def add_test(name: str, marks) -> list[dict]:
    """Keep one blind test of a piece. Its answers have now been shown, so the piece counts as seen."""
    marks = clean_observed(marks)
    if not marks:
        raise ValueError("a blind test needs at least one mark")
    pieces = load()
    p = _find(pieces, name)
    tests = p.setdefault("blind", [])
    at = datetime.now()
    while any(t.get("at") == at.isoformat(timespec="milliseconds") for t in tests):  # two tests in one millisecond
        at += timedelta(milliseconds=1)
    tests.append({"at": at.isoformat(timespec="milliseconds"), "marks": marks,  # to the millisecond, so undo can name it
                  "fresh": p.get("seen") is False and not tests})
    del tests[:-MAX_TESTS]
    p["seen"] = True
    _write(pieces)
    return pieces


def _take_back(p: dict, keep: list[dict]) -> None:
    """Leave only `keep` of a piece's blind tests. With none left, "seen" goes back to what it was
    before its first test: a first test was fresh only if the answers had never been shown."""
    old = p.get("blind") or []
    if len(keep) == len(old):
        return
    p["blind"] = keep
    if not keep:
        p["seen"] = not old[0].get("fresh")


def undo_tests(tests) -> list[dict]:
    """Take back blind tests, given as [{"name", "at"}], as if they had never been taken."""
    if not isinstance(tests, list) or not tests:
        raise ValueError("say which blind tests to take back")
    pieces = load()
    ats: dict[int, set] = {}
    for t in tests:
        if isinstance(t, dict):
            p = _find(pieces, t.get("name") or "")
            ats.setdefault(id(p), set()).add(str(t.get("at") or ""))
    for p in pieces:
        if id(p) in ats:
            _take_back(p, [x for x in p.get("blind") or [] if x.get("at") not in ats[id(p)]])
    _write(pieces)
    return pieces


def reset_tests(names=None) -> list[dict]:
    """Clear every blind test of the named pieces (all pieces when no names are given)."""
    pieces = load()
    if names is not None and not isinstance(names, list):
        raise ValueError("names must be a list")
    for p in pieces if names is None else [_find(pieces, n) for n in names]:
        _take_back(p, [])
    _write(pieces)
    return pieces


def mark_seen(name: str) -> list[dict]:
    """The engine's answers for a piece were shown on the main screen."""
    pieces = load()
    p = _find(pieces, name)
    if p.get("seen") is False:
        p["seen"] = True
        _write(pieces)
    return pieces
