"""My pieces: the words you brought in, how they were read, and your marks of what really happened.

A piece is what the page's three steps hold at one moment: the words in the box and what kind
they are ("lines", "chat", "song" or "script", with a song's singer and listener), the lines the
engine ran on, the settings from Advanced, and the observations (your marks, as in observe.py).
They are kept in one file, pieces.json, next to the GitHub key (update.key_file), so they outlast
the browser and every update. Saving a piece under a name that is already there replaces it.
"""

from __future__ import annotations

import json
import os
from datetime import date

from . import update
from .observe import clean as clean_observed

KINDS = ("lines", "chat", "song", "script")
MAX_PIECES = 1000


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
    for k in ("force", "rivals", "settings"):  # Advanced, as the page sent it; /run checks it when the piece runs
        if piece.get(k) not in (None, "", {}):
            out[k] = piece[k]
    return out


def save(piece) -> list[dict]:
    piece = clean(piece)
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
