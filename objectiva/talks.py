"""Talks saved to a folder: each talk with the engine (talk.py) as a file of its own.

The owner asked on 2026-10-27 for Talk to save to a folder instead of My pieces. A talk is saved as
"<name>.talk.json" in one folder on this computer, at first Documents\\Objectiva talks, which can be
changed on the laptop (the phone saves into the same folder but cannot move it). A file holds the
setup, the page's settings, the ready lines and every turn as shown, so Open brings the talk back to
carry on, and the file can be copied, backed up or sent like any other.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from datetime import datetime
from pathlib import Path

from . import pieces, update

SUFFIX = ".talk.json"
MAX_BYTES = 4_000_000
MAX_FILES = 500
BAD = re.compile(r'[<>:"/\\|?*\x00-\x1f]')


def _setting() -> Path:
    return update.key_file().with_name("talk-folder.txt")


def default_folder() -> Path:
    return Path.home() / "Documents" / "Objectiva talks"


def folder() -> Path:
    try:
        p = Path(_setting().read_text(encoding="utf-8").strip())
        if p.is_absolute():
            return p
    except OSError:
        pass
    return default_folder()


def set_folder(path: str) -> Path:
    """Make `path` the folder talks are saved in (created if needed)."""
    p = Path(str(path or "").strip().strip('"')).expanduser()
    if not str(p) or not p.is_absolute():
        raise ValueError("give the whole path of a folder, such as C:\\Users\\you\\Documents\\Talks")
    p.mkdir(parents=True, exist_ok=True)
    s = _setting()
    s.parent.mkdir(parents=True, exist_ok=True)
    s.write_text(str(p), encoding="utf-8")
    return p


def choose_folder() -> Path | None:
    """The computer's own folder picker, in a process of its own (Tk needs its own main thread).
    None when nothing was picked; ValueError when this computer has no picker."""
    code = ("import tkinter as t, tkinter.filedialog as f, sys\n"
            "r = t.Tk(); r.withdraw(); r.attributes('-topmost', True)\n"
            "print(f.askdirectory(title='Where should talks be saved?', initialdir=sys.argv[1]) or '')")
    start = folder() if folder().exists() else Path.home()
    try:
        out = subprocess.run([sys.executable, "-c", code, str(start)], capture_output=True, text=True, timeout=600)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise ValueError(f"the folder picker did not open ({e}); type the folder's path instead") from None
    if out.returncode != 0:
        raise ValueError("this computer has no folder picker; type the folder's path instead")
    picked = out.stdout.strip()
    return set_folder(picked) if picked else None


def file_name(name: str) -> str:
    """A safe file name for a talk called `name`."""
    stem = " ".join(BAD.sub(" ", str(name or "")).split()).strip(" .")[:80]
    if not stem:
        raise ValueError("a talk needs a name")
    return stem + SUFFIX


def _check(talk: dict) -> dict:
    if not isinstance(talk, dict) or not isinstance(talk.get("setup"), dict) or not isinstance(talk.get("lines"), list):
        raise ValueError("that is not a saved talk")
    return {"name": str(talk.get("name") or "")[:80], "saved": str(talk.get("saved") or "")[:40], "setup": talk["setup"],
            "run": talk.get("run") if isinstance(talk.get("run"), dict) else {},
            "lines": [str(x) for x in talk["lines"]][:400], "turns": list(talk.get("turns") or [])[:400]}


def save(talk: dict, replace: bool = False) -> dict:
    """Write a talk to the folder. Returns {"file", "path"}; {"exists": True} when the name is taken and not replace."""
    t = _check(talk)
    name = file_name(t["name"])
    d = folder()
    d.mkdir(parents=True, exist_ok=True)
    p = d / name
    if p.exists() and not replace:
        return {"exists": True, "file": name, "path": str(p)}
    t["saved"] = datetime.now().isoformat(timespec="seconds")
    data = json.dumps({"objectiva": "talk", **t}, indent=1, ensure_ascii=False)
    if len(data.encode()) > MAX_BYTES:
        raise ValueError("this talk is too long to save")
    tmp = p.with_name(p.name + ".tmp")
    tmp.write_text(data, encoding="utf-8")
    os.replace(tmp, p)  # all or nothing
    return {"file": name, "path": str(p)}


def listing() -> list[dict]:
    """The talks in the folder, newest first."""
    d = folder()
    try:
        files = sorted(d.glob("*" + SUFFIX), key=lambda f: f.stat().st_mtime, reverse=True)[:MAX_FILES]
    except OSError:
        return []
    out = []
    for f in files:
        try:
            t = _check(json.loads(f.read_text(encoding="utf-8")))
        except (OSError, ValueError):
            continue
        out.append({"file": f.name, "name": t["name"] or f.name[:-len(SUFFIX)], "saved": t["saved"],
                    "turns": sum(1 for x in t["turns"] if isinstance(x, dict) and x.get("by") == "you")})
    return out


def _file(file: str) -> Path:
    """A talk in the folder, by its file name (never a path)."""
    name = str(file or "")
    if not name.endswith(SUFFIX) or Path(name).name != name or BAD.search(name):
        raise ValueError("pick a talk from the list")
    return folder() / name


def load(file: str) -> dict:
    """One talk from the folder, by its file name."""
    p = _file(file)
    if p.stat().st_size > MAX_BYTES:
        raise ValueError("that file is too big to be a talk")
    return _check(json.loads(p.read_text(encoding="utf-8")))


def delete(file: str) -> None:
    """Delete one talk's file from the folder, by its file name."""
    p = _file(file)
    if not p.is_file():
        raise ValueError("that talk is no longer in the folder")
    p.unlink()


def move_from_pieces() -> int:
    """Talks saved to My pieces before talks had a folder are moved into it and taken out of My pieces
    (the owner asked for that on 2026-10-27), so every saved talk is a file in the folder. A talk
    already in the folder under the same name with the same turns is not written twice; another talk
    with that name is saved as "<name> (from My pieces)". Returns how many were taken out."""
    kept, moved = [], 0
    stored = pieces.load()
    for p in stored:
        t = p.get("talk")
        if not isinstance(t, dict):
            kept.append(p)
            continue
        talk = {"name": p["name"], "setup": t.get("setup") or {}, "run": {"force": p.get("force"), "rivals": p.get("rivals") or ""},
                "lines": list(p.get("lines") or []), "turns": list(t.get("turns") or [])}
        try:
            same = load(file_name(p["name"]))["turns"] == talk["turns"]
        except (OSError, ValueError):
            same = False
        if not same and save(talk).get("exists"):
            save({**talk, "name": f"{p['name']} (from My pieces)"}, replace=True)
        moved += 1
    if moved:
        pieces._write(kept)
    return moved
