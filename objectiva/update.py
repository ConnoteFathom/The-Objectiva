"""Updating this copy of The Objectiva from GitHub, so a new version needs no new ZIP.

The repository is public, so no key is needed. If it is ever made private, GitHub wants a key:
a fine-grained personal access token that can only read this one repository. It is pasted once
on the page and kept in a file on this computer (never in the project folder, never sent
anywhere but api.github.com).

An update downloads the newest main branch as a ZIP and writes it over this folder. Files
that are byte for byte the same are left alone, so a running Start Objectiva.bat is not
disturbed unless it really changed. Files the previous update wrote that the new version
no longer has are removed; anything else in the folder (results, your own files) is kept.
What was installed is recorded in .objectiva-version.json beside the code.

Before anything is written, the new version's own engine must pass the checks that mirror the
Lean proofs (tests/test_lean.py, see lean/README.md). If it fails one, nothing is installed and
the version you have stays: an update can never break maths that has been proved.

The server looks quietly in the background (watch, every two minutes, so it does not matter whether
the window is in front, behind or minimized) and, when a newer version is out, downloads it ahead
of time (download) into the same AppData folder as the key. The page only asks the server what it
last found (seen), which costs nothing. Nothing is written over the folder
until Update now is pressed; apply then uses that download instead of fetching it again.
"""

from __future__ import annotations

import io
import json
import os
import subprocess
import sys
import tempfile
import threading
import time
import zipfile
from pathlib import Path
from typing import Callable

from . import net

REPO = "ConnoteFathom/The-Objectiva"
BRANCH = "main"
API = "https://api.github.com"
ROOT = Path(__file__).resolve().parent.parent
RECORD = ".objectiva-version.json"
KEY_STEPS = "https://github.com/settings/personal-access-tokens/new"

Fetch = Callable[[str, str | None], bytes]


class NeedsKey(Exception):
    """GitHub refused: there is no key, or the key cannot read the repository."""


class FailsChecks(ValueError):
    """The new version's engine fails a check that mirrors a Lean proof, so it is not installed."""


LEAN_CHECKS = "tests.test_lean"
# The checks take about a minute and a half on a fast computer and grow with every proof, so a slow
# laptop gets plenty of time; a version is never refused only because the checks were slow.
CHECKS_TIMEOUT = 1800


def _python() -> str:
    """The Python running the app; python.exe rather than pythonw.exe, so the checks' output can be read."""
    exe = Path(sys.executable)
    console = exe.with_name("python.exe")
    return str(console) if exe.name.lower() == "pythonw.exe" and console.is_file() else str(exe)


def run_checks(zf: zipfile.ZipFile, members: dict[str, zipfile.ZipInfo]) -> None:
    """Unpack the new version on the side and run its Lean checks with this Python. Raises FailsChecks."""
    if LEAN_CHECKS.replace(".", "/") + ".py" not in members:
        raise FailsChecks("the new version has no Lean checks (tests/test_lean.py), so it was not installed")
    with tempfile.TemporaryDirectory(prefix="objectiva-check-") as tmp:
        for rel, info in members.items():
            target = Path(tmp, *rel.split("/"))
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(zf.read(info))
        env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
        try:
            run = subprocess.run([_python(), "-B", "-m", "unittest", LEAN_CHECKS], cwd=tmp, env=env,
                                 capture_output=True, text=True, timeout=CHECKS_TIMEOUT,
                                 creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        except subprocess.TimeoutExpired:
            raise FailsChecks("the new version's Lean checks took over half an hour, so it was not installed; "
                              "press Update now again with fewer windows open") from None
        except OSError as e:
            raise FailsChecks(f"the new version's Lean checks could not be run ({e}), so it was not installed") from None
    if run.returncode != 0:
        failed = [line.split("(")[0].split(":", 1)[1].strip() for line in run.stderr.splitlines()
                  if line.startswith(("FAIL:", "ERROR:"))]
        raise FailsChecks("the new version fails the Lean checks"
                          + (f" ({', '.join(failed)})" if failed else "")
                          + ", so it was not installed and you keep this version")


def key_file() -> Path:
    base = os.environ.get("APPDATA") or os.path.join(Path.home(), ".config")
    return Path(base) / "Objectiva" / "github-key"


def read_key() -> str | None:
    if os.environ.get("OBJECTIVA_GITHUB_KEY"):
        return os.environ["OBJECTIVA_GITHUB_KEY"].strip()
    try:
        return key_file().read_text(encoding="utf-8").strip() or None
    except OSError:
        return None


def save_key(key: str) -> None:
    key = key.strip()
    if not key or any(ch.isspace() for ch in key) or len(key) > 400:
        raise ValueError("that does not look like a GitHub key; copy it again from GitHub")
    path = key_file()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(key, encoding="utf-8")
    try:
        os.chmod(path, 0o600)
    except OSError:
        pass


def _refused(code: int, key: str | None) -> Exception:
    if code in (401, 403, 404):
        return NeedsKey("GitHub needs a key that can read the repository" if not key else
                        "GitHub refused the key: it may have expired, or it cannot read this repository")
    return ValueError(f"GitHub answered {code}; try again in a minute")


HEADERS = {"Accept": "application/vnd.github+json", "User-Agent": "objectiva-updater"}


def _secret(key: str | None) -> dict[str, str]:
    return {"Authorization": f"Bearer {key}"} if key else {}


def _curl(url: str, key: str | None) -> bytes:
    """The request through curl alone (see net.py)."""
    try:
        return net.curl(url, HEADERS, _secret(key))
    except net.Refused as e:
        raise _refused(e.code, key) from e


def fetch(url: str, key: str | None) -> bytes:
    # the key is only ever sent to api.github.com, not to where the ZIP is served from
    try:
        return net.get(url, HEADERS, _secret(key))
    except net.Refused as e:
        raise _refused(e.code, key) from e
    except ConnectionError as e:
        raise ValueError(f"could not reach GitHub. {e}") from e


def download_file(sha: str) -> Path:
    """Where a version downloaded ahead of time waits until Update now."""
    return key_file().parent / "updates" / f"{sha}.zip"


def _zip(data: bytes) -> tuple[zipfile.ZipFile, dict[str, zipfile.ZipInfo]]:
    try:
        zf = zipfile.ZipFile(io.BytesIO(data))
    except zipfile.BadZipFile as e:
        raise ValueError("the download was not a ZIP; try again") from e
    members = _members(zf)
    if "objectiva/__init__.py" not in members:
        raise ValueError("the download does not look like The Objectiva")
    return zf, members


def download(get: Fetch = fetch, root: Path = ROOT, latest: dict | None = None) -> dict:
    """Fetch the newest version now, without installing it, so Update now has nothing to wait for.
    Only the newest download is kept."""
    latest = latest or check(get, root)["latest"]
    path = download_file(latest["sha"])
    if not path.is_file():
        data = get(f"{API}/repos/{REPO}/zipball/{latest['sha']}", read_key())
        _zip(data)  # refuse a broken or foreign download before keeping it
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_name(path.name + ".part")
        tmp.write_bytes(data)
        os.replace(tmp, path)
    for old in path.parent.glob("*.zip"):
        if old != path:
            old.unlink(missing_ok=True)
    return {"downloaded": True, "latest": latest}


def installed(root: Path = ROOT) -> dict:
    """What this folder holds: {"sha", "date", "message", "files"}, or {} for a fresh ZIP."""
    try:
        return json.loads((root / RECORD).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def _git(root: Path) -> bool:
    return (root / ".git").exists()


def check(get: Fetch = fetch, root: Path = ROOT, known: dict | None = None) -> dict:
    """The newest version on GitHub and whether this folder already has it.
    known: an earlier answer; when it was about the same two versions its list of changes is reused,
    so looking often does not ask GitHub twice each time."""
    latest = json.loads(get(f"{API}/repos/{REPO}/commits/{BRANCH}", read_key()))
    sha = latest["sha"]
    commit = latest.get("commit", {})
    here = installed(root)
    return {"installed": {k: here.get(k) for k in ("sha", "date", "message")} if here else None,
            "latest": {"sha": sha, "date": commit.get("committer", {}).get("date"),
                       "message": _title(commit.get("message") or "")},
            "available": here.get("sha") != sha, "git": _git(root),
            "downloaded": here.get("sha") != sha and download_file(sha).is_file(),
            "changes": _changes(get, here.get("sha"), sha, known)}


def _changes(get: Fetch, base: str | None, head: str, known: dict | None) -> list[str]:
    if base in (None, head):
        return []
    if known and (known.get("latest") or {}).get("sha") == head and (known.get("installed") or {}).get("sha") == base \
            and known.get("changes"):
        return list(known["changes"])
    return changes(get, base, head)


# The background look: what it last found, for the page to ask about at any time.
WATCH_EVERY = 120  # seconds; GitHub allows 60 questions an hour without a key, a look asks one (two when newer)
_seen: dict = {}
_seen_lock = threading.Lock()


def remember(found: dict) -> None:
    with _seen_lock:
        _seen.clear()
        _seen.update(found)


def seen() -> dict:
    """What the last look found ({} before the first one)."""
    with _seen_lock:
        return dict(_seen)


def look(get: Fetch = fetch, root: Path = ROOT) -> dict:
    """One quiet look: ask GitHub, download a newer version ahead of time, and remember what was found,
    with the time of the look, so the page can tell an old answer from a fresh one."""
    try:
        found = check(get, root, seen())
    except NeedsKey as e:
        found = {"needs_key": True, "error": str(e), "steps": KEY_STEPS, "git": _git(root)}
    except Exception as e:  # any failure is remembered as one; the look must never stop the watch
        found = {"error": str(e) or "the update could not be checked"}
    if found.get("available") and not found.get("git") and not found.get("downloaded"):
        try:
            download(get, root, found["latest"])
            found["downloaded"] = True
        except Exception:
            pass  # it downloads again when Update now is pressed
    found["looked"] = time.time()
    remember(found)
    return found


def watch(stop: threading.Event, every: float = WATCH_EVERY, get: Fetch = fetch, root: Path = ROOT) -> None:
    """Look now and then every `every` seconds until `stop` is set. Runs in the server, not the page,
    because a browser slows down (or stops) the timers of a window that is behind others or minimized."""
    while not stop.is_set():
        started = time.monotonic()
        try:
            look(get, root)
        except Exception:
            pass  # look already catches everything; this only guards the loop, so it keeps going
        stop.wait(max(5.0, every - (time.monotonic() - started)))


CHANGES_KEPT = 60  # the window shows the newest few and counts the rest


def changes(get: Fetch, base: str, head: str) -> list[str]:
    """What is new between two versions, newest first: the titles of the pull requests merged since
    (or the commits' first lines when nothing was merged). Empty when GitHub cannot say."""
    try:
        commits = json.loads(get(f"{API}/repos/{REPO}/compare/{base}...{head}", read_key())).get("commits") or []
    except (NeedsKey, ValueError, AttributeError):
        return []
    messages = [(c.get("commit") or {}).get("message") or "" for c in commits]
    merged = [m for m in messages if m.startswith("Merge pull request")]
    titles = [_title(m) for m in (merged or messages)]
    return [t for t in reversed(titles) if t][:CHANGES_KEPT]


def _title(message: str) -> str:
    """A commit's first line, or for a merged pull request the pull request's own title."""
    lines = [x.strip() for x in message.splitlines() if x.strip()]
    if len(lines) > 1 and lines[0].startswith("Merge pull request"):
        return lines[1]
    return lines[0] if lines else ""


def _members(zf: zipfile.ZipFile) -> dict[str, zipfile.ZipInfo]:
    """The ZIP's files by path inside the repository (GitHub puts everything in one top folder)."""
    out = {}
    for info in zf.infolist():
        if info.is_dir():
            continue
        parts = info.filename.replace("\\", "/").split("/")[1:]
        if not parts or any(p in ("", ".", "..") for p in parts) or ":" in parts[0]:
            raise ValueError(f"the download has an unsafe path: {info.filename}")
        out["/".join(parts)] = info
    return out


def apply(get: Fetch = fetch, root: Path = ROOT, latest: dict | None = None) -> dict:
    """Download the newest version and write it over `root`. Returns what changed."""
    if _git(root):
        raise ValueError("this folder is a git checkout; update it with git pull instead")
    latest = latest or check(get, root)["latest"]
    early = download_file(latest["sha"])
    try:
        zf, members = _zip(early.read_bytes())
    except (OSError, ValueError):  # not downloaded ahead of time, or that download is broken
        zf, members = _zip(get(f"{API}/repos/{REPO}/zipball/{latest['sha']}", read_key()))
    run_checks(zf, members)  # looked up when called, so tests can stand in for it
    root_r = root.resolve()
    written, same = [], 0
    for rel, info in members.items():
        target = (root / rel).resolve()
        if root_r not in target.parents:
            raise ValueError(f"the download has an unsafe path: {rel}")
        body = zf.read(info)
        if target.is_file() and target.read_bytes() == body:
            same += 1
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        tmp = target.with_name(target.name + ".new")
        tmp.write_bytes(body)
        os.replace(tmp, target)
        written.append(rel)
    removed = []
    for rel in installed(root).get("files", []):
        if rel not in members and (root / rel).is_file():
            (root / rel).unlink()
            removed.append(rel)
    record = {**latest, "files": sorted(members)}
    (root / RECORD).write_text(json.dumps(record, indent=1), encoding="utf-8")
    early.unlink(missing_ok=True)
    return {"version": latest, "written": written, "removed": removed, "unchanged": same}
