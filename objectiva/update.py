"""Updating this copy of The Objectiva from GitHub, so a new version needs no new ZIP.

The repository is private, so GitHub wants a key: a fine-grained personal access token that
can only read this one repository. It is pasted once on the page and kept in a file on this
computer (never in the project folder, never sent anywhere but api.github.com).

An update downloads the newest main branch as a ZIP and writes it over this folder. Files
that are byte for byte the same are left alone, so a running Start Objectiva.bat is not
disturbed unless it really changed. Files the previous update wrote that the new version
no longer has are removed; anything else in the folder (results, your own files) is kept.
What was installed is recorded in .objectiva-version.json beside the code.
"""

from __future__ import annotations

import io
import json
import os
import shutil
import subprocess
import tempfile
import urllib.error
import urllib.request
import zipfile
from pathlib import Path
from typing import Callable

REPO = "ConnoteFathom/The-Objectiva"
BRANCH = "main"
API = "https://api.github.com"
ROOT = Path(__file__).resolve().parent.parent
RECORD = ".objectiva-version.json"
KEY_STEPS = "https://github.com/settings/personal-access-tokens/new"

Fetch = Callable[[str, str | None], bytes]


class NeedsKey(Exception):
    """GitHub refused: there is no key, or the key cannot read the repository."""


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


def _curl(url: str, key: str | None) -> bytes:
    """The same request through curl, which ships with Windows 10 and 11 and uses Windows' own
    certificates and proxy settings, for when Python's own connection is refused."""
    exe = shutil.which("curl")
    if not exe:
        raise FileNotFoundError("curl is not installed")
    with tempfile.TemporaryDirectory() as tmp:
        out = os.path.join(tmp, "body")
        # the settings go in on stdin, so the key never shows on a command line
        def q(v: str) -> str:  # a quoted curl config value: inside quotes a backslash starts an escape
            return '"' + v.replace("\\", "\\\\").replace('"', '\\"') + '"'

        conf = [f"url = {q(url)}", 'header = "Accept: application/vnd.github+json"', 'user-agent = "objectiva-updater"',
                "location", "silent", "show-error", 'max-time = 120', f"output = {q(out)}", 'write-out = "%{http_code}"']
        if os.name == "nt":
            conf.append("ssl-revoke-best-effort")  # antivirus that checks HTTPS often blocks Windows' revocation check
        if key:
            conf.append(f"header = {q('Authorization: Bearer ' + key)}")  # curl drops it when GitHub redirects elsewhere
        def ask(lines):
            return subprocess.run([exe, "--config", "-"], input="\n".join(lines) + "\n", capture_output=True, text=True,
                                  creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))

        done = ask(conf)
        if done.returncode != 0 and "ssl-revoke-best-effort" in conf:  # an old curl that lacks the option
            done = ask([c for c in conf if c != "ssl-revoke-best-effort"])
        code = int(done.stdout.strip() or 0) if done.stdout.strip().isdigit() else 0
        if done.returncode != 0 or not code:
            raise ConnectionError(done.stderr.strip() or f"curl stopped with code {done.returncode}")
        if code >= 400:
            raise _refused(code, key)
        if not os.path.isfile(out):
            raise ConnectionError("curl answered but saved nothing")
        with open(out, "rb") as f:
            return f.read()


def fetch(url: str, key: str | None) -> bytes:
    req = urllib.request.Request(url, headers={"Accept": "application/vnd.github+json", "User-Agent": "objectiva-updater"})
    if key:
        # unredirected, so the key goes to api.github.com only and not to where the ZIP is served from
        req.add_unredirected_header("Authorization", f"Bearer {key}")
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            return r.read()
    except urllib.error.HTTPError as e:
        raise _refused(e.code, key) from e
    except (urllib.error.URLError, OSError) as e:
        first = getattr(e, "reason", e)
    try:
        return _curl(url, key)
    except (FileNotFoundError, ConnectionError, OSError) as e:
        raise ValueError(f"could not reach GitHub. Python said: {first}. curl said: {e}") from e


def installed(root: Path = ROOT) -> dict:
    """What this folder holds: {"sha", "date", "message", "files"}, or {} for a fresh ZIP."""
    try:
        return json.loads((root / RECORD).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def _git(root: Path) -> bool:
    return (root / ".git").exists()


def check(get: Fetch = fetch, root: Path = ROOT) -> dict:
    """The newest version on GitHub and whether this folder already has it."""
    latest = json.loads(get(f"{API}/repos/{REPO}/commits/{BRANCH}", read_key()))
    sha = latest["sha"]
    commit = latest.get("commit", {})
    here = installed(root)
    return {"installed": {k: here.get(k) for k in ("sha", "date", "message")} if here else None,
            "latest": {"sha": sha, "date": commit.get("committer", {}).get("date"),
                       "message": _title(commit.get("message") or "")},
            "available": here.get("sha") != sha, "git": _git(root)}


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
    data = get(f"{API}/repos/{REPO}/zipball/{latest['sha']}", read_key())
    try:
        zf = zipfile.ZipFile(io.BytesIO(data))
    except zipfile.BadZipFile as e:
        raise ValueError("the download was not a ZIP; try again") from e
    members = _members(zf)
    if "objectiva/__init__.py" not in members:
        raise ValueError("the download does not look like The Objectiva")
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
    return {"version": latest, "written": written, "removed": removed, "unchanged": same}
