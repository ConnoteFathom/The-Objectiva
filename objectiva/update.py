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

The Lean checks take minutes, so they are not left until Update now either: as soon as a version is
downloaded ahead, the watch checks it in the background (prepare), as one process at the lowest
priority so the computer stays quick, and keeps the verdict beside the download, tied to that download's exact bytes. Update now
then reuses a pass and installs in seconds. A version is still never written over the folder unless
its own checks passed with this Python; if the download changed in any way they are run again.

A version that changes no engine code (nothing under objectiva/, tests/ or lean/ except the page's
own look in objectiva/page/, for example a docs, README or wording change) is not checked again: its
engine is byte for byte the one already installed, which passed when it was installed, so it is
installed without running the checks.

Only what changed is downloaded. GitHub lists every file of the new version with a fingerprint of
its exact bytes (the git blob hash); a file this folder already holds with that fingerprint is taken
from here, and only the others are fetched, each checked against its fingerprint. When that cannot be
done (a fresh ZIP with no record, many files changed, GitHub not answering), the whole version is
downloaded as one ZIP, as before. Either way the result is the same set of bytes, checked the same way.
"""

from __future__ import annotations

import base64
import hashlib
import io
import json
import os
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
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


LEAN_CHECKS = "tests.test_lean"
# The checks take a few minutes on a fast computer and grow with every proof, so a slow laptop gets
# plenty of time; a version is never refused only because the checks were slow.
CHECKS_TIMEOUT = 1800


class FailsChecks(ValueError):
    """The new version's engine fails a check that mirrors a Lean proof, so it is not installed.
    certain: the checks ran and a check failed (so running them again would only fail again), rather
    than the checks being unable to run or finish on this computer."""

    def __init__(self, message: str, certain: bool = False):
        super().__init__(message)
        self.certain = certain


def _python() -> str:
    """The Python running the app; python.exe rather than pythonw.exe, so the checks' output can be read."""
    exe = Path(sys.executable)
    console = exe.with_name("python.exe")
    return str(console) if exe.name.lower() == "pythonw.exe" and console.is_file() else str(exe)


def workers() -> int:
    """How many pieces the checks are split into: half the cores, at most four, so the computer stays usable."""
    return max(1, min(4, (os.cpu_count() or 2) // 2))


ENGINE = ("objectiva/", "tests/", "lean/")
LOOK = "objectiva/page/"  # the page's HTML, CSS and script: what the app looks like, never what the Lean checks run


def _engine(rel: str) -> bool:
    return rel.startswith(ENGINE) and not rel.startswith(LOOK)


def engine_unchanged(zf: zipfile.ZipFile, members: dict[str, zipfile.ZipInfo], root: Path | None = None) -> bool:
    """True when the new version's engine (everything under objectiva/, tests/ and lean/) is byte for byte
    the installed one: same files, same contents, none added or removed (the page's look aside). Then the checks it would run are
    the ones the installed version already passed, so they are skipped."""
    root = ROOT if root is None else root
    if LEAN_CHECKS.replace(".", "/") + ".py" not in members or not installed(root).get("files"):
        return False
    new = {rel for rel in members if _engine(rel)}
    old = {rel for rel in installed(root)["files"] if _engine(rel)}
    if new != old:
        return False
    try:
        return all((root / rel).read_bytes() == zf.read(members[rel]) for rel in sorted(new))
    except OSError:
        return False


def check_version(zf: zipfile.ZipFile, members: dict[str, zipfile.ZipInfo], root: Path | None = None,
                  background: bool = False) -> None:
    """Run the new version's Lean checks unless its engine is the installed one. Raises FailsChecks."""
    if engine_unchanged(zf, members, root):
        return
    if background:
        run_checks(zf, members, background=True)
    else:
        run_checks(zf, members)  # looked up when called, so tests can stand in for it


# Run inside the new version's folder: one share of its Lean checks (every n-th check from k on), so
# the slow checks of one kind are spread over all the pieces. Exits 1 if a check failed or none ran.
SHARE = """
import sys, unittest
k, n, name = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
def each(s):
    for t in s:
        yield from (each(t) if isinstance(t, unittest.TestSuite) else [t])
every = list(each(unittest.defaultTestLoader.loadTestsFromName(name)))
mine = unittest.TestSuite(t for i, t in enumerate(every) if i % n == k)
ok = unittest.TextTestRunner(verbosity=0).run(mine).wasSuccessful()
sys.exit(0 if ok and every else 1)
"""

# Windows: the checks run below normal priority and without a black window, so the laptop stays quick.
_QUIET = getattr(subprocess, "CREATE_NO_WINDOW", 0) | getattr(subprocess, "BELOW_NORMAL_PRIORITY_CLASS", 0)
# In the background (nobody is waiting) they run as one process at the lowest priority instead.
_IDLE = getattr(subprocess, "CREATE_NO_WINDOW", 0) | getattr(subprocess, "IDLE_PRIORITY_CLASS", 0)


def run_checks(zf: zipfile.ZipFile, members: dict[str, zipfile.ZipInfo], background: bool = False) -> None:
    """Unpack the new version on the side and run all of its Lean checks with this Python, split over
    several processes at once. Raises FailsChecks."""
    if LEAN_CHECKS.replace(".", "/") + ".py" not in members:
        raise FailsChecks("the new version has no Lean checks (tests/test_lean.py), so it was not installed", True)
    n = 1 if background else workers()
    with tempfile.TemporaryDirectory(prefix="objectiva-check-") as tmp:
        for rel, info in members.items():
            target = Path(tmp, *rel.split("/"))
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(zf.read(info))
        env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
        runs: list[subprocess.Popen] = []
        try:
            for k in range(n):
                runs.append(subprocess.Popen([_python(), "-B", "-c", SHARE, str(k), str(n), LEAN_CHECKS], cwd=tmp,
                                             env=env, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True,
                                             creationflags=_IDLE if background else _QUIET))
            # one slow process at the lowest priority gets longer; nobody is waiting on it
            ends = time.monotonic() + CHECKS_TIMEOUT * (4 if background else 1)
            outs = [r.communicate(timeout=max(1.0, ends - time.monotonic()))[1] for r in runs]
        except subprocess.TimeoutExpired:
            raise FailsChecks("the new version's Lean checks took over half an hour, so it was not installed; "
                              "press Update now again with fewer windows open") from None
        except OSError as e:
            raise FailsChecks(f"the new version's Lean checks could not be run ({e}), so it was not installed") from None
        finally:
            for r in runs:
                if r.poll() is None:
                    r.kill()
                    r.wait()
    if any(r.returncode != 0 for r in runs):
        failed = [line.split("(")[0].split(":", 1)[1].strip() for out in outs for line in out.splitlines()
                  if line.startswith(("FAIL:", "ERROR:"))]
        raise FailsChecks("the new version fails the Lean checks"
                          + (f" ({', '.join(failed)})" if failed else "")
                          + ", so it was not installed and you keep this version", True)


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


def verdict_file(sha: str) -> Path:
    """What the background checks found for a version downloaded ahead, kept beside the download."""
    return download_file(sha).with_suffix(".checked")


_checking = threading.Lock()  # one run of the checks at a time; Update now waits for one under way


def _fingerprint(data: bytes) -> dict:
    """What a verdict is tied to: the download's exact bytes and the Python that ran its checks."""
    return {"zip": hashlib.sha256(data).hexdigest(), "python": sys.version, "exe": _python()}


def _kept_verdict(sha: str, mark: dict) -> dict | None:
    try:
        found = json.loads(verdict_file(sha).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    return found if isinstance(found, dict) and all(found.get(k) == v for k, v in mark.items()) else None


def checked(sha: str) -> str | None:
    """"passed" or "failed" when the version downloaded ahead has been checked, "checking" while the
    checks run, else None."""
    try:
        mark = _fingerprint(download_file(sha).read_bytes())
    except OSError:
        return None
    found = _kept_verdict(sha, mark)
    if found:
        return "passed" if found.get("passed") else "failed"
    return "checking" if _checking.locked() else None


def prepare(sha: str, background: bool = False) -> bytes:
    """Run the Lean checks on the version downloaded ahead and keep the verdict. Returns the exact bytes
    that passed, for apply to install. Raises FailsChecks when they fail (now, or the last time these
    same bytes were checked). Waits for a run under way."""
    with _checking:
        data = download_file(sha).read_bytes()
        mark = _fingerprint(data)
        found = _kept_verdict(sha, mark)
        if found:
            if found.get("passed"):
                return data
            raise FailsChecks(found.get("error") or "the new version fails the Lean checks", True)
        zf, members = _zip(data)
        try:
            check_version(zf, members, background=background)
        except FailsChecks as e:
            if e.certain:  # a check really failed; a slow or busy computer is not kept as a verdict
                _keep_verdict(sha, {**mark, "passed": False, "error": str(e)})
            raise
        _keep_verdict(sha, {**mark, "passed": True})
        return data


def _keep_verdict(sha: str, found: dict) -> None:
    path = verdict_file(sha)
    if not download_file(sha).is_file():  # the download was replaced by a newer one meanwhile
        return
    tmp = path.with_name(path.name + ".part")
    tmp.write_text(json.dumps(found), encoding="utf-8")
    os.replace(tmp, path)


_preparing: threading.Thread | None = None


def prepare_soon(sha: str) -> None:
    """Start the checks of a version downloaded ahead in the background, unless they are running already."""
    global _preparing
    if _preparing and _preparing.is_alive():
        return

    def run():
        try:
            prepare(sha, background=True)
        except Exception:
            pass  # kept as a verdict (or not); Update now runs the checks again if needed

    _preparing = threading.Thread(target=run, name="objectiva-prepare", daemon=True)
    _preparing.start()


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
        data = fetch_version(get, root, latest["sha"])
        _zip(data)  # refuse a broken or foreign download before keeping it
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_name(path.name + ".part")
        tmp.write_bytes(data)
        os.replace(tmp, path)
    for old in [*path.parent.glob("*.zip"), *path.parent.glob("*.checked")]:
        if old.stem != path.stem:
            old.unlink(missing_ok=True)
    return {"downloaded": True, "latest": latest}


DELTA_MOST = 80  # more changed files than this and one ZIP is quicker than fetching them one by one


def blob_hash(body: bytes) -> str:
    """git's fingerprint of a file's exact bytes, the one GitHub lists for every file of a version."""
    return hashlib.sha1(b"blob %d\0" % len(body) + body).hexdigest()


def fetch_version(get: Fetch, root: Path, sha: str) -> bytes:
    """The version `sha` as a ZIP: built from the files that changed plus the ones already here when it
    can be (see the top of this file), else GitHub's own ZIP of the whole version."""
    try:
        data = fetch_changed(get, root, sha)
    except Exception:  # any trouble at all: fall back to the whole version
        data = None
    return data if data is not None else get(f"{API}/repos/{REPO}/zipball/{sha}", read_key())


def fetch_changed(get: Fetch, root: Path, sha: str) -> bytes | None:
    """Only the files of `sha` this folder does not already hold byte for byte, fetched and checked against
    GitHub's fingerprint of each, put together with the rest into the same ZIP GitHub would send.
    None when it is not worth it or not possible (no record of what is installed, a git checkout,
    too many changes, or a list GitHub cut short)."""
    if _git(root) or not installed(root).get("files"):
        return None
    key = read_key()
    tree = json.loads(get(f"{API}/repos/{REPO}/git/trees/{sha}?recursive=1", key))
    if tree.get("truncated") or not isinstance(tree.get("tree"), list):
        return None
    if any(e.get("mode") == "120000" or e.get("type") == "commit" for e in tree["tree"]):
        return None  # a link or a submodule: GitHub's ZIP handles those its own way
    want = {e["path"]: e["sha"] for e in tree["tree"] if e.get("type") == "blob"}
    if "objectiva/__init__.py" not in want:
        return None
    bodies, need = {}, []
    for rel, h in want.items():
        here = root / rel
        try:
            body = here.read_bytes() if here.is_file() else None
        except OSError:
            body = None
        if body is not None and blob_hash(body) == h:
            bodies[rel] = body
        else:
            need.append(rel)
    if len(need) > DELTA_MOST:
        return None
    for rel in need:
        if key:  # a private repository: through the API, which takes the key
            got = json.loads(get(f"{API}/repos/{REPO}/git/blobs/{want[rel]}", key))
            body = base64.b64decode(got["content"]) if got.get("encoding") == "base64" else None
        else:  # a public one: GitHub's raw files, which do not count against the hourly limit
            body = get(f"https://raw.githubusercontent.com/{REPO}/{sha}/{urllib.parse.quote(rel)}", None)
        if body is None or blob_hash(body) != want[rel]:
            raise ValueError(f"{rel} did not arrive as GitHub listed it")
        bodies[rel] = body
    out = io.BytesIO()
    top = f"{REPO.split('/')[1]}-{sha[:7]}/"
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as zf:
        for rel in sorted(bodies):
            zf.writestr(top + rel, bodies[rel])
    return out.getvalue()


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
            "checked": checked(sha) if here.get("sha") != sha else None,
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


def look(get: Fetch = fetch, root: Path = ROOT, ahead: bool = False) -> dict:
    """One quiet look: ask GitHub, download a newer version ahead of time, and remember what was found,
    with the time of the look, so the page can tell an old answer from a fresh one.
    ahead: also start the Lean checks of that download in the background (the watch does)."""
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
    if ahead and found.get("downloaded") and not found.get("checked"):
        prepare_soon(found["latest"]["sha"])
        found["checked"] = "checking"
    found["looked"] = time.time()
    remember(found)
    return found


def watch(stop: threading.Event, every: float = WATCH_EVERY, get: Fetch = fetch, root: Path = ROOT) -> None:
    """Look now and then every `every` seconds until `stop` is set. Runs in the server, not the page,
    because a browser slows down (or stops) the timers of a window that is behind others or minimized."""
    while not stop.is_set():
        started = time.monotonic()
        try:
            look(get, root, ahead=True)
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
        _zip(early.read_bytes())
    except (OSError, ValueError):  # not downloaded ahead of time, or that download is broken
        zf, members = _zip(fetch_version(get, root, latest["sha"]))
        check_version(zf, members, root)
    else:
        # reuses the background checks' pass for these exact bytes, else runs them; only bytes that passed come back
        zf, members = _zip(prepare(latest["sha"]))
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
    verdict_file(latest["sha"]).unlink(missing_ok=True)
    return {"version": latest, "written": written, "removed": removed, "unchanged": same}
