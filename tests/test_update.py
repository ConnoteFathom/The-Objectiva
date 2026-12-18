"""Updating from GitHub, the app window's icon, and the page's update endpoints, without the network."""

import base64
import io
import json
import os
import struct
import tempfile
import threading
import time
import unittest
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib
from http.server import ThreadingHTTPServer
from pathlib import Path
from unittest import mock

from objectiva import app, update
from objectiva.web import Handler


def zipball(files: dict[str, str], top: str = "ConnoteFathom-The-Objectiva-abc1234/") -> bytes:
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w") as zf:
        zf.writestr(top, "")
        for name, body in files.items():
            zf.writestr(top + name, body)
    return buf.getvalue()


class GitHub:
    """A stand-in for api.github.com: one commit on main and its ZIP."""

    def __init__(self, sha: str, files: dict[str, str], key: str | None = None):
        self.sha, self.zip, self.key, self.asked = sha, zipball(files), key, []
        self.since = ["Fix a thing", "Merge pull request #7 from x/y\n\nAsk before installing updates", "Tidy",
                      "Merge pull request #8 from x/z\n\nKeep words across a restart"]

    def __call__(self, url: str, key: str | None) -> bytes:
        self.asked.append((url, key))
        if self.key and key != self.key:
            raise update.NeedsKey("GitHub needs a key that can read the repository")
        if url.endswith("/commits/main"):
            return json.dumps({"sha": self.sha, "commit": {"message": "Add things\n\nmore", "committer": {"date": "2026-10-26T01:00:00Z"}}}).encode()
        if url.endswith("/zipball/" + self.sha):
            return self.zip
        if "/compare/" in url:
            return json.dumps({"commits": [{"commit": {"message": m}} for m in self.since]}).encode()
        raise AssertionError(url)


class GitHubTree(GitHub):
    """The same, also listing each file with its fingerprint and serving files one by one, as GitHub does."""

    def __init__(self, sha: str, files: dict[str, str], key: str | None = None, spoil: str | None = None):
        super().__init__(sha, files, key)
        self.files, self.spoil = {k: v.encode() for k, v in files.items()}, spoil

    def __call__(self, url: str, key: str | None) -> bytes:
        if f"/git/trees/{self.sha}" in url or "/git/blobs/" in url or url.startswith("https://raw.githubusercontent.com/"):
            self.asked.append((url, key))
            if self.key and key != self.key and "raw.githubusercontent" not in url:
                raise update.NeedsKey("GitHub needs a key that can read the repository")
            if "/git/trees/" in url:
                return json.dumps({"truncated": False, "tree": [{"path": k, "type": "blob", "mode": "100644", "sha": update.blob_hash(v)}
                                                                 for k, v in self.files.items()]}).encode()
            if "/git/blobs/" in url:
                h = url.rsplit("/", 1)[1]
                body = next(v for v in self.files.values() if update.blob_hash(v) == h)
                return json.dumps({"encoding": "base64", "content": base64.b64encode(body).decode()}).encode()
            rel = urllib.parse.unquote(url.split(f"/{self.sha}/", 1)[1])
            return b"spoiled" if rel == self.spoil else self.files[rel]
        return super().__call__(url, key)


V1 = {"objectiva/__init__.py": "", "objectiva/web.py": "one", "Start Objectiva.bat": "bat", "old.txt": "gone soon"}
V2 = {"objectiva/__init__.py": "", "objectiva/web.py": "two", "Start Objectiva.bat": "bat", "new.txt": "hello"}


class Updates(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.home = tempfile.TemporaryDirectory()
        self.env = mock.patch.dict(os.environ, {"APPDATA": self.home.name}, clear=False)
        self.env.start()
        os.environ.pop("OBJECTIVA_GITHUB_KEY", None)
        # these stand-in versions have no engine; the Lean checks have their own tests (LeanGate)
        self.checks = mock.patch.object(update, "run_checks")
        self.checks.start()
        self.addCleanup(self.checks.stop)
        self.addCleanup(update.remember, {})  # what the quiet look found does not carry into the next test

    def tearDown(self):
        self.env.stop()
        self.tmp.cleanup()
        self.home.cleanup()

    def test_a_fresh_zip_takes_the_newest_version_and_keeps_other_files(self):
        (self.root / "objectiva").mkdir()
        (self.root / "objectiva" / "web.py").write_text("zero")
        (self.root / "my results.csv").write_text("mine")
        info = update.check(GitHub("s1", V1), self.root)
        self.assertTrue(info["available"])
        self.assertIsNone(info["installed"])
        self.assertEqual(info["latest"]["message"], "Add things")
        out = update.apply(GitHub("s1", V1), self.root)
        self.assertEqual((self.root / "objectiva" / "web.py").read_text(), "one")
        self.assertEqual((self.root / "my results.csv").read_text(), "mine")
        self.assertEqual(update.installed(self.root)["sha"], "s1")
        self.assertEqual(len(out["written"]), 4)
        self.assertFalse(update.check(GitHub("s1", V1), self.root)["available"])

    def test_the_next_update_removes_what_the_last_one_wrote_and_leaves_same_files_alone(self):
        update.apply(GitHub("s1", V1), self.root)
        bat = self.root / "Start Objectiva.bat"
        before = bat.stat().st_mtime_ns
        os.utime(bat, ns=(before - 10**9, before - 10**9))
        out = update.apply(GitHub("s2", V2), self.root)
        self.assertEqual((self.root / "objectiva" / "web.py").read_text(), "two")
        self.assertFalse((self.root / "old.txt").exists())
        self.assertEqual((self.root / "new.txt").read_text(), "hello")
        self.assertEqual(out["removed"], ["old.txt"])
        self.assertNotIn("Start Objectiva.bat", out["written"])
        self.assertEqual(bat.stat().st_mtime_ns, before - 10**9)  # untouched

    def test_check_lists_what_is_new_since_this_copy(self):
        self.assertEqual(update.check(GitHub("s1", V1), self.root)["changes"], [])  # no version recorded yet
        update.apply(GitHub("s1", V1), self.root)
        hub = GitHub("s2", V2)
        info = update.check(hub, self.root)
        self.assertTrue(info["available"])
        self.assertEqual(info["changes"], ["Keep words across a restart", "Ask before installing updates"])
        self.assertTrue(hub.asked[-1][0].endswith("/compare/s1...s2"))
        hub.since = ["Fix a thing", "Tidy"]
        self.assertEqual(update.check(hub, self.root)["changes"], ["Tidy", "Fix a thing"])
        self.assertEqual(update.check(GitHub("s1", V1), self.root)["changes"], [])  # up to date

    def test_a_failed_list_of_changes_does_not_stop_the_check(self):
        update.apply(GitHub("s1", V1), self.root)
        hub = GitHub("s2", V2)
        real = hub.__call__

        def no_compare(url, key):
            if "/compare/" in url:
                raise ValueError("GitHub answered 500; try again in a minute")
            return real(url, key)
        info = update.check(no_compare, self.root)
        self.assertTrue(info["available"])
        self.assertEqual(info["changes"], [])

    def test_a_version_downloaded_ahead_of_time_is_installed_without_fetching_again(self):
        update.apply(GitHub("s1", V1), self.root)
        hub = GitHub("s2", V2)
        self.assertFalse(update.check(hub, self.root)["downloaded"])
        self.assertTrue(update.download(hub, self.root)["downloaded"])
        self.assertEqual((self.root / "objectiva/web.py").read_text(), "one")  # downloaded, not installed
        self.assertTrue(update.check(hub, self.root)["downloaded"])
        hub.asked.clear()
        update.download(hub, self.root)
        self.assertFalse([u for u, _ in hub.asked if "/zipball/" in u])  # kept, not fetched twice
        out = update.apply(hub, self.root)
        self.assertFalse([u for u, _ in hub.asked if "/zipball/" in u])
        self.assertIn("objectiva/web.py", out["written"])
        self.assertFalse(update.download_file("s2").exists())  # used up
        self.assertFalse(update.check(hub, self.root)["downloaded"])

    def test_the_quiet_look_downloads_ahead_and_remembers_without_the_window(self):
        update.apply(GitHub("s1", V1), self.root)
        hub = GitHub("s2", V2)
        found = update.look(hub, self.root)
        self.assertTrue(found["available"] and found["downloaded"])
        self.assertTrue(update.download_file("s2").is_file())
        self.assertEqual(update.seen()["latest"]["sha"], "s2")
        hub.asked.clear()
        update.look(hub, self.root)  # the same two versions: the list of changes and the download are reused
        self.assertEqual([u for u, _ in hub.asked], [update.API + "/repos/" + update.REPO + "/commits/main"])
        self.assertEqual(update.seen()["changes"], ["Keep words across a restart", "Ask before installing updates"])

    def test_the_watch_checks_a_download_ahead_so_update_now_does_not_wait(self):
        update.apply(GitHub("s1", V1), self.root)
        update.run_checks.reset_mock()
        hub = GitHub("s2", V2)
        self.assertEqual(update.look(hub, self.root, ahead=True)["checked"], "checking")
        update._preparing.join(30)
        self.assertEqual(update.run_checks.call_count, 1)
        self.assertEqual(update.check(hub, self.root)["checked"], "passed")
        update.look(hub, self.root, ahead=True)  # a pass is not checked again
        self.assertEqual(update.run_checks.call_count, 1)
        update.apply(hub, self.root)
        self.assertEqual(update.run_checks.call_count, 1)  # Update now reused the pass
        self.assertEqual((self.root / "objectiva/web.py").read_text(), "two")
        self.assertFalse(update.verdict_file("s2").exists())  # used up with the download

    def test_a_pass_counts_only_for_the_exact_bytes_that_were_checked(self):
        update.apply(GitHub("s1", V1), self.root)
        hub = GitHub("s2", V2)
        update.download(hub, self.root)
        update.prepare("s2")
        update.download_file("s2").write_bytes(zipball({**V2, "objectiva/web.py": "changed after the checks"}))
        self.assertIsNone(update.check(hub, self.root)["checked"])
        update.run_checks.reset_mock()
        update.apply(hub, self.root)
        self.assertEqual(update.run_checks.call_count, 1)  # checked again before anything was written
        self.assertEqual((self.root / "objectiva/web.py").read_text(), "changed after the checks")

    def test_a_failed_check_is_kept_but_a_slow_computer_is_not(self):
        update.apply(GitHub("s1", V1), self.root)
        hub = GitHub("s2", V2)
        update.download(hub, self.root)
        update.run_checks.side_effect = update.FailsChecks("took over half an hour")
        with self.assertRaises(update.FailsChecks):
            update.prepare("s2")
        self.assertIsNone(update.checked("s2"))  # tried again next time
        update.run_checks.side_effect = update.FailsChecks("fails the Lean checks (test_x)", True)
        with self.assertRaises(update.FailsChecks):
            update.prepare("s2")
        self.assertEqual(update.checked("s2"), "failed")
        update.run_checks.reset_mock()
        with self.assertRaises(update.FailsChecks) as e:
            update.apply(hub, self.root)
        self.assertIn("test_x", str(e.exception))
        update.run_checks.assert_not_called()  # the same bytes are not checked again only to fail again
        self.assertEqual((self.root / "objectiva/web.py").read_text(), "one")
        update.download(GitHub("s3", V2), self.root)
        self.assertFalse(update.verdict_file("s2").exists())  # a newer download clears the old verdict

    def test_the_quiet_look_remembers_a_failure_too(self):
        def down(url, key):
            raise ValueError("could not reach GitHub")
        self.assertEqual(update.look(down, self.root)["error"], "could not reach GitHub")
        self.assertEqual(update.seen()["error"], "could not reach GitHub")
        self.assertTrue(update.look(GitHub("s1", V1, key="k"), self.root)["needs_key"])

    def test_an_unexpected_failure_is_remembered_and_dated(self):
        """The watch thread runs for days: no kind of failure may stop it, or the window would show an old newest."""
        def odd(url, key):
            raise RuntimeError("something new went wrong")
        before = time.time()
        found = update.look(odd, self.root)
        self.assertEqual(found["error"], "something new went wrong")
        self.assertGreaterEqual(update.seen()["looked"], before)
        self.assertGreaterEqual(update.look(GitHub("s1", V1), self.root)["looked"], before)

    def test_watch_survives_a_look_that_breaks(self):
        stop = threading.Event()
        calls = []

        def look(get, root, ahead=False):
            calls.append(root)
            if len(calls) == 3:
                stop.set()
            raise RuntimeError("broken look")
        with mock.patch.object(update, "look", side_effect=look):
            t = threading.Thread(target=update.watch, args=(stop, 0, None, self.root), daemon=True)
            t.start()
            t.join(60)
        self.assertFalse(t.is_alive())
        self.assertEqual(len(calls), 3)

    def test_watch_keeps_looking_until_stopped(self):
        looked = threading.Event()
        stop = threading.Event()
        calls = []

        def look(get, root, ahead=False):
            calls.append(root)
            if len(calls) == 2:
                looked.set()
        with mock.patch.object(update, "look", side_effect=look):
            t = threading.Thread(target=update.watch, args=(stop, 0, None, self.root), daemon=True)
            t.start()
            self.assertTrue(looked.wait(30))
            stop.set()
            t.join(30)
        self.assertFalse(t.is_alive())

    def test_only_the_newest_download_is_kept_and_a_broken_one_is_fetched_again(self):
        update.download(GitHub("s1", V1), self.root)
        update.download(GitHub("s2", V2), self.root)
        self.assertFalse(update.download_file("s1").exists())
        self.assertTrue(update.download_file("s2").exists())
        with self.assertRaises(ValueError):
            update.download(GitHub("s3", {"README.md": "something else"}), self.root)
        self.assertFalse(update.download_file("s3").exists())
        update.download_file("s2").write_bytes(b"not a zip")
        hub = GitHub("s2", V2)
        update.apply(hub, self.root)
        self.assertTrue([u for u, _ in hub.asked if "/zipball/" in u])
        self.assertEqual((self.root / "objectiva/web.py").read_text(), "two")

    def test_refuses_unsafe_or_foreign_downloads_and_git_checkouts(self):
        bad = GitHub("s1", {**V1, "../escape.txt": "x"})
        with self.assertRaises(ValueError):
            update.apply(bad, self.root)
        self.assertFalse((self.root.parent / "escape.txt").exists())
        with self.assertRaises(ValueError):
            update.apply(GitHub("s1", {"README.md": "something else"}), self.root)
        (self.root / ".git").mkdir()
        with self.assertRaisesRegex(ValueError, "git pull"):
            update.apply(GitHub("s1", V1), self.root)

    def test_the_key_is_kept_outside_the_folder_and_sent_with_every_request(self):
        gh = GitHub("s1", V1, key="github_pat_abc")
        with self.assertRaises(update.NeedsKey):
            update.check(gh, self.root)
        with self.assertRaises(ValueError):
            update.save_key("not a key")
        update.save_key("  github_pat_abc\n")
        self.assertTrue(update.key_file().is_relative_to(Path(self.home.name)))
        self.assertEqual(update.read_key(), "github_pat_abc")
        update.apply(gh, self.root)
        self.assertTrue(all(k == "github_pat_abc" for _, k in gh.asked[1:]))

    def test_the_key_goes_to_github_only(self):
        req = {}
        with mock.patch("urllib.request.urlopen", side_effect=lambda r, timeout: req.setdefault("r", r) and io.BytesIO(b"{}")):
            update.fetch("https://api.github.com/x", "github_pat_abc")
        self.assertEqual(req["r"].unredirected_hdrs.get("Authorization"), "Bearer github_pat_abc")
        self.assertNotIn("Authorization", req["r"].headers)


    def test_falls_back_to_curl_and_says_why_when_both_fail(self):
        calls = []

        def run(cmd, input, **kw):
            calls.append(input)
            out = Path(next(l for l in input.splitlines() if l.startswith("output")).split('"')[1])
            out.write_bytes(b'{"sha": "s9"}')
            return mock.Mock(returncode=0, stdout="200", stderr="")

        refused = urllib.error.URLError("CERTIFICATE_VERIFY_FAILED")
        with mock.patch("urllib.request.urlopen", side_effect=refused), mock.patch("shutil.which", return_value="curl"), \
                mock.patch("subprocess.run", side_effect=run):
            self.assertEqual(json.loads(update.fetch("https://api.github.com/x", "github_pat_abc")), {"sha": "s9"})
        self.assertIn('header = "Authorization: Bearer github_pat_abc"', calls[0])
        with mock.patch("urllib.request.urlopen", side_effect=refused), mock.patch("shutil.which", return_value="curl"), \
                mock.patch("subprocess.run", return_value=mock.Mock(returncode=0, stdout="401", stderr="")):
            with self.assertRaises(update.NeedsKey):
                update.fetch("https://api.github.com/x", None)
        with mock.patch("urllib.request.urlopen", side_effect=refused), mock.patch("shutil.which", return_value=None):
            with self.assertRaisesRegex(ValueError, "CERTIFICATE_VERIFY_FAILED.*curl is not installed"):
                update.fetch("https://api.github.com/x", None)


    @unittest.skipUnless(__import__("shutil").which("curl"), "needs curl")
    def test_curl_saves_where_asked_even_with_backslashes_in_the_path(self):
        # Windows temp folders are full of backslashes, which curl's settings read as escapes
        odd = self.root / "C:\\Users\\you\\Temp"
        odd.mkdir()
        from http.server import BaseHTTPRequestHandler

        class Page(BaseHTTPRequestHandler):
            def do_GET(self):
                body = json.dumps({"auth": self.headers.get("Authorization")}).encode()
                self.send_response(200)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, *a):
                pass

        server = ThreadingHTTPServer(("127.0.0.1", 0), Page)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        try:
            with mock.patch("tempfile.TemporaryDirectory", return_value=tempfile.TemporaryDirectory(dir=odd)), \
                    mock.patch.dict(os.environ, {"NO_PROXY": "127.0.0.1", "no_proxy": "127.0.0.1"}):
                got = json.loads(update._curl(f"http://127.0.0.1:{server.server_address[1]}/", 'github_pat_"x\\'))
        finally:
            server.shutdown()
            server.server_close()
        self.assertEqual(got, {"auth": 'Bearer github_pat_"x\\'})


class OnlyWhatChanged(Updates):
    """An update fetches only the files that changed, and is the same as fetching the whole version."""

    def zips(self, gh):
        return [u for u, _ in gh.asked if "/zipball/" in u]

    def raws(self, gh):
        return sorted(u.rsplit("/", 1)[1] for u, _ in gh.asked if "raw.githubusercontent" in u or "/git/blobs/" in u)

    def test_the_blob_fingerprint_is_gits(self):
        self.assertEqual(update.blob_hash(b"hello\n"), "ce013625030ba8dba906f756967f9e9ca394464a")

    def test_only_changed_files_are_downloaded(self):
        update.apply(GitHub("s1", V1), self.root)  # first install: the whole ZIP
        gh = GitHubTree("s2", {**V2, "my folder/a b.txt": "spaced"})
        out = update.apply(gh, self.root)
        self.assertEqual(self.zips(gh), [])
        self.assertEqual(self.raws(gh), ["a%20b.txt", "new.txt", "web.py"])
        self.assertEqual((self.root / "objectiva" / "web.py").read_text(), "two")
        self.assertEqual((self.root / "my folder" / "a b.txt").read_text(), "spaced")
        self.assertFalse((self.root / "old.txt").exists())
        self.assertEqual(out["removed"], ["old.txt"])
        self.assertEqual(sorted(update.installed(self.root)["files"]), sorted([*V2, "my folder/a b.txt"]))

    def test_a_file_that_arrives_wrong_means_the_whole_zip(self):
        update.apply(GitHub("s1", V1), self.root)
        gh = GitHubTree("s2", V2, spoil="objectiva/web.py")
        update.apply(gh, self.root)
        self.assertEqual(len(self.zips(gh)), 1)
        self.assertEqual((self.root / "objectiva" / "web.py").read_text(), "two")

    def test_a_file_changed_here_by_hand_is_fetched_again(self):
        update.apply(GitHub("s1", V1), self.root)
        (self.root / "Start Objectiva.bat").write_text("edited")
        gh = GitHubTree("s2", V2)
        update.apply(gh, self.root)
        self.assertIn("Start%20Objectiva.bat", self.raws(gh))
        self.assertEqual((self.root / "Start Objectiva.bat").read_text(), "bat")

    def test_a_fresh_folder_and_a_big_change_take_the_whole_zip(self):
        gh = GitHubTree("s1", V1)
        update.apply(gh, self.root)
        self.assertEqual(len(self.zips(gh)), 1)
        many = {**V2, **{f"docs/{i}.md": str(i) for i in range(update.DELTA_MOST + 1)}}
        gh = GitHubTree("s2", many)
        update.apply(gh, self.root)
        self.assertEqual(len(self.zips(gh)), 1)

    def test_a_private_repository_fetches_files_through_github_with_the_key(self):
        update.save_key("k")
        update.apply(GitHub("s1", V1, key="k"), self.root)
        gh = GitHubTree("s2", V2, key="k")
        update.apply(gh, self.root)
        self.assertEqual(self.zips(gh), [])
        self.assertTrue(all("/git/blobs/" in u and k == "k" for u, k in gh.asked if "/git/blobs/" in u or "raw." in u))
        self.assertEqual((self.root / "new.txt").read_text(), "hello")

    def test_downloaded_ahead_the_same_way(self):
        update.apply(GitHub("s1", V1), self.root)
        gh = GitHubTree("s2", V2)
        update.download(gh, self.root)
        self.assertEqual(self.zips(gh), [])
        update.apply(gh, self.root)
        self.assertEqual((self.root / "objectiva" / "web.py").read_text(), "two")


class Icon(unittest.TestCase):
    def test_icon_is_a_valid_png_inside_an_ico(self):
        png = app.icon_png(32)
        self.assertTrue(png.startswith(b"\x89PNG\r\n\x1a\n"))
        w, h = struct.unpack(">II", png[16:24])
        self.assertEqual((w, h), (32, 32))
        raw = zlib.decompress(png[png.index(b"IDAT") + 4:-16])
        self.assertEqual(len(raw), 32 * (1 + 32 * 4))
        ico = app.icon_ico(32)
        self.assertEqual(struct.unpack("<HHH", ico[:6]), (0, 1, 1))
        self.assertEqual(ico[22:], png)


REPO = Path(__file__).resolve().parent.parent


def this_version(**changed: str) -> dict[str, str]:
    """The engine, its Lean checks and lean/ as they are now, with some files changed."""
    files = {}
    for pattern in ("objectiva/*.py", "lean/**/*", "tests/__init__.py", "tests/test_lean.py"):
        for f in REPO.glob(pattern):
            if not f.is_file() or "__pycache__" in f.parts:
                continue
            files[f.relative_to(REPO).as_posix()] = f.read_text(encoding="utf-8")
    files.update(changed)
    return files


class LeanGate(unittest.TestCase):
    """A new version is installed only if its engine passes the checks that mirror the Lean proofs."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        home = tempfile.TemporaryDirectory()
        self.addCleanup(home.cleanup)
        env = mock.patch.dict(os.environ, {"APPDATA": home.name}, clear=False)
        env.start()
        self.addCleanup(env.stop)
        (self.root / "objectiva").mkdir()
        (self.root / "objectiva" / "logic.py").write_text("the version you have")

    def test_a_version_that_keeps_the_proofs_is_installed(self):
        out = update.apply(GitHub("s1", this_version()), self.root)
        self.assertIn("objectiva/logic.py", out["written"])
        self.assertIn("tests/test_lean.py", out["written"])

    def test_a_version_that_breaks_a_proof_is_refused_and_nothing_changes(self):
        logic = (REPO / "objectiva" / "logic.py").read_text(encoding="utf-8")
        broken = logic.replace("return Verdict(u.a, 0)", "return Verdict(u.a, u.d)")  # withdrawal keeps "told false"
        self.assertNotEqual(broken, logic)
        with self.assertRaises(update.FailsChecks) as e:
            update.apply(GitHub("s2", this_version(**{"objectiva/logic.py": broken})), self.root)
        self.assertIn("test_withdraw_knot", str(e.exception))
        self.assertIn("not installed", str(e.exception))
        self.assertEqual((self.root / "objectiva" / "logic.py").read_text(), "the version you have")
        self.assertFalse((self.root / update.RECORD).exists())

    def test_a_proof_without_a_check_is_refused(self):
        knot = (REPO / "lean" / "Knot.lean").read_text(encoding="utf-8")
        more = knot + "\ntheorem knot_is_knot : knot = knot := rfl\n"
        with self.assertRaises(update.FailsChecks):
            update.apply(GitHub("s3", this_version(**{"lean/Knot.lean": more})), self.root)
        self.assertEqual((self.root / "objectiva" / "logic.py").read_text(), "the version you have")

    def test_a_version_without_the_checks_is_refused(self):
        files = this_version()
        del files["tests/test_lean.py"]
        with self.assertRaises(update.FailsChecks):
            update.apply(GitHub("s4", files), self.root)

    def test_the_checks_are_split_over_several_processes_and_none_is_lost(self):
        def version(*bodies):
            tests = "import unittest\nclass T(unittest.TestCase):\n" + "".join(
                f"    def test_{i}(self):\n        {b}\n" for i, b in enumerate(bodies))
            data = zipball({"objectiva/__init__.py": "", "tests/__init__.py": "", "tests/test_lean.py": tests})
            return update._zip(data)
        with mock.patch.object(update, "workers", return_value=3):
            update.run_checks(*version(*["pass"] * 7))
            with self.assertRaises(update.FailsChecks) as e:
                update.run_checks(*version(*["pass"] * 5, "self.fail()", "pass"))
            self.assertIn("test_5", str(e.exception))
            self.assertTrue(e.exception.certain)
            with self.assertRaises(update.FailsChecks):
                update.run_checks(*version())  # no checks at all is no pass

    def test_the_page_shows_why(self):
        server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        req = urllib.request.Request(f"http://127.0.0.1:{server.server_address[1]}/update/apply", b"{}",
                                     {"Content-Type": "application/json", "X-Objectiva": "1"})
        why = "the new version fails the Lean checks (test_asis_stable), so it was not installed and you keep this version"
        with mock.patch.object(update, "apply", side_effect=update.FailsChecks(why)):
            with self.assertRaises(urllib.error.HTTPError) as e:
                urllib.request.urlopen(req)
        self.assertEqual(json.load(e.exception)["error"], why)


class LighterChecks(unittest.TestCase):
    """The checks stay out of the way: skipped when the engine did not change, gentle in the background."""

    TESTS = "import unittest\nclass T(unittest.TestCase):\n    def test_ok(self):\n        pass\n"

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        home = tempfile.TemporaryDirectory()
        self.addCleanup(home.cleanup)
        env = mock.patch.dict(os.environ, {"APPDATA": home.name}, clear=False)
        env.start()
        self.addCleanup(env.stop)

    def files(self, **changed):
        files = {"README.md": "first", "objectiva/__init__.py": "", "objectiva/logic.py": "x = 1\n",
                 "tests/__init__.py": "", "tests/test_lean.py": self.TESTS}
        files.update(changed)
        return files

    def test_a_docs_only_version_is_installed_without_running_the_checks(self):
        update.apply(GitHub("s1", self.files()), self.root)
        with mock.patch.object(update, "run_checks") as checks:
            out = update.apply(GitHub("s2", self.files(**{"README.md": "second", "docs/GUIDE.md": "new"})), self.root)
            checks.assert_not_called()
        self.assertIn("README.md", out["written"])

    def test_any_engine_change_is_checked(self):
        update.apply(GitHub("s1", self.files()), self.root)
        for changed in ({"objectiva/logic.py": "x = 2\n"}, {"lean/New.lean": "theorem t : True := trivial"},
                        {"tests/test_lean.py": self.TESTS + "# more\n"}):
            with self.subTest(changed=list(changed)), mock.patch.object(update, "run_checks") as checks:
                update.apply(GitHub("s2", self.files(**changed)), self.root)
                checks.assert_called_once()
            update.apply(GitHub("s1", self.files()), self.root)

    def test_a_change_to_the_page_only_is_not_checked(self):
        update.apply(GitHub("s1", self.files()), self.root)
        with mock.patch.object(update, "run_checks") as checks:
            update.apply(GitHub("s2", self.files(**{"objectiva/page/style.css": "b { }"})), self.root)
            checks.assert_not_called()

    def test_a_fresh_folder_is_always_checked(self):
        with mock.patch.object(update, "run_checks") as checks:
            update.apply(GitHub("s1", self.files()), self.root)
            checks.assert_called_once()

    def test_background_checks_use_one_process(self):
        zf, members = update._zip(zipball(self.files()))
        with mock.patch.object(update, "workers", side_effect=AssertionError("background asked for workers")):
            update.run_checks(zf, members, background=True)

    def test_update_now_uses_at_most_half_the_cores(self):
        for cores, n in ((1, 1), (2, 1), (8, 4), (16, 4)):
            with mock.patch.object(update.os, "cpu_count", return_value=cores):
                self.assertEqual(update.workers(), n)


class Endpoints(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        cls.url = f"http://127.0.0.1:{cls.server.server_address[1]}"
        threading.Thread(target=cls.server.serve_forever, daemon=True).start()

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()

    def post(self, path, body=None, headers=None):
        req = urllib.request.Request(self.url + path, json.dumps(body or {}).encode(),
                                     {"Content-Type": "application/json", **({"X-Objectiva": "1"} if headers is None else headers)})
        return json.load(urllib.request.urlopen(req))

    def test_only_the_page_may_ask(self):
        with self.assertRaises(urllib.error.HTTPError) as e:
            self.post("/update/check", headers={})
        self.assertEqual(e.exception.code, 403)

    def test_check_and_a_missing_key(self):
        with mock.patch.object(update, "check", return_value={"available": True, "latest": {"sha": "s"}}):
            self.assertTrue(self.post("/update/check")["available"])
        with mock.patch.object(update, "check", side_effect=update.NeedsKey("GitHub needs a key")):
            out = self.post("/update/check")
        self.assertTrue(out["needs_key"])
        self.assertIn("personal-access-tokens", out["steps"])

    def test_the_page_asks_what_the_quiet_look_found(self):
        update.remember({"available": True, "downloaded": True, "latest": {"sha": "s9"}})
        self.addCleanup(update.remember, {})
        self.assertEqual(self.post("/update/seen")["latest"]["sha"], "s9")
        with mock.patch.object(update, "check", return_value={"available": False, "latest": {"sha": "s10"}}):
            self.post("/update/check")
        self.assertEqual(update.seen()["latest"]["sha"], "s10")  # a check by hand is remembered too

    def test_download_ahead_of_time(self):
        with mock.patch.object(update, "download", return_value={"downloaded": True, "latest": {"sha": "s"}}) as dl:
            self.assertTrue(self.post("/update/download")["downloaded"])
        dl.assert_called_once()

    def test_apply_restarts_only_under_the_app(self):
        done = {"version": {"sha": "s"}, "written": ["a"], "removed": [], "unchanged": 3}
        with mock.patch.object(update, "apply", return_value=dict(done)), mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop("OBJECTIVA_SUPERVISED", None)
            self.assertNotIn("restarting", self.post("/update/apply"))
        self.assertFalse(getattr(self.server, "restart", False))
        with mock.patch.object(update, "apply", return_value=dict(done)), \
                mock.patch.dict(os.environ, {"OBJECTIVA_SUPERVISED": "1"}), mock.patch("threading.Timer") as timer:
            self.assertTrue(self.post("/update/apply")["restarting"])
        self.assertTrue(self.server.restart)
        timer.assert_called_once()
        self.server.restart = False


if __name__ == "__main__":
    unittest.main()


class Taskbar(unittest.TestCase):
    def test_ico_holds_every_size_with_offsets_that_point_at_each_png(self):
        ico = app.icon_ico(16, 256)
        self.assertEqual(struct.unpack("<HHH", ico[:6]), (0, 1, 2))
        for i, n in enumerate((16, 256)):
            w, h, _, _, _, _, size, at = struct.unpack("<BBBBHHII", ico[6 + 16 * i:22 + 16 * i])
            self.assertEqual((w, h), (n % 256, n % 256))
            self.assertEqual(ico[at:at + size], app.icon_png(n))

    def test_nothing_is_tagged_off_windows(self):
        from objectiva import taskbar
        if os.name == "nt":
            self.skipTest("Windows")
        self.assertFalse(taskbar.tag_shortcut(Path("x.lnk")))
        self.assertFalse(taskbar.tag_window(1, "x", Path("x.ico"), "x"))
        self.assertEqual(taskbar.browser_windows(app.NAME), set())
        self.assertFalse(app.make_shortcuts())

    def test_a_second_start_finds_the_one_already_running(self):
        server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        try:
            port = server.server_address[1]
            self.assertEqual(app.running(port), f"http://127.0.0.1:{port}/")
        finally:
            server.shutdown()
            server.server_close()
        self.assertIsNone(app.running(port))
