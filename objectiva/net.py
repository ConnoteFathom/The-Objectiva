"""Fetching a page from the internet, the same way for updates and for reading conversations.

Python's own connection is tried first. Some Windows computers refuse it (antivirus or network
software that checks secure connections, which Python's certificate list does not know), so
then the same request goes through curl, which ships with Windows 10 and 11 and trusts what the
browser trusts.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
import urllib.error
import urllib.request

AGENT = "objectiva/1.0 (research instrument; reads public conversations)"


class Refused(Exception):
    """The site answered with an error status (`body` is what it said, which may explain why)."""

    def __init__(self, code: int, body: bytes = b""):
        super().__init__(f"the site answered {code}")
        self.code = code
        self.body = body


def curl(url: str, headers: dict[str, str], secret: dict[str, str] | None = None, data: bytes | None = None,
         timeout: float = 120) -> bytes:
    """`url` through curl. `secret` headers go in on stdin, so they never show on a command line,
    and curl drops them when the site redirects to another host. With `data` it is a POST of those bytes."""
    exe = shutil.which("curl")
    if not exe:
        raise FileNotFoundError("curl is not installed")
    with tempfile.TemporaryDirectory() as tmp:
        out = os.path.join(tmp, "body")

        def q(v: str) -> str:  # a quoted curl config value: inside quotes a backslash starts an escape
            return '"' + v.replace("\\", "\\\\").replace('"', '\\"') + '"'

        conf = [f"url = {q(url)}", "location", "silent", "show-error", f"max-time = {timeout:g}", f"output = {q(out)}",
                'write-out = "%{http_code}"']
        conf += [f"header = {q(f'{k}: {v}')}" for k, v in {**headers, **(secret or {})}.items()]
        if data is not None:
            sent = os.path.join(tmp, "sent")
            with open(sent, "wb") as f:
                f.write(data)
            conf.append(f"data-binary = {q('@' + sent)}")
        if os.name == "nt":
            conf.append("ssl-revoke-best-effort")  # antivirus that checks HTTPS often blocks Windows' revocation check

        def ask(lines):
            return subprocess.run([exe, "--config", "-"], input="\n".join(lines) + "\n", capture_output=True, text=True,
                                  creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))

        done = ask(conf)
        if done.returncode != 0 and "ssl-revoke-best-effort" in conf:  # an old curl that lacks the option
            done = ask([c for c in conf if c != "ssl-revoke-best-effort"])
        code = int(done.stdout.strip()) if done.stdout.strip().isdigit() else 0
        if done.returncode != 0 or not code:
            raise ConnectionError(done.stderr.strip() or f"curl stopped with code {done.returncode}")
        body = b""
        if os.path.isfile(out):
            with open(out, "rb") as f:
                body = f.read()
        if code >= 400:
            raise Refused(code, body)
        if not os.path.isfile(out):
            raise ConnectionError("curl answered but saved nothing")
        return body


def get(url: str, headers: dict[str, str] | None = None, secret: dict[str, str] | None = None, timeout: float = 60,
        data: bytes | None = None) -> bytes:
    """The body at `url` (sending `data` as a POST when given). Raises Refused for an error status,
    ConnectionError when nothing got through."""
    headers = {"User-Agent": AGENT, **(headers or {})}
    req = urllib.request.Request(url, headers=headers, data=data)
    for k, v in (secret or {}).items():
        req.add_unredirected_header(k, v)  # kept to this host, not sent on to where it redirects
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.read()
    except urllib.error.HTTPError as e:
        raise Refused(e.code, e.read()) from e
    except (urllib.error.URLError, OSError) as e:
        first = getattr(e, "reason", e)
    try:
        return curl(url, headers, secret, data, max(timeout, 120))
    except (FileNotFoundError, ConnectionError, OSError) as e:
        raise ConnectionError(f"Python said: {first}. curl said: {e}") from e
