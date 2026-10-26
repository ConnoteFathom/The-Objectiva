"""The Objectiva as a desktop app: its own window, a desktop shortcut, and restarts after an update.

    python -m objectiva app

starts the page's server (web.py) as a child process and opens the page in an app window
(Edge or Chrome with --app, so there is no address bar or tabs; any other browser otherwise).
When the page installs an update, the server stops with RESTART and is started again on the
new code, and the open page reloads itself. On Windows the first start also puts a shortcut
named "The Objectiva" on the desktop and in the Start menu.
"""

from __future__ import annotations

import os
import shutil
import struct
import subprocess
import sys
import threading
import webbrowser
import zlib
from pathlib import Path

from .update import ROOT, key_file

RESTART = 3  # the server's exit code when an update wants it started again
NAME = "The Objectiva"


def _browsers() -> list[str]:
    found = []
    if os.name == "nt":
        for base in (os.environ.get("PROGRAMFILES(X86)"), os.environ.get("PROGRAMFILES"), os.environ.get("LOCALAPPDATA")):
            if base:
                found += [os.path.join(base, *p) for p in (("Microsoft", "Edge", "Application", "msedge.exe"),
                                                           ("Google", "Chrome", "Application", "chrome.exe"))]
    else:
        found += [shutil.which(n) or "" for n in ("microsoft-edge", "google-chrome", "chromium", "chromium-browser")]
        found.append("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
    return [p for p in found if p and os.path.isfile(p)]


def open_window(url: str) -> None:
    """The page in a window of its own if Edge or Chrome is here, else in the usual browser.

    The browser's normal profile is used, so scenarios saved before still show."""
    for exe in _browsers():
        try:
            subprocess.Popen([exe, f"--app={url}"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            return
        except OSError:
            continue
    webbrowser.open(url)


def icon_png(size: int = 64) -> bytes:
    """The app's icon as a PNG: a ring with a dot, in the page's accent blue."""
    c, r_out, r_in, r_dot = (size - 1) / 2, size * 0.46, size * 0.33, size * 0.13
    rows = []
    for y in range(size):
        row = bytearray([0])
        for x in range(size):
            d = ((x - c) ** 2 + (y - c) ** 2) ** 0.5
            on = r_in <= d <= r_out or d <= r_dot
            row += bytes((37, 99, 235, 255) if on else (0, 0, 0, 0))
        rows.append(bytes(row))

    def chunk(kind: bytes, data: bytes) -> bytes:
        return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", zlib.crc32(kind + data) & 0xFFFFFFFF)

    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", size, size, 8, 6, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(b"".join(rows), 9)) + chunk(b"IEND", b""))


def icon_ico(size: int = 64) -> bytes:
    png = icon_png(size)
    return struct.pack("<HHH", 0, 1, 1) + struct.pack("<BBBBHHII", size, size, 0, 0, 1, 32, len(png), 22) + png


def make_shortcuts(root: Path = ROOT) -> bool:
    """A "The Objectiva" shortcut on the desktop and in the Start menu (Windows only)."""
    if os.name != "nt":
        return False
    home = key_file().parent
    home.mkdir(parents=True, exist_ok=True)
    ico = home / "objectiva.ico"
    ico.write_bytes(icon_ico())
    bat = root / "Start Objectiva.bat"
    q = lambda p: str(p).replace("'", "''")  # noqa: E731  (PowerShell single quotes)
    script = "; ".join(
        f"$s = (New-Object -ComObject WScript.Shell).CreateShortcut((Join-Path ([Environment]::GetFolderPath('{where}')) '{NAME}.lnk')); "
        f"$s.TargetPath = '{q(bat)}'; $s.WorkingDirectory = '{q(root)}'; $s.WindowStyle = 7; "
        f"$s.IconLocation = '{q(ico)}'; $s.Description = 'Open {NAME}'; $s.Save()"
        for where in ("Desktop", "Programs"))
    done = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-Command", script],
                          capture_output=True).returncode == 0
    if done:
        (home / "shortcut-made").write_text("yes", encoding="utf-8")
    return done


def run(port: int = 8765) -> None:
    """Keep the server going in a child process, start it again after an update, and open the window once."""
    if os.name == "nt" and not (key_file().parent / "shortcut-made").exists():
        if make_shortcuts():
            print(f'Made a "{NAME}" shortcut on the desktop and in the Start menu.')
    env = {**os.environ, "OBJECTIVA_SUPERVISED": "1", "PYTHONUNBUFFERED": "1"}
    opened = False
    while True:
        child = subprocess.Popen([sys.executable, "-m", "objectiva", "web", "--port", str(port), "--no-browser"],
                                 cwd=ROOT, env=env, stdout=subprocess.PIPE, text=True)
        first = child.stdout.readline()
        print(first, end="")
        url = first.rsplit(" ", 1)[-1].strip()
        if url.startswith("http") and not opened:
            open_window(url)
            opened = True
        port = int(url.rstrip("/").rsplit(":", 1)[-1]) if url.startswith("http") else port  # come back on the same port
        threading.Thread(target=lambda: [print(line, end="") for line in child.stdout], daemon=True).start()
        try:
            code = child.wait()
        except KeyboardInterrupt:
            child.terminate()
            return
        if code != RESTART:
            raise SystemExit(code)
        print("Updated. Starting the new version...")
