"""The Objectiva as a desktop app: its own window, a desktop shortcut, and restarts after an update.

    python -m objectiva app

starts the page's server (web.py) as a child process and opens the page in an app window
(Edge or Chrome with --app, so there is no address bar or tabs; any other browser otherwise).
When the page installs an update, the server stops with RESTART and is started again on the
new code, and the open page reloads itself. On Windows the first start also puts a shortcut
named "The Objectiva" on the desktop and in the Start menu, and the window is given The Objectiva's
own taskbar button (taskbar.py), so pinning it pins The Objectiva rather than Edge.
"""

from __future__ import annotations

import os
import shutil
import struct
import subprocess
import sys
import threading
import urllib.request
import webbrowser
import zlib
from pathlib import Path

from . import taskbar
from .update import ROOT, key_file

RESTART = 3  # the server's exit code when an update wants it started again
NAME = "The Objectiva"
SHORTCUTS = "3"  # bump to remake everyone's shortcuts once (2: they carry taskbar.APP_ID, 3: no black window)
NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)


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


def icon_ico(*sizes: int) -> bytes:
    """An .ico holding the icon at each size (PNG inside), so the taskbar and desktop both look sharp."""
    sizes = sizes or (16, 24, 32, 48, 64, 256)
    pngs = [icon_png(n) for n in sizes]
    out, at = struct.pack("<HHH", 0, 1, len(pngs)), 6 + 16 * len(pngs)
    for n, png in zip(sizes, pngs):
        out += struct.pack("<BBBBHHII", n % 256, n % 256, 0, 0, 1, 32, len(png), at)  # 0 means 256
        at += len(png)
    return out + b"".join(pngs)


def _home() -> Path:
    return key_file().parent


def quiet_python() -> Path | None:
    """pythonw.exe, the Python that runs without a black window, if it is next to this one."""
    w = Path(sys.executable).with_name("pythonw.exe")
    return w if os.name == "nt" and w.is_file() else None


def own_shortcut() -> Path:
    """The shortcut a pinned window starts again from; kept in the app's folder so deleting the desktop one is fine."""
    return _home() / f"{NAME}.lnk"


def make_shortcuts(root: Path = ROOT) -> bool:
    """A "The Objectiva" shortcut on the desktop, in the Start menu and in the app's folder (Windows only),
    each with The Objectiva's taskbar ID, so a pin made from any of them is the same button as the window."""
    if os.name != "nt":
        return False
    home = _home()
    home.mkdir(parents=True, exist_ok=True)
    ico = home / "objectiva.ico"
    ico.write_bytes(icon_ico())
    quiet = quiet_python()  # the shortcuts start it with no black window; the .bat is the fallback
    target, args = (quiet, "-m objectiva app") if quiet else (root / "Start Objectiva.bat", "")
    q = lambda p: str(p).replace("'", "''")  # noqa: E731  (PowerShell single quotes)
    folders = ("[Environment]::GetFolderPath('Desktop')", "[Environment]::GetFolderPath('Programs')", f"'{q(home)}'")
    script = "; ".join(
        f"$s = (New-Object -ComObject WScript.Shell).CreateShortcut((Join-Path ({where}) '{NAME}.lnk')); "
        f"$s.TargetPath = '{q(target)}'; $s.Arguments = '{args}'; $s.WorkingDirectory = '{q(root)}'; "
        f"$s.WindowStyle = {1 if quiet else 7}; "
        f"$s.IconLocation = '{q(ico)}'; $s.Description = 'Open {NAME}'; $s.Save(); $s.FullName"
        for where in folders)
    made = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-Command", script],
                          capture_output=True, text=True, creationflags=NO_WINDOW)
    if made.returncode != 0:
        return False
    for lnk in made.stdout.split("\n"):
        if lnk.strip():
            taskbar.tag_shortcut(Path(lnk.strip()))
    (home / "shortcut-made").write_text(SHORTCUTS, encoding="utf-8")
    return True


def shortcuts_current() -> bool:
    flag = _home() / "shortcut-made"
    return flag.exists() and flag.read_text(encoding="utf-8").strip() == SHORTCUTS and own_shortcut().exists()


def watch_window(on_closed=None) -> None:
    """Give the app window The Objectiva's own taskbar button (Windows only), in the background,
    and call `on_closed` once it is closed."""
    if os.name != "nt":
        return
    explorer = os.path.join(os.environ.get("SYSTEMROOT", r"C:\Windows"), "explorer.exe")
    command = f'"{explorer}" "{own_shortcut()}"'
    before = taskbar.browser_windows(NAME)
    threading.Thread(target=taskbar.watch, args=(NAME, before, command, _home() / "objectiva.ico", NAME, on_closed),
                     daemon=True).start()


def running(port: int) -> str | None:
    """The address of an Objectiva already running on `port`, so a second start just opens its window."""
    url = f"http://127.0.0.1:{port}/"
    try:
        with urllib.request.build_opener(urllib.request.ProxyHandler({})).open(url, timeout=2) as r:
            return url if f"<title>{NAME}</title>".encode() in r.read(4096) else None
    except (OSError, ValueError):
        return None


def log_quietly() -> None:
    """Started with no black window (pythonw), there is nowhere to print, so the messages go to app.log."""
    if sys.stdout is None:
        _home().mkdir(parents=True, exist_ok=True)
        sys.stdout = sys.stderr = open(_home() / "app.log", "w", encoding="utf-8", buffering=1)


def run(port: int = 8765) -> None:
    """Keep the server going in a child process, start it again after an update, and open the window once.
    When the app window is closed, the server is stopped too (Windows; elsewhere Ctrl+C stops it)."""
    log_quietly()
    if os.name == "nt" and not shortcuts_current():
        if make_shortcuts():
            print(f'Made a "{NAME}" shortcut on the desktop and in the Start menu.')
    already = running(port)
    if already:  # the first one keeps the server; it notices this window too
        print(f"{NAME} is already running at {already}")
        open_window(already)
        return
    env = {**os.environ, "OBJECTIVA_SUPERVISED": "1", "PYTHONUNBUFFERED": "1"}
    now = {"child": None, "closed": False}

    def closed() -> None:
        now["closed"] = True
        print("The window was closed. Stopping.")
        now["child"].terminate()

    opened = False
    while True:
        child = now["child"] = subprocess.Popen(
            [sys.executable, "-m", "objectiva", "web", "--port", str(port), "--no-browser"],
            cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, creationflags=NO_WINDOW)
        url = ""
        for line in child.stdout:  # warnings may come before the address
            print(line, end="")
            if line.startswith(f"{NAME} is running at "):
                url = line.rsplit(" ", 1)[-1].strip()
                break
        if url and not opened:
            watch_window(closed)
            open_window(url)
            opened = True
        port = int(url.rstrip("/").rsplit(":", 1)[-1]) if url else port  # come back on the same port
        threading.Thread(target=lambda: [print(line, end="") for line in child.stdout], daemon=True).start()
        try:
            code = child.wait()
        except KeyboardInterrupt:
            child.terminate()
            return
        if now["closed"]:
            return
        if code != RESTART:
            raise SystemExit(code)
        print("Updated. Starting the new version...")
