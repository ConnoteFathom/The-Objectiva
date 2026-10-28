"""The Objectiva's own place on the Windows taskbar, not Edge's.

The app window is an Edge (or Chrome) --app window, so Windows files it under the browser:
pinning it pins Edge, with Edge's icon. Windows lets any program give a window and a shortcut
an AppUserModelID; windows and shortcuts with the same ID share one taskbar button, and a
window can also say how to start it again, with which name and icon, once it is pinned.

So the shortcuts (app.make_shortcuts) carry APP_ID, and app.run tags the app window with APP_ID,
the relaunch command (open our own shortcut), the name and the icon. Windows does not let a
program pin itself, so the owner still right-clicks and picks "Pin to taskbar" once.
Built from shell32 calls through ctypes; nothing outside Windows is used.
"""

from __future__ import annotations

import os
import time
from pathlib import Path

APP_ID = "ConnoteFathom.TheObjectiva"

if os.name == "nt":
    import ctypes
    from ctypes import wintypes

    class GUID(ctypes.Structure):
        _fields_ = [("a", wintypes.DWORD), ("b", wintypes.WORD), ("c", wintypes.WORD), ("d", ctypes.c_ubyte * 8)]

    class PROPERTYKEY(ctypes.Structure):
        _fields_ = [("fmtid", GUID), ("pid", wintypes.DWORD)]

    class PROPVARIANT(ctypes.Structure):  # only the VT_LPWSTR form is used
        _fields_ = [("vt", wintypes.WORD), ("r1", wintypes.WORD), ("r2", wintypes.WORD), ("r3", wintypes.WORD),
                    ("text", ctypes.c_wchar_p), ("pad", ctypes.c_void_p)]

    def _guid(text: str) -> GUID:
        h = text.replace("-", "")
        return GUID(int(h[:8], 16), int(h[8:12], 16), int(h[12:16], 16),
                    (ctypes.c_ubyte * 8)(*bytes.fromhex(h[16:])))

    _AUMID = "9F4C2855-9F79-4B39-A8D0-E1D42DE1D5F3"  # PKEY_AppUserModel_*
    _KEYS = {"command": 2, "icon": 3, "name": 4, "id": 5}
    _IID_STORE = _guid("886D8EEB-8CF2-4446-8D02-CDBA1DBDCF99")  # IPropertyStore
    _VT_LPWSTR = 31

    def _set(store: ctypes.c_void_p, values: dict[str, str]) -> bool:
        """SetValue each one (relaunch details before the ID, as Windows asks), Commit, Release."""
        vtbl = ctypes.cast(store, ctypes.POINTER(ctypes.POINTER(ctypes.c_void_p))).contents
        proto = ctypes.WINFUNCTYPE
        set_value = proto(ctypes.c_long, ctypes.c_void_p, ctypes.POINTER(PROPERTYKEY), ctypes.POINTER(PROPVARIANT))(vtbl[6])
        commit = proto(ctypes.c_long, ctypes.c_void_p)(vtbl[7])
        release = proto(ctypes.c_ulong, ctypes.c_void_p)(vtbl[2])
        ok = True
        try:
            for name in sorted(values, key=lambda n: n == "id"):
                key = PROPERTYKEY(_guid(_AUMID), _KEYS[name])
                ok = set_value(store, ctypes.byref(key), ctypes.byref(PROPVARIANT(_VT_LPWSTR, 0, 0, 0, values[name]))) >= 0 and ok
            ok = commit(store) >= 0 and ok
        finally:
            release(store)
        return ok


def tag_shortcut(lnk: Path) -> bool:
    """Give a .lnk file APP_ID, so the window and a pin made from this shortcut share one button."""
    if os.name != "nt":
        return False
    ole32, shell32 = ctypes.OleDLL("ole32"), ctypes.WinDLL("shell32")
    try:
        ole32.CoInitializeEx(None, 2)  # apartment threaded
    except OSError:
        pass  # already started on this thread in another mode, which works too
    store = ctypes.c_void_p()
    get = shell32.SHGetPropertyStoreFromParsingName
    get.argtypes = [ctypes.c_wchar_p, ctypes.c_void_p, ctypes.c_int, ctypes.POINTER(GUID), ctypes.POINTER(ctypes.c_void_p)]
    get.restype = ctypes.c_long
    if get(str(lnk), None, 2, ctypes.byref(_IID_STORE), ctypes.byref(store)) < 0 or not store:  # GPS_READWRITE
        return False
    return _set(store, {"id": APP_ID})


def tag_window(hwnd: int, command: str, icon: Path, name: str) -> bool:
    """Give the app window APP_ID and the way to start it again, so pinning it pins The Objectiva."""
    if os.name != "nt":
        return False
    shell32 = ctypes.WinDLL("shell32")
    get = shell32.SHGetPropertyStoreForWindow
    get.argtypes = [wintypes.HWND, ctypes.POINTER(GUID), ctypes.POINTER(ctypes.c_void_p)]
    get.restype = ctypes.c_long
    store = ctypes.c_void_p()
    if get(hwnd, ctypes.byref(_IID_STORE), ctypes.byref(store)) < 0 or not store:
        return False
    return _set(store, {"command": command, "icon": f"{icon},0", "name": name, "id": APP_ID})


def browser_windows(title: str) -> set[int]:
    """Visible Edge/Chrome top-level windows titled exactly `title` (an --app window shows only the page's title;
    a browser tab's window adds " - Microsoft Edge" and so is left alone)."""
    if os.name != "nt":
        return set()
    user32 = ctypes.WinDLL("user32")
    found: set[int] = set()

    @ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
    def each(hwnd, _):
        if user32.IsWindowVisible(hwnd):
            cls, text = ctypes.create_unicode_buffer(64), ctypes.create_unicode_buffer(256)
            user32.GetClassNameW(hwnd, cls, 64)
            user32.GetWindowTextW(hwnd, text, 256)
            if cls.value == "Chrome_WidgetWin_1" and text.value == title:
                found.add(hwnd)
        return True

    user32.EnumWindows(each, 0)
    return found


def watch(title: str, before: set[int], command: str, icon: Path, name: str,
          on_closed=None, every: float = 2.0) -> None:
    """Tag each new app window as it appears (the first one and any opened later), in a thread.
    Once every app window seen so far is closed, call `on_closed` and stop."""
    user32 = ctypes.WinDLL("user32")
    seen: set[int] = set()
    tagged: set[int] = set()
    while True:
        seen |= browser_windows(title) - before  # the owner's own browser windows stay Edge's
        for hwnd in seen - tagged:
            if tag_window(hwnd, command, icon, name):
                tagged.add(hwnd)
        if on_closed and seen and not any(user32.IsWindow(h) for h in seen):  # a reload keeps the window
            on_closed()
            return
        time.sleep(every)
