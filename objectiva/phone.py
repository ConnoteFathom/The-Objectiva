"""Opening The Objectiva from a phone on the same Wi-Fi, served by this computer.

The page's own server only answers this computer (127.0.0.1). Phone access, when it is
turned on from the page's Phone dialog, starts a second server on the home network
(port 8766), and that one answers a phone only once it has been paired: the phone types
a six-digit code shown on the laptop and is given a long random key, kept as a cookie
in the phone's browser. Only a hash of each key is kept here, in phone.json beside the
other settings, so a paired phone stays paired after the app restarts and "Forget"
takes it back. A phone that stops coming back is let go on its own: pairing again under the
same name replaces its old pair (unless that one is still in use), and a phone not seen for
FORGET_AFTER days is dropped. The laptop's list shows only phones connected now: an open page
checks in every few seconds, and a phone quiet for five minutes (LIVE) leaves the list but stays
paired, so it comes back without the code. Nothing goes outside the home network, and the phone uses the laptop's
engine and the laptop's saved pieces.

qr_svg draws the address as a QR code for the phone's camera (standard library only).
"""

from __future__ import annotations

import hashlib
import json
import os
import secrets
import socket
import threading
import time
from pathlib import Path

from .update import key_file

PORT = 8766
COOKIE = "objectiva_phone"
CODE_LIFE = 10 * 60  # seconds a pairing code lasts
TRIES = 5  # wrong codes before the code is replaced
MAX_PHONES = 10
FORGET_AFTER = 30  # days without a visit before a pair is dropped
IN_USE = 10 * 60  # seconds: a phone seen this recently is in use, so a same-named one never replaces it
SEEN_EVERY = 60  # seconds between writes of a phone's last visit
LIVE = 5 * 60  # seconds: a phone heard from this recently stays on the laptop's list

_heard: dict[str, float] = {}  # key hash -> when this phone was last heard from (not saved)

_lock = threading.Lock()
_code: dict = {}


def settings_file() -> Path:
    return key_file().parent / "phone.json"


def load() -> dict:
    try:
        d = json.loads(settings_file().read_text(encoding="utf-8"))
    except (OSError, ValueError):
        d = {}
    gone = time.time() - FORGET_AFTER * 86400
    phones = [p for p in d.get("phones", []) if isinstance(p, dict) and isinstance(p.get("hash"), str)
              and _when(p.get("seen") or p.get("at")) > gone]
    port = d.get("port")
    return {"on": d.get("on") is True, "port": port if isinstance(port, int) and 1024 <= port <= 65535 else PORT,
            "phones": phones}


def _save(d: dict) -> None:
    path = settings_file()
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(d, indent=1), encoding="utf-8")
    os.replace(tmp, path)


def set_on(on: bool) -> dict:
    with _lock:
        d = load()
        d["on"] = bool(on)
        _save(d)
        return d


def _when(stamp) -> float:
    """A saved local time as seconds; one that cannot be read counts as now, so it is never dropped by mistake."""
    try:
        return time.mktime(time.strptime(stamp, "%Y-%m-%dT%H:%M:%S"))
    except (TypeError, ValueError, OverflowError):
        return time.time()


def _now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%S", time.localtime(time.time()))


def _hash(key: str) -> str:
    return hashlib.sha256(key.encode()).hexdigest()


def code() -> str:
    """The pairing code shown on the laptop: a new one when the last ran out or was guessed at too often."""
    with _lock:
        if not _code or time.time() > _code["until"] or _code["wrong"] >= TRIES:
            _code.update(code=f"{secrets.randbelow(10 ** 6):06d}", until=time.time() + CODE_LIFE, wrong=0)
        return _code["code"]


def new_code() -> str:
    with _lock:
        _code.clear()
    return code()


def pair(typed: str, name: str) -> str:
    """A key for a phone that typed the right code; the code then cannot be used again."""
    typed = "".join(ch for ch in str(typed) if ch.isdigit())
    with _lock:
        if not _code or time.time() > _code["until"] or _code["wrong"] >= TRIES:
            raise ValueError("that code has run out; look at the laptop for a new one")
        if not secrets.compare_digest(typed, _code["code"]):
            _code["wrong"] += 1
            left = TRIES - _code["wrong"]
            raise ValueError("that is not the code on the laptop" + (f" ({left} tries left)" if left else "; the laptop now shows a new one"))
        _code.clear()
        key = secrets.token_urlsafe(32)
        d = load()
        name = " ".join(str(name or "").split())[:40] or "Phone"
        # the same phone pairing again (its browser lost the key): its old pair is dead, unless it is in use
        busy = time.time() - IN_USE
        kept = [p for p in d["phones"] if str(p.get("name", "")).lower() != name.lower() or _when(p.get("seen") or p.get("at")) > busy]
        d["phones"] = (kept + [{"id": secrets.token_hex(4), "name": name, "hash": _hash(key), "at": _now(), "seen": _now()}])[-MAX_PHONES:]
        _save(d)
        return key


def known(key: str | None) -> bool:
    if not key:
        return False
    h = _hash(key)
    d = load()
    p = next((p for p in d["phones"] if secrets.compare_digest(h, p["hash"])), None)
    if p:
        _heard[h] = time.time()
    if p and time.time() - _when(p.get("seen") or p.get("at")) > SEEN_EVERY:
        with _lock:  # remember the visit, so a phone in use is never let go
            d = load()
            for q in d["phones"]:
                if q["hash"] == h:
                    q["seen"] = _now()
            _save(d)
    return p is not None


def left(key: str | None) -> None:
    """The phone closed its page: off the list at once."""
    if key:
        _heard.pop(_hash(key), None)


def connected(d: dict) -> list[dict]:
    """The paired phones heard from in the last LIVE seconds."""
    now = time.time()
    return [p for p in d["phones"] if now - _heard.get(p["hash"], 0) <= LIVE]


def quiet_for(p: dict) -> float:
    """Seconds since this phone was last heard from."""
    return time.time() - _heard.get(p["hash"], 0)


def forget_idle() -> dict:
    """Unpair every phone not connected now."""
    with _lock:
        d = load()
        d["phones"] = connected(d)
        _save(d)
        return d


def forget(phone_id: str | None = None) -> dict:
    """Unpair one phone (by id), or every phone."""
    with _lock:
        d = load()
        d["phones"] = [p for p in d["phones"] if phone_id and p.get("id") != phone_id]
        _save(d)
        return d


def lan_address() -> str | None:
    """This computer's address on the home network (no packet is sent to find it)."""
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("10.255.255.255", 1))
        ip = s.getsockname()[0]
    except OSError:
        return None
    finally:
        s.close()
    return None if ip.startswith("127.") else ip


def cookie_key(header: str | None) -> str | None:
    for part in (header or "").split(";"):
        k, _, v = part.strip().partition("=")
        if k == COOKIE:
            return v
    return None


# ---- QR code (byte mode, error correction M, versions 1-6: up to 106 characters) ----

_EC = {1: (10, 1), 2: (16, 1), 3: (26, 1), 4: (18, 2), 5: (24, 2), 6: (16, 4)}  # EC codewords per block, blocks
_TOTAL = {1: 26, 2: 44, 3: 70, 4: 100, 5: 134, 6: 172}
_ALIGN = {1: [], 2: [6, 18], 3: [6, 22], 4: [6, 26], 5: [6, 30], 6: [6, 34]}


def _gf_mul(x: int, y: int) -> int:
    z = 0
    for i in reversed(range(8)):
        z = (z << 1) ^ ((z >> 7) * 0x11D)
        z ^= ((y >> i) & 1) * x
    return z


def _rs_divisor(degree: int) -> list[int]:
    out = [0] * (degree - 1) + [1]
    root = 1
    for _ in range(degree):
        for j in range(degree):
            out[j] = _gf_mul(out[j], root)
            if j + 1 < degree:
                out[j] ^= out[j + 1]
        root = _gf_mul(root, 2)
    return out


def _rs_remainder(data: list[int], divisor: list[int]) -> list[int]:
    out = [0] * len(divisor)
    for b in data:
        factor = b ^ out.pop(0)
        out.append(0)
        for i, c in enumerate(divisor):
            out[i] ^= _gf_mul(c, factor)
    return out


def _codewords(data: bytes, version: int) -> list[int]:
    ec, blocks = _EC[version]
    capacity = _TOTAL[version] - ec * blocks
    bits = [0, 1, 0, 0] + [(len(data) >> i) & 1 for i in reversed(range(8))]
    for b in data:
        bits += [(b >> i) & 1 for i in reversed(range(8))]
    bits += [0] * min(4, capacity * 8 - len(bits))
    bits += [0] * (-len(bits) % 8)
    words = [int("".join(map(str, bits[i:i + 8])), 2) for i in range(0, len(bits), 8)]
    pad = 0xEC
    while len(words) < capacity:
        words.append(pad)
        pad ^= 0xEC ^ 0x11
    size = capacity // blocks
    data_blocks = [words[i * size:(i + 1) * size] for i in range(blocks)]
    divisor = _rs_divisor(ec)
    ec_blocks = [_rs_remainder(b, divisor) for b in data_blocks]
    return [b[i] for i in range(size) for b in data_blocks] + [b[i] for i in range(ec) for b in ec_blocks]


_MASKS = [lambda x, y: (x + y) % 2 == 0, lambda x, y: y % 2 == 0, lambda x, y: x % 3 == 0,
          lambda x, y: (x + y) % 3 == 0, lambda x, y: (x // 3 + y // 2) % 2 == 0,
          lambda x, y: x * y % 2 + x * y % 3 == 0, lambda x, y: (x * y % 2 + x * y % 3) % 2 == 0,
          lambda x, y: ((x + y) % 2 + x * y % 3) % 2 == 0]


def qr_matrix(text: str) -> list[list[bool]]:
    data = text.encode("utf-8")
    version = next((v for v in _TOTAL if len(data) * 8 + 12 <= (_TOTAL[v] - _EC[v][0] * _EC[v][1]) * 8), None)
    if version is None:
        raise ValueError("too long for a QR code here")
    n = 17 + 4 * version
    dark = [[False] * n for _ in range(n)]
    fixed = [[False] * n for _ in range(n)]

    def put(x: int, y: int, on: bool) -> None:
        dark[y][x] = on
        fixed[y][x] = True

    for i in range(n):
        put(6, i, i % 2 == 0)
        put(i, 6, i % 2 == 0)
    for cx, cy in ((3, 3), (n - 4, 3), (3, n - 4)):
        for dy in range(-4, 5):
            for dx in range(-4, 5):
                if 0 <= cx + dx < n and 0 <= cy + dy < n:
                    put(cx + dx, cy + dy, max(abs(dx), abs(dy)) not in (2, 4))
    al = _ALIGN[version]
    for i, ax in enumerate(al):
        for j, ay in enumerate(al):
            if (i, j) in ((0, 0), (0, len(al) - 1), (len(al) - 1, 0)):
                continue
            for dy in range(-2, 3):
                for dx in range(-2, 3):
                    put(ax + dx, ay + dy, max(abs(dx), abs(dy)) != 1)

    def format_bits(mask: int, grid: list[list[bool]]) -> None:
        def put(x: int, y: int, on: bool) -> None:
            grid[y][x] = on
            fixed[y][x] = True

        d = (0 << 3) | mask  # level M is 00
        rem = d
        for _ in range(10):
            rem = (rem << 1) ^ ((rem >> 9) * 0x537)
        bits = ((d << 10) | rem) ^ 0x5412
        bit = lambda i: (bits >> i) & 1 == 1  # noqa: E731
        for i in range(6):
            put(8, i, bit(i))
        put(8, 7, bit(6))
        put(8, 8, bit(7))
        put(7, 8, bit(8))
        for i in range(9, 15):
            put(14 - i, 8, bit(i))
        for i in range(8):
            put(n - 1 - i, 8, bit(i))
        for i in range(8, 15):
            put(8, n - 15 + i, bit(i))
        put(8, n - 8, True)

    format_bits(0, dark)  # reserves the format area
    words = _codewords(data, version)
    i, right = 0, n - 1
    while right >= 1:
        if right == 6:
            right = 5
        for vert in range(n):
            for j in range(2):
                x = right - j
                y = n - 1 - vert if ((right + 1) & 2) == 0 else vert
                if not fixed[y][x] and i < len(words) * 8:
                    dark[y][x] = (words[i >> 3] >> (7 - (i & 7))) & 1 == 1
                    i += 1
        right -= 2

    best = None
    for m, rule in enumerate(_MASKS):
        grid = [[dark[y][x] ^ (not fixed[y][x] and rule(x, y)) for x in range(n)] for y in range(n)]
        format_bits(m, grid)
        score = _penalty(grid)
        if best is None or score < best[0]:
            best = (score, grid)
    return best[1]


def _penalty(g: list[list[bool]]) -> int:
    n, score = len(g), 0
    for lines in (g, [list(c) for c in zip(*g)]):
        for row in lines:
            run = 1
            for a, b in zip(row, row[1:]):
                run = run + 1 if a == b else 1
                score += 3 if run == 5 else 1 if run > 5 else 0
    for y in range(n - 1):
        for x in range(n - 1):
            if g[y][x] == g[y][x + 1] == g[y + 1][x] == g[y + 1][x + 1]:
                score += 3
    darks = sum(map(sum, g))
    return score + 10 * (abs(darks * 20 - n * n * 10) // (n * n))


def qr_svg(text: str, scale: int = 6) -> str:
    g = qr_matrix(text)
    n, q = len(g), 4
    rects = "".join(f'<rect x="{x + q}" y="{y + q}" width="1" height="1"/>' for y in range(n) for x in range(n) if g[y][x])
    side = n + 2 * q
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {side} {side}" width="{side * scale}" height="{side * scale}" '
            f'shape-rendering="crispEdges" role="img" aria-label="QR code for {text}"><rect width="{side}" height="{side}" fill="#fff"/>'
            f'<g fill="#000">{rects}</g></svg>')
