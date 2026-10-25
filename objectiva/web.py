"""A page in the browser for running a Bath, so the engine can be used without the terminal.

    python -m objectiva web

starts a small server on this computer only (127.0.0.1) and opens the page. You type
the same lines the bath command takes, one per line ("NAME: text", "NAME>OTHER: text",
GOD or DEMON), press Run, and see what each speaker heard, every speaker's cells after
each line, and where each cell ends. Each run replays the whole conversation from
nothing, so the page holds no state of its own. Standard library only.
"""

from __future__ import annotations

import json
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

from .bath import Bath
from .dynamics import Params, classify, lambda_c
from .text import DEFAULT_LAMBDA, DEFAULT_PARAMS

PAGE = Path(__file__).with_name("web.html")
LIMITS = {"lines": 200, "gap": 1e4, "t_end": 1e4}


def parse_line(line: str) -> tuple[str, str | None, str]:
    """('GOD'|'DEMON', None, '') for a force, else (name, to or None, text)."""
    s = line.strip()
    if s.upper() in ("GOD", "DEMON"):
        return s.upper(), None, ""
    who, sep, text = s.partition(":")
    name, _, to = (w.strip() for w in who.partition(">"))
    if not sep or not name or not text.strip():
        raise ValueError(f"write each line as 'NAME: text' or 'NAME>OTHER: text', or GOD / DEMON; got {s!r}")
    return name, to or None, text.strip()


def _cells(bath: Bath) -> dict[str, list[dict]]:
    return {n: [{"attribute": a, "state": list(c.state), "verdict": repr(c.verdict), "end": classify(c.state)}
                for a, c in sp.cells.items()]
            for n, sp in bath.speakers.items()}


def run_lines(lines: list[str], params=None, lam: float = DEFAULT_LAMBDA, gap: float = 1.0,
              t_end: float = 400.0) -> dict:
    """Replay a conversation in a fresh Bath, the way the bath command does, and report every step."""
    lines = [ln for ln in lines if ln.strip()]
    if len(lines) > LIMITS["lines"]:
        raise ValueError(f"at most {LIMITS['lines']} lines at a time")
    if not 0 <= gap <= LIMITS["gap"] or not 0 <= t_end <= LIMITS["t_end"]:
        raise ValueError(f"times must be between 0 and {LIMITS['gap']:g}")
    if lam < 0:
        raise ValueError("the force lam must be 0 or more")
    p = Params(*(params or DEFAULT_PARAMS))
    parsed = [parse_line(ln) for ln in lines]
    bath = Bath(p, lam)
    steps = []
    for i, (name, to, text) in enumerate(parsed):
        if i:
            bath.live(gap)
        if name in ("GOD", "DEMON"):
            touched = bath.invoke_god() if name == "GOD" else bath.invoke_demon()
            step = {"force": name, "touched": touched}
        else:
            heard = bath.say(name, text, to)
            step = {"speaker": name, "to": to, "text": text,
                    "heard": {n: [{"text": r.text, "attribute": r.attribute, "axiom": r.axiom, "fold": r.fold,
                                   "negated": r.negated, "record": r.record} for r in trace]
                              for n, trace in heard.items()}}
        step["time"] = i * gap
        step["cells"] = _cells(bath)
        steps.append(step)
    bath.live(t_end)
    return {
        "params": {"alpha": p.alpha, "beta": p.beta, "gamma": p.gamma, "delta": p.delta, "eta": p.eta},
        "lam": lam, "lam_c": lambda_c(p), "gap": gap, "t_end": t_end,
        "steps": steps,
        "final": _cells(bath),
        "links": {a: [sorted(pair) for pair in sorted(bath.links[a], key=sorted)] for a in bath.links},
    }


def _run_request(body: dict) -> dict:
    params = body.get("params")
    if params is not None:
        params = [float(x) for x in params]
        if len(params) != 5 or any(x <= 0 for x in params):
            raise ValueError("alpha, beta, gamma, delta and eta must be five numbers above 0")
    return run_lines([str(x) for x in body.get("lines", [])], params,
                     float(body.get("lam", DEFAULT_LAMBDA)), float(body.get("gap", 1.0)),
                     float(body.get("t_end", 400.0)))


class Handler(BaseHTTPRequestHandler):
    def _send(self, code: int, body: bytes, kind: str) -> None:
        self.send_response(code)
        self.send_header("Content-Type", kind)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self) -> None:
        if self.path in ("/", "/index.html"):
            self._send(200, PAGE.read_bytes(), "text/html; charset=utf-8")
        elif self.path == "/defaults":
            self._send(200, json.dumps({"params": DEFAULT_PARAMS, "lam": DEFAULT_LAMBDA}).encode(), "application/json")
        else:
            self._send(404, b"not found", "text/plain")

    def do_POST(self) -> None:
        if self.path != "/run":
            self._send(404, b"not found", "text/plain")
            return
        try:
            size = int(self.headers.get("Content-Length", 0))
            out = _run_request(json.loads(self.rfile.read(min(size, 1_000_000)) or b"{}"))
            self._send(200, json.dumps(out).encode(), "application/json")
        except (ValueError, TypeError, KeyError) as e:
            self._send(400, json.dumps({"error": str(e)}).encode(), "application/json")

    def log_message(self, *args) -> None:  # keep the window quiet
        pass


def serve(port: int = 8765, open_browser: bool = True) -> None:
    for p in [port, *range(port + 1, port + 20), 0]:
        try:
            server = ThreadingHTTPServer(("127.0.0.1", p), Handler)
            break
        except OSError:
            continue
    url = f"http://127.0.0.1:{server.server_address[1]}/"
    print(f"The Objectiva is running at {url}")
    print("Leave this window open while you use the page. Close it (or press Ctrl+C) to stop.")
    if open_browser:
        webbrowser.open(url)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()
