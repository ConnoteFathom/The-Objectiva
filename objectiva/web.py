"""A page in the browser for running a Bath, so the engine can be used without the terminal.

    python -m objectiva web

starts a small server on this computer only (127.0.0.1) and opens the page. You type
the same lines the bath command takes, one per line ("NAME: text", "NAME>OTHER: text",
GOD or DEMON), press Run (or Play, to watch it unfold in time), and see what each speaker heard, every speaker's cells after
each line, and where each cell ends. The force can be a number or one of the shapes the
command line takes (ramp, fade, pulse, sine, steps), picked from a list and filled in field
by field. Words typed under Rivals compete as self-descriptions for every speaker. Ready-made scenarios
(scenarios.py) fill everything in at once, and your own are saved in the browser or to a file. Each run replays the whole conversation from
nothing, so the page holds no state of its own. Standard library only.

When phone access is turned on (the page's Phone button, phone.py), a second server answers
phones on the home network, each paired once with a code shown here.
"""

from __future__ import annotations

import functools
import hashlib
import json
import math
import os
import threading
import time
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

from .bath import Bath, SharedHoldUnderflowError
from .batch import TEMPLATE, parse_csv, run_batch
from .dynamics import KAPPA, KAPPA_R, OMEGA, RHO, Params, lambda_c
from .ingest import parse_transcript, to_lines
from .threads import read_link, read_saved
from .works import parse_script, parse_song
from .force import Constant, Piecewise, Schedule, parse
from .lexomorph import parse_rivals
from .observe import agreement
from .scenarios import SCENARIOS
from . import concepts
from .sweep import VARIABLES, sweep
from .text import DEFAULT_LAMBDA, DEFAULT_PARAMS
from . import caption, marker, objective, phone, pieces, predict, proofmap, talk, talks, update

PAGE_DIR = Path(__file__).with_name("page")
# The page's script, in the order it runs: each file is one part of the page, joined into one script when served.
SCRIPTS = ("base.js", "steps.js", "pieces.js", "advanced.js", "help.js", "examples.js", "updates.js",
           "phone.js", "talk.js", "captions.js", "judge.js", "start.js")
# this version of the code, so a phone that loaded an older page can tell the laptop has updated
BUILD = hashlib.sha256(b"".join(f.read_bytes() for f in sorted(Path(__file__).parent.glob("*.py")) + sorted(f for f in PAGE_DIR.iterdir() if f.is_file()))).hexdigest()[:12]


def page() -> bytes:
    """The page as one document: index.html with style.css and the scripts put in where it links them."""
    html = (PAGE_DIR / "index.html").read_text(encoding="utf-8")
    css = (PAGE_DIR / "style.css").read_text(encoding="utf-8")
    js = "".join((PAGE_DIR / name).read_text(encoding="utf-8") for name in SCRIPTS)
    html = html.replace('<link rel="stylesheet" href="style.css">', f"<style>\n{css}</style>", 1)
    return html.replace('<script src="app.js"></script>', f"<script>\n{js}</script>", 1).encode("utf-8")


_store = threading.Lock()  # the laptop and a phone may both save pieces at once
LIMITS = {"lines": 200, "gap": 1e4, "t_end": 1e4, "levels": 50}
FRAMES = {"per_gap": 12, "tail": 60}  # playback moments between two lines, and after the last one

# The fields of each force shape on the page, in the order the command line takes them.
SHAPES = {
    "constant": ("lam",),
    "ramp": ("start", "end", "t0", "t1"),
    "fade": ("start", "end", "tau"),
    "pulse": ("base", "peak", "at", "width", "period"),
    "sine": ("mean", "amp", "omega"),
    "steps": (),
}


def _num(x, what: str) -> float:
    try:
        v = float(x)
    except (TypeError, ValueError):
        raise ValueError(f"{what} needs a number") from None
    if not math.isfinite(v):
        raise ValueError(f"{what} needs a number")
    return v


def force_spec(force) -> str:
    """The command-line spelling of a force from the page: a number, a spec string, or
    {"shape": "ramp", "start": .., "end": .., "t0": .., "t1": ..}; steps take "levels": [[t, lam], ...]
    and a pulse with no "period" (or an empty one) happens once."""
    if isinstance(force, str) and ":" in force:
        return force.strip()
    if isinstance(force, (int, float, str)) and not isinstance(force, bool):
        return format(_num(force, "the force λ"), "g")
    if not isinstance(force, dict):
        raise ValueError("the force must be a number or a shape")
    shape = str(force.get("shape", "constant")).lower()
    if shape not in SHAPES:
        raise ValueError(f"unknown force shape {shape!r}; pick one of {', '.join(SHAPES)}")
    if shape == "steps":
        levels = force.get("levels") or []
        if not isinstance(levels, list) or not 1 <= len(levels) <= LIMITS["levels"]:
            raise ValueError(f"steps need between 1 and {LIMITS['levels']} levels")
        rows = [(_num(r[0], "each step's time"), _num(r[1], "each step's force")) for r in levels]
        if any(b[0] < a[0] for a, b in zip(rows, rows[1:])):
            raise ValueError("the step times must go up from one row to the next")
        return "steps:" + ";".join(f"{t:g},{lam:g}" for t, lam in rows)
    names = list(SHAPES[shape])
    if shape == "pulse" and force.get("period") in (None, ""):
        names.pop()
    vals = [_num(force.get(n), f"the {shape} field {n!r}") for n in names]
    if shape == "constant":
        return format(vals[0], "g")
    return f"{shape}:" + ",".join(format(v, "g") for v in vals)


def read_force(spec: str) -> float | Schedule:
    """A force from its spelling, as a plain number when it is constant (so a run is the same as before)."""
    try:
        sch = parse(spec)
    except (ValueError, TypeError) as e:
        raise ValueError(f"cannot use this force: {e}") from None
    if isinstance(sch, Constant):
        return sch.lam
    return sch


def curve(lam: float | Schedule, horizon: float, n: int = 240) -> list[list[float]]:
    """lam(t) sampled on [0, horizon] for the page's picture, with both sides of every jump."""
    if not isinstance(lam, Schedule):
        return [[0.0, lam], [horizon, lam]]
    ts = {horizon * i / n for i in range(n + 1)}
    if isinstance(lam, Piecewise):
        reps = range(int(horizon // lam.period) + 1) if lam.period else [0]
        for k in reps:
            for t, _ in lam.knots:
                t += k * (lam.period or 0)
                if 0 <= t <= horizon:
                    ts.update((t, max(0.0, t - 1e-9 * max(1.0, horizon))))
    return [[t, lam(t)] for t in sorted(ts)]


def force_info(lam: float | Schedule, horizon: float, p: Params, spec: str | None = None) -> dict:
    if isinstance(lam, Schedule):
        lo, hi = lam.bounds(0.0, horizon)
        label = repr(lam)
    else:
        lo = hi = lam
        label = f"constant {lam:g}"
    return {"spec": spec, "label": label,
            "lo": lo, "hi": hi, "lam_c": lambda_c(p), "horizon": horizon, "curve": curve(lam, horizon)}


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
    out = {}
    for n, sp in bath.speakers.items():
        ends = sp.outcomes()
        out[n] = [{"attribute": a, "state": list(c.state), "verdict": repr(c.verdict), "end": ends[a]}
                  for a, c in sp.cells.items()]
    return out


def _gap_times(gap: float) -> list[float]:
    """Moments between two lines for playback; the last is just before the next line lands."""
    n = FRAMES["per_gap"] if gap > 0 else 0
    return [gap * k / n for k in range(1, n + 1)]


def _tail_times(t_end: float) -> list[float]:
    """Moments after the last line, close together at first and further apart later, so
    playback shows the settling and then fast-forwards to the end."""
    m = FRAMES["tail"] if t_end > 0 else 0
    return [t_end * (k / m) ** 2 for k in range(1, m + 1)]


def _frame(t: float, step: int, bath: Bath, seen=None, k: int | None = None, tail: bool = False) -> dict:
    """One moment of playback: the time, the last line said, and every cell as [C, E, A, end],
    in the same order as the cells of that line's step."""
    states = {}
    for n, sp in bath.speakers.items():
        now = {a: seen[n][a][k] if seen is not None else c.state for a, c in sp.cells.items()}
        ends = sp.outcomes(now)
        states[n] = [[round(x, 5) for x in st] + [ends[a]] for a, st in now.items()]
    out = {"t": t, "step": step, "states": states}
    if tail:
        out["tail"] = True
    return out


def _watch(bath: Bath, duration: float, at: list[float], t0: float, step: int, frames: list | None, tail=False) -> None:
    try:
        if frames is None:  # no playback wanted: just let the room run on
            bath.live(duration)
            return
        seen = bath.live(duration, at)
    except SharedHoldUnderflowError as e:
        # The app replays the input, rather than retaining a live Bath.
        # Give the app's own recovery path, not the Python API instruction.
        raise ValueError(
            f"{e.reason} In the app, set shared hold κᵣ to 0 under More → Advanced → Constants "
            "and press Predict again. This replays the same lines with restoration disabled "
            "from the beginning; it does not continue the old run."
        ) from e
    frames.extend(_frame(t0 + t, step, bath, seen, k, tail) for k, t in enumerate(at))


def run_lines(lines: list[str], params=None, lam: float | Schedule = DEFAULT_LAMBDA, gap: float = 1.0,
              t_end: float = 400.0, rivals: list[list[str]] | None = None, kappa: float = KAPPA,
              rho: float = RHO, playback: bool = True, shared_not: bool = False,
              omega: float = OMEGA, kappa_r: float = KAPPA_R) -> dict:
    """Replay a conversation in a fresh Bath, the way the bath command does, and report every step.

    "frames" is the same run as a sequence of moments, for the page's Play button: one right
    after each line, a few between lines, and more after the last line as everything settles.

    A changing force is read on the conversation's clock: t = 0 at the first line, `gap` between lines.
    playback=False leaves "frames" empty, for sweeps that only need the steps and the end."""
    lines = [ln for ln in lines if ln.strip()]
    if len(lines) > LIMITS["lines"]:
        raise ValueError(f"at most {LIMITS['lines']} lines at a time")
    if not 0 <= gap <= LIMITS["gap"] or not 0 <= t_end <= LIMITS["t_end"]:
        raise ValueError(f"times must be between 0 and {LIMITS['gap']:g}")
    if not isinstance(lam, Schedule) and not lam >= 0:
        raise ValueError("the force lam must be 0 or more")
    p = Params(*(params or DEFAULT_PARAMS))
    parsed = [parse_line(ln) for ln in lines]
    if not 0 <= kappa <= 100:
        raise ValueError("the rivalry strength κ must be between 0 and 100")
    if not 0 <= rho <= 1000:
        raise ValueError("the rehearsal strength ρ must be between 0 and 1000")
    if not 0 <= omega <= 1000:
        raise ValueError("the “we” coupling ω must be between 0 and 1000")
    if not 0 <= kappa_r <= 1000:
        raise ValueError("the shared hold κᵣ must be between 0 and 1000")
    bath = Bath(p, lam, kappa=kappa, rho=rho, shared_not=shared_not, omega=omega, kappa_r=kappa_r)
    for group in rivals or []:
        bath.name_rivals(*group)
    steps, frames = [], [] if playback else None
    for i, (name, to, text) in enumerate(parsed):
        if i:
            _watch(bath, gap, _gap_times(gap), (i - 1) * gap, i - 1, frames)
        if name in ("GOD", "DEMON"):
            touched = bath.invoke_god() if name == "GOD" else bath.invoke_demon()
            step = {"force": name, "touched": touched}
        else:
            before = len(bath.let_go)
            heard = bath.say(name, text, to)
            step = {"speaker": name, "to": to, "text": text,
                    "heard": {n: [{"text": r.text, "attribute": r.attribute, "axiom": r.axiom, "fold": r.fold,
                                   "negated": r.negated, "record": r.record, "pattern": r.pattern} for r in trace]
                              for n, trace in heard.items()}}
            if len(bath.let_go) > before:  # a shared not let these go
                step["let_go"] = [{"speaker": n, "attribute": a} for n, a in bath.let_go[before:]]
        step["time"] = i * gap
        step["lam"] = lam(i * gap) if isinstance(lam, Schedule) else lam
        step["cells"] = _cells(bath)
        steps.append(step)
        if playback:
            frames.append(_frame(i * gap, i, bath))
    _watch(bath, t_end, _tail_times(t_end), max(len(parsed) - 1, 0) * gap, len(parsed) - 1, frames, tail=True)
    horizon = max(len(parsed) - 1, 0) * gap + t_end
    return {
        "params": {"alpha": p.alpha, "beta": p.beta, "gamma": p.gamma, "delta": p.delta, "eta": p.eta},
        "lam": lam if not isinstance(lam, Schedule) else None, "lam_c": lambda_c(p), "gap": gap, "t_end": t_end,
        "force": force_info(lam, horizon, p),
        "steps": steps,
        "final": _cells(bath),
        "frames": frames or [],
        "rivals": [sorted(g) for g in bath.rivals], "kappa": kappa, "rho": rho,
        "shared_not": shared_not, "omega": omega, "kappa_r": kappa_r,
        "links": {a: [sorted(pair) for pair in sorted(bath.links[a], key=sorted)] for a in bath.links},
    }


def _params(body: dict):
    params = body.get("params")
    if params is not None:
        params = [float(x) for x in params]
        if len(params) != 5 or any(not x > 0 for x in params):
            raise ValueError("alpha, beta, gamma, delta and eta must be five numbers above 0")
    return params


def _spec(body: dict) -> str:
    # "force" (a number or a shape) is what the page sends; a bare "lam" number still works
    return force_spec(body["force"] if body.get("force") is not None else body.get("lam", DEFAULT_LAMBDA))


def _run_request(body: dict, playback: bool = True) -> dict:
    spec = _spec(body)
    out = run_lines([str(x) for x in body.get("lines", [])], _params(body), read_force(spec),
                    float(body.get("gap", 1.0)), float(body.get("t_end", 400.0)),
                    parse_rivals(str(body.get("rivals") or "")), _num(body.get("kappa", KAPPA), "the rivalry strength κ"),
                    _num(body.get("rho", RHO), "the rehearsal strength ρ"), playback, bool(body.get("shared_not")),
                    _num(body.get("omega", OMEGA), "the “we” coupling ω"),
                    _num(body.get("kappa_r", KAPPA_R), "the shared hold κᵣ"))
    out["force"]["spec"] = spec
    if body.get("observed"):
        out["agreement"] = agreement(out["final"], body["observed"])
    return out


def _sweep_request(body: dict) -> dict:
    """The /run request in "run", varied over one setting: {"run": {..}, "vary": "lam", "from": .., "to": ..,
    "steps": 21, "log": false}."""
    base = body.get("run")
    if not isinstance(base, dict):
        raise ValueError("a sweep needs the conversation and settings to run")
    _run_request(base, playback=False)  # a readable error now, rather than one per value
    return sweep(lambda b: _run_request(b, playback=False), base, str(body.get("vary", "")),
                 _num(body.get("from"), "the sweep's start"), _num(body.get("to"), "the sweep's end"),
                 int(_num(body.get("steps", 21), "the number of steps")), bool(body.get("log")),
                 int(_num(body.get("refine", 6), "the refinement")))


def _batch_request(body: dict) -> dict:
    """Many conversations with the page's settings in "run": from a spreadsheet ("csv": its text)
    or already split up ("conversations": [{"id", "lines", "observed", "force"?, "rivals"?, "settings"?}])."""
    base = body.get("run")
    if not isinstance(base, dict):
        raise ValueError("a batch needs the settings to run with")
    if body.get("csv") is not None:
        convs = parse_csv(str(body["csv"]))
    else:
        convs = body.get("conversations")
        if not isinstance(convs, list) or not convs:
            raise ValueError("a batch needs a spreadsheet or a list of conversations")
        convs = [{"id": str(c.get("id") or f"#{i + 1}"), "lines": [str(x) for x in c.get("lines") or []],
                  "observed": c.get("observed") or {}, "force": c.get("force"), "rivals": c.get("rivals"),
                  "settings": {k: v for k, v in (c.get("settings") or {}).items() if k in ("gap", "t_end", "params", "kappa", "rho", "omega", "kappa_r", "shared_not")},
                  "problems": []} for i, c in enumerate(convs[:500])]
    out = run_batch(lambda b: _run_request(b, playback=False), base, convs)
    # what was read, so the page can open any one conversation on its own
    out["inputs"] = [{k: c[k] for k in ("id", "lines", "observed", "force", "rivals", "settings") if c.get(k)} for c in convs]
    return out


def _ingest_request(body: dict) -> dict:
    """A real conversation turned into lines, each with the text it came from: from a Reddit or Hacker News
    link ("url", threads.py) or pasted text ("text": one "Name: text" per turn). With "as_text" a thread comes back
as that pasted form instead ("text"), so it can be read and edited like any conversation. With "kind" "song" the text is a
song or poem ("speaker", "listener", "repeats"), and with "script" a play, screenplay or interview."""
    if body.get("url") or body.get("saved"):
        thread = read_link(str(body["url"])) if body.get("url") else read_saved(str(body["saved"]), str(body.get("name") or "a saved file"))
        if not thread["turns"]:
            raise ValueError("that thread has no comments to read")
        if body.get("as_text"):  # the turns as a "Name>To: text" conversation, to read like pasted talk
            text = "\n".join(f"{t['speaker']}{'>' + t['to'] if t.get('to') else ''}: {' '.join(t['text'].split())}" for t in thread["turns"])
            return {"text": text, "turns": len(thread["turns"]), **{k: thread[k] for k in ("title", "source", "skipped", "not_loaded")}}
        return {**to_lines(thread["turns"]), **{k: thread[k] for k in ("title", "source", "skipped", "not_loaded")}}
    text = str(body.get("text") or "")
    if len(text) > 2_000_000:
        raise ValueError("that conversation is too long; split it up")
    kind = body.get("kind") or "chat"
    if kind == "song":  # a song or poem (works.py): one voice, verses as turns
        song = parse_song(text, str(body.get("speaker") or ""), str(body.get("listener") or ""), bool(body.get("repeats")))
        listener = song["turns"][0]["to"]
        return {**to_lines(song["turns"], [listener], loose=True), "stanzas": song["stanzas"], "repeats_skipped": song["repeats_skipped"]}
    if kind == "script":  # a play, screenplay or interview (works.py)
        return to_lines(parse_script(text), loose=True)
    return to_lines(parse_transcript(text))


def _force_request(body: dict) -> dict:
    """The force on its own, for the picture under the shape picker before anything is run."""
    horizon = _num(body.get("horizon", 400.0), "the time span")
    if not 0 < horizon <= 2 * LIMITS["t_end"] + LIMITS["lines"] * LIMITS["gap"]:
        raise ValueError("the time span is out of range")
    params = _params(body)
    spec = _spec(body)
    return force_info(read_force(spec), horizon, Params(*(params or DEFAULT_PARAMS)), spec)


def _update_request(handler, action: str, body: dict) -> dict:
    """Check for, download ahead of time, or install, a new version from GitHub (update.py), or save the key it needs."""
    try:
        if action == "key":
            update.save_key(str(body.get("key", "")))
            return {"saved": True, **update.check()}
        if action == "check":
            out = update.check(known=update.seen())
            out["looked"] = time.time()
            update.remember(out)
            return out
        if action == "seen":
            return update.seen()
        if action == "download":
            return update.download()
        if action == "apply":
            out = update.apply()
            if os.environ.get("OBJECTIVA_SUPERVISED"):
                out["restarting"] = True
                handler.server.restart = True
                threading.Timer(0.5, handler.server.shutdown).start()  # after this answer has gone out
            return out
    except update.NeedsKey as e:
        return {"needs_key": True, "error": str(e), "steps": update.KEY_STEPS, "git": (update.ROOT / ".git").exists()}
    raise ValueError("unknown update action")


def _pieces_request(action: str, body: dict) -> dict:
    """My pieces (pieces.py): "list", "save" ({"piece"}), "delete" ({"name"}), "seen" ({"name"}: its answers were shown) or "auto" ({"name", "auto"}: the second coder's marks)."""
    if action == "seen":
        out = pieces.mark_seen(str(body.get("name") or ""))
    elif action == "auto":
        out = pieces.set_auto(str(body.get("name") or ""), body.get("auto"))
    elif action == "save":
        out = pieces.save(body.get("piece"))
    elif action == "delete":
        out = pieces.delete(str(body.get("name") or ""))
    elif action == "list":
        out = pieces.load()
    else:
        raise ValueError("unknown pieces action")
    return {"pieces": out, "file": str(pieces.path())}


def _talks_request(action: str, body: dict, on_phone: bool = False) -> dict:
    """Talks saved as files in a folder (talks.py): "list", "save" ({"talk", "replace"?}), "open" ({"file"}), "delete" ({"file"}),
    "folder" ({"path"}: move the folder) or "choose" (the computer's folder picker). A phone cannot move the folder."""
    if action in ("folder", "choose") and on_phone:
        raise ValueError("the folder can only be changed on the laptop")
    out: dict = {}
    if action == "save":
        out = talks.save(body.get("talk"), bool(body.get("replace")))
    elif action == "open":
        out = {"talk": talks.load(str(body.get("file") or ""))}
    elif action == "delete":
        talks.delete(str(body.get("file") or ""))
    elif action == "folder":
        talks.set_folder(str(body.get("path") or ""))
    elif action == "choose":
        out = {"picked": talks.choose_folder() is not None}
    elif action != "list":
        raise ValueError("unknown talks action")
    return {**out, "folder": str(talks.folder()), "talks": talks.listing()}


def _predict_request(body: dict) -> dict:
    """Theory checks (predict.py): three testable predictions checked against the marks in My pieces,
    each piece run with its saved settings ("run": the page's settings for anything a piece does not keep)."""
    base = body.get("run") if isinstance(body.get("run"), dict) else {}
    return predict.check_pieces(lambda b: _run_request(b, playback=False), base, pieces.load())


def _marker_request(action: str, body: dict) -> dict:
    """The second coder (marker.py): "mark" ({"run": the /run request, "text"}). It is told the cells, never the engine's ends."""
    if action != "mark":
        raise ValueError("unknown marker action")
    run = body.get("run")
    if not isinstance(run, dict):
        raise ValueError("there are no words to mark")
    out = _run_request(run, playback=False)
    cells = [(n, c["attribute"]) for n, cs in out["final"].items() for c in cs]
    if not cells:
        raise ValueError("these words make no self-descriptions to mark")
    return marker.mark(cells, out["steps"], str(body.get("text") or ""), out["rivals"])


MANIFEST = {"name": "The Objectiva", "short_name": "Objectiva", "start_url": "/", "scope": "/", "display": "standalone",
            "background_color": "#ffffff", "theme_color": "#4353c4",
            "icons": [{"src": "/icon-192.png", "sizes": "192x192", "type": "image/png"},
                      {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png"}]}
PAIR_PAGE = PAGE_DIR / "pair.html"


@functools.lru_cache(maxsize=None)
def _icon(size: int) -> bytes:
    from .app import icon_png
    return icon_png(size)


_phone_server: ThreadingHTTPServer | None = None
_phone_error: str | None = None


def phone_start() -> None:
    """Start answering paired phones on the home network (phone.py), if it is not already."""
    global _phone_server, _phone_error
    if _phone_server is not None:
        return
    port = phone.load()["port"]
    try:
        _phone_server = ThreadingHTTPServer(("0.0.0.0", port), PhoneHandler)
    except OSError:
        _phone_error = f"port {port} is busy, so the phone cannot connect; close other Objectiva windows and try again"
        return
    _phone_error = None
    threading.Thread(target=_phone_server.serve_forever, daemon=True).start()


def phone_stop() -> None:
    global _phone_server
    if _phone_server is not None:
        server, _phone_server = _phone_server, None
        server.shutdown()
        server.server_close()


def _phone_request(action: str, body: dict) -> dict:
    """The laptop's Phone dialog: "status", "on", "off", "code" (a new pairing code), "forget" ({"id"}, or every phone)."""
    if action == "on":
        phone.set_on(True)
        phone_start()
    elif action == "off":
        phone.set_on(False)
        phone_stop()
    elif action == "code":
        phone.new_code()
    elif action == "forget":
        phone.forget(body.get("id"))
    elif action == "forget-idle":
        phone.forget_idle()
    elif action != "status":
        raise ValueError("unknown phone action")
    d = phone.load()
    ip = phone.lan_address()
    url = f"http://{ip}:{_phone_server.server_address[1]}/" if ip and _phone_server else None
    return {"on": d["on"], "running": _phone_server is not None, "url": url,
            "error": _phone_error if d["on"] else None,
            "no_network": d["on"] and _phone_server is not None and not ip,
            "code": phone.code() if url else None, "qr": phone.qr_svg(url) if url else None,
            "phones": [{"id": p.get("id"), "name": p.get("name", "Phone"), "quiet": round(phone.quiet_for(p))} for p in phone.connected(d)],
            "idle": len(d["phones"]) - len(phone.connected(d))}


class Handler(BaseHTTPRequestHandler):
    phone = False  # PhoneHandler: a paired phone on the home network

    def _write_ok(self) -> bool:
        # only this page may ask, since these write files: a page from elsewhere can neither send this header nor pass the host check
        host = (self.headers.get("Host") or "").rsplit(":", 1)[0]
        return self.headers.get("X-Objectiva") == "1" and host in ("127.0.0.1", "localhost")

    def _send(self, code: int, body: bytes, kind: str) -> None:
        self.send_response(code)
        self.send_header("Content-Type", kind)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self) -> None:
        if self.path in ("/", "/index.html"):
            self._send(200, page(), "text/html; charset=utf-8")
        elif self.path == "/manifest.webmanifest":
            self._send(200, json.dumps(MANIFEST).encode(), "application/manifest+json")
        elif self.path in ("/icon-192.png", "/icon-512.png"):
            self._send(200, _icon(int(self.path[6:9])), "image/png")
        elif self.path == "/sw.js":  # lets Chrome install the page as an app; it passes every request straight through
            self._send(200, b'self.addEventListener("fetch", () => {});', "text/javascript")
        elif self.path == "/defaults":
            self._send(200, json.dumps({"build": BUILD, "phone": self.phone, "params": DEFAULT_PARAMS, "lam": DEFAULT_LAMBDA, "kappa": KAPPA, "rho": RHO, "omega": OMEGA, "kappa_r": KAPPA_R, "sweep": VARIABLES,
                                                 "version": update.installed() and {k: update.installed().get(k) for k in ("sha", "date", "message")},
                                                 "app": bool(os.environ.get("OBJECTIVA_SUPERVISED"))}).encode(), "application/json")
        elif self.path == "/batch-template.csv":
            self._send(200, TEMPLATE.encode(), "text/csv; charset=utf-8")
        elif self.path == "/scenarios":
            self._send(200, json.dumps(SCENARIOS).encode(), "application/json")
        elif self.path == "/proofs":  # the proof map: every Lean statement and what it uses
            self._send(200, (PAGE_DIR / "proofs.html").read_bytes(), "text/html; charset=utf-8")
        elif self.path == "/proofs.json":
            self._send(200, json.dumps(proofmap.cached(), ensure_ascii=False).encode("utf-8"), "application/json")
        elif self.path == "/concepts":
            self._send(200, json.dumps({"groups": concepts.GROUPS, "entries": concepts.ENTRIES}).encode(), "application/json")
        else:
            self._send(404, b"not found", "text/plain")

    def do_POST(self) -> None:
        if self.path.startswith(("/update/", "/pieces/", "/marker/", "/phone/", "/talks/")):
            if not self._write_ok():
                self._send(403, b"forbidden", "text/plain")
                return
            try:
                size = int(self.headers.get("Content-Length", 0))
                if self.path.startswith("/pieces/"):
                    with _store:
                        out = _pieces_request(self.path[len("/pieces/"):], json.loads(self.rfile.read(min(size, 4_000_000)) or b"{}"))
                elif self.path.startswith("/talks/"):
                    action = self.path[len("/talks/"):]
                    body = json.loads(self.rfile.read(min(size, 4_000_000)) or b"{}")
                    if action == "choose":  # the picker waits on the person, so nothing else waits on it
                        out = _talks_request(action, body, self.phone)
                    else:
                        with _store:
                            out = _talks_request(action, body, self.phone)
                elif self.path.startswith("/marker/"):
                    out = _marker_request(self.path[len("/marker/"):], json.loads(self.rfile.read(min(size, 4_000_000)) or b"{}"))
                elif self.path.startswith("/phone/"):
                    out = _phone_request(self.path[len("/phone/"):], json.loads(self.rfile.read(min(size, 10_000)) or b"{}"))
                else:
                    out = _update_request(self, self.path[len("/update/"):], json.loads(self.rfile.read(min(size, 10_000)) or b"{}"))
                self._send(200, json.dumps(out).encode(), "application/json")
            except (ValueError, TypeError, KeyError, OSError) as e:
                self._send(400, json.dumps({"error": str(e)}).encode(), "application/json")
            return
        handle = {"/run": _run_request, "/force": _force_request, "/sweep": _sweep_request, "/batch": _batch_request,
                  "/ingest": _ingest_request, "/predict": _predict_request, "/caption": caption.caption_request,
                  "/judge": objective.judge_request,
                  "/talk": lambda b: talk.turn(lambda r: _run_request(r, playback=False), b)}.get(self.path)
        if handle is None:
            self._send(404, b"not found", "text/plain")
            return
        try:
            size = int(self.headers.get("Content-Length", 0))
            out = handle(json.loads(self.rfile.read(min(size, 8_000_000)) or b"{}"))
            self._send(200, json.dumps(out).encode(), "application/json")
        except (ValueError, TypeError, KeyError, AttributeError, IndexError) as e:
            self._send(400, json.dumps({"error": str(e)}).encode(), "application/json")

    def log_message(self, *args) -> None:  # keep the window quiet
        pass


class PhoneHandler(Handler):
    """The same page for a phone on the home network, once it has paired with the code on the laptop.

    A phone can do everything the page does except install updates and change phone access,
    which stay on the laptop."""
    phone = True
    OPEN = ("/manifest.webmanifest", "/icon-192.png", "/icon-512.png", "/sw.js")

    def _paired(self) -> bool:
        return phone.known(phone.cookie_key(self.headers.get("Cookie")))

    def _write_ok(self) -> bool:
        # the key is a SameSite cookie and the header cannot be sent from another site's page
        return self.headers.get("X-Objectiva") == "1" and self._paired()

    def do_GET(self) -> None:
        self.path = self.path.split("?", 1)[0]
        if self.path == "/pair":
            self._send(200, PAIR_PAGE.read_bytes(), "text/html; charset=utf-8")
        elif self.path == "/here":  # an open page checking in, so the laptop lists it as connected
            self._send(204 if self._paired() else 401, b"", "text/plain")
        elif self.path in self.OPEN or self._paired():
            super().do_GET()
        elif self.path in ("/", "/index.html"):
            self.send_response(303)
            self.send_header("Location", "/pair")
            self.send_header("Content-Length", "0")
            self.end_headers()
        else:
            self._send(401, json.dumps({"error": "pair this phone first", "pair": True}).encode(), "application/json")

    def do_POST(self) -> None:
        if self.path == "/bye":  # the page was closed
            phone.left(phone.cookie_key(self.headers.get("Cookie")))
            self._send(204, b"", "text/plain")
        elif self.path == "/pair":
            try:
                body = json.loads(self.rfile.read(min(int(self.headers.get("Content-Length", 0)), 10_000)) or b"{}")
                key = phone.pair(body.get("code", ""), body.get("name", ""))
            except (ValueError, TypeError, AttributeError) as e:
                self._send(400, json.dumps({"error": str(e)}).encode(), "application/json")
                return
            out = b'{"paired": true}'
            self.send_response(200)
            self.send_header("Set-Cookie", f"{phone.COOKIE}={key}; Max-Age=315360000; Path=/; HttpOnly; SameSite=Strict")
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(out)))
            self.end_headers()
            self.wfile.write(out)
        elif not self._paired():
            self._send(401, json.dumps({"error": "pair this phone first", "pair": True}).encode(), "application/json")
        elif self.path.startswith(("/update/", "/phone/")):
            self._send(403, json.dumps({"error": "that is only done on the laptop"}).encode(), "application/json")
        else:
            super().do_POST()


def serve(port: int = 8765, open_browser: bool = True) -> None:
    for p in [port, *range(port + 1, port + 20), 0]:
        try:
            server = ThreadingHTTPServer(("127.0.0.1", p), Handler)
            break
        except OSError:
            continue
    try:
        pieces.clear_auto()  # base mode: every start begins without the marker's marks
    except (OSError, ValueError):
        pass
    if phone.load()["on"]:
        phone_start()
    watching = threading.Event()  # set to stop the quiet look for new versions
    threading.Thread(target=update.watch, args=(watching,), daemon=True).start()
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
        watching.set()
        server.server_close()
        phone_stop()
    if getattr(server, "restart", False):
        raise SystemExit(3)  # app.py starts the new version
