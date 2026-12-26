"""Command line: python -m objectiva run ... | text "..." | speak "..." "..." | bath "A>B: ..." | batch CSV | calibrate CSV | ingest LINK/FILE | paper | web | app | update"""

from __future__ import annotations

import argparse
import math

from .certify import certify
from .dynamics import KAPPA, OMEGA, RHO, Params, classify, contradiction_entropy, equilibria, lambda_c, simulate, threshold_relation
from .force import Constant, parse


def _fmt(s) -> str:
    return "(" + ", ".join(f"{x:.4g}" for x in s) + ")"


def _force(spec: str):
    """--lam as a plain number when it is constant, so constant runs are unchanged, else a schedule."""
    try:
        force = parse(spec)
    except ValueError as err:
        raise SystemExit(f"--lam: {err}")
    return force.lam if isinstance(force, Constant) else force


def run(args: argparse.Namespace) -> None:
    p = Params(*args.params)
    s0 = tuple(args.state)
    lc = lambda_c(p)
    lam = _force(args.lam)
    force = parse(args.lam)
    print(f"parameters      alpha={p.alpha} beta={p.beta} gamma={p.gamma} delta={p.delta} eta={p.eta}")
    if isinstance(force, Constant):
        side = {-1: "below", 0: "at", 1: "above"}[threshold_relation(p, lam)]
        print(f"force           lam={lam}   critical lam_c={lc:.6g}   ({side} threshold)")
    else:
        lo, hi = force.tail(0.0)
        print(f"force           {force}   between {lo:.4g} and {hi:.4g}   critical lam_c={lc:.6g}")
    print(f"initial state   (C, E, A) = {_fmt(s0)}")

    if isinstance(force, Constant):
        print("\nequilibria")
        for e in equilibria(p, lam):
            stab = {True: "stable", False: "unstable", None: "undecided by linear test"}[e.stable]
            print(f"  {e.kind:<12} {_fmt(e.state):<28} {stab}")

    tr = simulate(p, s0, lam, args.t_end)
    end = tr.final
    print(f"\nsimulated to t={args.t_end:g}")
    print(f"  end state     {_fmt(end)}   -> {classify(end)}")
    if end[0] + end[1] > 0:
        print(f"  entropy H     {contradiction_entropy(end):.4g} bits")

    if s0[0] > 0 and (lam is force or lam > 0):
        c = certify(p, s0, lam, eps=args.eps, h=args.h, n_max=args.n_max)
        print("\ncertified (Algorithm 1)")
        print(f"  status        {c.status}")
        if c.t_cert is not None:
            print(f"  certified at  t={c.t_cert:.4g}   ({c.reason})")
        else:
            print(f"  reason        {c.reason}")
        if not math.isinf(c.t_box):
            print(f"  eps-box at    t={c.t_box:.4g}")


def text_cmd(args: argparse.Namespace) -> None:
    from .lexicon import axiom_profile
    from .text import DEFAULT_PARAMS, run_text

    params = tuple(args.params) if args.params else DEFAULT_PARAMS
    ts, outcomes = run_text(args.text, params, _force(args.lam), args.t_end)
    prof = axiom_profile(args.text)
    print("axiom words     " + "  ".join(f"{k}={v}" for k, v in prof.items()))
    print(f"parameters      {params}{'  (anchor defaults)' if not args.params else ''}   lam={args.lam}")
    print("\nclauses")
    for r in ts.trace:
        print(f"  {r.text!r:<40} {r.axiom:<10} fold {r.fold}  {r.source:<10} {'negated' if r.negated else 'affirmed':<9} -> {r.attribute or '-'}: {r.record}")
    print("\ncells")
    for o in outcomes:
        print(f"  {o.attribute:<16} verdict {o.verdict}   start {_fmt(o.start):<24} end {_fmt(o.end):<24} {o.end_state}"
              + (f"   certified {o.certified}" if o.certified else ""))


def speak_cmd(args: argparse.Namespace) -> None:
    from .lexomorph import Lexomorph
    from .text import DEFAULT_PARAMS

    lx = Lexomorph("speaker", Params(*(args.params or DEFAULT_PARAMS)), _force(args.lam), kappa=args.kappa,
                   rho=args.rho)
    for group in _rivals(args):
        lx.name_rivals(*group)
    for i, text in enumerate(args.utterances):
        if i:
            lx.live(args.gap)
            if args.rehearse:
                lx.rehearse()
        clauses = lx.say(text)
        print(f"t={lx.clock:<6g} says {text!r}   (" + ", ".join(r.axiom for r in clauses) + ")")
        for a, c in lx.cells.items():
            print(f"         {a:<16} {_fmt(c.state)}")
    lx.live(args.t_end)
    print(f"\nafter t={lx.clock:g}")
    for a, c in lx.cells.items():
        print(f"  {a:<16} verdict {c.verdict!r}   end {_fmt(c.state):<24} {lx.outcomes()[a]}")
    print("axioms spoken   " + "  ".join(f"{k}={v}" for k, v in lx.profile().items()))
    if lx.rivals:
        print("rivals          " + "; ".join(", ".join(sorted(g)) for g in lx.rivals) + f"   (kappa={lx.kappa:g})")
    if lx.self_unaware():
        print("self-unaware    " + ", ".join(lx.self_unaware()))


def _rivals(args: argparse.Namespace) -> list[list[str]]:
    from .lexomorph import parse_rivals

    try:
        return [g for text in args.rivals or [] for g in parse_rivals(text)]
    except ValueError as e:
        raise SystemExit(str(e)) from None


def bath_cmd(args: argparse.Namespace) -> None:
    from .bath import Bath
    from .text import DEFAULT_PARAMS

    bath = Bath(Params(*(args.params or DEFAULT_PARAMS)), _force(args.lam), kappa=args.kappa, rho=args.rho,
                shared_not=args.shared_not, omega=args.omega)
    for group in _rivals(args):
        bath.name_rivals(*group)
    for i, line in enumerate(args.lines):
        if i:
            bath.live(args.gap)
        if line.strip().upper() in ("GOD", "DEMON"):
            force = line.strip().upper()
            touched = bath.invoke_god() if force == "GOD" else bath.invoke_demon()
            print(f"{force} acts on the Bath")
            for n, attrs in touched.items():
                done = ("restates " if force == "GOD" else "is told it is not ") + ", ".join(attrs)
                print(f"    {n:<8} " + (done if attrs else "holds nothing to act on"))
            continue
        who, sep, text = line.partition(":")
        if not sep:
            raise SystemExit(f"write each line as 'NAME: text' or 'NAME>OTHER: text', got {line!r}")
        name, _, to = (w.strip() for w in who.partition(">"))
        before = len(bath.let_go)
        heard = bath.say(name, text.strip(), to or None)
        print(f"{name}{' to ' + to if to else ''}: {text.strip()!r}")
        for n, trace in heard.items():
            print(f"    {n:<8} hears " + ", ".join(f"{r.attribute or 'everything'} ({r.axiom}{', fold ' + str(r.fold) if r.fold else ''})" for r in trace))
        for n, a in bath.let_go[before:]:
            print(f"    {n:<8} lets go of {a} (two speakers agreed on a not)")
    bath.live(args.t_end)
    for n, sp in bath.speakers.items():
        print(f"\n{n}")
        for a, c in sp.cells.items():
            print(f"  {a:<16} verdict {c.verdict!r}   end {_fmt(c.state):<24} {sp.outcomes()[a]}")
    if bath.rivals:
        print("\nrivals: " + "; ".join(", ".join(sorted(g)) for g in bath.rivals) + f"   (kappa={bath.kappa:g})")
    for a, pairs in bath.links.items():
        print(f"\nlinked on {a}: " + ", ".join(" & ".join(sorted(p)) for p in pairs))


def calibrate_cmd(args: argparse.Namespace) -> None:
    from .calibrate import fit, load_runs, trajectory

    runs = load_runs(args.csv, args.arm)
    if not runs:
        raise SystemExit(f"no {args.arm!r} rows in {args.csv}")
    print(f"fitting {sum(len(r.t) for r in runs)} readings from {len(runs)} runs (lam = "
          + ", ".join(f"{r.lam:g}" for r in runs) + ")")
    f = fit(runs, fit_beta=args.fit_beta)
    p = f.params
    print(f"alpha={p.alpha:.4g} beta={p.beta:.4g} gamma={p.gamma:.4g} delta={p.delta:.4g} eta={p.eta:.4g} A0={f.A0:.4g}")
    print(f"predicted lam_c = {f.lambda_c:.4g}   rms error = {f.loss ** 0.5:.3f}")
    for r in runs:
        end = trajectory(p, (r.C[0], r.E[0], f.A0), r.lam, r.t)[-1]
        print(f"  lam={r.lam:<6g} data end (C, E) = ({r.C[-1]:.2f}, {r.E[-1]:.2f})   model end = ({end[0]:.2f}, {end[1]:.2f})")


def paper_cmd(args: argparse.Namespace) -> None:
    import os
    import sys

    from .paper import FULL, QUICK, report, run_all

    scale = FULL if args.full else QUICK
    jobs = args.jobs or os.cpu_count() or 1
    print(f"running the paper's numerical checks at {'full' if args.full else 'quick'} scale on {jobs} worker(s)",
          file=sys.stderr)
    checks = run_all(scale, args.seed, jobs, args.only, progress=lambda n: print(f"  {n} ...", file=sys.stderr))
    text = report(checks)
    print(text)
    if args.out:
        with open(args.out, "w", encoding="utf-8") as fh:
            fh.write(text + "\n")
    if any(c.passed is False for c in checks):
        raise SystemExit(1)


def web_cmd(args: argparse.Namespace) -> None:
    from .web import serve

    serve(args.port, not args.no_browser)


def app_cmd(args: argparse.Namespace) -> None:
    from .app import make_shortcuts, run

    if args.shortcut:
        print("made the shortcuts" if make_shortcuts() else "shortcuts can only be made on Windows")
        return
    run(args.port)


def update_cmd(args: argparse.Namespace) -> None:
    from . import update

    if args.key:
        update.save_key(args.key)
    try:
        info = update.check()
    except update.NeedsKey as e:
        raise SystemExit(f"{e}. Make one at {update.KEY_STEPS} and run: python -m objectiva update --key YOUR_KEY")
    print(f"this folder: {(info['installed'] or {}).get('date') or 'a downloaded ZIP (version not recorded)'}")
    print(f"on GitHub:   {info['latest']['date']}  {info['latest']['message']}")
    if info["git"]:
        print("this folder is a git checkout; update it with git pull")
    elif not info["available"]:
        print("already up to date")
    elif not args.check:
        try:
            out = update.apply(latest=info["latest"])
        except update.FailsChecks as e:
            raise SystemExit(f"not updated: {e}")
        print(f"updated: {len(out['written'])} file(s) written, {len(out['removed'])} removed, {out['unchanged']} unchanged")


def ingest_cmd(args: argparse.Namespace) -> None:
    import pathlib
    import re

    from .batch import coding_sheet
    from .ingest import parse_transcript, to_lines
    from .threads import read_link, read_saved
    from .web import _run_request
    from .works import parse_script, parse_song

    convs = []
    for i, src in enumerate(args.sources, start=1):
        if re.match(r"(https?://)?([\w-]+\.)*(reddit\.com|news\.ycombinator\.com)/", src):
            thread = read_link(src)
            got, name = to_lines(thread["turns"]), thread["title"]
        elif src.lower().endswith(".json"):  # a thread saved from the browser
            thread = read_saved(pathlib.Path(src).read_text(encoding="utf-8-sig"), src)
            got, name = to_lines(thread["turns"]), thread["title"]
        elif args.kind == "song":
            song = parse_song(pathlib.Path(src).read_text(encoding="utf-8-sig"), args.speaker, args.listener, args.repeats)
            got, name = to_lines(song["turns"], [song["turns"][0]["to"]], loose=True), pathlib.Path(src).stem
        elif args.kind == "script":
            got, name = to_lines(parse_script(pathlib.Path(src).read_text(encoding="utf-8-sig")), loose=True), pathlib.Path(src).stem
        else:
            got, name = to_lines(parse_transcript(pathlib.Path(src).read_text(encoding="utf-8-sig"))), pathlib.Path(src).stem
        cid = re.sub(r"[^a-z0-9]+", "-", name.lower()).strip("-")[:40] or f"c{i}"
        while any(c["id"] == cid for c in convs):
            cid += "+"
        lines = [x["line"] for x in got["lines"]]
        print(f"{cid}: {got['turns']} turns, {len(lines)} lines" + (f" ({'; '.join(got['problems'])})" if got["problems"] else ""))
        if not args.sheet:
            for x in got["lines"]:
                print(f"  {x['line']:<50}  <- {x['source']}")
            for x in got.get("left_out", []):
                print(f"  {'(left out)':<50}  <- {x['source']}")
        if lines:
            convs.append({"id": cid, "lines": lines, "source": src})
    if args.sheet:
        if not convs:
            raise SystemExit("no lines found, so no sheet was written")
        pathlib.Path(args.sheet).write_text(coding_sheet(lambda b: _run_request(b, playback=False), {}, convs), encoding="utf-8")
        print(f"wrote {args.sheet}: {len(convs)} conversation(s), ready to code")


def batch_cmd(args: argparse.Namespace) -> None:
    from .batch import TEMPLATE, cells_csv, parse_csv
    from .web import _batch_request

    if args.template:
        with open(args.csv, "w", encoding="utf-8", newline="") as fh:
            fh.write(TEMPLATE)
        print(f"wrote a template spreadsheet to {args.csv}")
        return
    with open(args.csv, encoding="utf-8-sig", newline="") as fh:
        text = fh.read()
    base = {"force": args.lam, "gap": args.gap, "t_end": args.t_end, "kappa": args.kappa, "rho": args.rho,
            "shared_not": args.shared_not, "omega": args.omega}
    if args.params:
        base["params"] = list(args.params)
    try:
        parse_csv(text)  # a readable error before any run
        out = _batch_request({"run": base, "csv": text})
    except ValueError as err:
        raise SystemExit(f"{args.csv}: {err}")
    print(f"{'conversation':<16} {'lines':>5} {'cells':>5} {'observed':>8} {'match':>6}")
    for c in out["conversations"]:
        rate = "" if c["rate"] is None else f"{c['rate']:.0%}"
        print(f"{c['id']:<16} {c['lines']:>5} {c['cells']:>5} {c['observed']:>8} {rate:>6}")
        for p in c["problems"]:
            print(f"  ! {p}")
    pooled = out["pooled"]
    if pooled["n"]:
        kappa = "n/a" if pooled["kappa"] is None else f"{pooled['kappa']:.3f}"
        print(f"\nall observed cells: {pooled['matched']} of {pooled['n']} match ({pooled['rate']:.1%}), Cohen's kappa {kappa}")
    else:
        print("\nno observations to score")
    if args.out:
        with open(args.out, "w", encoding="utf-8", newline="") as fh:
            fh.write(cells_csv(out))
        print(f"every cell written to {args.out}")


CONVERSATION_FORCE = ("external force (withdrawal strength): a number, or one that changes over the conversation's "
                      "time, the same shapes as `run --lam` (ramp:..., fade:..., pulse:..., sine:..., steps:...)")


def main() -> None:
    ap = argparse.ArgumentParser(prog="objectiva", description="Exonegalysis engine")
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run", help="analyze, simulate and certify one trajectory")
    r.add_argument("--params", nargs=5, type=float, metavar=("ALPHA", "BETA", "GAMMA", "DELTA", "ETA"), required=True)
    r.add_argument("--lam", required=True, metavar="FORCE",
                   help="external force: a number for a constant force, or one that changes over time: "
                        "ramp:START,END,T0,T1 | fade:START,END,TAU | pulse:BASE,PEAK,AT,WIDTH[,PERIOD] | "
                        "sine:MEAN,AMP,OMEGA | steps:T,LAM;T,LAM;...")
    r.add_argument("--state", nargs=3, type=float, metavar=("C", "E", "A"), required=True)
    r.add_argument("--t-end", type=float, default=400.0)
    r.add_argument("--eps", type=float, default=1e-3)
    r.add_argument("--h", type=float, default=1e-3)
    r.add_argument("--n-max", type=int, default=200_000)
    tx = sub.add_parser("text", help="read a text into cells and run each one")
    tx.add_argument("text")
    tx.add_argument("--params", nargs=5, type=float, metavar=("ALPHA", "BETA", "GAMMA", "DELTA", "ETA"))
    tx.add_argument("--lam", default="0.01", metavar="FORCE", help=CONVERSATION_FORCE)
    tx.add_argument("--t-end", type=float, default=400.0)
    sp = sub.add_parser("speak", help="one speaker says several texts in turn and hears them")
    sp.add_argument("utterances", nargs="+")
    sp.add_argument("--params", nargs=5, type=float, metavar=("ALPHA", "BETA", "GAMMA", "DELTA", "ETA"))
    sp.add_argument("--lam", default="0.01", metavar="FORCE", help=CONVERSATION_FORCE)
    sp.add_argument("--gap", type=float, default=1.0, help="time that passes between utterances")
    sp.add_argument("--rehearse", action="store_true", help="restate held self-descriptions between utterances")
    sp.add_argument("--rivals", action="append", metavar="WORDS",
                    help="words that compete as self-descriptions, e.g. 'kind, calm' (repeat for more groups)")
    sp.add_argument("--kappa", type=float, default=KAPPA, help="rivalry strength (above 1: winner takes all)")
    sp.add_argument("--rho", type=float, default=RHO,
                    help="rehearsal strength: how fast holding a self-description wears the rating down (0 = paper)")
    sp.add_argument("--t-end", type=float, default=400.0, help="time to run after the last utterance")
    bt = sub.add_parser("bath", help="several speakers talk in one room")
    bt.add_argument("lines", nargs="+", help="'NAME: text' to the room, 'NAME>OTHER: text' to one speaker, or GOD / DEMON")
    bt.add_argument("--params", nargs=5, type=float, metavar=("ALPHA", "BETA", "GAMMA", "DELTA", "ETA"))
    bt.add_argument("--lam", default="0.01", metavar="FORCE", help=CONVERSATION_FORCE)
    bt.add_argument("--gap", type=float, default=1.0, help="time that passes between lines")
    bt.add_argument("--t-end", type=float, default=400.0, help="time to run after the last line")
    bt.add_argument("--rivals", action="append", metavar="WORDS",
                    help="words that compete as self-descriptions, e.g. 'kind, calm' (repeat for more groups)")
    bt.add_argument("--kappa", type=float, default=KAPPA, help="rivalry strength (above 1: winner takes all)")
    bt.add_argument("--rho", type=float, default=RHO,
                    help="rehearsal strength: how fast holding a self-description wears the rating down (0 = paper)")
    bt.add_argument("--shared-not", action="store_true",
                    help="two speakers agreeing on a 'not' about someone make that person let go of the word")
    bt.add_argument("--omega", type=float, default=OMEGA,
                    help="'we' coupling: speakers linked by 'we' share wholeness on the word (0 = paper)")
    bc = sub.add_parser("batch", help="run every conversation in a spreadsheet and score them against observations")
    bc.add_argument("csv", help="the spreadsheet (CSV): conversation, line, speaker, attribute, observed[, force, rivals]")
    bc.add_argument("--out", help="write every cell, with its observed end, to this CSV file")
    bc.add_argument("--template", action="store_true", help="write an example spreadsheet to CSV instead of reading it")
    bc.add_argument("--params", nargs=5, type=float, metavar=("ALPHA", "BETA", "GAMMA", "DELTA", "ETA"))
    bc.add_argument("--lam", default="0.01", metavar="FORCE", help=CONVERSATION_FORCE + "; a 'force' column wins")
    bc.add_argument("--gap", type=float, default=1.0, help="time that passes between lines")
    bc.add_argument("--t-end", type=float, default=400.0, help="time to run after the last line")
    bc.add_argument("--kappa", type=float, default=KAPPA, help="rivalry strength (above 1: winner takes all)")
    bc.add_argument("--rho", type=float, default=RHO, help="rehearsal strength (0 = paper)")
    bc.add_argument("--shared-not", action="store_true",
                    help="two speakers agreeing on a 'not' about someone make that person let go of the word")
    bc.add_argument("--omega", type=float, default=OMEGA, help="'we' coupling strength (0 = paper)")
    cb = sub.add_parser("calibrate", help="fit alpha..eta to measured (lam, t, C, E) readings")
    cb.add_argument("csv")
    cb.add_argument("--fit-beta", action="store_true",
                    help="fit beta too, so lam stays in the experiment's units (e.g. a loss weight)")
    cb.add_argument("--arm", default="withdraw", help="which arm to fit (withdraw or withdraw+answer)")
    pp = sub.add_parser("paper", help="rerun the paper's numerical checks (Step 3, Section IV)")
    pp.add_argument("--full", action="store_true", help="use the paper's sample sizes (a few minutes per core)")
    pp.add_argument("--jobs", type=int, default=0, help="worker processes (default: all cores)")
    pp.add_argument("--seed", type=int, default=0)
    pp.add_argument("--only", nargs="+", metavar="CHECK",
                    help="main threshold survey decay finite comparison between regions kicks timescales boundary")
    pp.add_argument("--out", help="also write the Markdown report to this file")
    wb = sub.add_parser("web", help="open a page in the browser for running a Bath without the terminal")
    wb.add_argument("--port", type=int, default=8765)
    wb.add_argument("--no-browser", action="store_true", help="start the page without opening a browser")
    ig = sub.add_parser("ingest", help="turn Reddit or Hacker News threads, 'Name: text' transcripts, songs, poems or scripts into lines")
    ig.add_argument("sources", nargs="+", help="thread links, threads saved from the browser (.json) or transcript files")
    ig.add_argument("--sheet", help="write a coding sheet (CSV) with every line and an empty observed column")
    ig.add_argument("--as", dest="kind", choices=["chat", "song", "script"], default="chat",
                    help="what the text files are: 'Name: text' chats (the default), a song or poem, or a play, screenplay or interview")
    ig.add_argument("--speaker", default="Singer", help="who speaks a song or poem (default Singer)")
    ig.add_argument("--listener", default="Listener", help="who a song or poem's \"you\" is (default Listener)")
    ig.add_argument("--repeats", action="store_true", help="count a repeated chorus or line every time it comes back")
    ap_ = sub.add_parser("app", help="open the page in its own window, restarting it after an update")
    ap_.add_argument("--port", type=int, default=8765)
    ap_.add_argument("--shortcut", action="store_true", help="only make the desktop and Start menu shortcuts (Windows)")
    up = sub.add_parser("update", help="get the newest version from GitHub")
    up.add_argument("--key", help="save a read-only GitHub key first")
    up.add_argument("--check", action="store_true", help="only say whether there is a newer version")
    args = ap.parse_args()
    if args.cmd == "run":
        run(args)
    elif args.cmd == "text":
        text_cmd(args)
    elif args.cmd == "speak":
        speak_cmd(args)
    elif args.cmd == "bath":
        bath_cmd(args)
    elif args.cmd == "batch":
        batch_cmd(args)
    elif args.cmd == "calibrate":
        calibrate_cmd(args)
    elif args.cmd == "paper":
        paper_cmd(args)
    elif args.cmd == "web":
        web_cmd(args)
    elif args.cmd == "ingest":
        ingest_cmd(args)
    elif args.cmd == "app":
        app_cmd(args)
    elif args.cmd == "update":
        update_cmd(args)


if __name__ == "__main__":
    main()
