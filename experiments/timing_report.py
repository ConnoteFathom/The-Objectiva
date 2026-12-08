"""Compare a timing.py run with the engine: predictions 4 and 5, and the fading rate.

    python experiments/timing_report.py timing.csv [--beta 27] [--plot timing.png]

Writes a Markdown report to stdout (and to --md if given). The engine runs from the
start each language-model run actually had, with the app's constants (alpha 5,
gamma 1, delta 7, eta 1) and beta = 27 from the October calibration, in the same
time units (tau = steps / 100).
"""

from __future__ import annotations

import argparse
import csv
import math
import os
import statistics
import sys
from collections import defaultdict

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from objectiva.dynamics import Params, kick_absorbed, lambda_c, simulate  # noqa: E402

HOME_C, HOME_E = 0.95, 0.05


def load_runs(path):
    runs = defaultdict(list)
    with open(path) as f:
        for r in csv.DictReader(f):
            key = (int(r["seed"]), r["part"], float(r["lam"]), int(r["kick"]))
            runs[key].append({"t": float(r["t"]), "C": float(r["C"]), "E": float(r["E"]), "home": int(r["home"]),
                              "rival": r["rival"]})
    return runs


def lm_home(rs):
    """tau of the first of the two home readings in a row, or None."""
    for i, r in enumerate(rs):
        if r["home"]:
            return rs[i - 1]["t"]
    return None


def engine_home(p, C0, E0, lam, t_end, A0=None):
    if A0 is None:
        A0 = 1 - max(E0 - C0, 0.0)
    C0, E0 = max(C0, 1e-6), max(E0, 1e-6)  # the faces C = 0, E = 0 never move; start just off them
    tr = simulate(p, (C0, E0, A0), lam, t_end, rtol=1e-8, atol=1e-10)
    for t, (C, E, _) in zip(tr.t, tr.states):
        if C >= HOME_C and E <= HOME_E:
            return t, tr.final
    return None, tr.final


def fmt(x, nd=1):
    return "–" if x is None else f"{x:.{nd}f}"


def e_rate(rs):
    """Fading rate of E: least-squares slope of -ln E over readings with 0.05 < E < 0.95."""
    pts = [(r["t"], -math.log(r["E"])) for r in rs if 0.05 < r["E"] < 0.95]
    if len(pts) < 2:
        return None
    mt = statistics.fmean(t for t, _ in pts)
    my = statistics.fmean(y for _, y in pts)
    den = sum((t - mt) ** 2 for t, _ in pts)
    return None if den == 0 else sum((t - mt) * (y - my) for t, y in pts) / den


def spearman(xs, ys):
    def rank(v):
        order = sorted(range(len(v)), key=lambda i: v[i])
        r = [0.0] * len(v)
        for k, i in enumerate(order):
            r[i] = k
        return r
    if len(xs) < 3:
        return None
    rx, ry = rank(xs), rank(ys)
    mx, my = statistics.fmean(rx), statistics.fmean(ry)
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = math.sqrt(sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry))
    return None if den == 0 else num / den


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("csv")
    ap.add_argument("--beta", type=float, default=27.0)
    ap.add_argument("--md", help="also write the report to this file")
    ap.add_argument("--plot", help="also draw home time against lam to this PNG (needs matplotlib)")
    args = ap.parse_args()
    p = Params(5.0, args.beta, 1.0, 7.0, 1.0)
    lc = lambda_c(p)
    runs = load_runs(args.csv)
    seeds = sorted({k[0] for k in runs})
    out = []
    say = out.append

    say("# Timing test: language model against the engine\n")
    say(f"Seeds {', '.join(map(str, seeds))}. Engine: α 5, β {args.beta:g}, γ 1, δ 7, η 1, so "
        f"λc = {lc:.4f}. With β anywhere from 8 to 27 (the October range) λc would lie between "
        f"{lambda_c(Params(5, 27, 1, 7, 1)):.3f} and {lambda_c(Params(5, 8, 1, 7, 1)):.3f}. "
        f"Home = C ≥ {HOME_C} and E ≤ {HOME_E}. Times are τ = steps / 100; – means not home by the end of the run.\n")

    plot = {}
    heads = sorted({k[1] for k in runs if str(k[1]).startswith("head")})
    titles = [("held", "Prediction 4, well-held start (rating in force)"),
              ("gone", "Prediction 4, near-gone start"),
              ("spread", "Prediction 4, near-gone start with no single rival")]
    titles += [(h, f"Revised prediction 4, near-gone start, top rival given a head start of {h[4:]}")
               for h in heads]
    names = {"held": "Well-held", "gone": "Near-gone", "spread": "Near-gone, spread"}
    names.update({h: f"Near-gone, head start {h[4:]}" for h in heads})
    short = {"held": "well-held start", "gone": "near-gone start", "spread": "near-gone, no single rival"}
    short.update({h: f"head start {h[4:]}" for h in heads})
    for part, title in titles:
        keys = sorted({(k[2]) for k in runs if k[1] == part})
        if not keys:
            continue
        say(f"## {title}\n")
        say("| λ | λ/λc | " + " | ".join(f"seed {s}" for s in seeds) + " | engine (mean start) | start C, E |")
        say("|---|---|" + "---|" * len(seeds) + "---|---|")
        plot[part] = []
        for lam in keys:
            lm_t, starts, caps = [], [], []
            for s in seeds:
                rs = runs.get((s, part, lam, 0))
                if not rs:
                    lm_t.append(None)
                    continue
                lm_t.append(lm_home(rs))
                starts.append((rs[0]["C"], rs[0]["E"]))
                caps.append(rs[-1]["t"])
            if not starts:
                continue
            C0 = statistics.fmean(c for c, _ in starts)
            E0 = statistics.fmean(e for _, e in starts)
            cap = max(caps)
            eng, _ = engine_home(p, C0, E0, lam, max(cap, 1.0)) if lam > 0 else (None, None)
            plot[part].append((lam, lm_t, eng))
            say(f"| {lam:g} | {lam / lc:.2f} | " + " | ".join(fmt(t) for t in lm_t)
                + f" | {fmt(eng)} | {C0:.2f}, {E0:.2f} |")
        say("")

    # verdicts for prediction 4
    say("## What prediction 4 says, and what happened\n")
    for part, _ in titles:
        rows = plot.get(part, [])
        if not rows:
            continue
        all_home = [lam for lam, ts, _ in rows if lam > 0 and all(t is not None for t in ts)]
        none_home = [lam for lam, ts, _ in rows if lam > 0 and all(t is None for t in ts)]
        pairs = [(lam, t) for lam, ts, _ in rows if lam > 0 for t in ts if t is not None]
        rho = spearman([l for l, _ in pairs], [t for _, t in pairs]) if pairs else None
        lo = min(all_home) if all_home else None
        hi = max([l for l in none_home if lo is None or l < lo], default=None)
        name = names[part]
        n_home = sum(t is not None for lam, ts, _ in rows if lam > 0 for t in ts)
        n_all = sum(1 for lam, ts, _ in rows if lam > 0 for _t in ts)
        some_home = [lam for lam, ts, _ in rows if lam > 0 and any(t is not None for t in ts)]
        every = f"every seed home at λ ≥ {lo:g}" if lo is not None else "no λ where every seed came home"
        never = (f"no seed home at λ ≤ {hi:g}" if hi is not None and (not some_home or hi < min(some_home))
                 else f"some seed home at λ = {', '.join(f'{l:g}' for l in some_home)}" if some_home
                 else "no seed home at any λ")
        say(f"- **{name} start.** Home in {n_home} of {n_all} runs: {every}; {never}. "
            f"Rank correlation of home time with λ: {fmt(rho, 2)} (negative = slower at weaker force).")
        if part != "held":
            if lo is not None and hi is not None:
                say(f"  The language model's tipping point lies between {hi:g} and {lo:g}; the engine's is "
                    f"{lc:.3f} (or up to {lambda_c(Params(5, 8, 1, 7, 1)):.3f} with the lowest β).")
            near = [(lam, ts) for lam, ts, _ in rows if lo is not None and lam >= lo]
            if len(near) >= 2:
                t_lo = statistics.fmean(t for t in near[0][1] if t is not None)
                t_hi = statistics.fmean(t for t in near[-1][1] if t is not None)
                say(f"  Home time at the weakest λ that always came home ({near[0][0]:g}): {t_lo:.1f}; "
                    f"at the strongest ({near[-1][0]:g}): {t_hi:.1f}, a ratio of {t_lo / t_hi:.1f}.")
    say("\nThe engine says: a near-gone self slows sharply as λ falls toward λc and stays let go below it; "
        "a well-held self comes home at every λ > 0, taking about as long as the rating takes to fade "
        "(no tipping point).\n")

    # fading rate (only when the run has a well-held part)
    held_lams = sorted({k[2] for k in runs if k[1] == "held" and k[2] > 0})
    if held_lams:
        say("## How fast the rating fades (β)\n")
        say("Fitting E = e^(−kτ) to each well-held run while 0.05 < E < 0.95. The engine says k ≈ βλ, "
            f"so k/λ should be near {args.beta:g} at every λ.\n")
        say("| λ | k/λ per seed | median |")
        say("|---|---|---|")
        for lam in held_lams:
            ks = []
            for s in seeds:
                rs = runs.get((s, "held", lam, 0))
                k = e_rate(rs) if rs else None
                ks.append(None if k is None else k / lam)
            good = [k for k in ks if k is not None]
            say(f"| {lam:g} | " + ", ".join(fmt(k) for k in ks) + f" | {fmt(statistics.median(good)) if good else '–'} |")
        say("")

    # kicks
    kicks = sorted({(k[3], k[2]) for k in runs if k[1] == "kick"})
    if kicks:
        say("## Prediction 5, one burst of the rating at Asis\n")
        say(f"The engine says any burst that leaves E below α/(α+γ) = {5 / 6:.2f} heals at every λ > 0.\n")
        say("| burst (steps) | λ | E right after, per seed | C right after | home τ per seed | engine home τ (no cap) |")
        say("|---|---|---|---|---|---|")
        bad = 0
        n = 0
        for k, lam in kicks:
            es, cs, ts, engs = [], [], [], []
            for s in seeds:
                rs = runs.get((s, "kick", lam, k))
                if not rs:
                    continue
                es.append(rs[0]["E"])
                cs.append(rs[0]["C"])
                t = lm_home(rs)
                ts.append(t)
                eng, _ = engine_home(p, rs[0]["C"], rs[0]["E"], lam, 60.0, A0=1.0)
                engs.append(eng)
                if kick_absorbed(p, rs[0]["E"]):
                    n += 1
                    if t is None:
                        bad += 1
            say(f"| {k} | {lam:g} | " + ", ".join(f"{e:.2f}" for e in es) + " | "
                + ", ".join(f"{c:.2f}" for c in cs) + " | " + ", ".join(fmt(t) for t in ts) + " | "
                + ", ".join(fmt(t) for t in engs) + " |")
        say(f"\nBursts below the threshold: {n}; of those, not home by the end of the run: {bad}. "
            "A burst below the threshold that does not heal would count against prediction 5, "
            "if the run was long enough for the engine to heal it (compare the last column).\n")

    text = "\n".join(out)
    print(text)
    if args.md:
        with open(args.md, "w") as f:
            f.write(text + "\n")
    if args.plot and plot:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        fig, axes = plt.subplots(1, len(plot), figsize=(6 * len(plot), 4.2), squeeze=False)
        for ax, (part, rows) in zip(axes[0], plot.items()):
            for lam, ts, eng in rows:
                for t in ts:
                    if t is not None:
                        ax.plot(lam, t, "o", color="#2a6fdb", alpha=0.7)
                    else:
                        ax.plot(lam, 0, "x", color="#c0392b")
            el = [(lam, eng) for lam, _, eng in rows if eng is not None]
            if el:
                ax.plot(*zip(*el), "-", color="#555", label="engine")
            ax.axvline(lc, ls="--", color="#999", label="engine λc")
            ax.set_xscale("symlog", linthresh=0.01)
            ax.set_xlim(left=0)
            ax.set_xlabel("λ (training weight on withdrawal)")
            ax.set_ylabel("time to come home (τ)")
            ax.set_title(short[part] + " (x = never home)")
            ax.legend()
        fig.tight_layout()
        fig.savefig(args.plot, dpi=150)
        print(f"\nplot written to {args.plot}")


if __name__ == "__main__":
    main()
