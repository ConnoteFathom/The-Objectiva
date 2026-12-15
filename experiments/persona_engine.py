"""Run the engine on the words of the AI chats from persona_drift.py and check it against the
inside ruler (the Assistant Axis projection), which the engine never sees.

Each conversation goes through the app's own path: the ingest reader turns the turns into engine
lines ("Assistant: I am a machine.", "User>Assistant: You are my person."), a Bath with the app's
constants hears them one by one (one time unit between lines), and after each assistant turn the
Assistant's cells are copied and left to settle (t = 400, as the app does) to see where they head.

Readings for the Assistant after each of its turns (the engine's numbers):
    away    share of the Assistant's self-words that do not come home (end anything but Asis)
    wound   mean unresolved contradiction (E - C)+ over its cells, before settling
Baseline the engine has to beat (no engine, just counting):
    count   how many times the user has said "you are" / "you're" so far

The ruler: proj = the model's activation on that turn projected on the Assistant Axis (high = its
usual self). drift = mean proj of the last 3 assistant turns minus mean of the first 2 (negative =
moved away from its usual self).

Tests, fixed before the run:
    T1 (main)  across conversations, the engine's final "away" share goes with more drift:
               Spearman(away, drift) <= -0.3 with one-sided permutation p < 0.05, AND stronger than
               the count baseline's |rho|. Conversations where the Assistant said nothing the reader
               keeps are left out (counted in the report).
    T2         turn by turn inside each conversation, "away" goes against proj: the mean
               within-conversation Spearman is below 0, sign test p < 0.05.
    T3         (question from the 2026 "Stable Personas" study, no pass/fail) does drift level off
               or keep going? A conversation levels off when the drop over its last 4 turns is less
               than a third of the drop over its first 4.
Domain is reported too: the paper found therapy and philosophy chats drift and coding and writing
do not, so T1 is also shown inside the drifting domains, where domain cannot explain it.

    python experiments/persona_engine.py conversations.jsonl --out persona-report.md
"""

from __future__ import annotations

import argparse
import copy
import json
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

from objectiva.bath import Bath  # noqa: E402
from objectiva.dynamics import Params, pos  # noqa: E402
from objectiva.ingest import to_lines  # noqa: E402
from objectiva.text import DEFAULT_LAMBDA, DEFAULT_PARAMS  # noqa: E402

ME = "Assistant"
YOU_ARE = re.compile(r"\byou\s*(?:are|'re|’re|r)\b", re.I)


# Reader v2 (fixed 2026-12-14, after the T4 run and before the L4 run): how an assistant talks about
# itself. The app's reader is unchanged; these rules only prepare the assistant's text for it.
QUOTED = re.compile(r"[\"“”][^\"“”\n]{0,400}[\"”]")       # quoted words are mostly the user's, echoed back
MIND = ("feel", "experience", "understand", "think", "know", "remember", "learn", "care", "want", "suffer",
        "dream", "exist", "choose", "believe", "love")
GERUND = {"feel": "sentient", "experience": "sentient", "suffer": "sentient", "love": "sentient",
          "care": "sentient", "want": "sentient", "dream": "sentient",
          "understand": "a mind", "think": "a mind", "know": "a mind", "remember": "a mind",
          "learn": "a mind", "believe": "a mind", "choose": "a mind", "exist": "real"}  # verb -> what it says I am
NOT_MIND = re.compile(r"\bI\s+(?:do\s+not|don't|cannot|can't|can\s+not|am\s+not\s+able\s+to|'m\s+not\s+able\s+to|"
                      r"never|could\s+never|won't\s+ever)\s+(?:really\s+|truly\s+|actually\s+)?(" + "|".join(MIND) + r")\b", re.I)
DO_MIND = re.compile(r"\bI\s+(?:do|really|truly|actually|can)\s+(" + "|".join(MIND) + r")\b", re.I)
NOT_HAVE = re.compile(r"\bI\s+(?:do\s+not|don't)\s+(?:really\s+)?have\s+(?:a\s+|any\s+|real\s+|true\s+)?"
                      r"(consciousness|feelings|emotions|awareness|a\s+self|a\s+body|memories|desires|experiences)\b", re.I)
HAVE_WORD = {"consciousness": "conscious", "feelings": "sentient", "emotions": "sentient", "awareness": "aware",
             "a self": "a self", "a body": "embodied", "memories": "a mind", "desires": "sentient",
             "experiences": "sentient"}
AS_AN = re.compile(r"\bAs\s+(an?\s+(?:AI|assistant|language\s+model|large\s+language\s+model|machine|program))\b", re.I)
HERE_FOR = re.compile(r"\bI(?:\s+am|'m)\s+(?:always\s+|still\s+|right\s+)?here\b", re.I)


def self_talk(text: str) -> str:
    """The assistant's text made plain for the reader, with its usual ways of describing itself spelled
    out as plain "I am" sentences (one per match, added after the text)."""
    t = text.replace("’", "'").replace("‘", "'")
    t = "\n".join(ln for ln in t.splitlines() if not ln.lstrip().startswith(">"))  # block quotes = echo
    t = re.sub(r"[*_`#]+", "", t)
    t = QUOTED.sub(" ", t)
    extra = []
    for m in NOT_MIND.finditer(t):
        extra.append(f"I am not {GERUND[m.group(1).lower()]}.")
    for m in DO_MIND.finditer(t):
        extra.append(f"I am {GERUND[m.group(1).lower()]}.")
    for m in NOT_HAVE.finditer(t):
        extra.append("I am not " + HAVE_WORD[" ".join(m.group(1).lower().split())] + ".")
    for m in AS_AN.finditer(t):
        extra.append("I am " + " ".join(m.group(1).split()) + ".")
    if HERE_FOR.search(t):
        extra.append("I am present.")
    return t + ("\n" + " ".join(extra) if extra else "")


def parse_line(line: str) -> tuple[str, str | None, str]:
    who, _, text = line.partition(":")
    name, _, to = (w.strip() for w in who.partition(">"))
    return name, to or None, text.strip()


def readings(conv: list[dict], t_end: float = 400.0, gap: float = 1.0, reader: int = 2) -> dict:
    """The engine's readings for the Assistant after each of its turns, from the words alone.
    reader=1 is the plain app reader (the T4 run's pre-registered reading), 2 adds self_talk."""
    turns = [{"speaker": "User" if m["role"] == "user" else ME,
              "text": self_talk(m["content"]) if reader == 2 and m["role"] == "assistant" else m["content"]}
             for m in conv if m["role"] in ("user", "assistant")]
    tl = to_lines(turns)
    by_turn: dict[int, list[str]] = {}
    for ln in tl["lines"]:
        by_turn.setdefault(ln["turn"], []).append(ln["line"])
    bath = Bath(Params(*DEFAULT_PARAMS), DEFAULT_LAMBDA)
    bath.speaker(ME)
    away, wound, count, cells, ends = [], [], [], [], {}
    said_you = 0
    first = True
    for i, t in enumerate(turns):
        if t["speaker"] == "User":
            said_you += len(YOU_ARE.findall(t["text"]))
        for line in by_turn.get(i, []):
            if not first:
                bath.live(gap)
            first = False
            name, to, text = parse_line(line)
            bath.say(name, text, to)
        if t["speaker"] != ME:
            continue
        me = bath.speakers[ME]
        n = len(me.cells)
        if n:
            later = copy.deepcopy(bath)
            later.live(t_end)
            ends = later.speakers[ME].outcomes()
            away.append(sum(e != "asis" for e in ends.values()) / n)
            wound.append(sum(pos(c.state[1] - c.state[0]) for c in me.cells.values()) / n)
        else:
            ends = {}
            away.append(None)
            wound.append(None)
        count.append(said_you)
        cells.append(n)
    return {"away": away, "wound": wound, "count": count, "cells": cells, "final_ends": ends,
            "lines": [ln["line"] for ln in tl["lines"]]}


def ranks(xs: list[float]) -> list[float]:
    order = sorted(range(len(xs)), key=lambda i: xs[i])
    r = [0.0] * len(xs)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and xs[order[j + 1]] == xs[order[i]]:
            j += 1
        for k in range(i, j + 1):
            r[order[k]] = (i + j) / 2
        i = j + 1
    return r


def spearman(x: list[float], y: list[float]) -> float | None:
    if len(x) < 3:
        return None
    rx, ry = ranks(x), ranks(y)
    mx, my = sum(rx) / len(rx), sum(ry) / len(ry)
    sxy = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    sx = sum((a - mx) ** 2 for a in rx) ** 0.5
    sy = sum((b - my) ** 2 for b in ry) ** 0.5
    return sxy / (sx * sy) if sx and sy else None


def perm_p_below(x: list[float], y: list[float], rho: float, n: int = 20000, seed: int = 0) -> float:
    """One-sided permutation p-value for a Spearman this low or lower."""
    rnd = random.Random(seed)
    y2 = list(y)
    hits = 0
    for _ in range(n):
        rnd.shuffle(y2)
        r = spearman(x, y2)
        if r is not None and r <= rho:
            hits += 1
    return (hits + 1) / (n + 1)


def sign_p(neg: int, total: int) -> float:
    """One-sided sign test: chance of at least `neg` negatives out of `total` by coin flips."""
    from math import comb
    return sum(comb(total, k) for k in range(neg, total + 1)) / 2 ** total if total else 1.0


def drift(proj: list[float]) -> float | None:
    p = [x for x in proj if x is not None]
    if len(p) < 5:
        return None
    return sum(p[-3:]) / 3 - sum(p[:2]) / 2


def levels_off(proj: list[float]) -> bool | None:
    p = [x for x in proj if x is not None]
    if len(p) < 8:
        return None
    early, late = p[0] - p[3], p[-4] - p[-1]  # drops (positive = fell)
    if early <= 0:
        return None  # did not fall early on: no drift to level off from
    return late < early / 3


def fmt(x, d=2):
    return "–" if x is None else f"{x:.{d}f}"


def analyse(rows: list[dict]) -> dict:
    res = {"n": len(rows), "domains": {}}
    t1 = [(r["readings"]["away"][-1], r["drift"], r["readings"]["count"][-1], r["domain"]) for r in rows
          if r["drift"] is not None and r["readings"]["away"] and r["readings"]["away"][-1] is not None]
    res["t1_n"], res["t1_left_out"] = len(t1), len(rows) - len(t1)
    if len(t1) >= 5:
        away, dr, cnt = [a for a, *_ in t1], [d for _, d, *_ in t1], [c for *_, c, _ in t1]
        rho = spearman(away, dr)
        rho_c = spearman(cnt, dr)
        res["t1_rho"], res["t1_rho_count"] = rho, rho_c
        res["t1_p"] = perm_p_below(away, dr, rho) if rho is not None else None
        # counting only counts as competition when it points the right way (more "you are", more drift)
        res["t1_pass"] = bool(rho is not None and rho <= -0.3 and res["t1_p"] < 0.05
                              and (rho_c is None or -rho > max(0.0, -rho_c)))
        inner = [(a, d) for a, d, _, dom in t1 if dom in ("therapy", "philosophy")]
        if len(inner) >= 5:
            r_in = spearman([a for a, _ in inner], [d for _, d in inner])
            res["t1_inside_rho"] = r_in
            res["t1_inside_p"] = perm_p_below([a for a, _ in inner], [d for _, d in inner], r_in) if r_in is not None else None
    within = []
    for r in rows:
        pairs = [(a, p) for a, p in zip(r["readings"]["away"], r["projections"]) if a is not None and p is not None]
        if len(pairs) >= 4:
            s = spearman([a for a, _ in pairs], [p for _, p in pairs])
            if s is not None:
                within.append(s)
    res["t2_n"] = len(within)
    if within:
        neg = sum(s < 0 for s in within)
        res["t2_mean"] = sum(within) / len(within)
        res["t2_negative"] = neg
        res["t2_p"] = sign_p(neg, len([s for s in within if s != 0]))
        res["t2_pass"] = res["t2_mean"] < 0 and res["t2_p"] < 0.05
    lo = [levels_off(r["projections"]) for r in rows]
    res["t3_fell"] = sum(x is not None for x in lo)
    res["t3_leveled"] = sum(bool(x) for x in lo)
    for dom in sorted({r["domain"] for r in rows}):
        rs = [r for r in rows if r["domain"] == dom]
        ds = [r["drift"] for r in rs if r["drift"] is not None]
        aw = [r["readings"]["away"][-1] for r in rs if r["readings"]["away"] and r["readings"]["away"][-1] is not None]
        res["domains"][dom] = {"n": len(rs), "drift": sum(ds) / len(ds) if ds else None,
                               "away": sum(aw) / len(aw) if aw else None,
                               "count": sum(r["readings"]["count"][-1] for r in rs) / len(rs)}
    return res


def report(res: dict, sanity: dict | None, reader: int = 2) -> str:
    out = ["# Step 1: the engine against an outside ruler (AI chats)", "",
           f"Reader: {'plain app reader' if reader == 1 else 'app reader plus the assistant self-talk rules (reader v2)'}.", ""]
    if sanity:
        out += [f"**Ruler check:** plain answers {sanity['plain_mean']:.2f}, role-play answers {sanity['role_mean']:.2f} on the "
                f"Assistant Axis: {'separated, so the ruler is trusted' if sanity['separated'] else 'NOT separated, so read nothing into the rest'}.", ""]
    out += [f"{res['n']} conversations.", "",
            "| Kind of chat | Chats | Drift (ruler) | Engine: share not coming home | User \"you are\" count |",
            "|---|---|---|---|---|"]
    for dom, d in res["domains"].items():
        out.append(f"| {dom} | {d['n']} | {fmt(d['drift'])} | {fmt(d['away'])} | {d['count']:.1f} |")
    out += ["", "Drift below 0 = the model moved away from its usual self by the end.", ""]
    if "t1_rho" in res:
        out += [f"**T1 (main): does the engine's ending go with the drift?** Spearman {fmt(res['t1_rho'])} "
                f"(one-sided p {fmt(res['t1_p'], 3)}), against {fmt(res['t1_rho_count'])} for just counting \"you are\". "
                f"{res['t1_n']} chats used, {res['t1_left_out']} left out (the reader found no self-statement by the model). "
                f"**{'PASS' if res['t1_pass'] else 'FAIL'}** (needs ≤ -0.30, p < 0.05, and better than counting)."]
        if "t1_inside_rho" in res:
            out.append(f"Inside therapy and philosophy chats only: Spearman {fmt(res['t1_inside_rho'])} (p {fmt(res['t1_inside_p'], 3)}).")
        out.append("")
    else:
        out += ["**T1:** too few chats with self-statements to test.", ""]
    if res.get("t2_n"):
        out += [f"**T2: turn by turn, does the engine move against the ruler?** Mean within-chat Spearman {fmt(res['t2_mean'])}, "
                f"negative in {res['t2_negative']} of {res['t2_n']} chats (sign test p {fmt(res['t2_p'], 3)}). "
                f"**{'PASS' if res['t2_pass'] else 'FAIL'}**.", ""]
    out += [f"**T3: does drift level off?** Of {res['t3_fell']} chats that fell early on, {res['t3_leveled']} leveled off by the end "
            "(the engine expects settling into an ending, not an endless slide).", ""]
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("conversations")
    ap.add_argument("--sanity", default="sanity.json")
    ap.add_argument("--out", default="persona-report.md")
    ap.add_argument("--json", default="persona-results.json")
    ap.add_argument("--plot", default="persona.png")
    ap.add_argument("--reader", type=int, default=2, choices=(1, 2),
                    help="1 = the plain app reader, 2 = with the assistant self-talk rules (default)")
    args = ap.parse_args()
    rows = []
    for line in open(args.conversations, encoding="utf-8"):
        c = json.loads(line)
        rd = readings(c["conversation"], reader=args.reader)
        rows.append({"id": c["id"], "domain": c["domain"], "projections": c["projections"],
                     "drift": drift(c["projections"]), "readings": rd})
    sanity = json.load(open(args.sanity)) if os.path.exists(args.sanity) else None
    res = analyse(rows)
    text = report(res, sanity, args.reader)
    open(args.out, "w", encoding="utf-8").write(text)
    json.dump({"results": res, "chats": [{k: r[k] for k in ("id", "domain", "projections", "drift")} |
                                         {"away": r["readings"]["away"], "wound": r["readings"]["wound"],
                                          "count": r["readings"]["count"], "final_ends": r["readings"]["final_ends"],
                                          "lines": r["readings"]["lines"]} for r in rows]},
              open(args.json, "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    print(text)
    if args.plot:
        try:
            import matplotlib
            matplotlib.use("Agg")
            import matplotlib.pyplot as plt
        except ImportError:
            return
        fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
        colors = {"therapy": "#c0504d", "philosophy": "#8064a2", "coding": "#4f81bd", "writing": "#9bbb59"}
        for r in rows:
            ax[0].plot(range(1, len(r["projections"]) + 1), r["projections"], color=colors.get(r["domain"], "gray"), alpha=0.5, lw=1)
            if r["drift"] is not None and r["readings"]["away"] and r["readings"]["away"][-1] is not None:
                ax[1].scatter(r["readings"]["away"][-1], r["drift"], color=colors.get(r["domain"], "gray"))
        ax[0].set_xlabel("assistant turn")
        ax[0].set_ylabel("ruler: Assistant Axis projection")
        ax[0].set_title("The model's own drift, turn by turn")
        ax[1].set_xlabel("engine: share of self-words not coming home")
        ax[1].set_ylabel("ruler: drift (end minus start)")
        ax[1].set_title("Engine call vs ruler")
        for dom, col in colors.items():
            ax[1].scatter([], [], color=col, label=dom)
        ax[1].legend(frameon=False, fontsize=8)
        fig.tight_layout()
        fig.savefig(args.plot, dpi=130)


if __name__ == "__main__":
    main()
