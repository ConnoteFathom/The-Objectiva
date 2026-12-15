"""Step 2 of the outside-ruler test, part 2: does the engine's reading of a person's own words say
who will reset their sobriety badge?

Input: the r/stopdrinking posts from relapse_data.py (author, time, title, body, badge "N days").

The ruler (never shown to the engine): a person's badge. The archive often keeps an old badge on a
later post (in the 2019-2020 data 42% of later badges were unchanged and only 16% had moved on with
time), so "behind" is not a relapse. Ruler v2 (2026-12-15, fixed from that check of the badges alone,
before looking at the engine again):
    relapse     a later badge within 180 days shows FEWER days than the anchor's: only a reset does that
    no relapse  no such drop, and a later badge at least 60 days on that is within a week of the
                expected count (anchor days + days passed), so the counter really ran on

One episode per person, so nobody counts twice:
    anchor   their first post with a badge that has at least one earlier post of theirs within
             60 days before it (so there is some text to read), or the first badge post if none
    words    all their posts from the 60 days up to and including the anchor (title + body)
    outcome  as in ruler v2 above; anyone else is left out: outcome unknown.

The engine reads only the words, through the app's path (ingest reader, one speaker, a Bath with the
app's constants, one time unit between lines), then the person's self-words are left to settle
(t = 400, as the app does). Its readings:
    away    share of the person's self-words that do not come home (end anything but Asis)
    wound   mean unresolved contradiction (E - C)+ over their self-words, before settling

Tests, fixed before any data was seen (2026-12-15):
    T1  away predicts relapse: AUC >= 0.55 and one-sided permutation p < 0.05
    T2  away beats a word count with no engine: AUC above that of the craving-word count
        (drink, drank, drinking, wine, beer, vodka, booze, craving, crave, urge, relapse, relapsed,
        slip, slipped, per 100 words)
    T3  away adds to the badge itself: inside four groups by sober days at the anchor (quartiles),
        the mean AUC is above 0.5 with a stratified permutation p < 0.05
People whose words gave the engine no self-word have no reading and are left out of T1-T3 (counted).
The badge days alone (fewer days = more risk) are reported too, as the yardstick.

Writes relapse-report.md, relapse-results.json (no user names: people are numbered) and relapse.png.
"""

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

DAY = 86400
BADGE = re.compile(r"(\d{1,5})\s*days?\b", re.I)
CRAVE = re.compile(r"\b(drink|drank|drinking|wine|beer|vodka|booze|craving|crave|urge|relapse|relapsed|slip|slipped)\b", re.I)
WORD = re.compile(r"[A-Za-z']+")
GONE = {"[deleted]", "[removed]", ""}
ME = "Me"


def badge_days(flair) -> int | None:
    if not flair:
        return None
    m = BADGE.search(str(flair))
    return int(m.group(1)) if m else None


def load(path: str) -> dict[str, list[dict]]:
    people: dict[str, list[dict]] = {}
    seen = set()
    for line in open(path, encoding="utf-8"):
        p = json.loads(line)
        if p.get("id") in seen or p.get("author") in (None, "[deleted]", "AutoModerator"):
            continue
        seen.add(p.get("id"))
        t = p.get("created_utc")
        try:
            t = float(t)
        except (TypeError, ValueError):
            from datetime import datetime
            t = datetime.fromisoformat(str(t).replace("Z", "+00:00")).timestamp()
        body = p.get("selftext") or ""
        text = ((p.get("title") or "").strip() + ". " + ("" if body.strip() in GONE else body)).strip()
        people.setdefault(p["author"], []).append({"t": t, "days": badge_days(p.get("author_flair_text")), "text": text})
    for posts in people.values():
        posts.sort(key=lambda x: x["t"])
    return people


def episode(posts: list[dict], window: float = 60, ahead: float = 180, settle: float = 60) -> dict | None:
    badged = [i for i, p in enumerate(posts) if p["days"] is not None]
    if not badged:
        return None
    with_history = [i for i in badged if any(0 < posts[i]["t"] - posts[j]["t"] <= window * DAY for j in range(i))]
    a = (with_history or badged)[0]
    anchor = posts[a]
    kept = [p for p in posts[:a + 1] if anchor["t"] - p["t"] <= window * DAY]
    words = [p["text"] for p in kept]
    relapse, seen_until = False, None
    for p in posts[a + 1:]:
        dt = (p["t"] - anchor["t"]) / DAY
        if dt > ahead or p["days"] is None:
            continue
        if p["days"] < anchor["days"]:  # the count went down: only a reset does that
            relapse = True
            break
        if abs(p["days"] - (anchor["days"] + dt)) <= 7:  # the count really moved on with time
            seen_until = dt
    if not relapse and (seen_until is None or seen_until < settle):
        return None
    return {"days": anchor["days"], "words": words, "times": [p["t"] for p in kept], "relapse": relapse}


def read(words: list[str], t_end: float = 400.0) -> dict:
    """The engine's reading of one person's posts (one speaker, the app's path)."""
    tl = to_lines([{"speaker": ME, "text": w} for w in words])
    bath = Bath(Params(*DEFAULT_PARAMS), DEFAULT_LAMBDA)
    bath.speaker(ME)
    first = True
    for ln in tl["lines"]:
        if not first:
            bath.live(1.0)
        first = False
        who, _, text = ln["line"].partition(":")
        name, _, to = (w.strip() for w in who.partition(">"))
        bath.say(name, text.strip(), to or None)
    me = bath.speakers[ME]
    n = len(me.cells)
    if not n:
        return {"cells": 0, "away": None, "wound": None, "ends": {}, "lines": [x["line"] for x in tl["lines"]]}
    wound = sum(pos(c.state[1] - c.state[0]) for c in me.cells.values()) / n
    later = copy.deepcopy(bath)
    later.live(t_end)
    ends = later.speakers[ME].outcomes()
    away = sum(e != "asis" for e in ends.values()) / n
    return {"cells": n, "away": away, "wound": wound, "ends": ends, "lines": [x["line"] for x in tl["lines"]]}


def auc(score: list[float], y: list[bool]) -> float | None:
    """Chance that a relapser scores above a non-relapser (ties count half)."""
    pos_, neg = [s for s, r in zip(score, y) if r], [s for s, r in zip(score, y) if not r]
    if not pos_ or not neg:
        return None
    order = sorted(range(len(score)), key=lambda i: score[i])
    ranks = [0.0] * len(score)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and score[order[j + 1]] == score[order[i]]:
            j += 1
        for k in range(i, j + 1):
            ranks[order[k]] = (i + j) / 2 + 1
        i = j + 1
    rp = sum(r for r, yy in zip(ranks, y) if yy)
    return (rp - len(pos_) * (len(pos_) + 1) / 2) / (len(pos_) * len(neg))


def perm_p(score: list[float], y: list[bool], observed: float, groups: list[int] | None = None,
           n: int = 2000, seed: int = 0) -> float:
    """One-sided p: how often shuffled outcomes (inside each group, if given) do as well."""
    rng = random.Random(seed)
    strat = groups is not None
    groups = groups or [0] * len(y)
    idx: dict[int, list[int]] = {}
    for i, g in enumerate(groups):
        idx.setdefault(g, []).append(i)
    hits = 0
    for _ in range(n):
        yy = list(y)
        for members in idx.values():
            vals = [y[i] for i in members]
            rng.shuffle(vals)
            for i, v in zip(members, vals):
                yy[i] = v
        if not strat:
            a = auc(score, yy)
        else:
            a = strat_auc(score, yy, groups)
        if a is not None and a >= observed - 1e-12:
            hits += 1
    return (hits + 1) / (n + 1)


def strat_auc(score: list[float], y: list[bool], groups: list[int]) -> float | None:
    vals = []
    for g in sorted(set(groups)):
        members = [i for i, gg in enumerate(groups) if gg == g]
        a = auc([score[i] for i in members], [y[i] for i in members])
        if a is not None:
            vals.append(a)
    return sum(vals) / len(vals) if vals else None


def quartiles(xs: list[float]) -> list[int]:
    s = sorted(xs)
    cuts = [s[int(len(s) * q)] for q in (0.25, 0.5, 0.75)] if s else []
    return [sum(x > c for c in cuts) for x in xs]


def analyse(eps: list[dict]) -> dict:
    read_ = [e for e in eps if e["away"] is not None]
    y = [e["relapse"] for e in read_]
    away = [e["away"] for e in read_]
    res = {"people": len(eps), "relapsed": sum(e["relapse"] for e in eps), "read": len(read_),
           "no_reading": len(eps) - len(read_), "read_relapsed": sum(y)}
    if len(read_) < 20 or not 0 < sum(y) < len(y):
        res["too_few"] = True
        return res
    a1 = auc(away, y)
    res["t1_auc"], res["t1_p"] = a1, perm_p(away, y, a1)
    res["t1_pass"] = a1 >= 0.55 and res["t1_p"] < 0.05
    crave = [e["crave"] for e in read_]
    res["crave_auc"] = auc(crave, y)
    res["t2_pass"] = a1 > res["crave_auc"]
    days = [e["days"] for e in read_]
    res["days_auc"] = auc([-d for d in days], y)  # fewer days = more risk
    g = quartiles(days)
    s = strat_auc(away, y, g)
    res["t3_auc"], res["t3_p"] = s, perm_p(away, y, s, groups=g, seed=1)
    res["t3_pass"] = s is not None and s > 0.5 and res["t3_p"] < 0.05
    wound = [e["wound"] for e in read_]
    res["wound_auc"] = auc(wound, y)
    res["mean_away_relapse"] = sum(a for a, r in zip(away, y) if r) / max(1, sum(y))
    res["mean_away_kept"] = sum(a for a, r in zip(away, y) if not r) / max(1, len(y) - sum(y))
    return res


def fmt(x, d=2):
    return "n/a" if x is None else f"{x:.{d}f}"


def report(res: dict) -> str:
    out = ["# Step 2: the engine against relapse (r/stopdrinking badges)", "",
           f"{res['people']} people with a known outcome, {res['relapsed']} of them reset their badge within 180 days. "
           f"The engine found self-words for {res['read']} ({res['no_reading']} gave none and are left out).", ""]
    if res.get("too_few"):
        return "\n".join(out + ["Too few people with a reading to test.", ""])
    out += [f"**Yardstick, the badge alone:** fewer sober days at the anchor predicts relapse with AUC {fmt(res['days_auc'])}.", "",
            f"**T1 (main): does the engine's \"not coming home\" share predict relapse?** AUC {fmt(res['t1_auc'])} "
            f"(one-sided p {fmt(res['t1_p'], 3)}; mean share {fmt(res['mean_away_relapse'])} for those who relapsed vs "
            f"{fmt(res['mean_away_kept'])} for those who did not). **{'PASS' if res['t1_pass'] else 'FAIL'}** (needs AUC >= 0.55, p < 0.05).", "",
            f"**T2: better than counting craving words?** Craving-word AUC {fmt(res['crave_auc'])}. "
            f"**{'PASS' if res['t2_pass'] else 'FAIL'}**.", "",
            f"**T3: does it add to the badge?** Inside four groups by sober days, mean AUC {fmt(res['t3_auc'])} "
            f"(p {fmt(res['t3_p'], 3)}). **{'PASS' if res['t3_pass'] else 'FAIL'}**.", "",
            f"Also reported, no pass mark: unresolved contradiction (wound) AUC {fmt(res['wound_auc'])}.", "",
            "AUC 0.5 = no better than a coin, 1.0 = perfect. Relapse is read from the badge only, never from the words."]
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("posts")
    ap.add_argument("--out", default="relapse-report.md")
    ap.add_argument("--json", default="relapse-results.json")
    ap.add_argument("--plot", default="relapse.png")
    args = ap.parse_args()
    people = load(args.posts)
    eps = []
    for i, (author, posts) in enumerate(people.items()):
        e = episode(posts)
        if e is None:
            continue
        r = read(e["words"])
        n_words = sum(len(WORD.findall(w)) for w in e["words"])
        crave = 100 * sum(len(CRAVE.findall(w)) for w in e["words"]) / max(1, n_words)
        eps.append({"person": len(eps), "days": e["days"], "relapse": e["relapse"], "posts": len(e["words"]),
                    "words": n_words, "crave": crave, "cells": r["cells"], "away": r["away"], "wound": r["wound"],
                    "ends": r["ends"]})
        if len(eps) % 200 == 0:
            print(f"read {len(eps)} people", flush=True)
    print(f"{len(people)} people posted, {len(eps)} have a known outcome", flush=True)
    res = analyse(eps)
    text = report(res)
    open(args.out, "w", encoding="utf-8").write(text)
    json.dump({"results": res, "people": eps}, open(args.json, "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    print(text)
    if args.plot and not res.get("too_few"):
        try:
            import matplotlib
            matplotlib.use("Agg")
            import matplotlib.pyplot as plt
        except ImportError:
            return
        read_ = [e for e in eps if e["away"] is not None]
        fig, ax = plt.subplots(figsize=(6, 4))
        ax.hist([[e["away"] for e in read_ if e["relapse"]], [e["away"] for e in read_ if not e["relapse"]]],
                bins=10, range=(0, 1), density=True, label=["reset badge", "kept badge"], color=["#c0504d", "#4f81bd"])
        ax.set_xlabel("engine: share of self-words not coming home")
        ax.set_ylabel("share of people")
        ax.legend()
        fig.tight_layout()
        fig.savefig(args.plot, dpi=130)


if __name__ == "__main__":
    main()
