"""Step 2, third try: reader v3 against the same relapse ruler, on two separate stretches of time.

Pre-registered in experiments/relapse-v3/PREREG.md (committed before any run). Nothing here was
tuned on posts: the reader (sober_reader.py) was written and checked on made-up sentences only.

Same people, same ruler v2 and same episodes as relapse_engine.py (anchor = first badge post with
an earlier post of theirs in the 60 days before; words = their posts in those 60 days; relapse = a
later badge within 180 days shows fewer days). What changes is how the words become a state:

    reader    sober_reader.read_post: every first-person saying about drinking is a record on one
              cell, the sober self (told true, told false or left behind)
    time      one unit = one day between posts (the app's own constants, lam = 0.01, no rivals,
              no rehearsal); records of one post arrive together
    reading   at the anchor post, where the person stands: risk = thr(E, A) - C, the distance below
              the proved home threshold (lean/Threshold.lean, Threshold.home_iff: a self comes home
              exactly when C > thr). Positive = the sober self will not come home on its own.

Tests (each must hold in BOTH stretches: 2019-2020, read before with the old reader, and a fresh
stretch never read by any reader):
    T1  risk predicts relapse: AUC >= 0.55 and one-sided permutation p < 0.05
    T2  risk beats two counts with no engine: the craving-word count (as before) and the tally of
        reader v3's own records (share of "not" records, told false / all), i.e. the dynamics add
        something to the reader
    T3  risk adds to the badge: inside four sober-day quartiles, mean AUC > 0.5, stratified p < 0.05
Also reported, no pass mark: coverage, whether the sober self comes home, and risk with one time
unit per post instead of per day.

    python experiments/relapse_v3.py stopdrinking.jsonl fresh.jsonl --labels 2019-2020 2021
"""

import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
sys.path.insert(0, HERE)

from objectiva.dynamics import Params, comes_home, home_threshold  # noqa: E402
from objectiva.lexomorph import Lexomorph  # noqa: E402
from objectiva.text import DEFAULT_LAMBDA, DEFAULT_PARAMS  # noqa: E402
from relapse_engine import CRAVE, DAY, WORD, auc, episode, load, perm_p, quartiles, strat_auc  # noqa: E402
from sober_reader import SOBER, read_post  # noqa: E402

P = Params(*DEFAULT_PARAMS)


def read(words: list[str], times: list[float], per_post: bool = False) -> dict | None:
    """The sober self at the last post, after living through the real gaps between posts."""
    lx = Lexomorph("me", P, DEFAULT_LAMBDA)
    last = None
    for text, t in zip(words, times):
        if last is not None:
            gap = 1.0 if per_post else max(0.0, (t - last) / DAY)
            if gap > 0:
                lx.live(gap)
        last = t
        recs = read_post(text)
        if recs:
            lx.hear(recs)
    cell = lx.cells.get(SOBER)
    if cell is None:
        return None
    C, E, A = cell.state
    thr = home_threshold(P, DEFAULT_LAMBDA, E, A, iters=16)
    return {"C": C, "E": E, "A": A, "thr": thr, "risk": thr - C, "home": comes_home(P, (C, E, A), DEFAULT_LAMBDA),
            "told_true": cell.told_true, "told_false": cell.told_false,
            "tally": cell.told_false / max(1, cell.told_true + cell.told_false)}


def people(path: str) -> list[dict]:
    out = []
    for author, posts in load(path).items():
        e = episode(posts)
        if e is None:
            continue
        n_words = sum(len(WORD.findall(w)) for w in e["words"])
        row = {"person": len(out), "days": e["days"], "relapse": e["relapse"], "posts": len(e["words"]),
               "words": n_words, "crave": 100 * sum(len(CRAVE.findall(w)) for w in e["words"]) / max(1, n_words)}
        r = read(e["words"], e["times"])
        if r is not None:
            row.update(r)
            row["risk_per_post"] = read(e["words"], e["times"], per_post=True)["risk"]
        out.append(row)
        if len(out) % 200 == 0:
            print(f"  read {len(out)} people", flush=True)
    return out


def analyse(rows: list[dict]) -> dict:
    got = [r for r in rows if "risk" in r]
    y = [r["relapse"] for r in got]
    res = {"people": len(rows), "relapsed": sum(r["relapse"] for r in rows), "read": len(got),
           "read_relapsed": sum(y)}
    if len(got) < 20 or not 0 < sum(y) < len(y):
        res["too_few"] = True
        return res
    risk = [r["risk"] for r in got]
    a = auc(risk, y)
    res["t1_auc"], res["t1_p"] = a, perm_p(risk, y, a)
    res["t1_pass"] = a >= 0.55 and res["t1_p"] < 0.05
    res["crave_auc"] = auc([r["crave"] for r in got], y)
    res["tally_auc"] = auc([r["tally"] for r in got], y)
    res["beats_crave"], res["beats_tally"] = a > res["crave_auc"], a > res["tally_auc"]
    res["t2_pass"] = res["beats_crave"] and res["beats_tally"]
    days = [r["days"] for r in got]
    res["days_auc"] = auc([-d for d in days], y)
    g = quartiles(days)
    s = strat_auc(risk, y, g)
    res["t3_auc"], res["t3_p"] = s, perm_p(risk, y, s, groups=g, seed=1)
    res["t3_pass"] = s is not None and s > 0.5 and res["t3_p"] < 0.05
    res["per_post_auc"] = auc([r["risk_per_post"] for r in got], y)
    res["home_relapsed"] = sum(r["home"] for r in got if r["relapse"]) / max(1, sum(y))
    res["home_kept"] = sum(r["home"] for r in got if not r["relapse"]) / max(1, len(y) - sum(y))
    return res


def f(x, d=2):
    return "n/a" if x is None else f"{x:.{d}f}"


def verdict(all_res: dict) -> str:
    ok = [r for r in all_res.values() if not r.get("too_few")]
    if len(ok) < len(all_res):
        return "Not enough people with a reading in one stretch: no verdict."
    t1 = all(r["t1_pass"] for r in ok)
    t2 = all(r["t2_pass"] for r in ok)
    t3 = all(r["t3_pass"] for r in ok)
    if t1 and t2 and t3:
        return ("**PASS in both stretches.** Reader v3 and the engine's sober self say who resets their badge, "
                "beyond the badge itself and beyond counting the same sayings.")
    if t1 and t3:
        if not all(r["beats_tally"] for r in ok):
            return ("**Reader v3 tracks relapse (T1, T3 pass in both stretches), but the engine's dynamics do no better "
                    "than counting the same sayings (T2 fails).** The gain is in the reader, not the equations.")
        return ("**Reader v3 and the dynamics track relapse (T1, T3 pass in both stretches), but a plain craving-word "
                "count does as well (T2 fails).**")
    if t1:
        return "**T1 passes in both stretches but T3 fails:** the reading mostly repeats what the badge already says."
    return "**FAIL.** Reader v3 does not say who resets their badge."


def report(all_res: dict) -> str:
    out = ["# Step 2, third try: reader v3 against relapse (r/stopdrinking badges)", "",
           "Pre-registered in PREREG.md. Each test must hold in both stretches of time.", ""]
    for label, r in all_res.items():
        out += [f"## {label}", "",
                f"{r['people']} people with a known outcome, {r['relapsed']} reset their badge. "
                f"Reader v3 heard the sober self for {r['read']} of them ({r['read_relapsed']} reset).", ""]
        if r.get("too_few"):
            out += ["Too few readings to test.", ""]
            continue
        out += [f"- Yardstick, sober days alone: AUC {f(r['days_auc'])}",
                f"- **T1** risk (distance below the home threshold): AUC {f(r['t1_auc'])}, p {f(r['t1_p'], 3)} "
                f"**{'PASS' if r['t1_pass'] else 'FAIL'}** (needs >= 0.55, p < 0.05)",
                f"- **T2** craving words AUC {f(r['crave_auc'])}, reader v3 tally AUC {f(r['tally_auc'])} "
                f"**{'PASS' if r['t2_pass'] else 'FAIL'}** (risk must beat both)",
                f"- **T3** inside sober-day quartiles: AUC {f(r['t3_auc'])}, p {f(r['t3_p'], 3)} "
                f"**{'PASS' if r['t3_pass'] else 'FAIL'}**",
                f"- No pass mark: sober self comes home for {f(100 * r['home_relapsed'], 0)}% of those who reset vs "
                f"{f(100 * r['home_kept'], 0)}% of those who kept; one time unit per post instead of per day: AUC "
                f"{f(r['per_post_auc'])}", ""]
    out += ["## Verdict", "", verdict(all_res), "",
            "AUC 0.5 = a coin, 1.0 = perfect. Relapse is read from the badge only, never from the words."]
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("posts", nargs="+")
    ap.add_argument("--labels", nargs="+")
    ap.add_argument("--out", default="relapse-v3-report.md")
    ap.add_argument("--json", default="relapse-v3-results.json")
    args = ap.parse_args()
    labels = args.labels or [os.path.basename(p) for p in args.posts]
    all_res, all_rows = {}, {}
    for label, path in zip(labels, args.posts):
        print(f"{label}: reading {path}", flush=True)
        rows = people(path)
        all_rows[label] = rows
        all_res[label] = analyse(rows)
    text = report(all_res)
    open(args.out, "w", encoding="utf-8").write(text)
    json.dump({"results": all_res, "people": all_rows}, open(args.json, "w", encoding="utf-8"), indent=1)
    print(text)


if __name__ == "__main__":
    main()
