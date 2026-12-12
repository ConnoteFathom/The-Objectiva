"""Read people-fades.csv (from people_fades.py) and write what it says about predictions 4 and 7.

    python experiments/people_report.py people-fades.csv --out people-report.md

A fade counts for a window of W days only when the writer kept writing for at least W days after
it, so a blog that simply stopped is not read as a self that never came back. Every comparison
has a shuffle control: the same numbers with the outcomes shuffled among fades of the same kind
and the same number of earlier "I am"s (1, 2-3, 4 or more), so a result cannot come from how often
a word was said in the first place.
"""

from __future__ import annotations

import argparse
import json
import os

import numpy as np
import pandas as pd
from scipy.stats import kendalltau, spearmanr

BINS = [(-9, 0, "below the threshold (engine: does not come home)"), (0, 0.1, "just above (margin 0-0.1)"),
        (0.1, 0.3, "margin 0.1-0.3"), (0.3, 0.6, "margin 0.3-0.6"), (0.6, 9, "far above (margin over 0.6)")]
REPS = 2000


def strata(d: pd.DataFrame) -> pd.Series:
    am = np.where(d.prior_am <= 1, "1", np.where(d.prior_am <= 3, "2-3", "4+"))
    return pd.Series(am, index=d.index) + "|" + d.kind


def shuffled(d: pd.DataFrame, col: str, rng) -> pd.Series:
    """col shuffled within strata."""
    out = d[col].copy()
    for _, idx in d.groupby(strata(d)).groups.items():
        out.loc[idx] = rng.permutation(d.loc[idx, col].values)
    return out


def auc(score: np.ndarray, y: np.ndarray) -> float:
    """Chance that a fade that came back scores higher than one that did not (0.5 = no signal)."""
    pos, neg = score[y == 1], score[y == 0]
    if len(pos) == 0 or len(neg) == 0:
        return float("nan")
    r = pd.Series(np.concatenate([pos, neg])).rank().values
    return (r[:len(pos)].sum() - len(pos) * (len(pos) + 1) / 2) / (len(pos) * len(neg))


def pct(x: float) -> str:
    return "–" if x != x else f"{100 * x:.0f}%"


def window(df: pd.DataFrame, W: int) -> pd.DataFrame:
    d = df[df.followup_days >= W].copy()
    d["back"] = ((d.returned == 1) & (d.return_days <= W)).astype(int)
    return d


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("fades", nargs="+", help="people-fades.csv (one per engine time unit, if more than one)")
    ap.add_argument("--out", default="people-report.md")
    ap.add_argument("--json", default=None)
    ap.add_argument("--roles", action="store_true",
                    help='only fades of things one is ("I am a sailor"), not states ("I am tired")')
    ap.add_argument("--title", default="Prediction 4 on people's writing")
    a = ap.parse_args()
    rng = np.random.default_rng(0)
    md, js = [], {}
    for path in a.fades:
        df = pd.read_csv(path)
        if a.roles:
            df = df[df.role == 1].reset_index(drop=True) if "role" in df else df.iloc[0:0]
        counts_path = os.path.splitext(path)[0] + "-counts.json"
        counts = json.load(open(counts_path)) if os.path.exists(counts_path) else {}
        unit = counts.get("unit_days", "?")
        res = {"counts": counts, "fades": len(df)}
        only = " — only things one is (\"I am a ...\")" if a.roles else ""
        md.append(f"# {a.title} ({os.path.basename(path)}{only}, 1 engine unit = {unit} days)\n")
        if len(df) == 0:
            md.append("No fades.\n")
            continue
        if counts:
            md.append(f"Posts {counts['posts']:,} by {counts['writers']:,} writers; {counts['posts_with_statement']:,} "
                      f"posts hold {counts['statements']:,} identity statements; {counts['pairs']:,} (writer, word) "
                      f"pairs have a fade after an \"I am\"; {len(df):,} fades in all.\n")
        md.append(f"Engine verdict at the fade: {pct(df.home.mean())} come home (margin > 0). "
                  f"Kinds: {', '.join(f'{k} {v:,}' for k, v in df.kind.value_counts().items())}.\n")
        near_gone, near_thr = int((df.C <= 0.3).sum()), int((df.margin.abs() <= 0.1).sum())
        res.update({"near_gone": near_gone, "near_threshold": near_thr})
        js[f"{path}|counts"] = res
        md.append(f"Where prediction 4 applies: {near_gone:,} fades left the self near-gone (C at most 0.3); "
                  f"{near_thr:,} landed within 0.1 of the threshold. Smallest margin above it: "
                  f"{df[df.margin > 0].margin.min() if (df.margin > 0).any() else float('nan'):.2f}.\n")
        for W in (30, 90):
            d = window(df, W)
            if len(d) < 20:
                md.append(f"## {W}-day window: too few fades ({len(d)})\n")
                continue
            r = {"n": len(d), "back": float(d.back.mean())}
            md.append(f"## Came back within {W} days (fades followed by at least {W} days of writing: {len(d):,})\n")
            md.append("| Engine state right after the fade | Fades | Came back | Median days to come back |")
            md.append("| --- | --- | --- | --- |")
            r["bins"] = []
            for lo, hi, name in BINS:
                b = d[(d.margin > lo) & (d.margin <= hi)]
                med = b[b.back == 1].return_days.median() if len(b) else float("nan")
                r["bins"].append({"bin": name, "n": len(b), "back": float(b.back.mean()) if len(b) else None,
                                  "median_days": None if med != med else float(med)})
                md.append(f"| {name} | {len(b):,} | {pct(b.back.mean()) if len(b) else '–'} | "
                          f"{'–' if med != med else f'{med:.0f}'} |")
            # 1. does the engine's margin tell which fades come back, beyond how often the word was said?
            y = d.back.values
            a_m = auc(d.margin.values, y)
            a_c = auc((d.prior_am - d.prior_not).values.astype(float), y)
            null = [auc(d.margin.values, shuffled(d, "back", rng).values) for _ in range(REPS)]
            p_auc = (1 + sum(x >= a_m for x in null)) / (REPS + 1)
            r.update({"auc_margin": a_m, "auc_counts": a_c, "auc_null_mean": float(np.mean(null)), "p_auc": p_auc})
            md.append(f"\nWhich fades come back: the engine's margin scores {a_m:.3f} (0.5 = no better than chance; "
                      f"shuffled within strata {np.mean(null):.3f}, p = {p_auc:.4f}). A plain count of \"I am\" minus "
                      f"\"not\" before the fade scores {a_c:.3f}.")
            below, above = d[d.margin <= 0], d[d.margin > 0]
            if len(below) >= 5 and len(above) >= 5:
                diff = above.back.mean() - below.back.mean()
                nd = []
                for _ in range(REPS):
                    s = shuffled(d, "back", rng)
                    nd.append(s[d.margin > 0].mean() - s[d.margin <= 0].mean())
                p = (1 + sum(x >= diff for x in nd)) / (REPS + 1)
                r.update({"home_back": float(above.back.mean()), "not_home_back": float(below.back.mean()), "p_home": p})
                md.append(f"Engine says home: {pct(above.back.mean())} came back; engine says not home: "
                          f"{pct(below.back.mean())} (shuffle p = {p:.4f}).")
            # 2. prediction 4: slower near the threshold (among fades the engine sends home that came back)
            h = d[(d.margin > 0) & (d.back == 1)]
            if len(h) >= 20:
                rho = spearmanr(h.margin, h.return_days)[0]
                nr = [spearmanr(h.margin, shuffled(h, "return_days", rng))[0] for _ in range(REPS)]
                p = (1 + sum(x <= rho for x in nr)) / (REPS + 1)
                ht = h.dropna(subset=["engine_home_time"])
                rho_t = spearmanr(ht.engine_home_time, ht.return_days)[0] if len(ht) >= 20 else float("nan")
                r.update({"rho_margin_days": rho, "p_slowing": p, "n_slowing": len(h), "rho_enginetime_days": rho_t})
                md.append(f"\nPrediction 4 (slower near the tipping point): among {len(h):,} fades the engine sends home "
                          f"that came back, margin vs days to come back: Spearman {rho:+.3f} (predicted negative; "
                          f"shuffle p = {p:.4f}). Engine time to come home vs days: {rho_t:+.3f} (predicted positive).")
            # 3. prediction 7: "no longer" comes back less than "not"
            L, N = d[d.kind == "left"], d[d.kind == "not"]
            if len(L) >= 5 and len(N) >= 5:
                diff = N.back.mean() - L.back.mean()
                nd = []
                for _ in range(REPS):
                    am = np.where(d.prior_am <= 1, 0, np.where(d.prior_am <= 3, 1, 2))
                    s = d.back.copy()
                    for g in (0, 1, 2):
                        idx = d.index[am == g]
                        s.loc[idx] = rng.permutation(d.loc[idx, "back"].values)
                    nd.append(s[d.kind == "not"].mean() - s[d.kind == "left"].mean())
                p = (1 + sum(x >= diff for x in nd)) / (REPS + 1)
                r.update({"left_n": len(L), "left_back": float(L.back.mean()), "not_n": len(N),
                          "not_back": float(N.back.mean()), "p_left": p})
                md.append(f"\nPrediction 7 (\"no longer\" stays gone): \"no longer\" fades came back {pct(L.back.mean())} "
                          f"of {len(L):,}; plain \"not\" {pct(N.back.mean())} of {len(N):,} (shuffle p = {p:.4f}).")
            js[f"{path}|{W}"] = r
            md.append("")
        # 4. slowing before a loss: return times over successive fades of one (writer, word)
        seqs = []
        for (w, word), g in df.sort_values("day").groupby(["writer", "word"]):
            if len(g) < 3:
                continue
            last = g.iloc[-1]
            lost = last.returned == 0 and last.followup_days >= 90
            rd = g[g.returned == 1].return_days.values
            if len(rd) >= 3:
                seqs.append((lost, kendalltau(range(len(rd)), rd)[0]))
        if seqs:
            lost_t = [t for lost, t in seqs if lost and t == t]
            kept_t = [t for lost, t in seqs if not lost and t == t]
            js[f"{path}|before_loss"] = {"lost_n": len(lost_t), "kept_n": len(kept_t),
                                         "lost_tau": float(np.mean(lost_t)) if lost_t else None,
                                         "kept_tau": float(np.mean(kept_t)) if kept_t else None}
            md.append("## Slowing before a loss\n")
            md.append(f"Words a writer let fade and come back at least three times: {len(seqs):,}. Trend of the "
                      f"days to come back over successive fades (Kendall tau, positive = getting slower): before a "
                      f"final loss {np.mean(lost_t) if lost_t else float('nan'):+.3f} (n = {len(lost_t)}); "
                      f"no final loss {np.mean(kept_t) if kept_t else float('nan'):+.3f} (n = {len(kept_t)}).\n")
        top = df.word.value_counts().head(15)
        md.append("## Most common faded words\n")
        md.append("| Word | Fades | Came back (any time) | Engine says home |")
        md.append("| --- | --- | --- | --- |")
        for word, n in top.items():
            g = df[df.word == word]
            md.append(f"| {word} | {n:,} | {pct(g.returned.mean())} | {pct(g.home.mean())} |")
        md.append("")
    open(a.out, "w", encoding="utf-8").write("\n".join(md) + "\n")
    json.dump(js, open(a.json or os.path.splitext(a.out)[0] + ".json", "w"), indent=1, default=float)
    print("\n".join(md))


if __name__ == "__main__":
    main()
