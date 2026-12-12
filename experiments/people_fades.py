"""Prediction 4 on real people's writing: when a self-description fades, does it come back, and
does it come back slower near the engine's tipping point?

Input: dated first-person writing, one row per post: who wrote it, when, and the text. The
default reader takes the Blog Authorship Corpus (blogtext.csv: id, gender, age, topic, sign,
date, text; 681,284 posts by 19,320 bloggers, dates like "14,May,2004").

For each post the built-in ingest reader (objectiva.ingest.statements, the one the Reddit
coding used) keeps only the writer's own identity statements: "I am X", "I am not X", and what
was left behind ("I used to be X", "I stopped X" -> "I am no longer X"). Each becomes an engine
line and the engine's reader (objectiva.text) names its word and record.

A fade is a post that says "not X" or "no longer X" after the same writer had said "I am X",
where the writer's last word about X before it was the "I am". It returns when the writer next
says "I am X". The engine runs one cell per (writer, word) with the app's constants, letting the
cell live between posts for the real time that passed (1 engine time unit = `--unit` days), and
reads the state (C, E, A) right after the fade. From that state it gives:

    home     the path from the state ends at Asis (holds)
    margin   C minus the threshold thr(E, A): the start comes home exactly when margin > 0
             (lean/Threshold.lean, home_iff); thr is read off a precomputed grid (thr-grid.json)

Prediction 4 in this setting: near the tipping point a self is slow to come back. So among fades
the engine sends home, a small margin should mean a later return (and fewer returns), and fades
below the threshold should come back least. Prediction 7: a "no longer" fade comes back less than
a plain "not".

Only derived numbers are written out (a hash of the writer id, the word, dates as day counts,
engine numbers): no one's writing leaves the machine that runs this.

    python experiments/people_fades.py blogtext.csv --out people-fades.csv
    python experiments/people_report.py people-fades.csv --out people-report.md
"""

from __future__ import annotations

import argparse
import bisect
import csv
import datetime
import hashlib
import json
import os
import re
import sys
from collections import defaultdict
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

from objectiva.dynamics import Params, simulate  # noqa: E402
from objectiva.ingest import statements  # noqa: E402
from objectiva.lexomorph import Lexomorph  # noqa: E402
from objectiva.text import DEFAULT_LAMBDA, DEFAULT_PARAMS, read_clauses  # noqa: E402

P = Params(*DEFAULT_PARAMS)
LAM = DEFAULT_LAMBDA
# Month names as they appear in the corpus (English, and the other languages some bloggers wrote in).
MONTHS = {}
for i, names in enumerate([
        "january janvier januar enero gennaio januari janeiro janvier stycznia leden tammikuu",
        "february fevrier février februar febrero febbraio februari fevereiro luty unor helmikuu",
        "march mars märz maerz marzo marco março maart marts marzec brezen maaliskuu",
        "april avril abril aprile kwiecien duben huhtikuu",
        "may mai mayo maggio mei maio maj kveten toukokuu",
        "june juin juni junio giugno junho czerwiec cerven kesakuu",
        "july juillet juli julio luglio julho lipiec cervenec heinakuu",
        "august aout août agosto augustus augusti sierpien srpen elokuu",
        "september septembre septiembre settembre setembro wrzesien zari syyskuu",
        "october octobre oktober octubre ottobre outubro oktober pazdziernik rijen lokakuu",
        "november novembre noviembre novembro listopad marraskuu",
        "december decembre décembre dezember diciembre dicembre dezembro december grudzien prosinec joulukuu"], 1):
    for n in names.split():
        MONTHS[n] = i
ROLE = re.compile(r"(?:a|an|the|one)\s", re.I)
YEARS = (1990, 2010)
PREFILTER = re.compile(r"\bi\s*(?:'|’)?\s*m\b|\bi\s+am\b|\bim\b|\bused\s+to\b|\bstopped\b|\bquit\b|\bgave\s+up\b", re.I)


def parse_date(s: str, years: tuple[int, int] = YEARS) -> datetime.date | None:
    """"14,May,2004" -> 2004-05-14; None when the month or the numbers cannot be read."""
    parts = [p.strip() for p in s.split(",")]
    if len(parts) != 3:
        return None
    try:
        day, year = int(parts[0]), int(parts[2])
    except ValueError:
        return None
    month = MONTHS.get(parts[1].lower().replace(".", ""))
    if month is None or not years[0] <= year <= years[1]:
        return None
    try:
        return datetime.date(year, month, day)
    except ValueError:
        return None


def records(text: str) -> list[tuple[str, int, str]]:
    """The writer's own identity statements in one post: [(word, sign, kind)], in order.

    sign is +1 for "I am X", -1 for "I am not X" or "no longer X"; kind is "am", "not" or "left";
    word is the engine reader's name for X, so different spellings of one description meet. role is
    1 when X was said as a thing one is ("a sailor", "an artist", "the mother"), not a state ("tired")."""
    if not PREFILTER.search(text):
        return []
    out = []
    for s in statements(text, []):
        if s.get("subject") != "i" or not s.get("what"):
            continue
        kind = "left" if s.get("left") else "not" if s["negated"] else "am"
        line = {"am": "I am {}.", "not": "I am not {}.", "left": "I am no longer {}."}[kind].format(s["what"])
        rs = [r for r in read_clauses(line) if r.attribute and r.record in ("told_true", "told_false", "left_behind")]
        if rs:
            role = int(bool(ROLE.match(s["what"])))
            out.append((rs[0].attribute, 1 if kind == "am" else -1, kind, role))
    return out


def read_corpus(path: str, limit: int | None = None):
    """Rows of the blog corpus as (writer, date, row number, text)."""
    csv.field_size_limit(1 << 30)
    with open(path, encoding="utf-8", errors="replace", newline="") as f:
        for i, row in enumerate(csv.DictReader(f)):
            if limit and i >= limit:
                break
            yield row["id"], row["date"], i, row["text"]


def _read_chunk(job):
    rows, years = job
    out, bad = [], 0
    for who, date, i, text in rows:
        d = parse_date(date, years)
        if d is None:
            bad += 1
            continue
        out.append((who, d.toordinal(), i, records(text)))
    return out, bad


def chunks(it, n):
    buf = []
    for x in it:
        buf.append(x)
        if len(buf) == n:
            yield buf
            buf = []
    if buf:
        yield buf


class ThresholdGrid:
    """thr(E, A) of lean/Threshold.lean on a grid, read by straight lines between grid points
    (thr is continuous, Curve.lean). Built by objectiva.dynamics.home_threshold."""

    def __init__(self, path: str):
        g = json.load(open(path))
        if list(g["params"]) != list(DEFAULT_PARAMS) or g["lam"] != LAM:
            raise ValueError("threshold grid was made for other constants")
        self.n, self.t = g["n"], g["thr"]

    def __call__(self, E: float, A: float) -> float:
        n = self.n
        x, y = min(max(E, 0.0), 1.0) * n, min(max(A, 0.0), 1.0) * n
        i, j = min(int(x), n - 1), min(int(y), n - 1)
        fx, fy = x - i, y - j
        t = self.t
        return ((1 - fx) * (1 - fy) * t[i][j] + fx * (1 - fy) * t[i + 1][j]
                + (1 - fx) * fy * t[i][j + 1] + fx * fy * t[i + 1][j + 1])


def home_time(s, t_end=2000.0, tol=0.05):
    """Engine time from s until the path is within tol of Asis (C, A near 1, E near 0); None if never."""
    tr = simulate(P, s, LAM, t_end, rtol=1e-7, atol=1e-9)
    for t, (C, E, A) in zip(tr.t, tr.states):
        if C > 1 - tol and E < tol and A > 1 - tol:
            return t
    return None


def _engine(job):
    """Run one (writer, word) cell through its dated records; one row per fade."""
    key, recs, last_day, unit, grid_path = job
    grid = ThresholdGrid(grid_path)
    who, word = key
    cell = Lexomorph(who)
    clock = None
    held_before = False  # the writer has said "I am X" at some point before
    last_sign = 0
    rows = []
    days = [r[0] for r in recs]
    role = int(any(r[4] for r in recs))
    for k, (day, order, sign, kind, _) in enumerate(recs):
        if clock is not None and day > clock:
            cell.live((day - clock) / unit)
        clock = day
        line = {"am": "I am {}.", "not": "I am not {}.", "left": "I am no longer {}."}[kind].format(word)
        cell.hear(read_clauses(line))
        if sign < 0 and held_before and last_sign > 0 and word in cell.cells:
            C, E, A = cell.cells[word].state
            thr = grid(E, A)
            later = next((r for r in recs[k + 1:] if r[2] > 0), None)
            ht = home_time((C, E, A)) if C > 0 else None
            rows.append({
                "writer": hashlib.sha1(who.encode()).hexdigest()[:10], "word": word, "kind": kind, "role": role,
                "day": day, "prior_am": sum(1 for r in recs[:k] if r[2] > 0),
                "prior_not": sum(1 for r in recs[:k] if r[2] < 0),
                "days_since_first": day - recs[0][0],
                "C": round(C, 5), "E": round(E, 5), "A": round(A, 5), "thr": round(thr, 5),
                "margin": round(C - thr, 5), "home": int(C - thr > 0),
                "engine_home_time": None if ht is None else round(ht, 3),
                "returned": int(later is not None),
                "return_days": None if later is None else later[0] - day,
                "followup_days": last_day - day,
                "posts_with_word_after": len(days) - k - 1,
            })
        if sign > 0:
            held_before = True
        last_sign = sign
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("corpus", help="blogtext.csv (id, gender, age, topic, sign, date, text)")
    ap.add_argument("--out", default="people-fades.csv")
    ap.add_argument("--unit", type=float, default=1.0, help="days per engine time unit (default 1)")
    ap.add_argument("--grid", default=os.path.join(HERE, "thr-grid.json"))
    ap.add_argument("--limit", type=int, default=None, help="read only the first N posts (a quick check)")
    ap.add_argument("--workers", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--years", type=int, nargs=2, default=list(YEARS),
                    help="keep posts dated in these years (default 1990 2010; diaries: 1500 1990)")
    a = ap.parse_args()
    years = tuple(a.years)

    per_writer = defaultdict(list)  # writer -> [(day, row, records)]
    n_posts = bad = with_rec = n_rec = 0
    with Pool(a.workers) as pool:
        for got, b in pool.imap(_read_chunk, ((c, years) for c in chunks(read_corpus(a.corpus, a.limit), 2000))):
            bad += b
            for who, day, i, recs in got:
                n_posts += 1
                per_writer[who].append((day, i))
                if recs:
                    with_rec += 1
                    n_rec += len(recs)
                    per_writer[who].append((day, i, recs))
            if n_posts and n_posts % 100000 < 2000:
                print(f"read {n_posts:,} posts", flush=True)
    print(f"posts read {n_posts:,} (dates not readable: {bad:,}); posts with an identity statement {with_rec:,}; "
          f"statements {n_rec:,}; writers {len(per_writer):,}", flush=True)

    jobs, stats = [], {"posts": n_posts, "bad_dates": bad, "posts_with_statement": with_rec, "statements": n_rec,
                       "writers": len(per_writer)}
    for who, items in per_writer.items():
        last_day = max(x[0] for x in items)
        words = defaultdict(list)
        for x in sorted(items, key=lambda x: (x[0], x[1])):
            if len(x) == 3:
                for order, (word, sign, kind, role) in enumerate(x[2]):
                    words[word].append((x[0], (x[1], order), sign, kind, role))
        for word, recs in words.items():
            signs = [r[2] for r in recs]
            if 1 in signs and -1 in signs[signs.index(1):]:
                jobs.append(((who, word), recs, last_day, a.unit, a.grid))
    print(f"(writer, word) pairs with a fade after an \"I am\": {len(jobs):,}", flush=True)
    rows = []
    with Pool(a.workers) as pool:
        for k, got in enumerate(pool.imap_unordered(_engine, jobs, chunksize=20)):
            rows.extend(got)
            if k and k % 5000 == 0:
                print(f"engine: {k:,} of {len(jobs):,}", flush=True)
    rows.sort(key=lambda r: (r["writer"], r["word"], r["day"]))
    if rows:
        with open(a.out, "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, fieldnames=list(rows[0]))
            w.writeheader()
            w.writerows(rows)
    stats.update({"pairs": len(jobs), "fades": len(rows), "unit_days": a.unit})
    json.dump(stats, open(os.path.splitext(a.out)[0] + "-counts.json", "w"), indent=1)
    print(f"fades {len(rows):,} -> {a.out}", flush=True)


if __name__ == "__main__":
    main()
