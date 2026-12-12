"""Public-domain diaries from Project Gutenberg as dated entries, for prediction 4 (people_fades.py).

Picks every English, non-fiction book in the Gutenberg catalogue whose subjects say "Diaries" (or
whose title says diary or journal), downloads its plain text, and cuts it into dated entries: a
paragraph that starts with a date ("January 1st.", "Monday, March 3, 1873.", "3rd March 1873",
"Jan. 1st (Lord's day)."), with the year carried over from headings like "JANUARY 1659-1660" or
"1873" when an entry leaves it out, and moved on by one when the months wrap past December.

A book is kept only if its dates look like a diary: at least --min-entries entries, over at least
half a year, mostly in order. Books by the same writer are joined into one writer, and a book whose
days are mostly already there (Pepys is on Gutenberg both whole and in volumes) is dropped.

Writes a CSV in the blog corpus layout people_fades.py reads (id, gender, age, topic, sign, date,
text; date as "14,May,1873"; id = the writer), and diaries-books.csv listing each book, how many
entries it gave, its span, and whether it was kept and why not. The texts stay on the machine that
runs this; only the list of books and the engine's numbers go back.

    python experiments/diaries.py --out diaries.csv            # downloads into gutenberg-cache/
    python experiments/people_fades.py diaries.csv --years 1500 1990 --out diary-fades.csv
"""

from __future__ import annotations

import argparse
import csv
import datetime
import io
import os
import re
import sys
import time
import urllib.request

CATALOG = "https://www.gutenberg.org/cache/epub/feeds/pg_catalog.csv"
TEXT = "https://www.gutenberg.org/cache/epub/{n}/pg{n}.txt"

MONTH_NAMES = ["January", "February", "March", "April", "May", "June", "July", "August", "September",
               "October", "November", "December"]
MONTH_RE = (r"(?P<mon>jan(?:uary|y)?|feb(?:ruary|y)?|mar(?:ch)?|apr(?:il)?|may|june?|july?|aug(?:ust)?|"
            r"sep(?:t(?:ember)?)?|oct(?:ober)?|nov(?:ember)?|dec(?:ember)?)\.?")
WEEKDAY = r"(?:(?:mon|tues?|wed(?:nes)?|thu(?:rs?)?|fri|sat(?:ur)?|sun)(?:day)?\.?,?\s+)?"
ORD = r"(?:st|nd|rd|th|d)?\.?"
LEAD = r"^[\s_*\[(\"'“‘-]*"
YEAR = r"(?P<year>1[5-9]\d\d)(?:\s*[-/–]\s*(?P<year2>\d{2,4}))?"
TAIL = r"(?=$|[\s.,;:—–\-)\]_*])"
# Month first: "January 1st", "Monday, March 3, 1873", "Jan. 1st (Lord's day)".
DATE_A = re.compile(LEAD + WEEKDAY + MONTH_RE + r"\s+(?P<day>\d{1,2})" + ORD + r"(?:,?\s+" + YEAR + r")?" + TAIL, re.I)
# Day first: "3rd March 1873", "Monday 3 March", "3d of March".
DATE_B = re.compile(LEAD + WEEKDAY + r"(?:the\s+)?(?P<day>\d{1,2})" + ORD + r"\s+(?:of\s+)?" + MONTH_RE
                    + r"(?:,?\s+" + YEAR + r")?" + TAIL, re.I)
# Day only, under the month of the entry before: "2nd. In the morning ..." (Pepys).
DATE_C = re.compile(LEAD + WEEKDAY + r"(?P<day>\d{1,2})(?:st|nd|rd|th|d)\.?" + r"(?=\s|$)", re.I)
# A heading that sets the year: "1873", "JANUARY 1659-1660", "Paris, 1876.", "CHAPTER III. 1874"
HEAD_YEAR = re.compile(r"\b" + YEAR + r"\b")

MONTH_NUM = {}
for i, m in enumerate(MONTH_NAMES, 1):
    for k in range(3, len(m) + 1):
        MONTH_NUM.setdefault(m[:k].lower(), i)
MONTH_NUM.update({"jany": 1, "feby": 2, "sept": 9})


def get(url: str, path: str, tries: int = 3) -> bytes | None:
    if os.path.exists(path) and os.path.getsize(path) > 0:
        return open(path, "rb").read()
    for k in range(tries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "diary-reader/1.0 (research)"})
            data = urllib.request.urlopen(req, timeout=60).read()
            open(path, "wb").write(data)
            time.sleep(1.0)  # be gentle with Project Gutenberg
            return data
        except Exception as e:  # noqa: BLE001
            print(f"  {url}: {e}", flush=True)
            time.sleep(3 * (k + 1))
    return None


def pick_books(catalog_csv: str, limit: int | None = None) -> list[dict]:
    """English non-fiction texts whose subjects say Diaries, or whose title says diary/journal."""
    out = []
    for row in csv.DictReader(io.StringIO(catalog_csv)):
        if row.get("Type") != "Text" or "en" not in (row.get("Language") or "").split("; "):
            continue
        subj, title = row.get("Subjects") or "", (row.get("Title") or "").replace("\n", " ")
        if re.search(r"fiction|juvenile|poetry|drama|periodicals", subj, re.I):
            continue
        if not (re.search(r"\bdiaries\b", subj, re.I) or re.search(r"\b(diary|diaries|journal|journals)\b", title, re.I)):
            continue
        if re.search(r"\b(magazine|review|quarterly|transactions|proceedings|index)\b", title, re.I):
            continue
        out.append({"id": int(row["Text#"]), "title": title, "author": (row.get("Authors") or "Unknown").split(";")[0].strip()})
    out.sort(key=lambda b: b["id"])
    return out[:limit] if limit else out


def body(text: str) -> str:
    """The book without the Project Gutenberg header and licence."""
    s = re.search(r"\*\*\*\s*START OF (?:THE|THIS) PROJECT GUTENBERG[^\n]*\n", text, re.I)
    e = re.search(r"\*\*\*\s*END OF (?:THE|THIS) PROJECT GUTENBERG", text, re.I)
    return text[s.end() if s else 0: e.start() if e else len(text)]


def year_of(m) -> int | None:
    if not m or not m.group("year"):
        return None
    y = int(m.group("year"))
    y2 = m.group("year2")
    if y2:  # "1659-60" / "1659-1660": old-style double year, the later is the new-style year
        y2n = int(y2) if len(y2) == 4 else (y // 100) * 100 + int(y2)
        if y < y2n <= y + 1:
            y = y2n
    return y


def entries(text: str) -> list[tuple[datetime.date, str]]:
    """Dated entries of one diary: [(date, text)], in the book's order."""
    paras = [p.strip() for p in re.split(r"\n\s*\n", body(text).replace("\r", "")) if p.strip()]
    out: list[list] = []
    year: int | None = None
    prev: datetime.date | None = None
    for p in paras:
        first = p.split("\n", 1)[0].strip()
        m = DATE_A.match(first) or DATE_B.match(first)
        if m is None and prev is not None:
            c = DATE_C.match(first)
            if c:
                day = int(c.group("day"))
                y, mon = prev.year, prev.month
                if day < prev.day:
                    y, mon = (y + 1, 1) if mon == 12 else (y, mon + 1)
                try:
                    d = datetime.date(y, mon, day)
                except ValueError:
                    d = None
                if d is not None and 0 <= (d - prev).days <= 31:
                    year, prev = d.year, d
                    out.append([d, [p]])
                    continue
        if m is None:
            # A short heading carrying a year sets the year for the entries under it.
            if len(first) <= 60 and len(p) <= 80:
                hy = HEAD_YEAR.search(first)
                if hy and not re.search(r"\b(page|vol|chapter \d)", first, re.I):
                    y = year_of(hy)
                    if y:
                        year = y
                        prev = None if prev is None or prev.year != y else prev
                        hm = re.match(r"[\W_]*" + MONTH_RE + r"[\s,.]", first + " ", re.I)
                        mon = MONTH_NUM.get(hm.group("mon").lower().rstrip(".")) if hm else None
                        if mon:  # "JANUARY 1660": day-only entries below it count from the 1st
                            prev = datetime.date(y, mon, 1) - datetime.timedelta(days=1)
            if out:
                out[-1][1].append(p)
            continue
        mon = MONTH_NUM.get(m.group("mon").lower().rstrip("."))
        day = int(m.group("day"))
        y = year_of(m)
        explicit = y is not None
        if not explicit:
            # A heading with a year inside the same paragraph's first line ("1660. January 1st") counts.
            y = year
        if mon is None or y is None or not 1 <= day <= 31:
            if out:
                out[-1][1].append(p)
            continue
        if not explicit and prev is not None and y == prev.year and mon < prev.month - 6:
            y += 1  # the months wrapped past December under one heading
        try:
            d = datetime.date(y, mon, day)
        except ValueError:
            if out:
                out[-1][1].append(p)
            continue
        if prev is not None and not explicit and (d - prev).days > 400:
            if out:
                out[-1][1].append(p)
            continue
        year, prev = d.year, d
        out.append([d, [p]])
    return [(d, "\n\n".join(ps)) for d, ps in out]


def judge(ents, min_entries: int) -> str:
    """'' if the dates look like a diary, else why not."""
    if len(ents) < min_entries:
        return f"only {len(ents)} dated entries"
    days = [d.toordinal() for d, _ in ents]
    if max(days) - min(days) < 182:
        return "spans under half a year"
    in_order = sum(1 for a, b in zip(days, days[1:]) if b >= a) / max(1, len(days) - 1)
    if in_order < 0.85:
        return f"dates out of order ({in_order:.0%} in order)"
    return ""


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--out", default="diaries.csv")
    ap.add_argument("--books-out", default="diaries-books.csv")
    ap.add_argument("--cache", default="gutenberg-cache")
    ap.add_argument("--min-entries", type=int, default=40)
    ap.add_argument("--limit", type=int, default=None, help="look at only the first N candidate books")
    ap.add_argument("--ids", default=None, help="comma-separated Gutenberg numbers to use instead of the catalogue")
    a = ap.parse_args()
    os.makedirs(a.cache, exist_ok=True)

    if a.ids:
        books = [{"id": int(x), "title": "", "author": f"book {x}"} for x in a.ids.split(",")]
    else:
        cat = get(CATALOG, os.path.join(a.cache, "pg_catalog.csv"))
        if cat is None:
            sys.exit("could not download the Gutenberg catalogue")
        books = pick_books(cat.decode("utf-8", "replace"), a.limit)
        if not books:
            sys.exit("no diaries found in the catalogue; its columns are: " + cat.decode("utf-8", "replace").split("\n", 1)[0])
    print(f"candidate books: {len(books)}", flush=True)

    found = []
    for k, b in enumerate(books, 1):
        raw = get(TEXT.format(n=b["id"]), os.path.join(a.cache, f"pg{b['id']}.txt"))
        if raw is None:
            b.update(entries=0, first="", last="", kept=0, why="download failed")
            continue
        ents = entries(raw.decode("utf-8", "replace"))
        why = judge(ents, a.min_entries)
        b.update(entries=len(ents), first=str(min(d for d, _ in ents)) if ents else "",
                 last=str(max(d for d, _ in ents)) if ents else "", kept=0, why=why,
                 words=sum(len(t.split()) for _, t in ents))
        if not why:
            found.append((b, ents))
        if k % 25 == 0:
            print(f"read {k} of {len(books)} books; {len(found)} look like diaries", flush=True)

    # Join books by writer, largest first; drop a book whose days the writer mostly has already.
    found.sort(key=lambda be: -len(be[1]))
    have: dict[str, set] = {}
    rows = []
    for b, ents in found:
        days = {d for d, _ in ents}
        seen = have.setdefault(b["author"], set())
        if len(days & seen) > 0.5 * len(days):
            b["why"] = "same days as another book by this writer"
            continue
        b["kept"] = 1
        for d, t in ents:
            if d in seen:
                continue
            rows.append({"id": b["author"], "gender": "", "age": "", "topic": f"pg{b['id']}", "sign": "",
                         "date": f"{d.day},{MONTH_NAMES[d.month - 1]},{d.year}", "text": t})
        seen |= days

    with open(a.out, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=["id", "gender", "age", "topic", "sign", "date", "text"])
        w.writeheader()
        w.writerows(rows)
    with open(a.books_out, "w", newline="", encoding="utf-8") as f:
        cols = ["id", "title", "author", "entries", "words", "first", "last", "kept", "why"]
        w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
        w.writeheader()
        w.writerows(books)
    kept = [b for b in books if b.get("kept")]
    print(f"diaries kept: {len(kept)} books by {len({b['author'] for b in kept})} writers; "
          f"{len(rows):,} dated entries -> {a.out}", flush=True)


if __name__ == "__main__":
    main()
