"""Batch runs: many coded conversations from one spreadsheet, scored together.

The spreadsheet is a CSV file (Excel and Google Sheets both save one) with one row per line
of conversation, and one row per observation:

    conversation, line,                        speaker, attribute, observed
    c1,           Ana: I am kind.,
    c1,           Ben>Ana: You are not kind.,
    c1,           ,                            Ana,     kind,      eclipse
    c2,           Cy>Dee: You are what I say to be.,
    c2,           ,                            Dee,     self,      asis

Lines are said in the order they appear. A blank "conversation" carries on the one above.
Two optional columns set a conversation's own force ("force": a number or a shape spelled as
for --lam, such as ramp:0.01,2,0,20) and rivals ("rivals": kind, calm). Everything else comes
from the settings the batch is run with. Header names ignore case, spaces and underscores, and
"id" or "text" work as well as "conversation" or "line".

Each conversation is run on its own. The result lists every cell of every conversation with
its observed end, a score per conversation, and one pooled agreement and Cohen's kappa over
every observed cell in the batch.
"""

from __future__ import annotations

import csv
import io
from typing import Callable

from .observe import ENDS, cohen_kappa

LIMITS = {"conversations": 500, "lines": 5000}
COLUMNS = {
    "conversation": ("conversation", "id", "conv", "dialogue"),
    "line": ("line", "text", "utterance"),
    "speaker": ("speaker", "who", "person"),
    "attribute": ("attribute", "word", "description"),
    "observed": ("observed", "outcome", "end", "observedend"),
    "force": ("force", "lam", "lambda"),
    "rivals": ("rivals",),
}
TEMPLATE = (
    "conversation,line,speaker,attribute,observed,force,rivals\r\n"
    "c1,Ana: I am kind.,,,,,\r\n"
    "c1,Ben>Ana: You are not kind.,,,,,\r\n"
    "c1,,Ana,kind,unresolved,,\r\n"
    "c2,Cy>Dee: You are what I say to be.,,,,0.3,\r\n"
    "c2,,Dee,self,asis,,\r\n"
    "c3,Ana: I am kind.,,,,,\"kind, calm\"\r\n"
    "c3,Ben>Ana: You are not kind.,,,,,\r\n"
    "c3,Ana: I am calm.,,,,,\r\n"
    "c3,,Ana,calm,asis,,\r\n"
    "c3,,Ana,kind,vanature,,\r\n"
)


def _key(name: str) -> str:
    return "".join(ch for ch in name.lower() if ch.isalnum())


def parse_csv(text: str) -> list[dict]:
    """The conversations in a spreadsheet, in the order they first appear.

    Each is {"id", "lines", "observed": {speaker: {attribute: end}}, "force"?, "rivals"?,
    "problems": [..]}; a problem in one row is noted on its conversation, not raised."""
    text = text.lstrip("﻿")
    if not text.strip():
        raise ValueError("the spreadsheet is empty")
    try:
        dialect = csv.Sniffer().sniff(text[:4096], delimiters=",;\t")
    except csv.Error:
        dialect = csv.excel
    rows = list(csv.reader(io.StringIO(text), dialect))
    header = [_key(h) for h in rows[0]]
    col = {}
    for name, aliases in COLUMNS.items():
        for i, h in enumerate(header):
            if h in aliases and name not in col:
                col[name] = i
    if "conversation" not in col or ("line" not in col and "observed" not in col):
        raise ValueError("the first row must name the columns, with at least 'conversation' and 'line' "
                         "(and 'speaker', 'attribute', 'observed' for observations)")

    def get(row, name):
        i = col.get(name)
        return row[i].strip() if i is not None and i < len(row) else ""

    convs: dict[str, dict] = {}
    current = None
    total = 0
    for n, row in enumerate(rows[1:], start=2):
        if not any(c.strip() for c in row):
            continue
        cid = get(row, "conversation") or current
        if not cid:
            raise ValueError(f"row {n} has no conversation, and there is none above it to carry on")
        current = cid
        if cid not in convs:
            if len(convs) >= LIMITS["conversations"]:
                raise ValueError(f"at most {LIMITS['conversations']} conversations in one batch")
            convs[cid] = {"id": cid, "lines": [], "observed": {}, "problems": []}
        c = convs[cid]
        if get(row, "force"):
            c["force"] = get(row, "force")
        if get(row, "rivals"):
            c["rivals"] = get(row, "rivals")
        line = get(row, "line")
        if line:
            total += 1
            if total > LIMITS["lines"]:
                raise ValueError(f"at most {LIMITS['lines']} lines in one batch")
            c["lines"].append(line)
        obs = get(row, "observed").lower()
        if obs:
            who, what = get(row, "speaker"), get(row, "attribute")
            if obs not in ENDS:
                c["problems"].append(f"row {n}: observed {obs!r} is not one of {', '.join(ENDS)}")
            elif not who or not what:
                c["problems"].append(f"row {n}: an observation needs a speaker and an attribute")
            else:
                c["observed"].setdefault(who, {})[what] = obs
    if not convs:
        raise ValueError("the spreadsheet has a header but no rows")
    return list(convs.values())


def run_batch(run: Callable[[dict], dict], base: dict, conversations: list[dict]) -> dict:
    """Run every conversation with the `base` settings (a /run request without lines), letting a
    conversation's own force and rivals win, and score each against its observations."""
    cells, convs, pairs = [], [], []
    for c in conversations:
        body = {k: v for k, v in base.items() if k not in ("lines", "observed")}
        body["lines"] = c["lines"]
        if c.get("force"):
            body["force"] = c["force"]
        if c.get("rivals"):
            body["rivals"] = c["rivals"]
        body.update(c.get("settings") or {})  # a saved scenario brings its own timing and constants
        summary = {"id": c["id"], "lines": len(c["lines"]), "problems": list(c.get("problems", []))}
        try:
            if not c["lines"]:
                raise ValueError("no lines")
            out = run(body)
        except ValueError as e:
            summary["problems"].append(str(e))
            summary.update(cells=0, observed=sum(len(v) for v in c["observed"].values()), matched=0, rate=None)
            convs.append(summary)
            continue
        obs = c["observed"]
        seen = set()
        matched = n = 0
        for speaker, cs in out["final"].items():
            for cell in cs:
                o = obs.get(speaker, {}).get(cell["attribute"], "")
                seen.add((speaker, cell["attribute"]))
                cells.append({"conversation": c["id"], "speaker": speaker, "attribute": cell["attribute"],
                              "state": cell["state"], "verdict": cell["verdict"], "end": cell["end"],
                              "observed": o, "match": (cell["end"] == o) if o else None})
                if o:
                    n += 1
                    matched += cell["end"] == o
                    pairs.append((o, cell["end"]))
        for speaker, cs in obs.items():  # observed cells the engine never made are misses
            for attribute, o in cs.items():
                if (speaker, attribute) not in seen:
                    cells.append({"conversation": c["id"], "speaker": speaker, "attribute": attribute, "state": None,
                                  "verdict": "", "end": "none", "observed": o, "match": False})
                    n += 1
                    pairs.append((o, "none"))
        summary.update(cells=len(seen), observed=n, matched=matched, rate=matched / n if n else None,
                       force=out["force"]["spec"])
        convs.append(summary)
    confusion: dict[str, dict[str, int]] = {}
    for o, p in pairs:
        confusion.setdefault(o, {}).setdefault(p, 0)
        confusion[o][p] += 1
    matched = sum(o == p for o, p in pairs)
    return {"conversations": convs, "cells": cells,
            "pooled": {"n": len(pairs), "matched": matched, "rate": matched / len(pairs) if pairs else None,
                       "kappa": cohen_kappa(pairs), "confusion": confusion},
            "problems": sum(len(c["problems"]) for c in convs)}


def cells_csv(result: dict) -> str:
    """Every cell of a batch as CSV, one row per conversation, speaker and attribute."""
    buf = io.StringIO()
    w = csv.writer(buf, lineterminator="\r\n")
    w.writerow(["conversation", "speaker", "attribute", "C", "E", "A", "verdict", "end", "observed", "match"])
    for c in result["cells"]:
        st = c["state"] or ["", "", ""]
        w.writerow([c["conversation"], c["speaker"], c["attribute"], *[round(x, 6) if x != "" else "" for x in st],
                    c["verdict"], c["end"], c["observed"], "" if c["match"] is None else ("yes" if c["match"] else "no")])
    return buf.getvalue()


def coding_sheet(run: Callable[[dict], dict], base: dict, conversations: list[dict]) -> str:
    """A spreadsheet ready to code: each conversation's lines, then one row per cell the engine
    makes (speaker and attribute) with "observed" left empty for you to fill in, and a "notes"
    column. Opened again in the Batch tab once filled."""
    buf = io.StringIO()
    w = csv.writer(buf, lineterminator="\r\n")
    w.writerow(["conversation", "line", "speaker", "attribute", "observed", "notes"])
    for c in conversations:
        for line in c["lines"]:
            w.writerow([c["id"], line, "", "", "", ""])
        body = {k: v for k, v in base.items() if k not in ("lines", "observed")}
        body["lines"] = c["lines"]
        for speaker, cells in run(body)["final"].items():
            for cell in cells:
                w.writerow([c["id"], "", speaker, cell["attribute"], "", c.get("source", "")])
    return buf.getvalue()
