"""Theory checks: three of the theory's testable predictions, checked against marks you already made.

The predictions come from results proved in Lean (lean/README.md); the full list, with what would
refute each one, is the "testable predictions" write-up. These three need only the words and your
marks of what really happened, so they run on My pieces with no blind marking and no outside help:

1. The order rule (Return.lean, Kamke's order; Soundness.not_slowed). If one self-description
   starts ahead of another on all three numbers (more held, C; less outside "not", E; more whole, A),
   it never ends worse. Ends are ranked holds > defined by what it is not / unresolved / displaced
   > let go. The check counts pairs that break the rule and compares with the same marks shuffled.

2. An Eclipse keeps both sides (Eclipse.lean, Entropy.eclipse_entropy_pos). A self defined by what
   it is not still holds something and still carries the "not": each one you marked Eclipse
   should start with C > 0 and E > 0.

3. Left behind is not let go (the owner's "used to", 2026-12-06; Rivals.face_C). Only a self with
   nothing left is let go for good. A self the words leave behind ("I am no longer X") still keeps a
   trace, so none you marked should be let go.

A cell "starts" where its words left it: its state right after the last line that spoke of it, before
the equations run on.
"""

from __future__ import annotations

import random
from typing import Callable

RANK = {"asis": 2, "eclipse": 1, "unresolved": 1, "displaced": 1, "vanature": 0}
SHUFFLES = 1000


def starts(run: dict) -> dict[tuple[str, str], dict]:
    """Every cell of a run (web.run_lines) where its words left it: {(speaker, attribute): {"state", "left_behind"}}."""
    out: dict[tuple[str, str], dict] = {}
    for step in run.get("steps", []):
        heard = step.get("heard") or {}
        touched = {(n, r["attribute"]): r["record"] for n, trace in heard.items() for r in trace if r.get("attribute")}
        for n, cells in step.get("cells", {}).items():
            for c in cells:
                key = (n, c["attribute"])
                if key in touched:
                    cell = out.setdefault(key, {"left_behind": False})
                    cell["state"] = tuple(c["state"])
                    cell["left_behind"] |= touched[key] == "left_behind"
    return out


def ahead(a, b) -> bool:
    """a is ahead of b in Kamke's order (C up, E down, A up) and not the same point."""
    return a != b and a[0] >= b[0] and a[1] <= b[1] and a[2] >= b[2]


def order_pairs(states: list, marks: list[str]) -> tuple[int, int, list[tuple[int, int]]]:
    """(kept, broken, the broken pairs as (ahead, behind) indexes) over every ordered pair of cells."""
    kept = broken = 0
    bad = []
    for i, a in enumerate(states):
        for j, b in enumerate(states):
            if i != j and ahead(a, b):
                if RANK[marks[i]] >= RANK[marks[j]]:
                    kept += 1
                else:
                    broken += 1
                    bad.append((i, j))
    return kept, broken, bad


def order_rule(states: list, marks: list[str], shuffles: int = SHUFFLES, seed: int = 0) -> dict:
    """The order rule with a chance level: the same marks shuffled at random `shuffles` times."""
    kept, broken, bad = order_pairs(states, marks)
    pairs = kept + broken
    out = {"pairs": pairs, "broken": broken, "share": broken / pairs if pairs else None, "bad": bad,
           "chance": None, "p": None}
    if not pairs or len(set(marks)) < 2:
        return out
    rng = random.Random(seed)
    shares = []
    for _ in range(shuffles):
        m = marks[:]
        rng.shuffle(m)
        k, b, _ = order_pairs(states, m)
        shares.append(b / (k + b))
    out["chance"] = sum(shares) / len(shares)
    out["p"] = sum(s <= out["share"] for s in shares) / len(shares)  # how often chance did as well
    return out


def check_pieces(run: Callable[[dict], dict], base: dict, pieces: list[dict]) -> dict:
    """Run every piece with its saved settings and check the three predictions against its marks."""
    cells, problems = [], []
    for p in pieces:
        if not p.get("observed") or not p.get("lines"):
            continue
        body = {k: v for k, v in base.items() if k not in ("lines", "observed")}
        body["lines"] = p["lines"]
        for k in ("force", "rivals"):
            if p.get(k):
                body[k] = p[k]
        body.update({k: v for k, v in (p.get("settings") or {}).items()
                     if k in ("gap", "t_end", "params", "kappa", "rho", "omega", "shared_not")})
        try:
            out = run(body)
        except ValueError as e:
            problems.append({"piece": p["name"], "problem": str(e)})
            continue
        found = starts(out)
        for speaker, marks in p["observed"].items():
            for attribute, mark in marks.items():
                s = found.get((speaker, attribute))
                if s and mark in RANK:
                    cells.append({"piece": p["name"], "speaker": speaker, "attribute": attribute,
                                  "state": [round(x, 4) for x in s["state"]], "mark": mark,
                                  "left_behind": s["left_behind"]})
    order = order_rule([tuple(c["state"]) for c in cells], [c["mark"] for c in cells])
    order["bad"] = [{"ahead": cells[i], "behind": cells[j]} for i, j in order["bad"][:50]]
    order["starts"] = len({tuple(c["state"]) for c in cells})
    eclipses = [c for c in cells if c["mark"] == "eclipse"]
    left = [c for c in cells if c["left_behind"]]
    return {
        "cells": len(cells), "pieces": len({c["piece"] for c in cells}), "problems": problems,
        "order": order,
        "eclipse": {"marked": len(eclipses), "both_sides": sum(c["state"][0] > 0 and c["state"][1] > 0 for c in eclipses),
                    "not": [c for c in eclipses if not (c["state"][0] > 0 and c["state"][1] > 0)]},
        "left_behind": {"cells": len(left), "let_go": [c for c in left if c["mark"] == "vanature"]},
    }
