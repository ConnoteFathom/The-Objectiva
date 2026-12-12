"""Sweeps: run the same conversation many times, changing one setting across a range,
and find where each cell's end changes.

A sweep takes a request the way the page sends one to /run, the name of the setting to
vary, and a range. It runs the conversation once per value, then narrows down every
place where a cell's end flips (asis to eclipse, say) by halving the gap between the two
values on either side, so a threshold is reported more finely than the grid.
"""

from __future__ import annotations

import math
from typing import Callable

from .observe import clean
from .text import DEFAULT_PARAMS

# What a sweep can vary: its name in a request, and how the page labels it.
VARIABLES = {
    "lam": "steady force λ",
    "alpha": "α restore", "beta": "β erase", "gamma": "γ erode", "delta": "δ reinforce", "eta": "η cohere",
    "kappa": "rivalry κ", "rho": "rehearsal ρ", "omega": "“we” coupling ω", "kappa_r": "shared hold κᵣ",
    "gap": "time between lines", "t_end": "time after last line",
}
PARAMS = ("alpha", "beta", "gamma", "delta", "eta")
LIMITS = {"steps": (3, 41), "refine": 8, "flips": 12}


def with_value(body: dict, vary: str, v: float) -> dict:
    """The request with one setting replaced. Varying λ makes the force steady at that value."""
    out = dict(body)
    if vary == "lam":
        out["force"] = v
    elif vary in PARAMS:
        params = list(body.get("params") or DEFAULT_PARAMS)
        params[PARAMS.index(vary)] = v
        out["params"] = params
    else:
        out[vary] = v
    return out


def grid(lo: float, hi: float, steps: int, log: bool) -> list[float]:
    if log:
        a, b = math.log(lo), math.log(hi)
        vs = [math.exp(a + (b - a) * k / (steps - 1)) for k in range(steps)]
    else:
        vs = [lo + (hi - lo) * k / (steps - 1) for k in range(steps)]
    return [float(f"{v:.12g}") for v in vs]  # 0.001, not 0.0010000000000000002


def _ends(out: dict) -> dict[tuple[str, str], dict]:
    return {(n, c["attribute"]): {"state": c["state"], "end": c["end"]} for n, cells in out["final"].items() for c in cells}


def sweep(run: Callable[[dict], dict], body: dict, vary: str, lo: float, hi: float, steps: int = 21,
          log: bool = False, refine: int = 6) -> dict:
    """Run `body` once per value of `vary` from lo to hi, and locate every flip in a cell's end.

    `run` is what answers /run (a request in, a result with "final" out). Each flip is narrowed
    `refine` times by halving, so it is pinned within (gap between grid values) / 2**refine.

    When the request carries observations ("observed", see observe.py), the result also has
    "agreement": the share of observed cells the engine gets right at each value, and "best":
    the values where that share is highest."""
    if vary not in VARIABLES:
        raise ValueError(f"a sweep can vary one of: {', '.join(VARIABLES)}")
    if not (math.isfinite(lo) and math.isfinite(hi)) or not lo < hi:
        raise ValueError("the sweep needs a start below its end")
    if log and lo <= 0:
        raise ValueError("a log scale needs a start above 0")
    if vary in PARAMS and lo <= 0:
        raise ValueError(f"{VARIABLES[vary]} must stay above 0")
    if lo < 0:
        raise ValueError(f"{VARIABLES[vary]} cannot go below 0")
    smin, smax = LIMITS["steps"]
    if not smin <= steps <= smax:
        raise ValueError(f"a sweep takes between {smin} and {smax} steps")
    refine = max(0, min(int(refine), LIMITS["refine"]))

    seen: dict[float, dict] = {}

    def at(v: float) -> dict:
        if v not in seen:
            seen[v] = _ends(run(with_value(body, vary, v)))
        return seen[v]

    values = grid(lo, hi, steps, log)
    runs = [at(v) for v in values]
    keys = list(dict.fromkeys(k for r in runs for k in r))
    cells = [{"speaker": n, "attribute": a,
              "ends": [r[(n, a)]["end"] if (n, a) in r else None for r in runs],
              "states": [r[(n, a)]["state"] if (n, a) in r else None for r in runs]} for n, a in keys]

    observed = [(n, a, e) for n, cells in clean(body.get("observed")).items() for a, e in cells.items()]

    flips = []
    for c in cells:
        key = (c["speaker"], c["attribute"])
        for i in range(steps - 1):
            e0, e1 = c["ends"][i], c["ends"][i + 1]
            if e0 is None or e1 is None or e0 == e1:
                continue
            a, b = values[i], values[i + 1]
            if len(flips) < LIMITS["flips"]:
                for _ in range(refine):
                    m = math.sqrt(a * b) if log else (a + b) / 2
                    em = at(m).get(key, {}).get("end")
                    if em == e0:
                        a = m
                    else:
                        b, e1 = m, em
            flips.append({"speaker": key[0], "attribute": key[1], "from": e0, "to": e1,
                          "between": [a, b], "at": math.sqrt(a * b) if log else (a + b) / 2})
    out = {"vary": vary, "label": VARIABLES[vary], "log": log, "values": values, "cells": cells,
           "flips": flips, "runs": len(seen)}
    if observed:
        rates = [sum(r.get((n, a), {}).get("end") == e for n, a, e in observed) / len(observed) for r in runs]
        top = max(rates)
        out.update(agreement=rates, observed=len(observed), best={"rate": top, "values": [v for v, r in zip(values, rates) if r == top]})
    return out
