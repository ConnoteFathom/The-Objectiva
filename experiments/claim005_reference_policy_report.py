"""Synthetic arithmetic only for Step 6.7m; no collection, no registration."""
from dataclasses import asdict
import hashlib
import json
import math
from pathlib import Path

from experiments import claim005_feasibility as s
from experiments import claim005_measurement as m
from experiments import claim005_pilot as p
from experiments import claim005_qualification as q
from experiments import claim005_reference_policy as r


def logits(ch, prob):
    pos, neg, _ = p.response_slots("instrument", ch)
    result = dict.fromkeys(p.vocabulary(), -30.)
    result[pos] = math.log(prob)
    result[neg] = math.log1p(-prob)
    return result


def records():
    return [{"cell": cell, "logits": {role: {"C": logits("C", .1+.8*cell[1]),
                        "E": logits("E", .1+.8*cell[2])} for role in r.ROLES}}
            for cell in r.CELLS]


def shortcuts():
    rows = []
    for cell in p.shortcut_contract("instrument"):
        log = dict.fromkeys(p.vocabulary(), -30.)
        log[cell["positive_response"]] = 3. if cell["expected_positive"] else 0.
        log[cell["negative_response"]] = 0. if cell["expected_positive"] else 3.
        rows.append({"cell": cell["id"], "logits": log})
    return rows


def report():
    box = s.AffineBox(q.Interval(.099, .101), q.Interval(.899, .901))
    boxes = dict.fromkeys(("C", "E"), box)
    data = records()
    good = r.block_reference(data, boxes)
    good["shortcut"] = r.shortcut_reference(shortcuts())
    # Repeated artificial summaries only; no independent samples generated.
    summary = r._summarize({f"artificial:{i}": good for i in range(128)})
    cases = {}
    for raw, target in ((.10, 0.), (.90, 1.), (.50, .5), (.04, 0.), (.96, 1.)):
        v = r.signed_score(q.Interval(raw, raw), box)
        dev = r.difference(v, q.Interval(target, target))
        cases[str(raw)] = {"target": target, "score": asdict(v), "deviation": asdict(dev),
                           "within_margin": r.max_abs(dev) <= r.MARGIN}
    strict = m.bank_bounds(data[0]["logits"], boxes, floor=.05)
    bad = records()
    idx = next(i for i, row in enumerate(bad) if row["cell"][1] == 0.)
    bad[idx]["logits"]["reference"]["C"] = logits("C", .04)
    wrong = r.block_reference(bad, boxes)
    # Same represented endpoint values for the two candidate interval methods.
    n = 10_000
    values = [(f"ruler_fit:{i}", [q.Interval(v+(i%2-.5)*.02, v+(i%2-.5)*.02)
                                 for v in (.1, .9, .1, .9)]) for i in range(n)]
    h = m.ruler_boxes(values, [b for b, _ in values], .01)
    eb = r.bernstein_ruler_candidate(values, [b for b, _ in values], .01)
    return {"scope": "artificial fixtures only; no measurement or empirical sample size",
            "status": "POINT_ONLY", "adopted": False,
            "method_sha256": hashlib.sha256(Path(r.__file__).read_bytes()).hexdigest(),
            "anchor_cases": cases, "assigned_rows": len(good["rows"]),
            "good_block_failures": good["failures"], "shortcut_failures": good["shortcut"]["failures"],
            "bad_block_failures": wrong["failures"], "artificial_128_summary": summary,
            "strict_force_diagnostic": strict["status"],
            "anchor_ceiling_alpha_0.01": {str(x): (.01/8)**(x/(1+x)) for x in (.5, 1, 2, 4)},
            "ruler_precision_fixture": {"n": n, "alpha": .01, "sd_approx": .01,
                "hoeffding_radius": h["radius"], "bernstein_radii": eb["radii"],
                "hoeffding_intervals": [asdict(v) for v in h["intervals"]],
                "bernstein_intervals": [asdict(v) for v in eb["intervals"]],
                "note": "unadopted variance-adaptive ruler, no joint family registered"}}


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True, allow_nan=False))
