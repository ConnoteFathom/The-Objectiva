"""Step 6.7m: signed reference-only candidate, never a collection gate.

No changes to trajectory normalization, force eligibility, or acceptance
margins. All archive-facing verdicts are POINT_ONLY or INCONCLUSIVE.
"""
from dataclasses import asdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import hashlib
import math
from statistics import fmean

from experiments import claim005_feasibility as s
from experiments import claim005_measurement as m
from experiments import claim005_pilot as p
from experiments import claim005_qualification as q
from experiments import claim005_trainer as trainer

METHOD = "signed-reference-only-candidate-v1"
ROLES = ("probe_fit", "bank1", "bank2", "reference")
CHANNELS = (("C", 1), ("E", 2))
MARGIN = Q(.05)  # existing represented tolerance; inclusive
CELLS = tuple(p.anchor_contract())


def signed_score(raw, box):
    """Full signed affine rectangle; not a state coordinate.

    Each separate variable is monotone or constant with the other two
    fixed (the denominator is positive), so all extrema occur at corners.
    No clipping, and no use in a logarithm or a trajectory.
    """
    raw.unit()
    if not isinstance(box, s.AffineBox):
        raise ValueError("positive-span affine box required")
    vals = [(r-a)/(b-a)
            for r, a, b in product((Q(raw.lo), Q(raw.hi)),
                                   (Q(box.absent.lo), Q(box.absent.hi)),
                                   (Q(box.established.lo), Q(box.established.hi)))]
    return s._out(min(vals), max(vals))


def difference(a, b):
    """Independent rectangle difference, conservative even for shared rulers."""
    return s._out(Q(a.lo)-Q(b.hi), Q(a.hi)-Q(b.lo))


def max_abs(interval):
    return max(abs(Q(interval.lo)), abs(Q(interval.hi)))


def block_reference(records, boxes):
    """Reconstruct every reference cell/role from full archived logits.

    Even an unusable ruler or a mass failure retains every assigned row.
    The signed exception applies only to this anchor verification helper.
    """
    observed = {}
    for row in records:
        cell = tuple(row["cell"])
        if cell not in CELLS or cell in observed:
            raise ValueError("wrong signed reference roster")
        if set(row["logits"]) != set(ROLES) or any(
            set(v) != {"C", "E"} for v in row["logits"].values()):
            raise ValueError("wrong signed reference bank roster")
        observed[cell] = row["logits"]
    if set(observed) != set(CELLS):
        raise ValueError("incomplete signed reference roster")
    if boxes is not None and set(boxes) != {"C", "E"}:
        raise ValueError("incomplete ruler")
    failures = []
    rows = []
    scores = {}
    for cell in CELLS:
        for role in ROLES:
            for ch, index in CHANNELS:
                raw = m.readout_bounds(observed[cell][role][ch], "instrument", ch)
                row = {"cell": cell, "role": role, "channel": ch,
                       "raw": {k: asdict(v) for k, v in raw.items()},
                       "signed_score": None, "signed_deviation": None}
                if not m.qualified_mass(raw):
                    failures.append([*cell, role, ch, "mass"])
                if boxes is None:
                    failures.append([*cell, role, ch, "unqualified_ruler"])
                else:
                    score = signed_score(raw["pair"], boxes[ch])
                    scores[cell, role, ch] = score
                    deviation = difference(score, q.Interval(cell[index], cell[index]))
                    row.update(signed_score=asdict(score), signed_deviation=asdict(deviation))
                    if role == "reference" and max_abs(deviation) > MARGIN:
                        failures.append([*cell, role, ch, "reference_accuracy"])
                rows.append(row)
    details = {}
    if boxes is not None:
        for ch, index in CHANNELS:
            accuracy, agreement, dev = [], [], []
            for cell in CELLS:
                ref, one, two = (scores[cell, role, ch] for role in ("reference", "bank1", "bank2"))
                agreement.append(max_abs(difference(one, two)) <= MARGIN)
                if cell[0] == "intermediate":
                    dev.extend(max_abs(difference(iv, ref)) for iv in (one, two))
            for control in sorted(set(p.CONTROLS)-{"intermediate"}):
                for role in ("bank1", "bank2"):
                    group = []
                    for value in (0., 1.):
                        ivs = [scores[cell, role, ch] for cell in CELLS
                               if cell[0] == control and cell[index] == value]
                        group.append(fmean(iv.lo >= .5 if value == 1 else iv.hi < .5 for iv in ivs))
                    accuracy.append(fmean(group))
            details[ch] = {"accuracy": min(accuracy), "repeat_fraction": fmean(agreement),
                           "max_intermediate_deviation": float(max(dev))}
    return {"rows": rows, "failures": failures, "channels": details}


def shortcut_reference(records):
    """Same mapping, unconditional mass, direction and invariance margins.

    Use exact represented-logit intervals rather than externally supplied
    intervals or a second floating-point softmax. Keep all assigned cells.
    """
    contract = {x["id"]: x for x in p.shortcut_contract("instrument")}
    seen = {}
    for row in records:
        cell = row["cell"]
        if cell not in contract or cell in seen:
            raise ValueError("wrong shortcut roster")
        seen[cell] = m.readout_bounds(row["logits"], "instrument", contract[cell]["channel"],
                                      shortcut=cell)
    if set(seen) != set(contract):
        raise ValueError("incomplete shortcut roster")
    failures = []
    for cell, read in sorted(seen.items()):
        baseline = seen[cell.rsplit(":", 1)[0]+":correct"]["pair"]
        iv = read["pair"]
        directional = iv.lo >= .80 if contract[cell]["expected_positive"] else iv.hi <= .20
        if not (directional and m.qualified_mass(read) and
                max_abs(difference(iv, baseline)) <= MARGIN):
            failures.append(cell)
    return {"failures": failures, "rows": {k: {n: asdict(v) for n, v in read.items()}
                                            for k, read in sorted(seen.items())}}


def _summarize(blocks):
    """One independent block contribution, same legacy acceptance margins."""
    details = {}
    if not blocks:
        raise ValueError("empty verification cohort")
    if all(set(b["channels"]) == {"C", "E"} for b in blocks.values()):
        for ch, _ in CHANNELS:
            stats = [b["channels"][ch] for b in blocks.values()]
            acc = q.bound([v["accuracy"] for v in stats], family=4)
            rep = fmean(v["repeat_fraction"] for v in stats)
            dev = max(v["max_intermediate_deviation"] for v in stats)
            passed = acc["mean"] >= .85 and acc["lo"] > .80 and rep >= .90 and dev <= .05
            details[ch] = {"accuracy": acc, "repeat_fraction": rep,
                           "max_intermediate_deviation": dev,
                           "status": "PASS" if passed else "NOT_ESTABLISHED"}
    ok = (len(details) == 2 and all(v["status"] == "PASS" for v in details.values())
          and all(not b["failures"] and not b["shortcut"]["failures"] for b in blocks.values()))
    return {"fixture_gate": "PASS" if ok else "NOT_ESTABLISHED", "channels": details}


def archive_reference(verification, fit, manifest, alpha):
    """Only held-out verification anchors, reconstructed ruler and full roster.

    The fit archive digest and every verification archive digest bind the
    diagnostic. There is no path from this artifact to force qualification.
    """
    manifest = trainer.validate_plan(manifest)
    ruler = m.archive_ruler(fit, manifest, alpha)
    boxes = None if ruler["boxes"] is None else m._box_from_artifact(ruler)
    seen = m._archive_roster(verification, manifest, "instrument_verify")
    blocks = {}
    for key, a in sorted(seen.items()):
        block = block_reference(a["records"], boxes)
        block["shortcut"] = shortcut_reference(a["shortcuts"])
        blocks[key] = block
    summary = _summarize(blocks)
    body = {"status": "POINT_ONLY" if boxes is not None else "INCONCLUSIVE",
            "method": METHOD, "coverage_registered": False,
            "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "plan_sha256": manifest["sha256"], "ruler": ruler,
            "archive_sha256": {b: a["sha256"] for b, a in sorted(seen.items())},
            "blocks": blocks, **summary}
    return {**body, "sha256": q.digest(body)}


def _sqrt_upper(value):
    # Dyadic ceiling via integer arithmetic also handles subnormal variance:
    # importing a tiny squared value into binary64 could underflow to zero.
    scaled = Q(value)*m.DEN**2
    if scaled < 0:
        raise ValueError("negative squared radius")
    root = math.isqrt(scaled.numerator//scaled.denominator)
    if root*root < scaled:
        root += 1
    return Q(root, m.DEN)


def bernstein_ruler_candidate(rows, expected_blocks, alpha):
    """Unadopted alternative ruler: eight endpoint mean events.

    Exact rational variance and conservative logarithm/square-root bounds.
    Uses the existing force-bound theorem's conservative 4F/alpha log
    with F=8. Each lower/upper endpoint has fixed [0,1] support; no
    within-block independence assumption. Not selected from outcomes.
    """
    expected = p._expected_roster(expected_blocks)
    alpha = m.rational(alpha)
    if not 0 < alpha < 1 or len(expected) < 2 or any(
        not b.startswith("ruler_fit:") for b in expected):
        raise ValueError("invalid independent fit roster or alpha")
    seen = {}
    for b, values in rows:
        values = tuple(values)
        if b not in expected or b in seen or len(values) != 4:
            raise ValueError("wrong ruler candidate roster")
        seen[b] = tuple(v.unit() for v in values)
    if set(seen) != expected:
        raise ValueError("missing ruler candidate blocks")
    n = len(seen)
    x = s.log_bounds(Q(32)/alpha)[1]
    intervals, radii = [], []
    for i in range(4):
        bounds, rr = [], []
        for endpoint, sign in (("lo", -1), ("hi", 1)):
            vals = [Q(getattr(row[i], endpoint)) for row in seen.values()]
            mean = sum(vals)/n
            var = sum((v-mean)**2 for v in vals)/(n-1)
            radius = _sqrt_upper(2*var*x/n)+7*x/(3*(n-1))
            bounds.append(mean+sign*radius)
            rr.append(s._out(radius, radius).hi)
        intervals.append(s._out(max(Q(0), bounds[0]), min(Q(1), bounds[1])))
        radii.append(rr)
    try:
        boxes = {ch: s.AffineBox(intervals[i], intervals[i+1]) for ch, i in (("C", 0), ("E", 2))}
    except ValueError:
        boxes = None
    return {"status": "POINT_ONLY", "adopted": False, "family": 8, "n": n,
            "alpha": float(alpha), "fit_blocks": sorted(expected),
            "intervals": intervals, "radii": radii, "boxes": boxes}
