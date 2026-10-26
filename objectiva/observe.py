"""Observed against predicted: how well the engine's ends match what really happened.

An observation says where a speaker's attribute really ended, in the engine's own words
(asis, vanature, eclipse, unresolved or displaced), as {speaker: {attribute: end}}: the same
shape as a scenario's "expect". Cells nobody observed are left out of the score.

The score is the share of observed cells the engine got right, with Cohen's kappa beside it:
the same agreement corrected for what matching by chance alone would give (1 is perfect, 0 is
no better than chance, below 0 is worse than chance).
"""

from __future__ import annotations

ENDS = ("asis", "vanature", "eclipse", "unresolved", "displaced")


def clean(observed) -> dict[str, dict[str, str]]:
    """Observations as {speaker: {attribute: end}}, with blanks dropped and unknown ends refused."""
    if not observed:
        return {}
    if not isinstance(observed, dict):
        raise ValueError("observations must be {speaker: {attribute: end}}")
    out: dict[str, dict[str, str]] = {}
    for speaker, cells in observed.items():
        if not isinstance(cells, dict):
            raise ValueError("observations must be {speaker: {attribute: end}}")
        for attribute, end in cells.items():
            if end in (None, ""):
                continue
            end = str(end).strip().lower()
            if end not in ENDS:
                raise ValueError(f"an observed end must be one of {', '.join(ENDS)}; got {end!r}")
            out.setdefault(str(speaker), {})[str(attribute)] = end
    return out


def cohen_kappa(pairs: list[tuple[str, str]]) -> float | None:
    """Cohen's kappa for (observed, predicted) pairs; None when chance agreement is already total."""
    n = len(pairs)
    if not n:
        return None
    po = sum(o == p for o, p in pairs) / n
    labels = {x for pair in pairs for x in pair}
    pe = sum((sum(o == k for o, _ in pairs) / n) * (sum(p == k for _, p in pairs) / n) for k in labels)
    if pe >= 1:
        return None
    return (po - pe) / (1 - pe)


def agreement(final: dict[str, list[dict]], observed) -> dict:
    """Compare a run's "final" cells with observations.

    "rows" lists every observed cell with what the engine predicted (None when the engine
    never made that cell, which counts as a miss)."""
    obs = clean(observed)
    predicted = {(n, c["attribute"]): c["end"] for n, cells in final.items() for c in cells}
    rows = [{"speaker": n, "attribute": a, "observed": e, "predicted": predicted.get((n, a)),
             "match": predicted.get((n, a)) == e} for n, cells in obs.items() for a, e in cells.items()]
    pairs = [(r["observed"], r["predicted"] or "none") for r in rows]
    matched = sum(r["match"] for r in rows)
    confusion: dict[str, dict[str, int]] = {}
    for o, p in pairs:
        confusion.setdefault(o, {}).setdefault(p, 0)
        confusion[o][p] += 1
    return {"n": len(rows), "matched": matched, "rate": matched / len(rows) if rows else None,
            "kappa": cohen_kappa(pairs), "rows": rows, "confusion": confusion}
