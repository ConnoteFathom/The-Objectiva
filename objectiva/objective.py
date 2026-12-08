"""Objective judgment: how many independent links carry the same verdict.

Zurek's quantum Darwinism counts a fact as objective when many separate pieces of the world
each hold a full copy of it, so that many observers can read it without asking one another
(its redundancy). Here the world is a Confinite network of respectives with shares m[i][j]
(the same m as `dynamics.restore`), and each respective i holds a reading of a record about
one source s: a Belnap verdict from logic.py (n, t, f or b).

A set S of respectives are independent witnesses of verdict v about s when
  * every member is not s itself, is linked to s (m[s][i] > cut: it read s directly),
    and carries v (its reading tells at least what v tells, `v <= reading`; with
    exact=True, its reading is exactly v);
  * no two members are linked to each other (neither could have copied the other).

The redundancy of v is the size of the largest such set. A judgment is objective at
threshold k when its redundancy is at least k. Proved in lean/Objective.lean.

Belief to knowing (owner, 2026-12-08: "what I believe is a direct link to the reality from
which I am"; belief becomes individual or collective knowing depending on the evidence
available about the event and the selves present). One link carrying v is a belief. The
evidence available is how many independent links to s there are at all, whatever they read
(`available`); redundancy never exceeds it. v is known when its redundancy reaches the
threshold k, or everything available when fewer than k selves could ever witness it:
individually when that is one link, collectively when it is more.

Readings are given, not inferred: the engine does not guess what a respective believes.
"""

from __future__ import annotations

from typing import Sequence

from objectiva.logic import B, F, N, T, Verdict

Shares = Sequence[Sequence[float]]


def linked(m: Shares, i: int, j: int, cut: float = 0.0) -> bool:
    """i and j share something: m[i][j] above `cut` (the Lean file's `linked`, with cut 0)."""
    return m[i][j] > cut


def carries(reading: Verdict, v: Verdict, exact: bool = False) -> bool:
    """A reading carries v when it tells at least what v tells (b carries both t and f)."""
    return reading == v if exact else v <= reading


def _check(m: Shares, s: int, readings: Sequence[Verdict]) -> None:
    n = len(readings)
    if len(m) != n or any(len(row) != n for row in m):
        raise ValueError("m must give a share for every pair of respectives")
    if not 0 <= s < n:
        raise ValueError("the source must be one of the respectives")
    if any(x < 0 for row in m for x in row):
        raise ValueError("every share m[i][j] must be 0 or more")


def are_witnesses(m: Shares, s: int, readings: Sequence[Verdict], v: Verdict, group: Sequence[int],
                  exact: bool = False, cut: float = 0.0) -> bool:
    """`group` is a set of independent witnesses of v about s (the Lean file's `Witnesses`)."""
    _check(m, s, readings)
    g = list(group)
    if len(set(g)) != len(g):
        return False
    if any(i == s or not linked(m, s, i, cut) or not carries(readings[i], v, exact) for i in g):
        return False
    return not any(i != j and linked(m, i, j, cut) for i in g for j in g)


def candidates(m: Shares, s: int, readings: Sequence[Verdict], v: Verdict, exact: bool = False,
               cut: float = 0.0) -> list[int]:
    """Every respective that could witness v about s on its own: linked to s and carrying v."""
    _check(m, s, readings)
    return [i for i in range(len(readings)) if i != s and linked(m, s, i, cut) and carries(readings[i], v, exact)]


def _largest_independent(nodes: list[int], clash: dict[int, set[int]]) -> list[int]:
    """The largest set of `nodes` with no two clashing (exact, branch and bound)."""
    best: list[int] = []

    def go(chosen: list[int], left: list[int]) -> None:
        nonlocal best
        if len(chosen) + len(left) <= len(best):
            return
        if not left:
            best = list(chosen)
            return
        # Branch on the node with most clashes left: either it is in, or it is out.
        pick = max(left, key=lambda x: len(clash[x] & set(left)))
        if not clash[pick] & set(left):  # nothing left clashes: take them all
            best = chosen + left if len(chosen) + len(left) > len(best) else best
            return
        rest = [x for x in left if x != pick]
        go(chosen + [pick], [x for x in rest if x not in clash[pick]])
        go(chosen, rest)

    go([], sorted(nodes))
    return sorted(best)


def redundancy(m: Shares, s: int, readings: Sequence[Verdict], v: Verdict, exact: bool = False,
               cut: float = 0.0, without: Sequence[int] = ()) -> tuple[int, list[int]]:
    """The redundancy of v about s, and one largest set of independent witnesses.

    `without` leaves those respectives out (lost, or silenced): Objective.lean proves
    leaving out d of them lowers the redundancy by at most d.
    """
    gone = set(without)
    nodes = [i for i in candidates(m, s, readings, v, exact, cut) if i not in gone]
    clash = {i: {j for j in nodes if j != i and (linked(m, i, j, cut) or linked(m, j, i, cut))} for i in nodes}
    best = _largest_independent(nodes, clash)
    return len(best), best


def available(m: Shares, s: int, readings: Sequence[Verdict], cut: float = 0.0,
              without: Sequence[int] = ()) -> tuple[int, list[int]]:
    """The evidence available about s: the most independent links to s, whatever they read."""
    _check(m, s, readings)
    gone = set(without)
    nodes = [i for i in range(len(readings)) if i != s and linked(m, s, i, cut) and i not in gone]
    clash = {i: {j for j in nodes if j != i and (linked(m, i, j, cut) or linked(m, j, i, cut))} for i in nodes}
    best = _largest_independent(nodes, clash)
    return len(best), best


def knowing(m: Shares, s: int, readings: Sequence[Verdict], v: Verdict, k: int = 2, exact: bool = False,
            cut: float = 0.0) -> str:
    """Where v about s stands: "none" (no link carries it), "belief" (fewer independent links
    than the threshold, or than are available), "individual knowing" (the one link there can
    be carries it) or "collective knowing" (at least min(k, available) independent links, 2 or more)."""
    if k < 1:
        raise ValueError("the threshold k must be at least 1")
    r, _ = redundancy(m, s, readings, v, exact, cut)
    if r == 0:
        return "none"
    if r < min(k, available(m, s, readings, cut)[0]):
        return "belief"
    return "individual knowing" if r == 1 else "collective knowing"


def is_objective(m: Shares, s: int, readings: Sequence[Verdict], v: Verdict, k: int, exact: bool = False,
                 cut: float = 0.0) -> bool:
    """v about s is objective at threshold k: at least k independent links carry it."""
    return redundancy(m, s, readings, v, exact, cut)[0] >= k


def judge(m: Shares, s: int, readings: Sequence[Verdict], k: int = 2, cut: float = 0.0) -> dict:
    """The record about s, judged by the network.

    For t and f: how many independent links carry it, and how many hold it uncontested
    (exactly t or exactly f, not b). The bar is k, or the evidence available when fewer
    links could ever exist (the knowing ladder's bar). A verdict is objective when its
    uncontested redundancy reaches the bar and the other's does not; when both t and f
    reach it on what they carry, the network holds a knot (b) about s, which no later
    "no" erases.
    """
    avail = available(m, s, readings, cut)[0]
    bar = max(1, min(k, avail))
    out: dict = {"source": s, "threshold": k, "available": avail, "bar": bar}
    for name, v in (("t", T), ("f", F)):
        r, who = redundancy(m, s, readings, v, False, cut)
        u, uwho = redundancy(m, s, readings, v, True, cut)
        out[name] = {"carried": r, "witnesses": who, "uncontested": u, "uncontested_witnesses": uwho,
                     "standing": knowing(m, s, readings, v, k, True, cut)}
    t_ok, f_ok = out["t"]["uncontested"] >= bar, out["f"]["uncontested"] >= bar
    if t_ok and not f_ok:
        out["objective"] = "t"
    elif f_ok and not t_ok:
        out["objective"] = "f"
    elif out["t"]["carried"] >= bar and out["f"]["carried"] >= bar:
        out["objective"] = "b"
    else:
        out["objective"] = "n"  # not yet objective: too few independent links agree
    return out


__all__ = ["linked", "carries", "are_witnesses", "candidates", "redundancy", "is_objective", "judge", "available", "knowing", "N", "T", "F", "B"]


# --- The app's "Who knows?" window (POST /judge) ---------------------------------

_SAYS = {"n": N, "t": T, "f": F, "b": B}
MAX_SELVES = 40


def judge_request(body: dict) -> dict:
    """POST /judge: {"event": text, "k": n, "selves": [{"name", "saw", "says", "talks"}]}.

    `saw`: read the event directly (linked to it). `says`: what they hold about it, "t" it
    happened, "f" it did not, "b" both, "n" nothing. `talks`: the names of the others they
    talk with (a link both ways: either could have copied the other). Answers with the
    network's judgment, by name.
    """
    selves = body.get("selves")
    if not isinstance(selves, list) or not selves:
        raise ValueError("add at least one self who might know")
    if len(selves) > MAX_SELVES:
        raise ValueError(f"at most {MAX_SELVES} selves at once")
    names = [str(s.get("name", "")).strip() for s in selves]
    if any(not x for x in names):
        raise ValueError("every self needs a name")
    if len(set(x.lower() for x in names)) != len(names):
        raise ValueError("two selves have the same name")
    k = body.get("k", 2)
    if not isinstance(k, int) or isinstance(k, bool) or k < 1:
        raise ValueError("the number of links needed must be a whole number, 1 or more")
    index = {x.lower(): i + 1 for i, x in enumerate(names)}
    n = len(names) + 1  # respective 0 is the event
    m = [[0.0] * n for _ in range(n)]
    readings = [N]
    for i, s in enumerate(selves, start=1):
        says = s.get("says", "n")
        if says not in _SAYS:
            raise ValueError(f"{names[i - 1]}: says must be t, f, b or n")
        readings.append(_SAYS[says])
        if s.get("saw"):
            m[0][i] = m[i][0] = 1.0
        talks = s.get("talks") or []
        if not isinstance(talks, list):
            raise ValueError(f"{names[i - 1]}: talks must be a list of names")
        for other in talks:
            j = index.get(str(other).strip().lower())
            if j is None:
                raise ValueError(f"{names[i - 1]} talks with {other}, who is not in the list")
            if j != i:
                m[i][j] = m[j][i] = 1.0
    out = judge(m, 0, readings, k)

    def who(ids: list[int]) -> list[str]:
        return [names[i - 1] for i in ids]

    avail, avail_ids = available(m, 0, readings)
    res = {"event": str(body.get("event", "")).strip(), "k": k, "available": avail, "available_names": who(avail_ids),
           "objective": out["objective"]}
    for v in ("t", "f"):
        o = out[v]
        res[v] = {"carried": o["carried"], "carried_names": who(o["witnesses"]),
                  "uncontested": o["uncontested"], "uncontested_names": who(o["uncontested_witnesses"]),
                  "standing": knowing(m, 0, readings, _SAYS[v], k, False)}
    return res
