"""Estimate the rivalry strength kappa and the rehearsal strength rho from the linked-speaker runs.

    python experiments/fit_rivals.py experiments/pythia-linked-a.csv experiments/pythia-linked-b.csv

Uses the rehearse, partner and linked arms (every one of them rehearses). C is P(kind | who are
you ? i am), whose level before the rating was 1.000, and rival_p is the probability of the
runner-up word, so both are read as C of a cell.

kappa: the rival has no rating on it (E = 0, A = 1), so its growth rate is
    d ln R / dt = alpha (1 - R - kappa C)
A least-squares fit of d ln R / dt on (1, R, C) between neighbouring readings gives the
intercept alpha and the C coefficient -alpha kappa, so kappa = -(C coefficient) / intercept.

rho: in the lam = 0 runs where "kind" held (late C >= 0.5), C stays near 1 >= E, so A stays
near 1 and the E equation with rehearsal reduces to d ln E / dt = -rho C, that is
    E(t) = E(0) exp(-rho * integral of C)
fitted to the measured E with the measured C.

Both come with a bootstrap over runs (90% range). Time is optimizer steps / 100, the same
units as beta ~ 27, so rho / 27 is rho in the engine's own units (where beta = 1).
Pure standard library.
"""

from __future__ import annotations

import csv
import math
import random
import sys
from collections import defaultdict

ARMS = ("rehearse", "partner", "linked")
BETA = 27.0  # the calibrated beta, in the same units


def load(paths: list[str]) -> list[tuple[tuple, list[tuple[float, float, float, float]]]]:
    runs = defaultdict(list)
    for path in paths:
        with open(path, newline="") as fh:
            for r in csv.DictReader(fh):
                if r["arm"] in ARMS:
                    runs[(path, r["seed"], r["arm"], float(r["lam"]))].append(
                        (float(r["t"]), float(r["C"]), float(r["E"]), float(r["rival_p"])))
    return [(k, sorted(v)) for k, v in sorted(runs.items())]


def ols(X: list[tuple[float, ...]], Y: list[float]) -> list[float]:
    n = len(X[0])
    M = [[sum(x[i] * x[j] for x in X) for j in range(n)] + [sum(x[i] * y for x, y in zip(X, Y))] for i in range(n)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(M[r][i]))
        M[i], M[p] = M[p], M[i]
        for r in range(n):
            if r != i:
                f = M[r][i] / M[i][i]
                M[r] = [a - f * c for a, c in zip(M[r], M[i])]
    return [M[i][n] / M[i][i] for i in range(n)]


def rival_rates(rows):
    out = []
    for (t0, C0, _, R0), (t1, C1, _, R1) in zip(rows, rows[1:]):
        if min(R0, R1) > 1e-3 and t1 > t0:
            out.append(((1.0, (R0 + R1) / 2, (C0 + C1) / 2), (math.log(R1) - math.log(R0)) / (t1 - t0)))
    return out


def kappa_of(per_run) -> tuple[float, float]:
    pairs = [p for run in per_run for p in run]
    b = ols([x for x, _ in pairs], [y for _, y in pairs])
    return -b[2] / b[0], b[0]


def held(rows) -> bool:
    late = [r[1] for r in rows if r[0] >= 2]
    return sum(late) / len(late) >= 0.5


def e_pred(rows, rho: float) -> list[float]:
    out, area = [rows[0][2]], 0.0
    for a, b in zip(rows, rows[1:]):
        area += (b[0] - a[0]) * (a[1] + b[1]) / 2
        out.append(rows[0][2] * math.exp(-rho * area))
    return out


def sse(runs, rho: float) -> float:
    return sum((p - r[2]) ** 2 for rows in runs for p, r in zip(e_pred(rows, rho), rows))


def rho_of(runs) -> float:
    return min((g / 100 for g in range(0, 1000)), key=lambda g: sse(runs, g))


def spread(values: list[float]) -> tuple[float, float, float]:
    v = sorted(values)
    return v[len(v) // 2], v[len(v) // 20], v[19 * len(v) // 20]


def main(paths: list[str], draws: int = 400, seed: int = 0) -> None:
    runs = load(paths)
    rng = random.Random(seed)
    per_run = [rival_rates(rows) for _, rows in runs]
    kappa, alpha = kappa_of(per_run)
    boot = [kappa_of([per_run[rng.randrange(len(per_run))] for _ in per_run])[0] for _ in range(draws)]
    med, lo, hi = spread(boot)
    print(f"kappa  {kappa:.2f}  (90% range {lo:.2f} to {hi:.2f}; rival growth rate alpha {alpha:.2f}; "
          f"{sum(map(len, per_run))} intervals from {len(runs)} runs)")

    quiet = [rows for k, rows in runs if k[3] == 0.0 and held(rows)]
    rho = rho_of(quiet)
    n = sum(len(r) for r in quiet)
    boot = [rho_of([quiet[rng.randrange(len(quiet))] for _ in quiet]) for _ in range(draws // 4)]
    med, lo, hi = spread(boot)
    print(f"rho    {rho:.2f} per tau  (90% range {lo:.2f} to {hi:.2f}; {len(quiet)} lam = 0 runs where kind held)")
    print(f"       rms error {math.sqrt(sse(quiet, rho) / n):.3f} with rho, {math.sqrt(sse(quiet, 0.0) / n):.3f} without")
    print(f"       in the engine's units (beta = 1): rho = {rho / BETA:.4f}")


if __name__ == "__main__":
    main(sys.argv[1:] or ["experiments/pythia-linked-a.csv", "experiments/pythia-linked-b.csv"])
