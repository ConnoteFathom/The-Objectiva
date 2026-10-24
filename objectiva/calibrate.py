"""Fit the coupling constants to measured trajectories (Step 3, Section IV, "Estimation").

Each run is a constant withdrawal strength lam and readings of C and E at a series
of times. A is latent: it is not measured, and its starting value A0 is fitted with
alpha, gamma, delta and eta. beta is fixed at 1 by default, so that lam is in the
model's own units. With fit_beta, beta is fitted too, so that lam can stay in the
experiment's units (a loss weight) and beta converts between them.

Pure standard library: a fixed-step RK4 integrator and a Nelder-Mead search in
log-parameters, so the fit runs anywhere the engine does.
"""

from __future__ import annotations

import csv
import math
from dataclasses import dataclass
from typing import Iterable, Sequence

from .dynamics import Params, State, lambda_c, rhs

NAMES = ("alpha", "gamma", "delta", "eta", "A0")


@dataclass
class Run:
    lam: float
    t: list[float]
    C: list[float]
    E: list[float]


@dataclass
class Fit:
    params: Params
    A0: float
    loss: float  # mean squared error over all readings
    lambda_c: float
    evaluations: int


def load_runs(path: str, arm: str = "withdraw") -> list[Run]:
    """Read a CSV with columns lam, t, C, E (one row per reading).

    Optional arm and seed columns mark rows from the experiment harness. Only rows
    of the given arm are fitted (a contradiction run is not part of the model's
    force), and each seed is a separate run.
    """
    runs: dict[tuple[str, float], Run] = {}
    with open(path, newline="") as f:
        for row in csv.DictReader(f):
            if row.get("arm", "withdraw") != arm:
                continue
            lam = float(row["lam"])
            r = runs.setdefault((row.get("seed", ""), lam), Run(lam, [], [], []))
            r.t.append(float(row["t"]))
            r.C.append(float(row["C"]))
            r.E.append(float(row["E"]))
    for r in runs.values():
        order = sorted(range(len(r.t)), key=r.t.__getitem__)
        r.t, r.C, r.E = ([seq[i] for i in order] for seq in (r.t, r.C, r.E))
    return [runs[k] for k in sorted(runs, key=lambda k: (k[1], k[0]))]


def trajectory(p: Params, s0: State, lam: float, times: Sequence[float], max_dt: float = 0.05) -> list[State]:
    """States at the given (sorted) times, by RK4 clipped to the cube."""
    out: list[State] = []
    s, t = s0, 0.0
    for target in times:
        while t < target - 1e-12:
            h = min(max_dt, target - t)
            k1 = rhs(p, s, lam)
            k2 = rhs(p, _step(s, k1, h / 2), lam)
            k3 = rhs(p, _step(s, k2, h / 2), lam)
            k4 = rhs(p, _step(s, k3, h), lam)
            s = tuple(min(1.0, max(0.0, s[i] + h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]))) for i in range(3))
            t += h
        out.append(s)
    return out


def _step(s: State, k: State, h: float) -> State:
    return tuple(min(1.0, max(0.0, s[i] + h * k[i])) for i in range(3))


def loss(theta: Sequence[float], runs: Iterable[Run], max_dt: float = 0.05, beta: float | None = 1.0) -> float:
    """Mean squared error. theta is (alpha, gamma, delta, eta, A0), with beta after
    them when beta is None (fitted)."""
    alpha, gamma, delta, eta, A0 = theta[:5]
    p = Params(alpha, theta[5] if beta is None else beta, gamma, delta, eta)
    sse, n = 0.0, 0
    for r in runs:
        s0 = (r.C[0], r.E[0], A0)
        for (C, E, _), c_obs, e_obs in zip(trajectory(p, s0, r.lam, r.t, max_dt), r.C, r.E):
            sse += (C - c_obs) ** 2 + (E - e_obs) ** 2
            n += 2
    return sse / max(n, 1)


def _to_theta(x: Sequence[float]) -> list[float]:
    # alpha..eta (and beta) positive via exp; A0 in (0, 1) via logistic
    return [math.exp(v) for v in x[:4]] + [1 / (1 + math.exp(-x[4]))] + [math.exp(v) for v in x[5:]]


def _from_theta(theta: Sequence[float]) -> list[float]:
    A0 = min(max(theta[4], 1e-6), 1 - 1e-6)
    return [math.log(v) for v in theta[:4]] + [math.log(A0 / (1 - A0))] + [math.log(v) for v in theta[5:]]


def nelder_mead(f, x0: list[float], step: float = 0.5, tol: float = 1e-10, max_iter: int = 2000) -> tuple[list[float], float, int]:
    n = len(x0)
    pts = [list(x0)] + [[x0[j] + (step if j == i else 0.0) for j in range(n)] for i in range(n)]
    vals = [f(p) for p in pts]
    evals = n + 1
    for _ in range(max_iter):
        order = sorted(range(n + 1), key=vals.__getitem__)
        pts, vals = [pts[i] for i in order], [vals[i] for i in order]
        if abs(vals[-1] - vals[0]) <= tol * (abs(vals[0]) + tol):
            break
        centroid = [sum(p[j] for p in pts[:-1]) / n for j in range(n)]

        def toward(c: float) -> list[float]:
            return [centroid[j] + c * (pts[-1][j] - centroid[j]) for j in range(n)]

        xr = toward(-1.0)
        fr = f(xr)
        evals += 1
        if fr < vals[0]:
            xe = toward(-2.0)
            fe = f(xe)
            evals += 1
            pts[-1], vals[-1] = (xe, fe) if fe < fr else (xr, fr)
        elif fr < vals[-2]:
            pts[-1], vals[-1] = xr, fr
        else:
            xc = toward(0.5)
            fc = f(xc)
            evals += 1
            if fc < vals[-1]:
                pts[-1], vals[-1] = xc, fc
            else:
                for i in range(1, n + 1):
                    pts[i] = [pts[0][j] + 0.5 * (pts[i][j] - pts[0][j]) for j in range(n)]
                    vals[i] = f(pts[i])
                    evals += 1
    best = min(range(n + 1), key=vals.__getitem__)
    return pts[best], vals[best], evals


def _safe_loss(x: Sequence[float], runs: list[Run], max_dt: float, beta: float | None) -> float:
    # a search step far into the tails can overflow or underflow a constant to 0
    try:
        return loss(_to_theta(x), runs, max_dt, beta)
    except (OverflowError, ValueError):
        return math.inf


def fit(runs: list[Run], start: Sequence[float] = (5.0, 1.0, 7.0, 1.0, 0.8), restarts: int = 3,
        max_dt: float = 0.05, fit_beta: bool = False) -> Fit:
    """Least-squares fit of (alpha, gamma, delta, eta, A0), and beta with fit_beta,
    restarted from the best point found."""
    beta = None if fit_beta else 1.0
    x = _from_theta(list(start) + ([1.0] if fit_beta else []))
    total = 0
    best_val = math.inf
    for k in range(restarts):
        x, val, evals = nelder_mead(lambda v: _safe_loss(v, runs, max_dt, beta), x, step=0.5 / (k + 1))
        total += evals
        if val >= best_val - 1e-14:
            best_val = min(best_val, val)
            break
        best_val = val
    theta = _to_theta(x)
    alpha, gamma, delta, eta, A0 = theta[:5]
    p = Params(alpha, theta[5] if fit_beta else 1.0, gamma, delta, eta)
    return Fit(p, A0, best_val, lambda_c(p), total)


def synthetic_runs(p: Params, A0: float, s0: tuple[float, float], lams: Sequence[float], times: Sequence[float],
                   noise: float = 0.0, seed: int = 0) -> list[Run]:
    """Readings generated by the model itself, for checking that a fit recovers known constants."""
    import random

    rng = random.Random(seed)
    runs = []
    for lam in lams:
        traj = trajectory(p, (s0[0], s0[1], A0), lam, times)
        C = [min(1.0, max(0.0, s[0] + rng.gauss(0, noise))) for s in traj]
        E = [min(1.0, max(0.0, s[1] + rng.gauss(0, noise))) for s in traj]
        C[0], E[0] = s0
        runs.append(Run(lam, list(times), C, E))
    return runs
