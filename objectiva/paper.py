"""The numerical checks of The Exonegalysis (Step 3, Section IV), rerun against this engine.

Each check states what the paper reports and what the engine gets. Claims the
paper proves (Theorems 2-4, Propositions 1-3) must hold in every run; counts
that depend on the random draw (how many runs below the threshold end in
Vanature, say) are reported side by side and marked informational.

`python -m objectiva paper` runs the quick scale; `--full` uses the paper's
sample sizes (6,000 main runs and so on) and takes a few minutes per core.
"""

from __future__ import annotations

import math
import random
import statistics
from fractions import Fraction
from dataclasses import dataclass
from multiprocessing import Pool
from typing import Callable, Iterable

from .certify import certify, certify_outward
from .dynamics import (
    Checkpoint, Params, State, classify, contradiction_entropy, eclipse_equilibria, eigenvalues3, in_no_return,
    in_return_r1, in_return_r2, jacobian, lambda_c, pos, rhs, simulate, t_eps_a_posteriori, t_eps_a_priori,
    threshold_relation, vanature_roots,
)

from .force import Constant, Piecewise

EPS = 1e-3


@dataclass(frozen=True)
class Check:
    name: str
    section: str
    paper: str
    engine: str
    passed: bool | None  # None: informational or insufficient numerical evidence


@dataclass(frozen=True)
class Scale:
    main: int = 120
    threshold_sets: int = 6
    threshold_starts: int = 10
    survey: int = 1000
    decay: int = 4
    finite: int = 200
    comparison: int = 60
    between: int = 40
    return_states: int = 1500
    no_return_states: int = 6000
    kick_sets: int = 15
    boundary: int = 20


QUICK = Scale()
FULL = Scale(main=6000, threshold_sets=60, threshold_starts=80, survey=20_000, decay=8, finite=4000,
             comparison=1500, between=1500, return_states=12_000, no_return_states=40_000, kick_sets=300,
             boundary=485)


# --- Sampling, as described at the top of "Numerical checks" -------------------

def random_params(rng: random.Random, alpha_gt_gamma: bool | None = None) -> Params:
    while True:
        p = Params(rng.uniform(0.5, 4), rng.uniform(0.5, 2), rng.uniform(0.1, 3),
                   rng.uniform(0.5, 5), rng.uniform(0.5, 2))
        if alpha_gt_gamma is None or (p.alpha > p.gamma) == alpha_gt_gamma:
            return p


def random_state(rng: random.Random) -> State:
    return (rng.uniform(0.01, 1), rng.uniform(0.05, 1), rng.uniform(0, 1))


def _rng(seed: int, *key: int) -> random.Random:
    # One stream per run, so results do not depend on how runs are split across workers
    return random.Random(hash((seed,) + key))


def _map(fn: Callable, args: Iterable, jobs: int) -> list:
    args = list(args)
    if jobs <= 1:
        return [fn(a) for a in args]
    with Pool(jobs) as pool:
        return pool.map(fn, args, chunksize=max(1, len(args) // (jobs * 8)))


# --- Shared helpers -------------------------------------------------------------

def _constant_tail(lam, t: float) -> float | None:
    """Recognize a force that is known to be constant from t onward.

    An arbitrary callback's present value tells us nothing about its future.
    Even an asymptotically constant schedule is not a constant tail.
    """
    if not callable(lam):
        return lam
    if isinstance(lam, Constant):
        return lam.lam
    if isinstance(lam, Piecewise) and lam.period is None and t >= lam.knots[-1][0]:
        return lam.knots[-1][1]
    return None


def _global_return(p: Params, lam: float) -> bool:
    """Match Return.global_between and the alpha > gamma equality theorem.

    Compare the polynomial inequalities exactly for the supplied floats,
    rather than classifying the rounded value of lambda_c.
    """
    a, b, g, d = map(Fraction, (p.alpha, p.beta, p.gamma, p.delta))
    force = b * Fraction(lam)
    if a > g:
        return force * (a + g) ** 2 >= d * a * g
    return 4 * force > d


def _no_return_box(p: Params, cp: Checkpoint, lam: float) -> bool:
    """Find a numerical upper comparison point inside the no-return region.

    Use a lower E between the stable upper root and the larger of 1/2
    and alpha/(alpha+gamma); enlarge A to cover the invariant box.
    One float above a rounded zero bounds a hidden positive C. Exact
    rational inequalities check the witness, not the integrator error.
    """
    C, E, A = cp.state
    roots = vanature_roots(p, lam)
    if roots is None:
        return False
    upper = roots[1]
    lower = max(.5, p.alpha / (p.alpha + p.gamma))
    if upper <= lower:
        return False
    e = Fraction(min(math.nextafter(E, 0.), (upper + lower) / 2))
    c = Fraction(min(1., math.nextafter(C, math.inf)))
    a = max(Fraction(min(1., math.nextafter(A, math.inf))), 1 - e + c)
    return (0 < c < e and Fraction(p.alpha) * a < Fraction(p.gamma) * e
            and Fraction(p.delta) * (1 - a) * (1 - e) > Fraction(p.beta) * Fraction(lam))


def _inside_box(state, box) -> bool:
    return all(lo < x < hi for x, (lo, hi) in zip(state, box))


def _eclipse_box(p: Params, state: State, lam: float):
    """Find a contracting inward box containing the represented endpoint.

    The candidate equilibrium is numerical. Check all box inequalities with
    exact rationals of the supplied floats. Coordinates use the cooperative
    order (C up, E down, A up), strictly inside 0 < C < E < 1, 0 < A < 1.
    This does not enclose the error of the numerical trajectory.
    """
    a, b, g, d, eta = map(Fraction, (p.alpha, p.beta, p.gamma, p.delta, p.eta))
    L = b * Fraction(lam)

    def corner(s):
        C, E, A = s
        return (a * A * C * (1 - C) - g * E * C,
                L * E - d * (1 - A) * (1 - E) * E,
                eta * (1 - E + C - A))

    def parabola_max(lo, hi):
        if lo <= Fraction(1, 2) <= hi:
            return Fraction(1, 4)
        return max(lo * (1 - lo), hi * (1 - hi))

    for root in eclipse_equilibria(p, lam):
        if max(abs(x - y) for x, y in zip(state, root)) >= 1e-4:
            continue
        C, E, A = map(Fraction, root)
        if not (0 < C < E < 1 and 0 < A < 1):
            continue
        # Positive-weight candidate from Lasting.eclipse_stable_of_neg.
        # At an exact resting Eclipse these are the entries of kOrd.
        P, Q = a * A * C, d * (1 - A) * E
        K, G, U = d * E * (1 - E), g * C, a * C * (1 - C)
        v = (U * eta + U * Q + eta * G + eta * (Q - K) + G * K,
             eta * (K + P - U) + K * P,
             eta * G + eta * P + eta * Q + P * Q)
        if min(v) <= 0:
            continue
        scale = max(v)
        v = tuple(x / scale for x in v)

        for exponent in range(4, 13):
            width = Fraction(1, 10 ** exponent)
            box = tuple((x - width * w, x + width * w)
                        for x, w in zip((C, E, A), v))
            if not _inside_box(state, box):
                break  # smaller boxes cannot contain this endpoint
            (cl, ch), (el, eh), (al, ah) = box
            if not (0 < cl < ch < el < eh < 1 and 0 < al < ah < 1):
                continue
            # Cooperative order bounds each face by its corresponding corner.
            if not (all(x > 0 for x in corner((cl, eh, al)))
                    and all(x < 0 for x in corner((ch, el, ah)))):
                continue
            # Entrywise upper bounds for the actual order-turned Jacobian
            # throughout the entire box, not just at the estimated root.
            M = (
                (a * max(al * (1 - 2 * cl), ah * (1 - 2 * cl)) - g * el,
                 g * ch, a * parabola_max(cl, ch)),
                (0, -L + d * max((1 - al) * (1 - 2 * el),
                                 (1 - ah) * (1 - 2 * el)),
                 d * parabola_max(el, eh)),
                (eta, eta, -eta),
            )
            if all(sum(m * w for m, w in zip(row, v)) < 0 for row in M):
                # Strict negative weighted row sums imply contraction in
                # the weighted maximum norm on this inward box.
                return box
    return None


def _eclipse_persistence_sample(p: Params, end: State, lam: float) -> bool:
    """Separate finite continuation from the accepted numerical endpoint."""
    box = _eclipse_box(p, end, lam)
    if box is None:
        return False
    followup = simulate(p, end, lam, 2000., rtol=1e-12, atol=1e-14)
    return (followup.t[-1] >= 2000.
            and all(_inside_box(s, box) for s in followup.states))


def _numerical_end(p: Params, cp: Checkpoint, lam: float) -> str:
    """A candidate endpoint, with safeguards against false numerical endings.

    This is not an enclosure of the exact path or a proof of convergence.
    """
    s = cp.state
    if max(abs(x) for x in rhs(p, s, lam)) >= 1e-9:
        return "unresolved"
    kind = classify(s, tol=1e-3)
    # The exact-zero face is invariant. For a positive C, the global-return
    # theorem precludes accepting another ending, even at a display zero.
    must_return = cp.has_c and _global_return(p, lam)
    if must_return and kind != "asis":
        return "unresolved"
    if kind == "asis":
        if (must_return or (cp.has_c and cp.log_e is None)
                or in_return_r1(p, s, lam) or in_return_r2(p, s, lam)):
            return kind
    elif kind == "vanature":
        if not cp.has_c:
            return kind
        # Require a no-return witness for the represented state. A small
        # derivative alone also occurs near unstable zero-face equilibria.
        if _no_return_box(p, cp, lam):
            return kind
    elif kind == "eclipse":
        # Numerical proximity alone even accepts saddles. Require the
        # represented state to be inside a checked attracting neighborhood.
        if _eclipse_box(p, s, lam) is not None:
            return kind
    return "unresolved"


def end_state(p: Params, s0: State | Checkpoint, lam, t_end: float = 2000.0, t_max: float = 200_000.0) -> tuple[State, str]:
    """Extend until a supported numerical ending, or return unresolved at t_max.

    Preserve the checkpoint and absolute force clock. Never infer an ending
    from a changing force's instantaneous derivative, or from exhaustion
    of the integration budget. A supported label is still numerical.
    """
    if not (math.isfinite(t_end) and math.isfinite(t_max) and t_end > 0 and t_max > 0):
        raise ValueError("end_state needs finite positive horizons")
    if not callable(lam) and not (math.isfinite(lam) and lam >= 0):
        raise ValueError("end_state needs a finite nonnegative constant force")
    start: State | Checkpoint = s0
    t = 0.0
    while True:
        duration = min(t_end, t_max - t)
        shifted = (lambda local, offset=t: lam(offset + local)) if callable(lam) else lam
        tr = simulate(p, start, shifted, duration)
        s = tr.final
        if tr.checkpoint is None:
            raise RuntimeError("integration did not provide a continuation checkpoint")
        if tr.t[-1] < duration:
            raise RuntimeError("integration stopped before the requested horizon")
        start = tr.checkpoint
        t += tr.t[-1]
        tail = _constant_tail(lam, t)
        if tail is not None:
            kind = _numerical_end(p, start, tail)
            if kind != "unresolved":
                return s, kind
        if t >= t_max:
            return s, "unresolved"
        t_end *= 4


def in_box(s: State, eps: float = EPS) -> bool:
    return abs(1 - s[0]) <= eps and s[1] <= eps and abs(1 - s[2]) <= eps


def time_to_box(p: Params, s0: State, lam: float, eps: float = EPS, t_end: float = 200_000.0) -> float:
    """First time every coordinate is within eps of Asis, interpolated between integrator steps."""
    tr = simulate(p, s0, lam, t_end)
    dist = [max(abs(1 - C), E, abs(1 - A)) for C, E, A in tr.states]
    for i, d in enumerate(dist):
        if d <= eps:
            if i == 0:
                return 0.0
            d0, t0, t1 = dist[i - 1], tr.t[i - 1], tr.t[i]
            return t0 + (t1 - t0) * math.log(d0 / eps) / math.log(d0 / d) if d > 0 else t1
    return math.inf


def _first_time_below(ts: list[float], xs: list[float], level: float) -> float:
    for i, x in enumerate(xs):
        if x < level:
            if i == 0:
                return 0.0
            x0, t0, t1 = xs[i - 1], ts[i - 1], ts[i]
            return t0 + (t1 - t0) * math.log(x0 / level) / math.log(x0 / x) if x > 0 else t1
    return math.inf


def _slope(xs: list[float], ys: list[float]) -> float:
    mx, my = statistics.fmean(xs), statistics.fmean(ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


# --- Main sample: threshold, outcomes below it, entropy, Algorithm 1 -------------

def _main_inputs(arg: tuple[int, int, int]) -> tuple[Params, State, float]:
    seed, i, n = arg
    rng = _rng(seed, 1, i)
    p, s0 = random_params(rng), random_state(rng)
    lc = lambda_c(p)
    lam = rng.uniform(0.05, 8) if i < n // 2 else lc * rng.uniform(0.02, 0.98)
    return p, s0, lam


def _main_run(arg: tuple[int, int, int]) -> dict:
    p, s0, lam = _main_inputs(arg)
    _, i, _ = arg
    end, kind = end_state(p, s0, lam)
    out = {"threshold_relation": threshold_relation(p, lam), "kind": kind, "converged": kind != "unresolved",
           "H": contradiction_entropy(end) if end[0] + end[1] > 0 else None}
    if kind == "eclipse":
        # A separate continuation at tighter tolerances tests finite
        # persistence, not convergence of the exact original trajectory.
        out["eclipse_followup"] = _eclipse_persistence_sample(p, end, lam)
    cert = certify(p, s0, lam, h=1e-3, n_max=200_000)
    out["status"] = cert.status
    out["by"] = "theorem3" if cert.t_cert == 0.0 and "Theorem 3" in cert.reason else cert.reason[-3:-1]
    out["wrong"] = _main_disagreement(kind, cert.status)
    if math.isfinite(cert.t_box) and i % 15 == 0:
        at_T = simulate(p, s0, lam, cert.t_box).final if cert.t_box > 0 else s0
        out["box_ok"] = in_box(at_T)
        out["box_ratio"] = time_to_box(p, s0, lam) / cert.t_box if cert.t_box > 0 else 1.0
    return out


def check_main(scale: Scale, seed: int, jobs: int) -> list[Check]:
    n = scale.main
    runs = _map(_main_run, [(seed, i, n) for i in range(n)], jobs)
    return summarize_main(runs)


def _main_disagreement(kind: str, status: str) -> bool:
    """An issued verdict contradicts a resolved numerical ending."""
    if kind not in ("asis", "vanature", "eclipse", "unresolved"):
        raise ValueError(f"unknown numerical destination: {kind!r}")
    if status not in ("Asis", "Vanature", "Undecided"):
        raise ValueError(f"unknown certificate status: {status!r}")
    return kind != "unresolved" and ((status == "Asis" and kind != "asis")
                                     or (status == "Vanature" and kind != "vanature"))


def validate_main_result(result: dict, *, case_id: int | None = None) -> bool:
    """Validate report fields and return the independently derived disagreement.

    Cached Boolean flags are not evidence; an inconsistent record is invalid.
    This checks report consistency, not the numerical trajectory itself.
    """
    if not isinstance(result, dict):
        raise ValueError("main result must be an object")
    required = {"kind", "status", "threshold_relation", "converged", "wrong", "H", "by"}
    if missing := required - result.keys():
        raise ValueError(f"main result missing fields: {sorted(missing)}")
    kind, status = result["kind"], result["status"]
    wrong = _main_disagreement(kind, status)
    if result["wrong"] is not wrong:
        raise ValueError("cached wrong disagrees with destination and certificate status")
    if result["converged"] is not (kind != "unresolved"):
        raise ValueError("cached converged disagrees with destination")
    relation = result["threshold_relation"]
    if type(relation) is not int or relation not in (-1, 0, 1):
        raise ValueError("invalid threshold relation")
    by = result["by"]
    # These are the existing serialized source strings, including the
    # legacy reason slices for Vanature and Undecided. Preserve the digest.
    sources = {"Asis": ("theorem3", "R1", "R2"), "Vanature": ("(V",), "Undecided": ("rg",)}
    if not isinstance(by, str) or by not in sources[status]:
        raise ValueError("invalid certificate source for status")
    # A constant, strictly supercritical force always takes the immediate
    # Theorem 3 shortcut. The V certificate requires a strictly low force.
    if (by == "theorem3") != (relation == 1):
        raise ValueError("Theorem 3 attribution disagrees with threshold relation")
    if status == "Vanature" and relation != -1:
        raise ValueError("Vanature certificate requires strictly subcritical force")
    if (kind == "eclipse") != ("eclipse_followup" in result):
        raise ValueError("Eclipse follow-up missing or unexpected")
    if "eclipse_followup" in result and type(result["eclipse_followup"]) is not bool:
        raise ValueError("invalid Eclipse follow-up")
    if ("box_ok" in result) != ("box_ratio" in result):
        raise ValueError("incomplete finite-box record")
    if "box_ok" in result:
        if case_id is not None and case_id % 15 != 0:
            raise ValueError("finite-box measurement belongs to an ineligible case ID")
        if (status != "Asis" or type(result["box_ok"]) is not bool
                or type(result["box_ratio"]) not in (float, int)
                or math.isnan(result["box_ratio"]) or result["box_ratio"] < 0):
            raise ValueError("invalid finite-box record")
    h = result["H"]
    if h is None:
        if kind != "unresolved":
            raise ValueError("resolved ending lacks entropy")
    elif type(h) not in (float, int) or not math.isfinite(h) or h < 0:
        raise ValueError("invalid entropy")
    return wrong


def summarize_main(runs: list[dict]) -> list[Check]:
    disagreements = [validate_main_result(r, case_id=i) for i, r in enumerate(runs)]
    above = [r for r in runs if r["threshold_relation"] > 0]
    equal = [r for r in runs if r["threshold_relation"] == 0]
    below = [r for r in runs if r["threshold_relation"] < 0]
    kinds = {k: sum(r["kind"] == k for r in below) for k in ("asis", "vanature", "eclipse", "unresolved")}
    resolved = [r for r in runs if r["kind"] in ("asis", "vanature")]
    eclipses = [r for r in runs if r["kind"] == "eclipse"]
    statuses = {k: sum(r["status"] == k for r in runs) for k in ("Asis", "Vanature", "Undecided")}
    via = {k: sum(r["status"] == "Asis" and r["by"] == k for r in runs) for k in ("theorem3", "R2", "R1")}
    undecided_eclipse = sum(r["status"] == "Undecided" and r["kind"] == "eclipse" for r in runs)
    unresolved_certified = sum(r["kind"] == "unresolved" and r["status"] != "Undecided" for r in runs)
    boxed = [r for r in runs if "box_ok" in r]
    hs = [r["H"] for r in eclipses]
    return [
        Check("Above the threshold every run reaches Asis", "Theorem 3",
              "2,836 of 2,836 runs with lam >= lam_c reached Asis",
              f"{sum(r['kind'] == 'asis' for r in above)} of {len(above)} strictly above",
              False if any(r["kind"] not in ("asis", "unresolved") for r in above)
              else True if above and all(r["kind"] == "asis" for r in above) else None),
        Check("Every run obtains a supported numerical ending", "Theorem 3 (not proved below lam_c)",
              "every run converged", f"{sum(r['converged'] for r in runs)} of {len(runs)} classified; others unresolved",
              True if runs and all(r["converged"] for r in runs) else None),
        Check("Outcomes at the exact threshold", "Theorem 3, CLAIM-003",
              "not reported separately",
              f"{len(equal)} runs: " + ", ".join(f"{sum(r['kind'] == k for r in equal)} {k}"
                                                for k in ("asis", "vanature", "eclipse", "unresolved")),
              None),
        Check("Outcomes below the threshold", "Theorem 3, Prop. 3",
              "of 3,164 runs: 2,083 Asis, 1,076 Vanature, 5 persistent Eclipse",
              f"of {len(below)} runs: {kinds['asis']} Asis, {kinds['vanature']} Vanature, {kinds['eclipse']} attracting Eclipse candidates, {kinds['unresolved']} unresolved",
              None),
        Check("Attracting Eclipse candidates: separate finite continuation", "Theorem 3",
              "stable equilibria with C in 0.58-0.84, E in 0.95-0.98",
              f"{sum(r.get('eclipse_followup', False) for r in eclipses)} of {len(eclipses)} "
              "remained in their checked boxes at sampled times for another 2000 units (tighter tolerances)",
              all(r.get("eclipse_followup", False) for r in eclipses) if eclipses else None),
        Check("Entropy vanishes at resolved end states", "Prop. 2",
              "H < 1e-5 at Asis (once converged), < 1e-16 at Vanature",
              f"max H at Asis/Vanature ends = {max((r['H'] for r in resolved), default=0):.2g}",
              all(r["H"] < 1e-5 for r in resolved) if resolved else None),
        Check("Entropy stays positive at classified Eclipse candidates", "Prop. 2",
              "H tends to 0.957-0.997 bits",
              f"H = {min(hs):.3f}-{max(hs):.3f} bits" if hs else "no persistent Eclipse in this sample",
              all(0 < h <= 1 for h in hs) if hs else None),
        Check("Algorithm 1 agrees with resolved numerical comparisons", "Theorem 4",
              "agreed with the exact trajectory in every certified run",
              f"{sum(disagreements)} disagreements; "
              f"{unresolved_certified} certified runs lack a numerical ending",
              False if any(disagreements) else None if unresolved_certified or not any(
                  r["kind"] != "unresolved" and r["status"] != "Undecided" for r in runs) else True),
        Check("Algorithm 1 verdict counts", "Step 3 §III",
              "Asis 4,919 (2,836 Theorem 3, 2,009 R2, 74 R1), Vanature 1,076, Undecided 5",
              f"Asis {statuses['Asis']} ({via['theorem3']} Theorem 3, {via['R2']} R2, {via['R1']} R1), "
              f"Vanature {statuses['Vanature']}, Undecided {statuses['Undecided']}",
              None),
        Check("Undecided runs and attracting Eclipse candidates", "Step 3 §III",
              "the 5 Undecided runs were exactly the 5 persistent Eclipses",
              f"{undecided_eclipse} of {statuses['Undecided']} Undecided are attracting Eclipse candidates",
              None),
        Check("The certified box time T is honest", "Theorem 4 (b)",
              "exact time to the eps-box never exceeded T (median ratio 0.991)",
              f"{sum(r['box_ok'] for r in boxed)} of {len(boxed)} inside the box at T, median ratio "
              f"{statistics.median(r['box_ratio'] for r in boxed):.3f}" if boxed else
              "no finite-box measurements (insufficient evidence)",
              all(r["box_ok"] and r["box_ratio"] <= 1 + 1e-6 for r in boxed) if boxed else None),
    ]


# --- Threshold sharpness: 1.1 lam_c vs 0.9 lam_c --------------------------------

def _threshold_set(arg: tuple[int, int, int]) -> tuple[list[str], list[str]]:
    seed, k, starts = arg
    rng = _rng(seed, 2, k)
    p = random_params(rng, alpha_gt_gamma=(k % 3 != 2))  # two thirds with alpha > gamma, as in the paper
    lc = lambda_c(p)
    states = [random_state(rng) for _ in range(starts)]
    # Evaluate every requested start, rather than short-circuiting on the
    # first counterexample or witness. Retain unresolved separately.
    return ([end_state(p, s, 1.1 * lc)[1] for s in states],
            [end_state(p, s, 0.9 * lc)[1] for s in states])


def check_threshold(scale: Scale, seed: int, jobs: int) -> list[Check]:
    res = _map(_threshold_set, [(seed, k, scale.threshold_starts) for k in range(scale.threshold_sets)], jobs)
    n = len(res)
    above = [kind for a, _ in res for kind in a]
    below = [kind for _, b in res for kind in b]
    above_unresolved = above.count("unresolved")
    below_unresolved = below.count("unresolved")
    return [
        Check("Every start reaches Asis at 1.1 lam_c", "Hypothesis 2 (i)",
              "all 80 starts in all 60 sets",
              f"all starts in {sum(all(k == 'asis' for k in a) for a, _ in res)} of {n} sets; "
              f"{above.count('asis')} of {len(above)} starts Asis; {above_unresolved} unresolved",
              False if any(k not in ("asis", "unresolved") for k in above) else None if above_unresolved else True),
        Check("Some start fails at 0.9 lam_c", "Hypothesis 2 (ii)",
              "in 47 of 60 sets",
              f"in {sum(any(k in ('vanature', 'eclipse') for k in b) for _, b in res)} of {n} sets; "
              f"{len(below)} starts examined; {below_unresolved} unresolved", None),
    ]


# --- Survey of persistent Eclipses ---------------------------------------------

def _survey_draw(arg: tuple[int, int]) -> float | None:
    seed, i = arg
    rng = _rng(seed, 3, i)
    p = random_params(rng)
    lc = lambda_c(p)
    lam = lc * rng.uniform(0, 1)
    if lam <= 0:
        return None
    for s in eclipse_equilibria(p, lam):
        if all(z.real < 0 for z in eigenvalues3(jacobian(p, s, lam))):
            return lam / lc
    return None


def check_survey(scale: Scale, seed: int, jobs: int) -> list[Check]:
    hits = [r for r in _map(_survey_draw, [(seed, i) for i in range(scale.survey)], jobs) if r is not None]
    alpha_bound_ok = True
    rng = _rng(seed, 3, -1)
    for _ in range(200):  # Theorem 3: such equilibria need beta lam < delta alpha gamma/(alpha+gamma)^2
        p = random_params(rng)
        bound = p.delta * p.alpha * p.gamma / (p.alpha + p.gamma) ** 2 / p.beta
        lam = bound * rng.uniform(1.0001, 3)
        alpha_bound_ok &= not eclipse_equilibria(p, lam)
    return [
        Check("Stable persistent Eclipses are rare and need a weak force", "Theorem 3",
              "201 of 20,000 draws (1.0%), all with lam <= 0.134 lam_c",
              f"{len(hits)} of {scale.survey} draws ({100 * len(hits) / scale.survey:.1f}%), "
              f"largest lam/lam_c = {max(hits, default=0):.3f}", None),
        Check("No persistent Eclipse above beta lam = delta alpha gamma/(alpha+gamma)^2", "Theorem 3",
              "proved", "none found in 200 draws above the bound", alpha_bound_ok),
    ]


# --- Late-time decay rates (Hypothesis 1 (b), (c)) -------------------------------

def _tail_log(p: Params, s0: State, lam: float, t_end: float, h: float = 2e-3) -> tuple[list[float], list[float], list[float]]:
    """RK4 in (ln(1 - C), ln E, A), so both tails stay exact far below double-precision spacing near 1."""
    def f(y: list[float]) -> list[float]:
        u, v, A = y  # u = ln(1 - C), v = ln E
        C, E = -math.expm1(u), math.exp(v)
        return [-p.alpha * A * C + p.gamma * C * math.exp(v - u),
                -p.beta * lam + p.delta * (1 - A) * (1 - E),
                p.eta * (1 - pos(E - C) - A)]

    y = [math.log(1 - s0[0]), math.log(s0[1]), s0[2]]
    ts, us, vs = [0.0], [y[0]], [y[1]]
    t = 0.0
    while t < t_end:
        k1 = f(y)
        k2 = f([a + h / 2 * b for a, b in zip(y, k1)])
        k3 = f([a + h / 2 * b for a, b in zip(y, k2)])
        k4 = f([a + h * b for a, b in zip(y, k3)])
        y = [a + h / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)]
        t += h
        ts.append(t)
        us.append(y[0])
        vs.append(y[1])
    return ts, us, vs


def check_decay(scale: Scale, seed: int, jobs: int) -> list[Check]:
    rng = _rng(seed, 4, 0)
    n, saturated, err_e, err_c = 0, 0, 0.0, 0.0
    while n < scale.decay:
        p = random_params(rng)
        bl = rng.uniform(0.4, 2.1)
        lam = bl / p.beta
        # Need the Asis basin for every start, and the two rates apart so the late regime is reached
        if threshold_relation(p, lam) <= 0 or abs(p.alpha - bl) < 0.3:
            continue
        ts, us, vs = _tail_log(p, (0.5, 0.5, 0.5), lam, 80 / min(p.alpha, bl, p.eta))
        late = [i for i, t in enumerate(ts) if t > ts[-1] / 2]
        rE = -_slope([ts[i] for i in late], [vs[i] for i in late])
        rC = -_slope([ts[i] for i in late], [us[i] for i in late])
        n += 1
        saturated += p.alpha < bl
        err_e = max(err_e, abs(rE - bl))
        err_c = max(err_c, abs(rC - min(p.alpha, bl)))
    return [Check("Late-time rates: E at beta lam, 1 - C at min(alpha, beta lam)", "Hypothesis 1 (b), (c)",
                  "E rate = beta lam to 4 decimals, 1 - C rate = min(alpha, beta lam) within 0.0002 (8 cases, 2 saturated)",
                  f"{n} cases, {saturated} saturated at alpha; largest error {err_e:.1e} for E, {err_c:.1e} for 1 - C",
                  err_e < 5e-5 and err_c < 2e-4)]


# --- Finite-tolerance bounds -----------------------------------------------------

def _finite_run(arg: tuple[int, int]) -> tuple:
    seed, i = arg
    rng = _rng(seed, 5, i)
    p, s0 = random_params(rng), random_state(rng)
    lam = rng.uniform(0.05, 8) if i % 2 else lambda_c(p) * rng.uniform(0.02, 0.98)
    tr = simulate(p, s0, lam, 2000)
    t_eps = _first_time_below(tr.t, [s[1] for s in tr.states], EPS)
    if math.isinf(t_eps):
        return (False, None, None)
    a_min = min([s[2] for t, s in zip(tr.t, tr.states) if t <= t_eps] + [s0[2]])
    post = t_eps_a_posteriori(p, lam, s0[1], a_min, EPS)
    prio = t_eps_a_priori(p, lam, s0[1], s0[2], EPS)
    return (True, None if post is None else (t_eps, post), None if prio is None else (t_eps, prio))


def check_finite(scale: Scale, seed: int, jobs: int) -> list[Check]:
    res = _map(_finite_run, [(seed, i) for i in range(scale.finite)], jobs)
    post = [r[1] for r in res if r[1]]
    prio = [r[2] for r in res if r[2]]
    tol = 1e-6
    ratio = statistics.median(t / b for t, b in prio if b > 0) if prio else float("nan")
    return [Check("T_eps never exceeds the a posteriori and a priori bounds", "Finite-Tolerance Criterion",
                  "held in all 3,363 and all 3,154 runs where each condition held; median ratio 0.80",
                  f"{sum(r[0] for r in res)} of {len(res)} reached E < eps; held in {sum(t <= b + tol for t, b in post)} of "
                  f"{len(post)} and {sum(t <= b + tol for t, b in prio)} of {len(prio)}; median ratio {ratio:.2f}",
                  all(t <= b + tol for t, b in post + prio))]


# --- Comparison bound (Theorem 3, global convergence) ----------------------------

def _rk4_pair(p: Params, s0: State, lam: Callable[[float], float], lam0: float, t_end: float,
              h: float = 5e-3) -> float:
    """Integrate the system and its comparison system (C held at 0, force lam0) together.

    Returns the largest violation of E <= E_bar and A >= A_bar seen at any step.
    """
    def f(t: float, y: list[float]) -> list[float]:
        C, E, A, Eb, Ab = y
        dC, dE, dA = rhs(p, (C, E, A), lam(t))
        return [dC, dE, dA,
                -p.beta * lam0 * Eb + p.delta * (1 - Ab) * (1 - Eb) * Eb,
                p.eta * (1 - Eb - Ab)]

    y = [s0[0], s0[1], s0[2], s0[1], s0[2]]
    t, worst = 0.0, 0.0
    while t < t_end:
        k1 = f(t, y)
        k2 = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k1)])
        k3 = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k2)])
        k4 = f(t + h, [a + h * b for a, b in zip(y, k3)])
        y = [a + h / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)]
        t += h
        worst = max(worst, y[1] - y[3], y[4] - y[2])
    return worst


def _comparison_run(arg: tuple[int, int, int]) -> tuple[float, bool]:
    seed, i, n = arg
    rng = _rng(seed, 6, i)
    p, s0 = random_params(rng), random_state(rng)
    lam0 = rng.uniform(1.01, 3) * p.delta / 4 / p.beta
    if i < n // 2:
        def lam(t: float) -> float:
            return lam0
    else:
        def lam(t: float) -> float:
            return lam0 * (2 + math.sin(1.7 * t))
    worst = _rk4_pair(p, s0, lam, lam0, 40.0)
    end = simulate(p, s0, lam, 4000).final
    return worst, classify(end, tol=1e-3) == "asis"


def check_comparison(scale: Scale, seed: int, jobs: int) -> list[Check]:
    n = 2 * scale.comparison
    res = _map(_comparison_run, [(seed, i, n) for i in range(n)], jobs)
    worst = max(w for w, _ in res)
    return [Check("Comparison bound E <= E_bar, A >= A_bar, and convergence to Asis", "Theorem 3 (beta lam > delta/4)",
                  "held at every sampled time (largest apparent violation < 5e-10) in 3,000 runs, half with "
                  "lam(t) = lam0 (2 + sin 1.7t); every run reached Asis",
                  f"largest violation {worst:.1e} in {n} runs (same split); {sum(a for _, a in res)} reached Asis",
                  worst < 1e-8 and all(a for _, a in res))]


# --- Between the two thresholds (alpha > gamma, lam_c < lam < delta/(4 beta)) ------

def _between_run(arg: tuple[int, int]) -> tuple[bool, float]:
    seed, i = arg
    rng = _rng(seed, 7, i)
    while True:
        p = random_params(rng, alpha_gt_gamma=True)
        lo, hi = lambda_c(p), p.delta / (4 * p.beta)
        if hi > lo * 1.0001:
            break
    lam = rng.uniform(lo, hi)
    s0 = random_state(rng)
    tr = simulate(p, s0, lam, 100_000)
    t_r1 = next((t for t, s in zip(tr.t, tr.states) if in_return_r1(p, s, lam)), math.inf)
    return classify(tr.final, tol=1e-3) == "asis" and math.isfinite(t_r1), t_r1


def check_between(scale: Scale, seed: int, jobs: int) -> list[Check]:
    res = _map(_between_run, [(seed, i) for i in range(scale.between)], jobs)
    return [Check("Between lam_c and delta/(4 beta), every run enters R1 and reaches Asis", "Theorem 3",
                  "all 1,500 runs certified by R1, the slowest at t ~ 19,000",
                  f"{sum(ok for ok, _ in res)} of {len(res)}; slowest R1 entry at t = {max(t for _, t in res):.0f}",
                  all(ok for ok, _ in res))]


# --- Regions of return and no return (Proposition 3) ------------------------------

def _region_run(arg: tuple[int, int, str]) -> tuple[str, bool] | None:
    seed, i, which = arg
    rng = _rng(seed, 8 if which == "return" else 9, i)
    p = random_params(rng)
    lam = lambda_c(p) * rng.uniform(0.02, 1.5)
    s = (rng.uniform(0.01, 1), rng.uniform(0, 1), rng.uniform(0, 1))
    if which == "return":
        if not (in_return_r1(p, s, lam) or in_return_r2(p, s, lam)):
            return None
        return which, end_state(p, s, lam)[1] == "asis"
    if not in_no_return(p, s, lam):
        return None
    C, E, A = s
    a0 = max(A, 1 - E + C)
    rate = p.gamma * E - p.alpha * a0
    tr = simulate(p, s, lam, 200)
    tol = 1e-9
    ok = all(c <= C + tol and e >= E - tol and a <= a0 + tol and c <= C * math.exp(-rate * t) * (1 + 1e-6) + tol
             for t, (c, e, a) in zip(tr.t, tr.states))
    return which, ok


def check_regions(scale: Scale, seed: int, jobs: int) -> list[Check]:
    args = ([(seed, i, "return") for i in range(scale.return_states)]
            + [(seed, i, "no_return") for i in range(scale.no_return_states)])
    res = [r for r in _map(_region_run, args, jobs) if r is not None]
    ret = [ok for w, ok in res if w == "return"]
    nor = [ok for w, ok in res if w == "no_return"]
    return [
        Check("States in R1 or R2 reach Asis", "Prop. 3 (a)",
              "1,055 of 12,000 random states were in R1/R2; all reached Asis",
              f"{len(ret)} of {scale.return_states} in R1/R2; {sum(ret)} reached Asis", all(ret)),
        Check("States in V stay in their box and decay", "Prop. 3 (b)",
              "1,001 of 40,000 states satisfied V; all stayed in the box and obeyed the decay bound",
              f"{len(nor)} of {scale.no_return_states} satisfied V; {sum(nor)} obeyed both", all(nor)),
    ]


# --- Kicks out of Asis (Proposition 3 (c), (d)) ------------------------------------

class EstimateUnresolved(RuntimeError):
    """A numerical search exhausted its budget without establishing an ending."""


def smallest_relapse_kick(p: Params, lam: float, iters: int = 14) -> float | None:
    """Smallest E_k for which a kick from Asis to (1, E_k, 1) does not return to Asis.

    The order is cooperative, so a larger kick is lower in the order and relapses
    whenever a smaller one does: bisection is valid.
    """
    def relapses(ek: float) -> bool:
        kind = end_state(p, (1.0, ek, 1.0), lam, t_end=1000)[1]
        if kind == "unresolved":
            raise EstimateUnresolved(f"relapse kick estimate unresolved at force {lam:g}, E_k={ek:g}")
        return kind != "asis"

    if not relapses(1.0):
        return None
    lo, hi = 0.0, 1.0
    for _ in range(iters):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if relapses(mid) else (mid, hi)
    return hi


def certified_relapse_kick(p: Params, lam: float, h: float = 0.002, iters: int = 8,
                           n_max: int = 400_000) -> tuple[float, float | None] | None:
    """The smallest relapse kick E_k pinned between two certified values: (lo, hi) with
    a kick to (1, lo, 1) certified Asis (or lo = alpha/(alpha + gamma), below which
    Return.kick_absorbed proves every kick returns) and a kick to (1, hi, 1) certified
    Vanature. Algorithm 1 is proved sound (lean/Soundness.lean) and run with outward rounding
    (certify_outward), so both verdicts hold for the exact path, computer decimals and all, and by the order every kick below lo returns and every kick above hi
    relapses. hi is None when the kick to (1, 1, 1) is itself certified Asis: no kick
    relapses. None when that top kick is Undecided. Bisection stops early at an Undecided
    midpoint."""
    def verdict(ek: float) -> str:
        for k in (1, 4, 16):  # near the boundary, try smaller steps before giving up
            v = certify_outward(p, (1.0, ek, 1.0), lam, h=h / k, n_max=n_max * k).status
            if v != "Undecided":
                return v
        return v

    lo = p.alpha / (p.alpha + p.gamma)
    top = verdict(1.0)
    if top == "Asis":
        return 1.0, None
    if top != "Vanature":
        return None  # cannot pin: the kick to (1, 1, 1) is Undecided at this step size
    hi = 1.0
    for _ in range(iters):
        mid = (lo + hi) / 2
        v = verdict(mid)
        if v == "Asis":
            lo = mid
        elif v == "Vanature":
            hi = mid
        else:
            break
    return lo, hi


# --- The relapse kicks proved in Lean (lean/Kicks.lean) -----------------------------

KICK_GRID = Fraction(2 ** 48)
KICK_STEP = Fraction(1, 250)
# (force, largest kick proved to return, steps, smallest kick proved to relapse, steps) for
# (alpha, beta, gamma, delta, eta) = (1, 1, 3, 4, 1), where lambda_c = 1.
KICK_RUNS = (
    (Fraction(1, 20), Fraction(8, 25), 1314, Fraction(17, 50), 1481),
    (Fraction(1, 5), Fraction(23, 50), 974, Fraction(12, 25), 1145),
    (Fraction(1, 2), Fraction(7, 10), 1583, Fraction(18, 25), 1341),
    (Fraction(9, 10), Fraction(1), 960, None, None),
)


def kick_dn(q: Fraction) -> Fraction:
    """Round down to a multiple of 2^-48 (Kicks.dn)."""
    return Fraction(math.floor(q * KICK_GRID)) / KICK_GRID


def kick_up(q: Fraction) -> Fraction:
    """Round up to a multiple of 2^-48 (Kicks.up)."""
    return Fraction(math.ceil(q * KICK_GRID)) / KICK_GRID


def kick_rates(p, lam, h, s):
    """Rates f_l, f_E, f_A at s = (c, E, A) and the remainders of Algorithm 1 with rho = 0,
    in exact fractions (Kicks.ql, qE, qA, rl, rE, rA)."""
    al, be, ga, de, et = p
    c, E, A = s
    fl = al * A * (1 - c) - ga * E
    fE = -be * lam * E + de * (1 - A) * (1 - E) * E
    fA = et * (1 - max(E - c, 0) - A)
    Gl = al * (al + ga) + ga * (be * lam + de / 4) + al * et
    GE = (be * lam + de) * (be * lam + de / 4) + de / 4 * et
    GA = et * ((al + ga) + (be * lam + de / 4) + et)
    rl = h ** 2 / 2 * (al * (abs(fl) + h * Gl) + ga * (abs(fE) + h * GE) + al * (abs(fA) + h * GA))
    rE = h ** 2 / 2 * ((be * lam + de) * (abs(fE) + h * GE) + de / 4 * (abs(fA) + h * GA))
    rA = h ** 2 / 2 * (et * (abs(fl) + h * Gl) + et * (abs(fE) + h * GE) + et * (abs(fA) + h * GA))
    return fl, fE, fA, rl, rE, rA


def kick_lo_step(p, lam, h, s):
    """Kicks.loQ: the self times 1 + x (x = h f_l - Delta_l), E up and A down, rounded outward.
    None where 1 + x is not above 0."""
    c, E, A = s
    fl, fE, fA, rl, rE, rA = kick_rates(p, lam, h, s)
    x = h * fl - rl
    if not 1 + x > 0:
        return None
    return (kick_dn(c * (1 + x)), min(Fraction(1), kick_up(E + h * fE + rE)),
            max(Fraction(0), kick_dn(A + h * fA - rA)))


def kick_hi_step(p, lam, h, s):
    """Kicks.hiQ: the self divided by 1 - x (x = h f_l + Delta_l), E down and A up, rounded
    outward. None where x is not below 1."""
    c, E, A = s
    fl, fE, fA, rl, rE, rA = kick_rates(p, lam, h, s)
    x = h * fl + rl
    if not x < 1:
        return None
    return (min(Fraction(1), kick_up(c / (1 - x))), max(Fraction(0), kick_dn(E + h * fE - rE)),
            min(Fraction(1), kick_up(A + h * fA + rA)))


def kick_r2(p, lam, s) -> bool:
    """Kicks.r2Q: R2 strictly, with a self above 0."""
    al, be, ga, de, et = p
    c, E, A = s
    return c > 0 and c - E > 0 and al * A * (1 - E) - ga * E > 0 and be * lam - de * (1 - A) * (1 - E) >= 0


def kick_v(p, lam, s) -> bool:
    """Kicks.vQ: the region of no return, with a self above 0."""
    al, be, ga, de, et = p
    c, E, A = s
    a0 = max(A, 1 - E + c)
    return c > 0 and c < E and al * a0 < ga * E and be * lam <= de * (1 - a0) * (1 - E)


def exact_kick_run(lam, ek, side: str, p=(1, 1, 3, 4, 1), h=KICK_STEP, n_max: int = 5000) -> int | None:
    """Algorithm 1 from the kick (1, ek, 1) in exact fractions, as lean/Kicks.lean runs it
    (okLo, okHi): the first step at which the lower point is in R2 (side "lo": the kick comes
    home) or the upper point is in V (side "hi": it relapses). None if not within n_max."""
    p = tuple(Fraction(x) for x in p)
    lam, h = Fraction(lam), Fraction(h)
    s = (Fraction(1), Fraction(ek), Fraction(1))
    for n in range(n_max + 1):
        if (kick_r2 if side == "lo" else kick_v)(p, lam, s):
            return n
        if not s[0] > 0 or (side == "hi" and not s[0] <= 1):
            return None
        s = (kick_lo_step if side == "lo" else kick_hi_step)(p, lam, h, s)
        if s is None:
            return None
    return None


def _kick_set(arg: tuple[int, int]) -> tuple[float, float | None] | str:
    seed, k = arg
    rng = _rng(seed, 10, k)
    p = random_params(rng)
    lam = lambda_c(p) * rng.uniform(0.02, 0.98)
    try:
        return p.alpha / (p.alpha + p.gamma), smallest_relapse_kick(p, lam)
    except EstimateUnresolved as exc:
        return f"set {k}: {exc}"


def check_kicks(scale: Scale, seed: int, jobs: int) -> list[Check]:
    res = _map(_kick_set, [(seed, k) for k in range(scale.kick_sets)], jobs)
    unresolved = [r for r in res if isinstance(r, str)]
    relapsed = [(b, ek) for b, ek in (r for r in res if not isinstance(r, str)) if ek is not None]
    margins = [ek - b for b, ek in relapsed]
    factors = [ek / b for b, ek in relapsed]
    p = Params(1, 1, 3, 4, 1)
    lc = lambda_c(p)
    want = {0.05: 0.33, 0.2: 0.47, 0.5: 0.71, 0.9: None}
    got = {}
    for f in want:
        try:
            got[f] = smallest_relapse_kick(p, f * lc)
        except EstimateUnresolved:
            got[f] = "unresolved"
    exact_ok = all((got[f] is None) if w is None else (got[f] is not None and abs(got[f] - w) < 0.01)
                   for f, w in want.items() if got[f] != "unresolved")
    if exact_ok and "unresolved" in got.values():
        exact_ok = None
    show = ", ".join(
        f"{'none' if got[f] is None else 'unresolved' if got[f] == 'unresolved' else f'{got[f]:.2f}'} at {f} lam_c"
        for f in want)
    pinned = {f: certified_relapse_kick(p, f * lc) for f in want}
    pin_ok = all(pinned[f] is not None and (pinned[f][1] is None if w is None else pinned[f][0] < w < pinned[f][1] + 0.01)
                 for f, w in want.items())
    pin_show = ", ".join(f"{'none' if pinned[f] is None or pinned[f][1] is None else f'{pinned[f][0]:.3f}-{pinned[f][1]:.3f}'}"
                         f" at {f} lam_c" for f in want)
    proved = [(exact_kick_run(lam, lo, "lo"), n_lo, None if hi is None else exact_kick_run(lam, hi, "hi"), n_hi)
              for lam, lo, n_lo, hi, n_hi in KICK_RUNS]
    proved_ok = all(a == b and c == d for a, b, c, d in proved)
    proved_show = ", ".join(f"{a}/{c}" if c is not None else f"{a}" for a, _, c, _ in proved)
    return [
        Check("No kick below alpha/(alpha+gamma) causes a relapse", "Prop. 3 (d)",
              "relapse in 138 of 300 sets; smallest relapsing E_k always above the bound, by >= 0.023, median factor 1.5",
              f"relapse in {len(relapsed)} of {len(res)} sets; smallest margin {min(margins, default=0):.3f}, "
              f"median factor {statistics.median(factors) if factors else 0:.2f}; "
              f"{len(unresolved)} unresolved searches"
              + (": " + "; ".join(unresolved) if unresolved else ""),
              False if any(m <= 0 for m in margins) else None if unresolved else True),
        Check("Relapse kicks for (1, 1, 3, 4, 1)", "Prop. 3 (c)",
              "0.33 at 0.05 lam_c, 0.47 at 0.2, 0.71 at 0.5, none at 0.9", show, exact_ok),
        Check("Relapse kicks proved in Lean (Kicks.lean)", "Prop. 3 (c)",
              "kicks up to 0.32 / 0.46 / 0.70 return, from 0.34 / 0.48 / 0.72 relapse; all return at 0.9",
              f"exact fraction runs reach R2 / V at steps {proved_show}", proved_ok),
        Check("Relapse kicks pinned by certified runs", "Prop. 3 (c) with Theorem 4",
              "measured, not proved, in the paper",
              f"smallest relapse kick between two certified values: {pin_show}", pin_ok),
    ]


# --- Time scales near the threshold (Proposition 4) ---------------------------------

def _scaling_exponent(p: Params, s0: State, ss: Iterable[float]) -> float:
    lc = lambda_c(p)
    pts = [(math.log(s), math.log(time_to_box(p, s0, lc * (1 + s)))) for s in ss]
    return _slope([x for x, _ in pts], [y for _, y in pts])


def check_timescales(scale: Scale, seed: int, jobs: int) -> list[Check]:
    near = (1e-2, 1e-3, 1e-4)
    slow = [_scaling_exponent(p, (0.5, 0.95, 0.1), near) for p in (Params(1, 1, 3, 4, 1), Params(0.8, 1.5, 2, 3, 0.7))]
    times = []
    for p in (Params(3, 1, 1, 4, 1), Params(2.5, 1, 0.6, 3, 1.5)):
        for s0 in ((0.5, 0.95, 0.1), (0.01, 0.95, 0.1), (0.1, 0.99, 0.0)):
            times += [time_to_box(p, s0, lambda_c(p) * (1 + s)) for s in (1e-1, 1e-4)]
    p = Params(3, 1, 1, 4, 1)
    E2 = (1 + math.sqrt(1 - 4 * p.beta * lambda_c(p) / p.delta)) / 2
    vexp = _scaling_exponent(p, (1e-8, E2, 1 - E2), near)
    return [
        Check("alpha <= gamma: bottleneck slowing with exponent -1/2", "Prop. 4 (a), estimate",
              "fitted exponents -0.506 and -0.508", f"{slow[0]:.3f} and {slow[1]:.3f}",
              all(abs(x + 0.5) < 0.05 for x in slow)),
        Check("alpha > gamma: generic trajectories are not slowed", "Prop. 4 (b), estimate",
              "time to the eps-box stayed between 11 and 86 as s fell to 1e-4",
              f"between {min(times):.0f} and {max(times):.0f}", max(times) < 200),
        Check("alpha > gamma: a start at the Vanature point slows", "Prop. 4 (b), estimate",
              "C(0) = 1e-8 at the Vanature point slowed, fitted exponent -0.90", f"{vexp:.2f}", None),
    ]


# --- Near basin boundaries ------------------------------------------------------------

def _boundary_run(arg: tuple[int, int]) -> tuple[str, str, str] | None:
    seed, i = arg
    rng = _rng(seed, 11, i)
    for _ in range(50):
        p = random_params(rng)
        lam = lambda_c(p) * rng.uniform(0.2, 0.95)
        E0, A0 = rng.uniform(0.05, 1), rng.uniform(0, 1)

        def asis(c: float) -> bool:
            kind = end_state(p, (c, E0, A0), lam, t_end=1000)[1]
            if kind == "unresolved":
                raise EstimateUnresolved(f"basin boundary estimate unresolved at force {lam:g}, C={c:g}")
            return kind == "asis"

        if asis(1e-4) or not asis(1.0):
            continue
        lo, hi = 1e-4, 1.0
        for _ in range(20):
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if asis(mid) else (mid, hi)
        d = rng.uniform(0.001, 0.03) * rng.choice((-1, 1))
        c0 = hi + d
        if not 0 < c0 <= 1:
            continue
        s0 = (c0, E0, A0)
        exact = end_state(p, s0, lam)[1]
        coarse = certify(p, s0, lam, h=0.01, n_max=20_000).status
        fine = certify(p, s0, lam, h=0.001, n_max=200_000).status
        return exact, coarse, fine
    return None


def _boundary_record(arg: tuple[int, int]) -> tuple[str, str, str] | str | None:
    try:
        return _boundary_run(arg)
    except EstimateUnresolved as exc:
        return f"draw {arg[1]}: {exc}"


def check_boundary(scale: Scale, seed: int, jobs: int) -> list[Check]:
    records = _map(_boundary_record, [(seed, i) for i in range(scale.boundary)], jobs)
    unresolved_searches = [r for r in records if isinstance(r, str)]
    no_bracket = sum(r is None for r in records)
    res = [r for r in records if isinstance(r, tuple)]

    def wrong(exact: str, status: str) -> bool:
        return exact != "unresolved" and ((status == "Asis" and exact != "asis")
                                          or (status == "Vanature" and exact != "vanature"))

    bad = sum(wrong(e, c) + wrong(e, f) for e, c, f in res)
    unresolved = sum(e == "unresolved" for e, _, _ in res)
    cert_c = sum(c != "Undecided" for _, c, _ in res)
    cert_f = sum(f != "Undecided" for _, _, f in res)
    return [
        Check("Agreement with resolved numerical outcomes near basin boundaries", "Theorem 4",
              "485 states 0.001-0.03 from the boundary: no wrong verdict",
              f"{len(res)} states of {scale.boundary} requested: {bad} disagreements; {unresolved} unresolved endings; "
              f"{len(unresolved_searches)} unresolved searches; {no_bracket} without a usable bracket"
              + (": " + "; ".join(unresolved_searches) if unresolved_searches else ""),
              False if bad else None if unresolved or unresolved_searches or no_bracket else True),
        Check("Smaller steps certify more boundary states", "Step 3 §III",
              "h = 0.01: 185 certified, 300 Undecided; h = 0.001: 435 certified, 50 Undecided",
              f"h = 0.01: {cert_c} certified, {len(res) - cert_c} Undecided; "
              f"h = 0.001: {cert_f} certified, {len(res) - cert_f} Undecided", None),
    ]


# --- Runner -----------------------------------------------------------------------------

CHECKS: tuple[tuple[str, Callable[[Scale, int, int], list[Check]]], ...] = (
    ("main", check_main), ("threshold", check_threshold), ("survey", check_survey), ("decay", check_decay),
    ("finite", check_finite), ("comparison", check_comparison), ("between", check_between),
    ("regions", check_regions), ("kicks", check_kicks), ("timescales", check_timescales),
    ("boundary", check_boundary),
)


def run_all(scale: Scale = QUICK, seed: int = 0, jobs: int = 1, only: Iterable[str] | None = None,
            progress: Callable[[str], None] | None = None) -> list[Check]:
    wanted = set(only) if only else None
    if wanted is not None:
        unknown = wanted - {name for name, _ in CHECKS}
        if unknown:
            raise ValueError(f"unknown paper checks: {sorted(unknown)}")
    out: list[Check] = []
    for name, fn in CHECKS:
        if wanted is None or name in wanted:
            if progress:
                progress(name)
            out += fn(scale, seed, jobs)
    return out


def report(checks: list[Check]) -> str:
    """A Markdown table: what the paper reports, what the engine gets, and the outcome."""
    mark = {True: "pass", False: "FAIL", None: "info"}
    lines = ["| Check | Paper section | Paper reports | Engine gets | Result |", "| --- | --- | --- | --- | --- |"]
    for c in checks:
        lines.append(f"| {c.name} | {c.section} | {c.paper} | {c.engine} | {mark[c.passed]} |")
    passed = sum(c.passed is True for c in checks)
    failed = sum(c.passed is False for c in checks)
    info = sum(c.passed is None for c in checks)
    lines.append(f"\n{passed} passed, {failed} failed, {info} informational.")
    return "\n".join(lines)
