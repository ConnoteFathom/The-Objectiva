"""Compare a fixed sample of the paper helper before and after a solver revision.

Set PYTHONPATH to the root of the code version to examine. Output JSON records
endpoints, classifications, accepted segment durations and kick estimates.
This is a sampled numerical regression, not a proof or the full paper suite.
"""
import argparse
import json
from multiprocessing import Pool

from objectiva import paper
from objectiva.dynamics import Params, in_return_r1, in_return_r2, lambda_c


def compare_one(case):
    label, p, s, lam, horizon = case
    calls = []
    simulate = paper.simulate

    def tracked(*args, **kwargs):
        tr = simulate(*args, **kwargs)
        calls.append(tr.t[-1])
        return tr

    paper.simulate = tracked
    try:
        end, kind = paper.end_state(p, s, lam, t_end=horizon)
    finally:
        paper.simulate = simulate
    return [label, kind, end, calls]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    jobs = parser.parse_args().jobs
    if jobs < 1:
        parser.error("--jobs must be positive")
    cases = []
    for i in range(40):
        rng = paper._rng(0, 1, i)
        p, s = paper.random_params(rng), paper.random_state(rng)
        lc = lambda_c(p)
        lam = rng.uniform(.05, 8) if i < 20 else lc * rng.uniform(.02, .98)
        cases.append((f"main-{i}", p, s, lam, 2000.))
    for k in range(3):
        rng = paper._rng(0, 2, k)
        p = paper.random_params(rng, alpha_gt_gamma=(k % 3 != 2))
        for i in range(6):
            s = paper.random_state(rng)
            for f in (.9, 1.1):
                cases.append((f"threshold-{k}-{i}-{f}", p, s, f * lambda_c(p), 2000.))
    # Use the first 60 draws from the SMALL return-region sample.
    for i in range(60):
        rng = paper._rng(0, 8, i)
        p = paper.random_params(rng)
        lam = lambda_c(p) * rng.uniform(.02, 1.5)
        s = (rng.uniform(.01, 1), rng.uniform(0, 1), rng.uniform(0, 1))
        if in_return_r1(p, s, lam) or in_return_r2(p, s, lam):
            cases.append((f"return-{i}", p, s, lam, 2000.))
    # Deliberately short first horizons exercise real constant-force extensions.
    cases.extend((f"extension-{label}", p, s, lam, 1.)
                 for label, p, s, lam, _ in cases[:4])
    # Near-critical long transient with the ordinary 2000-unit first horizon.
    p = Params(1, 1, 3, 4, 1)
    cases.append(("extension-near-critical", p, (.5, .95, .1), lambda_c(p) * (1 + 1e-5), 2000.))
    # Fixed kick checks in the paper, same 14 bisection iterations.
    p = Params(1, 1, 3, 4, 1)
    lc = lambda_c(p)
    with Pool(jobs) as pool:
        rows = list(pool.imap(compare_one, cases, chunksize=1))
        kicks = list(pool.starmap(paper.smallest_relapse_kick, [(p, f * lc) for f in (.05, .2, .5, .9)]))
    print(json.dumps({"rows": rows, "kick_fractions": [.05, .2, .5, .9], "kicks": kicks}, allow_nan=False))


if __name__ == "__main__":
    main()
