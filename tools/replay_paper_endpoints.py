"""Replay October's endpoints using the pinned historical checkout.

From an independent directory, PYTHONPATH=/path/to/historical_checkout
python /path/to/candidate/tools/replay_paper_endpoints.py --jobs 4 > endpoints.jsonl
Then compare with the candidate main database using --compare endpoints.jsonl main.sqlite.
Input mismatches and incomplete samples are errors, not comparison results.
"""
import argparse
from collections import Counter
from dataclasses import asdict
import json
from multiprocessing import Pool
import sqlite3


def one(i):
    from objectiva import paper
    from objectiva.dynamics import lambda_c

    rng = paper._rng(0, 1, i)
    p, s = paper.random_params(rng), paper.random_state(rng)
    lc = lambda_c(p)
    lam = rng.uniform(.05, 8) if i < 3000 else lc * rng.uniform(.02, .98)
    _, kind = paper.end_state(p, s, lam)
    return [i, {"params": asdict(p), "state": s, "force": lam, "kind": kind}]


def compare(historical, candidate):
    previous = {}
    with open(historical, encoding="utf-8") as fh:
        for line in fh:
            i, row = json.loads(line)
            if i in previous:
                raise ValueError(f"duplicate historical case {i}")
            previous[i] = row
    with sqlite3.connect(candidate) as db:
        current = {i: json.loads(record) for i, record in db.execute("SELECT id, record FROM cases")}
    if set(previous) != set(range(6000)) or set(current) != set(previous):
        raise ValueError("both samples must contain exactly the 6000 historical case IDs")
    transitions = Counter()
    changes = []
    for i in sorted(previous):
        a, b = previous[i], current[i]
        if any(a[key] != b[key] for key in ("params", "state", "force")):
            raise ValueError(f"represented inputs differ at case {i}")
        before, after = a["kind"], b["result"]["kind"]
        transitions[before, after] += 1
        if before != after:
            changes.append({"id": i, "before": before, "after": after,
                            "params": a["params"], "state": a["state"], "force": a["force"]})
    return {"input_matches": len(previous),
            "transitions": [[a, b, n] for (a, b), n in sorted(transitions.items())],
            "changes": changes}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--compare", nargs=2, metavar=("HISTORICAL_JSONL", "CANDIDATE_DB"))
    args = parser.parse_args()
    if args.compare:
        print(json.dumps(compare(*args.compare), indent=2))
        return
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with Pool(args.jobs) as pool:
        for row in pool.imap_unordered(one, range(6000), chunksize=10):
            print(json.dumps(row), flush=True)


if __name__ == "__main__":
    main()
