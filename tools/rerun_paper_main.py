"""Resume the historical seed-0 FULL main sample without changing its input stream.

Run from a checkout with PYTHONPATH=. python tools/rerun_paper_main.py --db /path/main.sqlite
Each completed case is committed to the database. A changed Python source or
runtime fingerprint requires a new database. Only a complete sample produces
a summary; neither interruption nor a worker exception counts as a result.
"""
import argparse
from dataclasses import asdict
import hashlib
import json
import math
from multiprocessing import Pool
from pathlib import Path
import platform
import sqlite3
import sys

from objectiva import paper


def manifest():
    root = Path(paper.__file__).resolve().parent
    return {
        "source_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in sorted(root.glob("*.py"))},
        "runner_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "python": sys.version,
        "platform": platform.platform(),
        "hash_width": sys.hash_info.width,
        "seed": 0,
        "count": paper.FULL.main,
    }


def run_case(i):
    arg = (0, i, paper.FULL.main)
    p, s, lam = paper._main_inputs(arg)
    result = paper._main_run(arg)
    # JSON has no infinity. Preserve a nonfinite ratio as an explicit string;
    # restore it for summary computation, never discard the case.
    if "box_ratio" in result and not math.isfinite(result["box_ratio"]):
        result["box_ratio"] = repr(result["box_ratio"])
    return i, json.dumps({"params": asdict(p), "state": s, "force": lam,
                          "result": result}, sort_keys=True, allow_nan=False)


def database(path):
    db = sqlite3.connect(path)
    db.execute("CREATE TABLE IF NOT EXISTS metadata (id INTEGER PRIMARY KEY, manifest TEXT NOT NULL)")
    db.execute("CREATE TABLE IF NOT EXISTS cases (id INTEGER PRIMARY KEY, record TEXT NOT NULL)")
    actual = json.dumps(manifest(), sort_keys=True)
    existing = db.execute("SELECT manifest FROM metadata WHERE id = 1").fetchone()
    if existing is None:
        if db.execute("SELECT COUNT(*) FROM cases").fetchone()[0]:
            db.close()
            raise ValueError("case records have no manifest")
        db.execute("INSERT INTO metadata VALUES (1, ?)", (actual,))
        db.commit()
    elif existing[0] != actual:
        db.close()
        raise ValueError("source/runtime fingerprint changed; use a new database")
    return db


def validate_record(i, record):
    """Regenerate the seeded inputs and validate one stored report record."""
    if type(i) is not int or not 0 <= i < paper.FULL.main:
        raise ValueError(f"unexpected case ID: {i!r}")
    try:
        row = json.loads(record)
        p, s, lam = paper._main_inputs((0, i, paper.FULL.main))
        expected = {"params": asdict(p), "state": list(s), "force": lam}
        actual = {key: row[key] for key in expected}
        # Canonical JSON preserves the represented float values and types.
        if json.dumps(actual, sort_keys=True, allow_nan=False) != json.dumps(expected, sort_keys=True):
            raise ValueError("represented inputs differ from seeded case")
        result = row["result"]
        if not isinstance(result, dict):
            raise ValueError("main result must be an object")
        if result.get("box_ratio") == "inf":
            result["box_ratio"] = math.inf
        paper.validate_main_result(result, case_id=i)
        if result["threshold_relation"] != paper.threshold_relation(p, lam):
            raise ValueError("cached threshold relation disagrees with seeded inputs")
        return result
    except (ValueError, KeyError, TypeError, OverflowError) as exc:
        raise ValueError(f"invalid case {i}: {exc}") from exc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", required=True)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with database(args.db) as db:
        expected = set(range(paper.FULL.main))
        done = set()
        # Validate cached cases before treating them as completed or skipping work.
        for i, record in db.execute("SELECT id, record FROM cases"):
            if i in done:
                raise ValueError(f"duplicate case ID: {i}")
            validate_record(i, record)
            done.add(i)
        print(f"Starting with {len(done)}/{len(expected)} cases", flush=True)
        with Pool(args.jobs) as pool:
            for i, record in pool.imap_unordered(run_case, sorted(expected - done), chunksize=1):
                validate_record(i, record)
                db.execute("INSERT INTO cases VALUES (?, ?)", (i, record))
                db.commit()
                done.add(i)
                if len(done) % 100 == 0:
                    print(f"{len(done)}/{len(expected)} cases", flush=True)
        if done != expected:
            raise RuntimeError("incomplete main sample")
        digest = hashlib.sha256()
        results = []
        final_ids = set()
        for i, record in db.execute("SELECT id, record FROM cases ORDER BY id"):
            if i in final_ids:
                raise ValueError(f"duplicate case ID: {i}")
            final_ids.add(i)
            results.append(validate_record(i, record))
            digest.update(f"{i}\t{record}\n".encode())
        if final_ids != expected:
            raise RuntimeError("incomplete main sample")
        checks = paper.summarize_main(results)
        print(f"Ordered case records SHA-256: {digest.hexdigest()}")
        print(paper.report(checks))
        return int(any(c.passed is False for c in checks))


if __name__ == "__main__":
    raise SystemExit(main())
