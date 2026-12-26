"""Run one disjoint part of the standard unittest discovery suite in CI.

Keep modules whole so their module/class fixtures and test order are preserved.
The updater tests still run their own nested proof-mirror checks.
"""

import argparse
import unittest

SHARDS = ("mirrors", "updater", "regressions")
MODULE_SHARDS = {"tests.test_lean": "mirrors", "tests.test_update": "updater"}


def test_cases(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from test_cases(item)
        else:
            yield item


def partition(suite):
    """Assign every discovered test to exactly one shard, in discovery order."""
    shards = {name: [] for name in SHARDS}
    seen = set()
    for test in test_cases(suite):
        if test.id() in seen:
            raise ValueError(f"Duplicate discovered test ID: {test.id()}")
        seen.add(test.id())
        group = MODULE_SHARDS.get(type(test).__module__, "regressions")
        shards[group].append(test)
    empty = [name for name, tests in shards.items() if not tests]
    if empty:
        raise ValueError(f"Empty CI shard(s): {', '.join(empty)}")
    if sum(map(len, shards.values())) != suite.countTestCases():
        raise ValueError("CI shard count does not match discovery")
    return shards


def discover():
    loader = unittest.TestLoader()
    suite = loader.discover(".")
    if loader.errors:
        raise ValueError("Test discovery failed:\n" + "\n".join(loader.errors))
    return partition(suite)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("shard", choices=(*SHARDS, "plan"))
    args = p.parse_args()
    shards = discover()
    for name, tests in shards.items():
        print(f"{name}: {len(tests)} discovered tests", flush=True)
    print(f"Total: {sum(map(len, shards.values()))}", flush=True)
    if args.shard == "plan":
        return 0
    tests = shards[args.shard]
    result = unittest.TextTestRunner(verbosity=2).run(unittest.TestSuite(tests))
    # No successful partial/empty execution: class/module fixture failures or
    # unexpected whole-class skips must not silently remove discovered tests.
    return int(not result.wasSuccessful() or result.testsRun != len(tests))


if __name__ == "__main__":
    raise SystemExit(main())
