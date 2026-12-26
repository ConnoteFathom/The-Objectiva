"""Tests for the CI-only partition, not the mathematical engine."""

import unittest

from tests import ci_shards


def example(module, name):
    case = type(name, (unittest.TestCase,), {"__module__": module})
    return case()


class CIShards(unittest.TestCase):
    def fixture(self):
        mirror = example("tests.test_lean", "Mirror")
        updater = example("tests.test_update", "Updater")
        first = example("tests.test_new_module", "First")
        second = example("tests.test_new_module", "Second")
        return mirror, updater, first, second

    def test_partition_preserves_discovery_order_and_all_cases(self):
        mirror, updater, first, second = self.fixture()
        suite = unittest.TestSuite([
            unittest.TestSuite([mirror, first]),
            unittest.TestSuite([updater, second]),
        ])
        shards = ci_shards.partition(suite)
        self.assertEqual(shards, {
            "mirrors": [mirror], "updater": [updater],
            "regressions": [first, second],
        })
        self.assertEqual(sum(map(len, shards.values())), suite.countTestCases())

    def test_duplicate_discovery_is_rejected(self):
        mirror, updater, first, _ = self.fixture()
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            ci_shards.partition(unittest.TestSuite([mirror, updater, first, first]))

    def test_empty_required_shard_is_rejected(self):
        mirror, updater, _, _ = self.fixture()
        with self.assertRaisesRegex(ValueError, "Empty"):
            ci_shards.partition(unittest.TestSuite([mirror, updater]))
