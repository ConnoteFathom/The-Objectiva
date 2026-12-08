"""Objective judgment (objectiva/objective.py): belief, individual knowing, collective knowing."""

import unittest

from objectiva.logic import B, F, N, T
from objectiva.objective import available, are_witnesses, judge, knowing, redundancy


def star(k: int, extra: tuple[tuple[int, int], ...] = ()) -> list[list[float]]:
    """Respective 0 is the event; 1..k-1 each read it directly; `extra` links two readers."""
    m = [[0.0] * k for _ in range(k)]
    for i in range(1, k):
        m[0][i] = m[i][0] = 1.0
    for i, j in extra:
        m[i][j] = m[j][i] = 1.0
    return m


class Ladder(unittest.TestCase):
    def test_one_self_alone_knows_individually(self):
        self.assertEqual(knowing(star(2), 0, [N, T], T), "individual knowing")

    def test_one_link_among_many_is_belief(self):
        self.assertEqual(knowing(star(4), 0, [N, T, N, N], T), "belief")

    def test_many_independent_links_are_collective_knowing(self):
        self.assertEqual(knowing(star(4), 0, [N, T, T, T], T), "collective knowing")

    def test_an_echo_is_one_link(self):
        # 1, 2, 3 all read the event but also talk to each other: they could have copied
        m = star(4, ((1, 2), (2, 3), (1, 3)))
        self.assertEqual(redundancy(m, 0, [N, T, T, T], T)[0], 1)
        self.assertEqual(available(m, 0, [N, T, T, T])[0], 1)
        self.assertEqual(knowing(m, 0, [N, T, T, T], T), "individual knowing")

    def test_hearsay_does_not_count(self):
        # 2 never read the event; it only heard from 1
        m = [[0.0, 1.0, 0.0], [1.0, 0.0, 1.0], [0.0, 1.0, 0.0]]
        self.assertEqual(redundancy(m, 0, [N, T, T], T), (1, [1]))
        self.assertFalse(are_witnesses(m, 0, [N, T, T], T, [1, 2]))

    def test_none(self):
        self.assertEqual(knowing(star(3), 0, [N, F, F], T), "none")
        with self.assertRaises(ValueError):
            knowing(star(3), 0, [N, F, F], T, k=0)


class Judge(unittest.TestCase):
    def test_objective_true(self):
        j = judge(star(5), 0, [N, T, T, T, F], k=2)
        self.assertEqual(j["objective"], "t")
        self.assertEqual(j["t"]["uncontested"], 3)
        self.assertEqual(j["available"], 4)

    def test_a_later_no_keeps_the_record_as_a_knot(self):
        before = judge(star(5), 0, [N, T, T, T, N], k=2)
        after = judge(star(5), 0, [N, B, B, B, F], k=2)  # everyone later told "no" as well
        self.assertEqual(before["objective"], "t")
        self.assertEqual(after["t"]["carried"], 3)  # the record of t is still carried
        self.assertEqual(after["objective"], "b")

    def test_too_few(self):
        self.assertEqual(judge(star(5), 0, [N, T, N, N, F], k=2)["objective"], "n")

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            redundancy([[0.0, 1.0]], 0, [N, T], T)
        with self.assertRaises(ValueError):
            redundancy(star(2), 5, [N, T], T)
        with self.assertRaises(ValueError):
            redundancy([[0.0, -1.0], [1.0, 0.0]], 0, [N, T], T)


if __name__ == "__main__":
    unittest.main()


class Request(unittest.TestCase):
    """POST /judge, the app's Who knows? window."""

    def test_by_name(self):
        from objectiva.objective import judge_request
        r = judge_request({"event": "the window broke", "k": 2, "selves": [
            {"name": "Ana", "saw": True, "says": "t"},
            {"name": "Ben", "saw": True, "says": "t", "talks": ["ana"]},  # Ben could have copied Ana
            {"name": "Cal", "saw": True, "says": "t"},
            {"name": "Dee", "saw": False, "says": "f", "talks": ["Cal"]},  # only heard about it
        ]})
        self.assertEqual(r["objective"], "t")
        self.assertEqual(r["t"]["carried"], 2)
        self.assertEqual(r["t"]["standing"], "collective knowing")
        self.assertEqual(r["f"]["standing"], "none")
        self.assertEqual(r["available"], 2)
        self.assertIn("Cal", r["t"]["carried_names"])

    def test_one_alone(self):
        from objectiva.objective import judge_request
        r = judge_request({"selves": [{"name": "Ana", "saw": True, "says": "f"}]})
        self.assertEqual(r["f"]["standing"], "individual knowing")
        self.assertEqual(r["objective"], "f")  # all the evidence there is

    def test_bad(self):
        from objectiva.objective import judge_request
        for body in ({}, {"selves": []}, {"selves": [{"name": ""}]},
                     {"selves": [{"name": "A"}, {"name": "a"}]},
                     {"selves": [{"name": "A", "says": "x"}]},
                     {"selves": [{"name": "A", "talks": ["Zed"]}]},
                     {"selves": [{"name": "A"}], "k": 0}):
            with self.assertRaises(ValueError):
                judge_request(body)
