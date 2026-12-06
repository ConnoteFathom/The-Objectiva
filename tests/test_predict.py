import unittest

from objectiva import predict
from objectiva.web import _run_request


def run(body):
    return _run_request(body, playback=False)


class TestPredict(unittest.TestCase):
    def test_ahead_is_kamke_order(self):
        self.assertTrue(predict.ahead((1, 0, 1), (0.5, 0.2, 0.9)))
        self.assertFalse(predict.ahead((1, 0.3, 1), (0.5, 0.2, 0.9)))  # more "not": not ahead
        self.assertFalse(predict.ahead((0.5, 0, 1), (0.5, 0, 1)))  # the same point

    def test_order_rule_counts_broken_pairs(self):
        states = [(0.5, 0, 1), (0, 0.5, 0.5), (0, 0.5, 0.5)]
        good = predict.order_rule(states, ["asis", "vanature", "vanature"])
        self.assertEqual((good["pairs"], good["broken"]), (2, 0))
        bad = predict.order_rule(states, ["vanature", "asis", "vanature"])
        self.assertEqual((bad["pairs"], bad["broken"]), (2, 1))
        self.assertIsNotNone(bad["chance"])

    def test_starts_where_the_words_left_it(self):
        out = run({"lines": ["Ana: I am kind.", "Ben: I am calm.", "Ben: I am calm."]})
        s = predict.starts(out)
        self.assertEqual(s[("Ana", "kind")]["state"], (0.5, 0.0, 1.0))  # before the equations ran on
        self.assertGreater(s[("Ben", "calm")]["state"][0], 0.5)  # after its second line, not its first
        left = predict.starts(run({"lines": ["Ana: I am no longer empty."]}))
        self.assertTrue(left[("Ana", "empty")]["left_behind"])

    def test_check_pieces(self):
        pieces = [
            {"name": "one", "lines": ["Ana: I am kind.", "Ben: I am not calm."],
             "observed": {"Ana": {"kind": "asis"}, "Ben": {"calm": "vanature"}}},
            {"name": "two", "lines": ["Cy: I am no longer empty.", "Dee>Eve: You are what I say to be."],
             "observed": {"Cy": {"empty": "eclipse"}, "Eve": {"self": "eclipse"}}},
            {"name": "unmarked", "lines": ["Fay: I am bold."], "observed": {}},
        ]
        out = predict.check_pieces(run, {}, pieces)
        self.assertEqual((out["cells"], out["pieces"]), (4, 2))
        self.assertEqual(out["order"]["broken"], 0)
        self.assertEqual(out["eclipse"], {"marked": 2, "both_sides": 2, "not": []})
        self.assertEqual(out["left_behind"]["cells"], 1)
        self.assertEqual(out["left_behind"]["let_go"], [])


if __name__ == "__main__":
    unittest.main()
