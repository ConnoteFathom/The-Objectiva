"""Reader v3 (experiments/sober_reader.py): each kind of saying lands on the sober self as fixed
in experiments/relapse-v3/PREREG.md. Made-up sentences only, no posts."""

import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "experiments"))

from sober_reader import read_post  # noqa: E402

CASES = {
    "I'm 30 days sober today": "told_true",
    "I didn't drink last night": "told_true",
    "I drank last night": "told_false",
    "I relapsed on Friday": "told_false",
    "I really want a drink": "told_false",
    "I don't want to drink anymore": "told_true",
    "I quit drinking in May": "told_true",
    "I can't stop drinking": "told_false",
    "I used to drink every night": "told_true",
    "I used to be sober": "left_behind",
    "I'm no longer sober": "left_behind",
    "IWNDWYT": "told_true",
    "I had two beers": "told_false",
    "I poured the wine out": None,
    "I drink tea now": None,
    "If I drink tonight I lose everything": None,
    "Will I ever stop drinking?": None,
    "I am an alcoholic": None,
    "I have not drunk in a month": "told_true",
    "I gave up drinking": "told_true",
    "I gave in and drank": "told_false",
    "I'm so tired of drinking": "told_true",
    "I'm not sober": "told_false",
    "I'm not not sober": "told_true",
    "I feel great": None,
    "I won't drink with you today": "told_true",
    "I'm hungover again": "told_false",
    "My dad drank every night": None,
}


class SoberReader(unittest.TestCase):
    def test_cases(self):
        for text, want in CASES.items():
            with self.subTest(text=text):
                got = [r.record for r in read_post(text)]
                self.assertEqual(got, [want] if want else [])

    def test_one_record_per_clause(self):
        recs = read_post("I drank on Friday. I'm sober again today, and IWNDWYT.")
        self.assertEqual([r.record for r in recs], ["told_false", "told_true", "told_true"])
        self.assertTrue(all(r.attribute == "sober" for r in recs))


if __name__ == "__main__":
    unittest.main()
