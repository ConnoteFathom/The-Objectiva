import unittest

from objectiva import concepts
from objectiva.lexicon import AXIOMS


class ConceptsTest(unittest.TestCase):
    def test_every_entry_is_complete(self):
        for e in concepts.ENTRIES:
            self.assertIn(e["group"], concepts.GROUPS, e["id"])
            self.assertTrue(e["term"] and e["meaning"] and e["in_app"], e["id"])
            for s in e["see"]:
                self.assertIn(s, concepts.BY_ID, f"{e['id']} sees {s}")
        self.assertEqual(len(concepts.BY_ID), len(concepts.ENTRIES))

    def test_plain_names_and_axioms(self):
        self.assertEqual([concepts.BY_ID[k]["plain"] for k in ("asis", "vanature", "eclipse")],
                         ["Holds", "Let go", "Defined by what it is not"])
        self.assertIn("by what it is not", concepts.BY_ID["eclipse"]["quote"])
        for name, ax in AXIOMS.items():
            self.assertEqual(concepts.BY_ID["axiom-" + name]["words"], list(ax["words"]))

    def test_find(self):
        ids = [e["id"] for e in concepts.find("used to")]
        self.assertIn("rule-used-to", ids)
        self.assertIn("axiom-ambiture", [e["id"] for e in concepts.find("whom")])
        self.assertEqual(concepts.find("zzzz"), [])


if __name__ == "__main__":
    unittest.main()
