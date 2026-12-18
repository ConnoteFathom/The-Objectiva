"""The proof map reads every Lean file and every statement in it, and the lines it draws are real uses."""
import re
import unittest

from objectiva import proofmap

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure|inductive)\s",
                  re.M)


class ProofMap(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.map = proofmap.build()
        cls.ids = {n["id"] for n in cls.map["nodes"]}

    def test_every_file_and_statement(self):
        lean = sorted(proofmap.LEAN_DIR.glob("*.lean"))
        self.assertEqual([f["id"] for f in self.map["files"]], [p.stem for p in lean])
        for p in lean:
            count = len(DECL.findall(p.read_text(encoding="utf-8")))
            self.assertEqual(sum(n["file"] == p.stem for n in self.map["nodes"]), count, p.stem)
        self.assertEqual(len(self.ids), len(self.map["nodes"]))

    def test_line_count(self):
        lean = sorted(proofmap.LEAN_DIR.glob("*.lean"))
        each = {p.stem: p.read_text(encoding="utf-8").count("\n") for p in lean}
        self.assertEqual({f["id"]: f["lines"] for f in self.map["files"]}, each)
        self.assertEqual(self.map["lines"], sum(each.values()))

    def test_nothing_assumed(self):
        self.assertEqual(self.map["sorry"], 0)

    def test_every_file_says_what_it_proves(self):
        for f in self.map["files"]:
            self.assertTrue(f["desc"], f["id"])
            self.assertIn(f["group"], ("Exonegalysis", "Lexomorphia", "Riemann bridge", "Algorithm 1", "Joining"))
        certify = next(f for f in self.map["files"] if f["id"] == "Certify")
        self.assertIn("(|f| + hG)", certify["desc"])  # a | inside a README cell is kept

    def test_lines_are_real_uses(self):
        files = {f["id"]: f for f in self.map["files"]}
        for a, b in self.map["edges"]:
            self.assertIn(a, self.ids)
            self.assertIn(b, self.ids)
            fa, fb = a.split(".")[0], b.split(".")[0]
            self.assertTrue(fa == fb or fb in files[fa]["imports"], (a, b))
        self.assertIn(["Join.reading_reaches_asis", "Return.global_between"], self.map["edges"])

    def test_no_file_stands_alone(self):
        """Every file is joined to the rest: Join uses it, or it builds on a file Join uses."""
        uses = {}
        for a, b in self.map["edges"]:
            fa, fb = a.split(".")[0], b.split(".")[0]
            if fa != fb:
                uses.setdefault(fa, set()).add(fb)
        joined = uses["Join"] | {"Join"}
        for f in self.map["files"]:
            self.assertTrue(f["id"] in joined or uses.get(f["id"], set()) & joined, f["id"])

    def test_online_map_is_the_app_page(self):
        """The online proof map is built from the app's own Proofs page and the same lean/ files."""
        page = proofmap.web_page(self.map)
        self.assertNotIn("/proofs.json", page)
        self.assertNotIn('src="/d3.min.js"', page)
        self.assertNotIn('id="back"', page)
        self.assertIn('"Join.reading_reaches_asis"', page)
        self.assertIn('"RHLink.', page)


if __name__ == "__main__":
    unittest.main()
