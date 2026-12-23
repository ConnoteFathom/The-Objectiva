"""Unit tests of the verification infrastructure without Lean or networking."""
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from tools import verify_lean as v


class LinkChecks(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        (self.root / "lean").mkdir()
        (self.root / "claims").mkdir()
        (self.root / "lean" / "Fixture.lean").write_text(
            "/- ignored: /- theorem ghost : True := by trivial -/ -/\n"
            "namespace A\nsection Inner\ntheorem real : True := by trivial\n"
            "end Inner\nend A\n"
            "theorem global : True := by trivial\n", encoding="utf-8")

    def claim(self, links):
        (self.root / "claims" / "CLAIM-001.md").write_text(
            "# Claim\n## Formal mapping\n" + links + "\n## Notes\n", encoding="utf-8")

    def test_namespace_and_root_links(self):
        self.claim("[`A.real`](../lean/Fixture.lean#L4)\n"
                   "[`_root_.global`](../lean/Fixture.lean#L7)")
        rows, targets = v.ledger_links(self.root)
        self.assertEqual(targets, {"A.real": "Fixture", "global": "Fixture"})
        self.assertEqual(len(rows), 2)
        self.assertEqual(rows[0]["claim_coverage"], "NOT_AUTOMATED")

    def test_wrong_namespace_fails(self):
        self.claim("[`Fixture.real`](../lean/Fixture.lean#L4)")
        with self.assertRaises(v.VerificationError):
            v.ledger_links(self.root)

    def test_wrong_line_missing_module_or_comment_fails(self):
        for link in ("[`A.real`](../lean/Fixture.lean#L5)",
                     "[`ghost`](../lean/Fixture.lean#L1)",
                     "[`A.real`](../lean/Missing.lean#L4)",
                     "[`A.real`](../lean/Fixture.lean)"):
            with self.subTest(link=link):
                self.claim(link)
                with self.assertRaises(v.VerificationError):
                    v.ledger_links(self.root)

    def test_no_links_fails(self):
        self.claim("No references")
        with self.assertRaises(v.VerificationError):
            v.ledger_links(self.root)

    def test_duplicate_links_are_deduplicated_for_queries(self):
        self.claim("[`A.real`](../lean/Fixture.lean#L4)\n"
                   "[`A.real`](../lean/Fixture.lean#L4)")
        rows, targets = v.ledger_links(self.root)
        self.assertEqual(len(rows), 2)
        self.assertEqual(len(targets), 1)

    def test_roots_and_dependency_order(self):
        (self.root / "lean" / "Other.lean").write_text("import Fixture\n")
        config = self.root / "lakefile.toml"
        config.write_text('roots = ["Other", "Fixture"]\n')
        self.assertEqual(v.module_order(self.root), ["Fixture", "Other"])
        config.write_text('roots = ["Fixture"]\n')
        with self.assertRaises(v.VerificationError):
            v.module_order(self.root)


    def test_explicit_external_module_not_silently_built_or_omitted(self):
        (self.root / "lean" / "RHLink.lean").write_text("public import Main\n")
        (self.root / "lakefile.toml").write_text('roots = ["Fixture"]\n')
        with self.assertRaises(v.VerificationError):
            v.module_order(self.root)
        self.assertEqual(v.module_order(self.root, frozenset({"RHLink"})), ["Fixture"])
        (self.root / "lakefile.toml").write_text('roots = ["Fixture", "RHLink"]\n')
        with self.assertRaises(v.VerificationError):
            v.module_order(self.root, frozenset({"RHLink"}))

    def test_standalone_cannot_import_external_module(self):
        (self.root / "lean" / "RHLink.lean").write_text("public import Main\n")
        (self.root / "lakefile.toml").write_text('roots = ["Fixture"]\n')
        for code in ("public import RHLink\n", "  import RHLink\n",
                     "\tpublic import RHLink\n", "import\n  RHLink\n",
                     "  import «RHLink»\n"):
            with self.subTest(code=code):
                (self.root / "lean" / "Fixture.lean").write_text(code, encoding="utf-8")
                with self.assertRaises(v.VerificationError):
                    v.module_order(self.root, frozenset({"RHLink"}))

    def test_external_import_mentions_in_comments_and_strings_are_ignored(self):
        (self.root / "lean" / "RHLink.lean").write_text("public import Main\n")
        (self.root / "lakefile.toml").write_text('roots = ["Fixture"]\n')
        (self.root / "lean" / "Fixture.lean").write_text(
            '/-\n  import RHLink\n-/\n-- import RHLink\ndef mention := "import RHLink"\n')
        self.assertEqual(v.module_order(self.root, frozenset({"RHLink"})), ["Fixture"])

    def test_external_report_requires_original_separate_procedure(self):
        path = self.root / "lean" / "RHLink.lean"
        path.write_text("public import Main\n")
        bridge = self.root / "lean" / "Bridge.lean"
        bridge.write_text("import Mathlib\n")
        with self.assertRaises(v.VerificationError):
            v.external_module_report(self.root)
        notebook = self.root / "lean" / "colab" / "check_rh_link.ipynb"
        notebook.parent.mkdir()
        notebook.write_text("{}")
        with self.assertRaises(v.VerificationError):
            v.external_module_report(self.root)
        original = v.EXTERNAL_MODULES["RHLink"]
        text = json.dumps({"cells": [
            {"cell_type": "code", "source": ["%%bash\n", "git checkout -q "
                                            + original["documented_commit"]]},
            {"cell_type": "code", "source": "%%writefile /content/rh/src/Bridge.lean\n"
                                            + bridge.read_text().rstrip("\n")},
            {"cell_type": "code", "source": "%%writefile /content/rh/src/RHLink.lean\n"
                                            + path.read_text().rstrip("\n")},
        ]})
        metadata = {**original, "reviewed_procedure_sha256":
                    hashlib.sha256(text.encode("utf-8")).hexdigest()}
        notebook.write_text(text)
        with patch.dict(v.EXTERNAL_MODULES, {"RHLink": metadata}):
            report = v.external_module_report(self.root)["RHLink"]
            self.assertEqual(report["status"], "EXTERNAL_NOT_RUN")
            self.assertEqual(report["procedure_integrity"], "PASS")
            notebook.write_text("{}")
            with self.assertRaisesRegex(v.VerificationError, "hash differs"):
                v.external_module_report(self.root)
            notebook.write_text(text)
            bridge.write_text("import Mathlib\n-- changed\n")
            with self.assertRaisesRegex(v.VerificationError, "source copy differs"):
                v.external_module_report(self.root)
            bridge.write_text("import Mathlib\n")
            path.write_text("import Mathlib\n")
            with self.assertRaises(v.VerificationError):
                v.external_module_report(self.root)

    def test_malformed_lean_directory_and_link_label_are_rejected(self):
        for link in ("[`A.real`](../leann/Fixture.lean#L4)",
                     "[`A.real`](../leann/Fixture#L4)",
                     "[wrong label](../lean/Fixture.lean#L4)"):
            with self.subTest(link=link):
                self.claim("[`_root_.global`](../lean/Fixture.lean#L7)\n" + link)
                with self.assertRaisesRegex(v.VerificationError, "Unsupported Lean link"):
                    v.ledger_links(self.root)

    def inventory(self, links):
        inventory_path = self.root / v.INVENTORY_PATH
        inventory_path.parent.mkdir(exist_ok=True)
        inventory_path.write_text(json.dumps({
            "schema": 1, "baseline_revision": "a" * 40, "claim_files": ["CLAIM-001"],
            "links": [{"claim": "CLAIM-001", "module": "Fixture", "declaration": name,
                       "count": count} for name, count in links.items()],
            "historical_targets": v.HISTORICAL_EXTRA,
        }))
        return inventory_path

    def check_inventory(self):
        rows, targets = v.ledger_links(self.root)
        return v.check_ledger_inventory(self.root, rows, {**targets, **v.HISTORICAL_EXTRA})

    def test_inventory_catches_deleted_duplicate_and_omitted_links(self):
        real = "[`A.real`](../lean/Fixture.lean#L4)"
        global_ = "[`_root_.global`](../lean/Fixture.lean#L7)"
        self.inventory({"A.real": 2, "global": 1})
        self.claim("\n".join([real, real, global_]))
        self.assertEqual(self.check_inventory()["link_occurrences"], 3)
        for links in ([real, global_], [real, real], [real, global_, global_],
                      [real, real, "`_root_.global`"]):
            with self.subTest(links=links):
                self.claim("\n".join(links))
                with self.assertRaisesRegex(v.VerificationError, "inventory differs"):
                    self.check_inventory()

    def test_inventory_allows_reviewed_expansion_and_anchor_movement(self):
        real = "[`A.real`](../lean/Fixture.lean#L4)"
        global_ = "[`_root_.global`](../lean/Fixture.lean#L7)"
        self.inventory({"A.real": 1})
        self.claim(real + "\n" + global_)
        with self.assertRaisesRegex(v.VerificationError, "unreviewed"):
            self.check_inventory()
        self.inventory({"A.real": 1, "global": 1})
        self.assertEqual(self.check_inventory()["link_occurrences"], 2)
        p = self.root / "lean" / "Fixture.lean"
        p.write_text("\n" + p.read_text())
        self.claim(real.replace("#L4", "#L5") + "\n" + global_.replace("#L7", "#L8"))
        self.assertEqual(self.check_inventory()["link_occurrences"], 2)

    def test_commented_or_escaped_links_cannot_satisfy_inventory(self):
        real = "[`A.real`](../lean/Fixture.lean#L4)"
        global_ = "[`_root_.global`](../lean/Fixture.lean#L7)"
        self.inventory({"A.real": 1, "global": 1})
        self.claim(real + "\n<!-- " + global_ + " -->")
        with self.assertRaisesRegex(v.VerificationError, "HTML comment intersects formal mapping"):
            self.check_inventory()
        self.claim(real + "\n" + "\\" + global_)
        with self.assertRaisesRegex(v.VerificationError, "Escaped Lean link"):
            self.check_inventory()
        self.claim(real + "\n" + "\\\\" + global_)
        self.assertEqual(self.check_inventory()["link_occurrences"], 2)

    def test_non_navigable_markdown_cannot_satisfy_inventory(self):
        real = "[`A.real`](../lean/Fixture.lean#L4)"
        global_ = "[`_root_.global`](../lean/Fixture.lean#L7)"
        self.inventory({"A.real": 1, "global": 1})
        for transformed in (
                "`` " + global_ + " ``",
                "```markdown\n" + global_ + "\n```",
                "~~~\n" + global_ + "\n~~~~",
                "    " + global_,
                "!" + global_,
                "| reference | !" + global_ + " |",
                "> " + global_,
                "<code>" + global_ + "</code>",
                "[outer](https://example.org/" + global_ + ")",
                "````\n## Formal mapping\n" + global_ + "\n````"):
            with self.subTest(transformed=transformed):
                self.claim(real + "\n" + transformed)
                with self.assertRaises(v.VerificationError):
                    self.check_inventory()
        # An HTML block starting before the formal heading must not pass.
        self.claim(real + "\n" + global_)
        path = self.root / "claims/CLAIM-001.md"
        path.write_text("<pre>\n" + path.read_text() + "</pre>\n")
        with self.assertRaises(v.VerificationError):
            self.check_inventory()
        # Ordinary code labels are not an enclosing code span.
        self.claim("| kind | declaration |\n| --- | --- |\n| ordinary | " + real + ", " + global_ + " |")
        self.assertEqual(self.check_inventory()["link_occurrences"], 2)

    def test_mapping_table_width_and_visibility(self):
        real = "[`A.real`](../lean/Fixture.lean#L4)"
        global_ = "[`_root_.global`](../lean/Fixture.lean#L7)"
        self.inventory({"A.real": 1, "global": 1})
        header = "| declaration | result | scope | evidence |\n| --- | --- | --- | --- |\n"
        self.claim(header + f"| {real} | a | b | c |\n| {global_} | d | e | f |")
        self.assertEqual(self.check_inventory()["link_occurrences"], 2)
        for mutated in (
                f"| x | y | z | w | {real} |",  # exact overflow class
                f"| {real} | a | b |",
                f"| {real} | a | b | c",
                f"| {real} | a | b | c | extra |",
                f"| {real} | a | b | c |\n\n| {global_} | d | e | f |",
                f"| {real} | a | b | c \u005c| d |"):
            with self.subTest(mutated=mutated):
                self.claim(header + mutated + f"\n| {global_} | d | e | f |")
                with self.assertRaises(v.VerificationError):
                    self.check_inventory()
        for bad_header in (
                "| declaration | result | scope | evidence |\n| --- | --- | --- |\n",
                "| declaration | result | scope | evidence |\n| -- | --- | --- | --- |\n",
                f"| {real} | result | scope | evidence |\n| --- | --- | --- | --- |\n",
                ""):
            with self.subTest(bad_header=bad_header):
                self.claim(bad_header + f"| {real} | a | b | c |\n| {global_} | d | e | f |")
                with self.assertRaises(v.VerificationError):
                    self.check_inventory()

    def test_formal_mapping_comments_cannot_conceal_table_delimiters(self):
        # S4.5-06: GFM uses the raw pipes in the HTML comment to split the
        # row, whereas the old masked row appeared to have four cells.
        real = "[`A.real`](../lean/Fixture.lean#L4)"
        global_ = "[`_root_.global`](../lean/Fixture.lean#L7)"
        self.inventory({"A.real": 1, "global": 1})
        header = "| Claim part | Lean declaration | Scope | Evidence |\n"
        delimiter = "| --- | --- | --- | --- |\n"
        first = f"| (a) Constant-force finite-time positivity | {real} | a | b |"
        second = f"| other | {global_} | c | d |"
        mapping = header + delimiter + first + "\n" + second
        self.claim(mapping)
        self.assertEqual(self.check_inventory()["link_occurrences"], 2)
        mutations = (
            mapping.replace("positivity |", "positivity <!-- x | y | z | --> |"),
            mapping.replace("positivity |", "positivity <!-- x | y\n| z | --> |"),
            mapping.replace("positivity |", "positivity <!-- plain comment --> |"),
            mapping.replace(header, header.replace("Claim part", "Claim part <!-- x | -->")),
            mapping.replace(delimiter, delimiter.replace("---", "--- <!-- | -->", 1)),
            mapping.replace("\n" + second, "\n<!-- hidden row boundary -->\n" + second),
            mapping + "\n<!-- comment running into next section",
        )
        for mutated in mutations:
            with self.subTest(mutated=mutated):
                self.claim(mutated)
                with self.assertRaisesRegex(v.VerificationError, "HTML comment intersects formal mapping"):
                    self.check_inventory()
        # Comment masking may also make the heading appear well-formed.
        self.claim(mapping)
        path = self.root / "claims/CLAIM-001.md"
        clean = path.read_text()
        path.write_text(clean.replace("## Formal mapping", "## Formal mapping <!-- hidden -->"))
        with self.assertRaisesRegex(v.VerificationError, "HTML comment intersects formal mapping"):
            self.check_inventory()
        # Non-mapping comments are still permitted; hidden links there
        # neither contribute to nor alter the formal mapping inventory.
        path.write_text("<!-- outside | \n" + real + " -->\n" + clean
                        + "\n<!-- outside | " + global_ + " -->\n")
        self.assertEqual(self.check_inventory()["link_occurrences"], 2)

    def test_formal_mapping_cannot_escape_fence_with_invalid_closer(self):
        # S4.5-07: a column-zero opener remains active at an apparent
        # closer that GFM treats as literal code (including a blockquote).
        real = "[`A.real`](../lean/Fixture.lean#L4)"
        global_ = "[`_root_.global`](../lean/Fixture.lean#L7)"
        self.inventory({"A.real": 1, "global": 1})
        self.claim(real + "\n" + global_)
        path = self.root / "claims/CLAIM-001.md"
        clean = path.read_text()
        for fence in ("~~~", "```"):
            for invalid in ("    " + fence, "> " + fence, "\t" + fence,
                            "- " + fence, fence + " text",
                            fence + " <!-- comment -->", fence[:2],
                            "```" if fence == "~~~" else "~~~"):
                with self.subTest(fence=fence, invalid=invalid):
                    path.write_text(clean.replace("## Formal mapping",
                                                   fence + "\n" + invalid + "\n## Formal mapping")
                                    .replace("## Notes", fence + "\n## Notes"))
                    with self.assertRaisesRegex(v.VerificationError,
                                                "Missing formal mapping|Unsupported comment/fence interaction"):
                        self.check_inventory()
            # A real closing fence may have 0–3 leading spaces and
            # enough matching delimiters, with trailing spaces/tabs.
            for valid in (fence, " " + fence, "   " + fence,
                          fence + fence[0] + " \t"):
                with self.subTest(fence=fence, valid=valid):
                    path.write_text(clean.replace("## Formal mapping",
                                                   fence + "text\nexample\n" + valid + "\n## Formal mapping"))
                    self.assertEqual(self.check_inventory()["link_occurrences"], 2)

    def test_unsupported_fence_openers_and_comment_interactions_fail_closed(self):
        real = "[`A.real`](../lean/Fixture.lean#L4)"
        self.inventory({"A.real": 1})
        self.claim(real)
        path = self.root / "claims/CLAIM-001.md"
        clean = path.read_text()
        for prefix in ("> ~~~\n", "- ~~~\n", "   ~~~\n",
                       "```bad`info\n",
                       "~~~ <!-- comment -->\n",
                       "<!--\n~~~\n-->\n",
                       "~~~\n<!-- literal comment in code\n~~~\n-->\n"):
            with self.subTest(prefix=prefix):
                path.write_text(prefix + clean)
                with self.assertRaisesRegex(v.VerificationError, "Unsupported"):
                    self.check_inventory()

    def test_public_theorem_links_resolve(self):
        p = self.root / "lean/Fixture.lean"
        p.write_text(p.read_text().replace("theorem real", "public theorem real")
                     .replace("theorem global", "public lemma global"))
        self.claim("[`A.real`](../lean/Fixture.lean#L4)\n"
                   "[`_root_.global`](../lean/Fixture.lean#L7)")
        self.assertEqual(len(v.ledger_links(self.root)[0]), 2)

    def test_inventory_catches_missing_claim_file_even_without_links(self):
        self.inventory({"A.real": 1})
        self.claim("[`A.real`](../lean/Fixture.lean#L4)")
        (self.root / "claims" / "CLAIM-002.md").write_text(
            "# Claim\n## Formal mapping\nNo declaration identified\n")
        with self.assertRaisesRegex(v.VerificationError, "Claim file inventory"):
            self.check_inventory()

    def test_inventory_catches_changed_historical_query(self):
        p = self.inventory({"A.real": 1})
        self.claim("[`A.real`](../lean/Fixture.lean#L4)")
        inventory = json.loads(p.read_text())
        inventory["historical_targets"] = {}
        p.write_text(json.dumps(inventory))
        with self.assertRaisesRegex(v.VerificationError, "historical target inventory"):
            self.check_inventory()

    def test_external_ledger_target_cannot_pass_core_audit(self):
        v.require_standalone_targets({"A.real": "Fixture"}, ["Fixture"])
        with self.assertRaises(v.VerificationError):
            v.require_standalone_targets({"RHLink.example": "RHLink"}, ["Fixture"])


class AxiomChecks(unittest.TestCase):
    def test_admitted_proof_warning_actual_formats(self):
        for warning in ("warning: declaration uses `sorry`",
                        "warning: declaration uses 'sorry'",
                        "warning: declaration uses ‘sorry’"):
            with self.subTest(warning=warning):
                with self.assertRaisesRegex(v.VerificationError, "Admitted proof warning"):
                    v.check_admitted_warnings(warning, "Fixture")
        v.check_admitted_warnings("warning: imports Mathlib; no unrelated error", "Fixture")

    def test_actual_format_no_axioms_and_standard_axioms(self):
        output = ("Audit.lean:2:0: info: 'A.real' depends on axioms: "
                  "[propext, Classical.choice,\n Quot.sound]\n"
                  "'global' does not depend on any axioms\n")
        found = v.parse_axioms(output, {"A.real", "global"})
        self.assertEqual(found["global"], [])
        self.assertEqual(set(found["A.real"]), v.ALLOWED_AXIOMS)
        v.check_axiom_policy(found)

    def test_missing_duplicate_and_extra_results_fail(self):
        result = "'A.real' does not depend on any axioms\n"
        for output in ("Build completed successfully.", result + result,
                       result + "'unrelated' does not depend on any axioms"):
            with self.subTest(output=output):
                with self.assertRaises(v.VerificationError):
                    v.parse_axioms(output, {"A.real"})

    def test_forbidden_axioms_fail(self):
        for axiom in ("sorryAx", "Custom.assumption"):
            found = v.parse_axioms(
                f"'A.real' depends on axioms: [propext, {axiom}]", {"A.real"})
            with self.assertRaises(v.VerificationError):
                v.check_axiom_policy(found)

    def test_wrong_version_commit_or_unreported_commit_fails(self):
        v.check_lean_version(
            f"Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit {v.LEAN_COMMIT}, Release)")
        for bad in ("Lean (version 4.36.0, commit " + v.LEAN_COMMIT + ")",
                    "Lean (version 4.37.0, commit " + "f" * 40 + ")",
                    "Lean (version 4.37.0)"):
            with self.assertRaises(v.VerificationError):
                v.check_lean_version(bad)


class EnvironmentAuditChecks(unittest.TestCase):
    def test_source_private_root_and_apostrophe(self):
        text = ("namespace Different\n"
                "theorem name' : True := by trivial\n"
                "private lemma secret : True := by trivial\n"
                "theorem _root_.root : True := by trivial\nend Different\n")
        rows = v.source_theorems(text)
        self.assertEqual(rows[2]["name"], "Different.name'")
        self.assertTrue(rows[3]["private"])
        self.assertEqual(rows[4]["name"], "root")
        self.assertEqual(v.source_declarations(text),
                         {2: "Different.name'", 4: "_root_.root"})
        with self.assertRaisesRegex(v.VerificationError, "Unsupported theorem"):
            v.source_theorems("@[simp] theorem altered : True := by trivial\n")

    def fixture(self, root, decorator):
        (root / "lean").mkdir(exist_ok=True)
        (root / "tests").mkdir(exist_ok=True)
        (root / "lean/Fixture.lean").write_text(
            "namespace Different\ntheorem name' : True := by trivial\n"
            "private lemma secret : True := by trivial\nend Different\n")
        (root / "lean/RHLink.lean").write_text(
            "namespace Outside\ntheorem link : True := by trivial\nend Outside\n")
        (root / v.ANNOTATION_SOURCE).write_text(
            "import unittest\nclass Test(unittest.TestCase):\n"
            "    " + decorator + "\n"
            "    def test_example(self): pass\n")

    def test_public_and_unsupported_explicit_theorems(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root, '@proves("Fixture.name\'", "RHLink.link")')
            file = root / "lean/Fixture.lean"
            original = file.read_text()
            for decl in ("public theorem extraAuditProbe : True := trivial",
                         "public lemma extraAuditProbe : True := trivial"):
                file.write_text(original + decl + "\n")
                self.assertEqual(list(v.source_theorems(file.read_text()).values())[-1]["name"],
                                 "extraAuditProbe")
                with self.assertRaisesRegex(v.VerificationError, "Missing @proves references"):
                    v.annotation_inventory(root, ["Fixture"])
            for form in ("protected theorem x : True := trivial",
                         "@[simp] theorem x : True := trivial",
                         "set_option pp.all true in theorem x : True := trivial",
                         "  theorem x : True := trivial",
                         "theorem «quoted name» : True := trivial",
                         "theorem α : True := trivial",
                         "public theorem\n  x : True := trivial",
                         "theorem x : True := by trivial theorem y : True := by trivial"):
                with self.subTest(form=form), self.assertRaisesRegex(v.VerificationError, "Unsupported theorem"):
                    v.source_theorems(form)

    def test_character_literals_do_not_hide_authored_theorems(self):
        from unittest.mock import patch
        from tests import test_lean
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root, '@proves("Fixture.name\'", "RHLink.link")')
            file = root / "lean/Fixture.lean"
            probe = """def quote1 : Char := '"'
public /- probe -/ theorem betweenQuotes : True := trivial
def quote2 : Char := '"'
"""
            file.write_text(file.read_text() + probe)
            located = v.source_theorems(file.read_text())
            self.assertIn("betweenQuotes", [row["name"] for row in located.values()])
            with self.assertRaisesRegex(v.VerificationError, "Fixture.betweenQuotes"):
                v.annotation_inventory(root, ["Fixture"])
            with patch.object(test_lean, "LEAN", root / "lean"):
                names = test_lean.LeanCoverage().theorems()
                self.assertIn("Fixture.betweenQuotes", names)
                self.assertNotIn("Fixture.secret", names)
            self.fixture(root, '@proves("Fixture.name\'", "RHLink.link", "Fixture.betweenQuotes")')
            file.write_text(file.read_text() + probe)
            sources, annotations = v.annotation_inventory(root, ["Fixture"])
            self.assertEqual(annotations["Fixture.betweenQuotes"]["name"], "betweenQuotes")
        # Valid escapes and Unicode scalar characters preserve line offsets.
        for literal in (r"""'\n'""", r"""'\x22'""", r"""'\u0022'""",
                        r"""'\''""", r"""'\"'""", "'λ'", """'"'""", r"""'\\'"""):
            with self.subTest(literal=literal):
                source = f"def x : Char := {literal}\ntheorem keep' : True := trivial\n"
                self.assertEqual(v.source_theorems(source)[2]["name"], "keep'")
                self.assertEqual(len(v.mask_comments_and_strings(source)), len(source))
        with self.assertRaisesRegex(v.VerificationError, "Unsupported character literal"):
            v.source_theorems("def bad := 'ab'\n")

    def test_duplicate_annotated_class_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root, '@proves("Fixture.name\'", "RHLink.link")')
            path = root / v.ANNOTATION_SOURCE
            path.write_text(path.read_text() + "\nclass Test(unittest.TestCase): pass\n")
            with self.assertRaisesRegex(v.VerificationError, "Duplicate annotated test class"):
                v.annotation_inventory(root, ["Fixture"])

    def test_runtime_discovery_and_rebinding_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root, '@proves("Fixture.name\'", "RHLink.link")')
            (root / "tests/__init__.py").write_text("")
            path = root / v.ANNOTATION_SOURCE
            text = path.read_text()
            text = text.replace("import unittest\n", """import unittest
PROVED = {}
def proves(*names):
    def mark(fn):
        for name in names:
            PROVED[name] = fn.__name__
        return fn
    return mark
""")
            path.write_text(text)
            _, annotations = v.annotation_inventory(root, ["Fixture"])
            result = v.check_annotation_discovery(root, annotations)
            self.assertEqual(result["annotated_test_methods"], 1)
            self.assertEqual(result["annotation_references"], 2)
            self.assertEqual(result["test_execution"], "NOT_RUN")
            self.assertEqual(annotations["Fixture.name'"]["discovery"], "PASS")
            # All of these retain the literal AST annotation and runtime
            # PROVED entry but remove/replace/hide the actual runnable test.
            for tail in ("\nTest = None\n",
                         "\nTest.test_example = lambda self: None\n",
                         "\nTest.test_example.__unittest_skip__ = True\n",
                         "\ndef load_tests(loader, tests, pattern): return unittest.TestSuite()\n"):
                with self.subTest(tail=tail):
                    path.write_text(text + tail)
                    _, annotations = v.annotation_inventory(root, ["Fixture"])
                    with self.assertRaisesRegex(v.VerificationError, "Annotated test missing, replaced or skipped"):
                        v.check_annotation_discovery(root, annotations)

    def test_annotation_mapping_and_external_scope(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root, '@proves("Fixture.name\'", "RHLink.link")')
            sources, annotations = v.annotation_inventory(root, ["Fixture"])
            self.assertEqual(len(sources), 3)
            self.assertEqual(annotations["Fixture.name'"]["name"], "Different.name'")
            self.assertEqual(annotations["Fixture.name'"]["test"], "Test.test_example")
            self.assertEqual(annotations["RHLink.link"]["status"], "EXTERNAL_NOT_RUN")
            self.assertEqual(annotations["Fixture.name'"]["status"], "NOT_RUN")

    def test_invalid_annotations_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for decorator in ('@proves("Fixture.name\'")',
                              '@proves("Fixture.name\'", "Fixture.name\'", "RHLink.link")',
                              '@proves("Fixture.secret", "RHLink.link")',
                              '@proves("Different.name\'", "RHLink.link")',
                              '@proves("Fixture.name\'", variable)',
                              '@proves("Fixture.name\'", "RHLink.link", extra=True)',
                              '@proves'):
                with self.subTest(decorator=decorator):
                    self.fixture(root, decorator)
                    with self.assertRaises(v.VerificationError):
                        v.annotation_inventory(root, ["Fixture"])

    @staticmethod
    def row(name, user_name=None, kind="theorem", axioms=None):
        return {"name": name, "user_name": user_name or name, "kind": kind,
                "axioms": axioms if axioms is not None else ["propext"]}

    def output(self, *rows):
        return "\n".join([*(v.AUDIT_PREFIX + json.dumps(r) for r in rows),
                          v.AUDIT_END + str(len(rows))])

    def test_structured_environment_and_reconciliation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root, '@proves("Fixture.name\'", "RHLink.link")')
            sources, annotations = v.annotation_inventory(root, ["Fixture"])
            rows = [self.row("Different.name'"),
                    self.row("_private.Fixture.0.Different.secret", "Different.secret"),
                    self.row("Different.helper", kind="definition", axioms=[])]
            records = v.parse_environment_audit(self.output(*rows), "Fixture")
            v.reconcile_environment("Fixture", sources, annotations, records)
            self.assertEqual(annotations["Fixture.name'"]["status"], "PASS")
            self.assertEqual(annotations["RHLink.link"]["status"], "EXTERNAL_NOT_RUN")
            self.assertEqual(sources[("Fixture", "Different.secret", True)]["status"], "PASS")
            self.assertTrue(all(r["status"] == "PASS" for r in records.values()))

    def test_incomplete_wrong_kind_wrong_owner_and_unaudited_axioms_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root, '@proves("Fixture.name\'", "RHLink.link")')
            sources, annotations = v.annotation_inventory(root, ["Fixture"])
            public = self.row("Different.name'")
            private = self.row("_private.Fixture.0.Different.secret", "Different.secret")
            cases = [
                [public], [private], [public, {**private, "kind": "definition"}],
                [public, private, self.row("Other.unlinked", axioms=["sorryAx"])],
                [public, private, self.row("Other.unused", kind="axiom", axioms=[])],
                [public, private, self.row("_private.Fixture.1.Different.secret", "Different.secret")],
            ]
            for rows in cases:
                with self.subTest(rows=rows):
                    records = v.parse_environment_audit(self.output(*rows), "Fixture")
                    with self.assertRaises(v.VerificationError):
                        v.reconcile_environment("Fixture", sources, annotations, records)
            records = v.parse_environment_audit(self.output(public, private), "Fixture")
            records["Different.name'"]["module"] = "Other"
            with self.assertRaises(v.VerificationError):
                v.reconcile_environment("Fixture", sources, annotations, records)

    def test_environment_only_inventory_is_exact(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.fixture(root, '@proves("Fixture.name\'", "RHLink.link")')
            sources, annotations = v.annotation_inventory(root, ["Fixture"])
            base = [self.row("Different.name'"),
                    self.row("_private.Fixture.0.Different.secret", "Different.secret")]
            generated = self.row("Different.helper.eq_1")
            unknown = self.row("betweenQuotes", axioms=[])
            expected = {"Different.helper.eq_1"}
            for rows, matches in ((base + [generated, unknown], "unclassified=.*betweenQuotes"),
                                  (base, "missing=.*Different.helper"),
                                  (base + [unknown], "unclassified=.*betweenQuotes")):
                with self.subTest(rows=rows):
                    records = v.parse_environment_audit(self.output(*rows), "Fixture")
                    with self.assertRaisesRegex(v.VerificationError, matches):
                        v.reconcile_environment("Fixture", sources, annotations, records, expected)
            records = v.parse_environment_audit(self.output(*base, generated), "Fixture")
            v.reconcile_environment("Fixture", sources, annotations, records, expected)
            self.assertEqual(records[generated["name"]]["source_correspondence"], "ENVIRONMENT_ONLY")

    def test_environment_inventory_requires_exact_modules_and_unique_names(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            path = root / v.ENVIRONMENT_INVENTORY_PATH
            path.parent.mkdir()
            payload = {"schema": 1, "baseline_revision": "a" * 40,
                       "tested_merge_revision": "b" * 40, "artifact_sha256": "c" * 64,
                       "modules": {"Fixture": ["helper"]}}
            path.write_text(json.dumps(payload))
            expected, report = v.load_environment_inventory(root, ["Fixture"])
            self.assertEqual(expected, {"Fixture": {"helper"}})
            self.assertEqual(report["status"], "NOT_RUN")
            for bad in ({}, {"Other": ["helper"]}, {"Fixture": ["helper", "helper"]},
                        {"Fixture": ["z", "a"]}, {"Fixture": [""]}):
                path.write_text(json.dumps({**payload, "modules": bad}))
                with self.assertRaises(v.VerificationError):
                    v.load_environment_inventory(root, ["Fixture"])

    def test_bad_environment_protocol_fails(self):
        row = self.row("A")
        for output in (self.output(), self.output(row).splitlines()[0],
                       self.output(row, row), self.output(row) + "\n" + v.AUDIT_END + "1",
                       self.output(row).replace(v.AUDIT_END + "1", v.AUDIT_END + "2"),
                       self.output({**row, "axioms": "propext"}),
                       self.output({**row, "axioms": ["propext", "propext"]}),
                       self.output({**row, "kind": "unknown"}),
                       v.AUDIT_PREFIX + "{}\n" + v.AUDIT_END + "1"):
            with self.subTest(output=output), self.assertRaises(v.VerificationError):
                v.parse_environment_audit(output, "Fixture")


class RunnerChecks(unittest.TestCase):
    def test_nonzero_command_is_reported_as_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            runner = v.Runner(root, root / "report")
            with self.assertRaises(v.VerificationError):
                runner.run("failure", [sys.executable, "-c", "print('bad'); raise SystemExit(9)"])
            report = json.loads((root / "report/report.json").read_text())
            self.assertEqual(report["status"], "FAIL")
            self.assertEqual(report["commands"][0]["returncode"], 9)
            self.assertEqual(report["commands"][0]["status"], "FAIL")
            self.assertIn("bad", (root / "report/failure.log").read_text())

    def test_missing_binary_is_reported_as_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            runner = v.Runner(root, root / "report")
            with self.assertRaises(v.VerificationError):
                runner.run("missing", [str(root / "does-not-exist")])
            self.assertEqual(runner.report["commands"][0]["status"], "FAIL")
            self.assertTrue((root / "report/missing.log").is_file())


if __name__ == "__main__":
    unittest.main()
