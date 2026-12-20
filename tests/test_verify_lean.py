"""Unit tests of the verification infrastructure without Lean or networking."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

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
        (self.root / "lean" / "Fixture.lean").write_text("public import RHLink\n")
        (self.root / "lakefile.toml").write_text('roots = ["Fixture"]\n')
        with self.assertRaises(v.VerificationError):
            v.module_order(self.root, frozenset({"RHLink"}))

    def test_external_report_requires_original_separate_procedure(self):
        path = self.root / "lean" / "RHLink.lean"
        path.write_text("public import Main\n")
        with self.assertRaises(v.VerificationError):
            v.external_module_report(self.root)
        notebook = self.root / "lean" / "colab" / "check_rh_link.ipynb"
        notebook.parent.mkdir()
        notebook.write_text("{}")
        self.assertEqual(v.external_module_report(self.root)["RHLink"]["status"],
                         "EXTERNAL_NOT_RUN")
        path.write_text("import Mathlib\n")
        with self.assertRaises(v.VerificationError):
            v.external_module_report(self.root)

    def test_external_ledger_target_cannot_pass_core_audit(self):
        v.require_standalone_targets({"A.real": "Fixture"}, ["Fixture"])
        with self.assertRaises(v.VerificationError):
            v.require_standalone_targets({"RHLink.example": "RHLink"}, ["Fixture"])


class AxiomChecks(unittest.TestCase):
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
