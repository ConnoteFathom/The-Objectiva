"""Step 5.2 reporting and resumable sample safeguards."""
from dataclasses import asdict
import io
import json
from contextlib import redirect_stdout
import sqlite3
import tempfile
from pathlib import Path
import unittest
from unittest.mock import patch

from objectiva import paper
from tools import rerun_paper_main as rerun
from tools.replay_paper_endpoints import compare


class HistoricalRerun(unittest.TestCase):
    def _record(self, i, **updates):
        p, state, force = paper._main_inputs((0, i, paper.FULL.main))
        relation = paper.threshold_relation(p, force)
        row = {"params": asdict(p), "state": state, "force": force,
               "result": {"threshold_relation": relation,
                          "kind": "asis", "status": "Asis", "by": "theorem3" if relation == 1 else "R2",
                          "wrong": False, "converged": True, "H": 0.}}
        row["result"].update(updates)
        return row

    def test_astra_s52_02_exact_mutation_rejected_before_resume(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(paper, "FULL", paper.Scale(main=2)):
            path = Path(tmp) / "main.sqlite"
            with rerun.database(path) as db:
                for i in range(paper.FULL.main):
                    db.execute("INSERT INTO cases VALUES (?, ?)", (i, json.dumps(self._record(i))))
                # Exact review mutation: change only the certificate status.
                row = self._record(0, status="Vanature")
                db.execute("UPDATE cases SET record = ? WHERE id = 0", (json.dumps(row),))
            output = io.StringIO()
            with patch("sys.argv", ["rerun", "--db", str(path)]), redirect_stdout(output), \
                    patch.object(rerun, "Pool") as pool:
                with self.assertRaisesRegex(ValueError, "invalid case 0: cached wrong"):
                    rerun.main()
                pool.assert_not_called()
            self.assertNotIn("SHA-256", output.getvalue())
            self.assertNotIn("disagreements", output.getvalue())

    def test_aggregation_recomputes_disagreement_and_refuses_stale_flags(self):
        row = self._record(87, status="Vanature")["result"]
        with self.assertRaisesRegex(ValueError, "cached wrong"):
            paper.summarize_main([row])
        row.update(wrong=True, by="(V")
        checks = paper.summarize_main([row])
        agreement = next(c for c in checks if c.name.startswith("Algorithm 1 agrees"))
        self.assertIs(agreement.passed, False)
        self.assertIn("1 disagreements", agreement.engine)
        row = self._record(0, kind="unresolved", converged=False)["result"]
        agreement = next(c for c in paper.summarize_main([row])
                         if c.name.startswith("Algorithm 1 agrees"))
        self.assertIsNone(agreement.passed)
        self.assertIn("1 certified runs lack a numerical ending", agreement.engine)

    def test_resume_rejects_bad_categories_and_derived_fields(self):
        mutations = (
            ({"kind": "unknown"}, "unknown numerical destination"),
            ({"status": "unknown"}, "unknown certificate status"),
            ({"wrong": 0}, "cached wrong"),
            ({"converged": False}, "cached converged"),
            ({"threshold_relation": True}, "invalid threshold relation"),
            ({"by": "unknown"}, "invalid certificate source"),
            ({"box_ok": True}, "incomplete finite-box"),
            ({"box_ok": True, "box_ratio": "nan"}, "invalid finite-box"),
        )
        for updates, message in mutations:
            with self.subTest(updates=updates):
                with self.assertRaisesRegex(ValueError, message):
                    rerun.validate_record(0, json.dumps(self._record(0, **updates)))

    def test_resume_reconstructs_inputs_and_exact_threshold(self):
        row = self._record(0)
        self.assertFalse(rerun.validate_record(0, json.dumps(row))["wrong"])
        for key, value in (("force", row["force"] + 1),
                           ("state", [0., 0., 0.]),
                           ("params", {**row["params"], "alpha": 0.})):
            with self.subTest(key=key):
                with self.assertRaisesRegex(ValueError, "represented inputs differ"):
                    rerun.validate_record(0, json.dumps({**row, key: value}))
        row["result"]["threshold_relation"] = 0 if row["result"]["threshold_relation"] else 1
        # Keep the source internally consistent so the independently regenerated
        # threshold relation, not only the source check, catches this change.
        row["result"]["by"] = "theorem3" if row["result"]["threshold_relation"] == 1 else "R2"
        with self.assertRaisesRegex(ValueError, "cached threshold relation"):
            rerun.validate_record(0, json.dumps(row))

    def test_infinite_box_ratio_is_not_a_pass(self):
        row = self._record(0, box_ok=True, box_ratio="inf")
        result = rerun.validate_record(0, json.dumps(row))
        check = next(c for c in paper.summarize_main([result])
                     if c.name.startswith("The certified box time"))
        self.assertIs(check.passed, False)

    def test_valid_completed_database_resumes_without_recomputing_cases(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(paper, "FULL", paper.Scale(main=2)):
            path = Path(tmp) / "main.sqlite"
            with rerun.database(path) as db:
                for i in range(paper.FULL.main):
                    db.execute("INSERT INTO cases VALUES (?, ?)", (i, json.dumps(self._record(i))))
            output = io.StringIO()
            with patch("sys.argv", ["rerun", "--db", str(path)]), redirect_stdout(output), \
                    patch.object(rerun, "Pool") as pool:
                pool.return_value.__enter__.return_value.imap_unordered.return_value = iter(())
                self.assertEqual(rerun.main(), 0)
                self.assertEqual(pool.return_value.__enter__.return_value.imap_unordered.call_args.args[1], [])
            self.assertIn("Ordered case records SHA-256:", output.getvalue())
            self.assertIn("0 disagreements", output.getvalue())

    def test_astra_s52_03_strict_threshold_attribution_and_source_categories(self):
        # Cases 87 and 48 are the exact review reproductions.
        row = self._record(87)
        self.assertEqual(row["result"]["threshold_relation"], -1)
        self.assertEqual(rerun.validate_record(87, json.dumps(row))["by"], "R2")
        row["result"]["by"] = "theorem3"
        with self.assertRaisesRegex(ValueError, "Theorem 3 attribution"):
            rerun.validate_record(87, json.dumps(row))
        row = self._record(48, kind="vanature", status="Vanature", by="(V")
        self.assertEqual(rerun.validate_record(48, json.dumps(row))["by"], "(V")
        row["result"]["by"] = "unknown"
        with self.assertRaisesRegex(ValueError, "invalid certificate source"):
            rerun.validate_record(48, json.dumps(row))
        row = self._record(87, status="Undecided", by="rg")
        self.assertEqual(rerun.validate_record(87, json.dumps(row))["by"], "rg")
        row["result"]["by"] = "unknown"
        with self.assertRaisesRegex(ValueError, "invalid certificate source"):
            rerun.validate_record(87, json.dumps(row))
        for relation, source in ((1, "R2"), (0, "theorem3"), (-1, "theorem3")):
            with self.subTest(relation=relation, source=source):
                result = self._record(0, threshold_relation=relation, by=source)["result"]
                with self.assertRaisesRegex(ValueError, "Theorem 3 attribution"):
                    paper.validate_main_result(result)
        result = self._record(0, threshold_relation=0, status="Vanature",
                              by="(V", kind="vanature")["result"]
        with self.assertRaisesRegex(ValueError, "strictly subcritical"):
            paper.validate_main_result(result)

    def test_astra_s52_04_rejects_ineligible_box_measurement(self):
        row = self._record(87, box_ok=True, box_ratio=0.1)
        with self.assertRaisesRegex(ValueError, "ineligible case ID"):
            rerun.validate_record(87, json.dumps(row))
        row = self._record(15, box_ok=True, box_ratio=0.1)
        self.assertTrue(rerun.validate_record(15, json.dumps(row))["box_ok"])

    def test_astra_s52_04_missing_box_evidence_is_not_pass(self):
        result = self._record(0)["result"]
        check = next(c for c in paper.summarize_main([result])
                     if c.name.startswith("The certified box time"))
        self.assertIsNone(check.passed)
        self.assertIn("no finite-box measurements", check.engine)

    def test_above_threshold_insufficient_evidence_is_not_pass(self):
        for records in ([], [self._record(0, kind="unresolved", converged=False)["result"]]):
            with self.subTest(records=records):
                self.assertIsNone(paper.summarize_main(records)[0].passed)
        result = self._record(0, kind="vanature", wrong=True)["result"]
        self.assertIs(paper.summarize_main([result])[0].passed, False)

    def test_other_empty_main_evidence_is_informational(self):
        checks = paper.summarize_main([self._record(87, status="Undecided", by="rg")["result"]])
        for prefix in ("Entropy stays positive", "Algorithm 1 agrees"):
            self.assertIsNone(next(c for c in checks if c.name.startswith(prefix)).passed)
        for check in paper.summarize_main([]):
            self.assertIsNone(check.passed, check.name)

    def test_exact_threshold_buckets_are_disjoint(self):
        runs = []
        for relation, kind in ((-1, "vanature"), (0, "unresolved"), (1, "asis")):
            runs.append({"threshold_relation": relation, "kind": kind,
                         "converged": kind != "unresolved", "status": "Asis" if relation == 1 else "Undecided",
                         "H": 0., "by": "theorem3" if relation == 1 else "rg", "wrong": False})
        checks = paper.summarize_main(runs)
        self.assertIn("1 of 1 strictly above", checks[0].engine)
        self.assertIsNone(checks[1].passed)
        equal = next(c for c in checks if c.name == "Outcomes at the exact threshold")
        below = next(c for c in checks if c.name == "Outcomes below the threshold")
        self.assertIn("1 unresolved", equal.engine)
        self.assertIn("of 1 runs: 0 Asis, 1 Vanature", below.engine)

    def test_threshold_checks_count_all_starts_and_unknowns(self):
        with patch.object(paper, "end_state", side_effect=[
                ((0., 0., 0.), k) for k in ("asis", "unresolved", "vanature", "unresolved")]):
            above, below = paper._threshold_set((0, 0, 2))
        self.assertEqual(above, ["asis", "unresolved"])
        self.assertEqual(below, ["vanature", "unresolved"])
        with patch.object(paper, "_threshold_set", return_value=(above, below)):
            checks = paper.check_threshold(paper.Scale(threshold_sets=1, threshold_starts=2), 0, 1)
        self.assertIsNone(checks[0].passed)
        self.assertIn("1 unresolved", checks[1].engine)

    def test_boundary_omissions_do_not_pass(self):
        with patch.object(paper, "_boundary_record", side_effect=[
                None, "draw 1: estimate unresolved", ("asis", "Asis", "Asis")]):
            checks = paper.check_boundary(paper.Scale(boundary=3), 0, 1)
        self.assertIsNone(checks[0].passed)
        self.assertIn("1 states of 3 requested", checks[0].engine)
        self.assertIn("1 unresolved searches; 1 without a usable bracket", checks[0].engine)

    def test_unresolved_search_keeps_case_id(self):
        with patch.object(paper, "smallest_relapse_kick",
                          side_effect=paper.EstimateUnresolved("estimate unresolved")):
            self.assertEqual(paper._kick_set((0, 7)), "set 7: estimate unresolved")
        with patch.object(paper, "_boundary_run",
                          side_effect=paper.EstimateUnresolved("estimate unresolved")):
            self.assertEqual(paper._boundary_record((0, 8)), "draw 8: estimate unresolved")

    def test_unknown_group_rejected(self):
        with self.assertRaisesRegex(ValueError, "unknown paper checks"):
            paper.run_all(only=["not-a-group"])

    def test_pairing_rejects_incomplete_and_mismatched_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            historical, candidate = Path(tmp) / "old.jsonl", Path(tmp) / "new.sqlite"
            row = {"params": {}, "state": [0.5, 0.5, 0.5], "force": 1.0, "kind": "asis"}
            with sqlite3.connect(candidate) as db:
                db.execute("CREATE TABLE cases (id INTEGER PRIMARY KEY, record TEXT NOT NULL)")
                entry = json.dumps({**row, "result": {"kind": "asis"}})
                db.executemany("INSERT INTO cases VALUES (?, ?)", ((i, entry) for i in range(6000)))
            historical.write_text(json.dumps([0, row]) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "exactly the 6000"):
                compare(historical, candidate)
            historical.write_text("".join(json.dumps([i, row]) + "\n" for i in range(6000)),
                                  encoding="utf-8")
            self.assertEqual(compare(historical, candidate)["transitions"], [["asis", "asis", 6000]])
            with sqlite3.connect(candidate) as db:
                db.execute("UPDATE cases SET record = ? WHERE id = 0",
                           (json.dumps({**row, "force": 2.0, "result": {"kind": "asis"}}),))
            with self.assertRaisesRegex(ValueError, "inputs differ at case 0"):
                compare(historical, candidate)

    def test_database_rejects_changed_fingerprint(self):
        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "main.sqlite"
            with patch.object(rerun, "manifest", return_value={"version": 1}):
                db = rerun.database(db_path)
                db.close()
                db = rerun.database(db_path)
                db.close()
            with patch.object(rerun, "manifest", return_value={"version": 2}):
                with self.assertRaisesRegex(ValueError, "fingerprint changed"):
                    rerun.database(db_path)


if __name__ == "__main__":
    unittest.main()
