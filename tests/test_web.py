"""The browser page: the same Bath as the command line, served from this computer only."""

import json
import threading
import unittest
import urllib.error
import urllib.request
from http.server import ThreadingHTTPServer

from objectiva.bath import Bath
from objectiva.force import parse
from objectiva.scenarios import SCENARIOS
from objectiva.web import FRAMES, Handler, curve, force_spec, parse_line, read_force, run_lines


class Lines(unittest.TestCase):
    def test_parse(self):
        self.assertEqual(parse_line("Ana: I am kind."), ("Ana", None, "I am kind."))
        self.assertEqual(parse_line(" Ben>Ana : You are not kind."), ("Ben", "Ana", "You are not kind."))
        self.assertEqual(parse_line("god"), ("GOD", None, ""))
        for bad in ("no colon here", ": no name", "Ana:"):
            with self.assertRaises(ValueError):
                parse_line(bad)

    def test_god_rehearses_hidden_order_after_moving_force(self):
        lines = ["Ben>Ana: You are what I say to be.", "GOD"]
        lam = read_force("ramp:0.1,2,400,401")
        for playback in (False, True):
            with self.subTest(playback=playback):
                out = run_lines(lines, params=[1, 1, 3, 4, 1], lam=lam,
                                gap=800., t_end=0., playback=playback)
                self.assertEqual(out["steps"][-1]["touched"], {"Ben": [], "Ana": ["self"]})
                cell = out["steps"][-1]["cells"]["Ana"][0]
                self.assertAlmostEqual(cell["state"][0], 1 / 3)
                self.assertEqual(cell["state"][1:], [0., 1.])

    def test_matches_the_bath_it_replays(self):
        lines = ["Ana: I am kind.", "Ben>Ana: You are not kind.", "", "Ana>Ben: We are kind.", "DEMON", "GOD"]
        out = run_lines(lines, gap=1.0, t_end=50.0)
        bath = Bath()
        bath.say("Ana", "I am kind.")
        bath.live(1); bath.say("Ben", "You are not kind.", "Ana")
        bath.live(1); bath.say("Ana", "We are kind.", "Ben")
        bath.live(1); bath.invoke_demon()
        bath.live(1); bath.invoke_god()
        bath.live(50)
        for n, sp in bath.speakers.items():
            self.assertEqual({c["attribute"]: tuple(c["state"]) for c in out["final"][n]},
                             {a: c.state for a, c in sp.cells.items()})
        self.assertEqual(len(out["steps"]), 5)
        self.assertEqual(out["steps"][1]["heard"], {"Ana": out["steps"][1]["heard"]["Ana"]})
        self.assertEqual(out["links"], {"kind": [["Ana", "Ben"]]})
        self.assertEqual(out["steps"][3]["force"], "DEMON")

    def test_frames_play_the_same_run(self):
        lines = ["Ana: I am kind.", "Ben>Ana: You are not kind.", "Ana>Ben: We are kind."]
        out = run_lines(lines, gap=2.0, t_end=30.0)
        frames = out["frames"]
        per_gap, tail = FRAMES["per_gap"], FRAMES["tail"]
        self.assertEqual(len(frames), 3 + 2 * per_gap + tail)
        ts = [f["t"] for f in frames]
        self.assertEqual(ts, sorted(ts))
        self.assertAlmostEqual(ts[-1], 4.0 + 30.0)
        # right after each line, the frame is that line's step
        after = [f for f in frames if not f.get("tail") and f["t"] in (0.0, 2.0, 4.0) and f["step"] * 2.0 == f["t"]]
        self.assertEqual([f["step"] for f in after], [0, 1, 2])
        for f in after:
            for n, rows in f["states"].items():
                for row, cell in zip(rows, out["steps"][f["step"]]["cells"][n]):
                    self.assertEqual(row[:3], [round(x, 5) for x in cell["state"]])
        # the last frame is the end, and watching did not move the end
        for n, rows in frames[-1]["states"].items():
            self.assertEqual([r[:3] for r in rows], [[round(x, 5) for x in c["state"]] for c in out["final"][n]])
            self.assertEqual([r[3] for r in rows], [c["end"] for c in out["final"][n]])
        self.assertEqual(out["final"], run_lines(lines, gap=2.0, t_end=30.0)["final"])

    def test_no_gap_means_no_frames_between_lines(self):
        out = run_lines(["Ana: I am kind.", "Ana: I am kind."], gap=0.0, t_end=0.0)
        self.assertEqual([f["step"] for f in out["frames"]], [0, 1])

    def test_limits(self):
        with self.assertRaises(ValueError):
            run_lines(["Ana: I am."] * 201)
        with self.assertRaises(ValueError):
            run_lines(["Ana: I am kind."], lam=-1)


class Force(unittest.TestCase):
    def test_shapes_spell_like_the_command_line(self):
        cases = [
            (0.3, "0.3"), ("0.3", "0.3"), ({"shape": "constant", "lam": 0.3}, "0.3"),
            ({"shape": "ramp", "start": 0.01, "end": 2, "t0": 0, "t1": 20}, "ramp:0.01,2,0,20"),
            ({"shape": "fade", "start": 2, "end": 0.01, "tau": 5}, "fade:2,0.01,5"),
            ({"shape": "pulse", "base": 0.01, "peak": 2, "at": 1, "width": 1, "period": ""}, "pulse:0.01,2,1,1"),
            ({"shape": "pulse", "base": 0.01, "peak": 2, "at": 1, "width": 1, "period": 5}, "pulse:0.01,2,1,1,5"),
            ({"shape": "sine", "mean": 1, "amp": 0.5, "omega": 1.7}, "sine:1,0.5,1.7"),
            ({"shape": "steps", "levels": [[0, 0.1], [2, 1]]}, "steps:0,0.1;2,1"),
            ("ramp:0.01,2,0,20", "ramp:0.01,2,0,20"),
        ]
        for force, spec in cases:
            self.assertEqual(force_spec(force), spec)
        self.assertEqual(read_force("0.3"), 0.3)  # a steady force stays a plain number

    def test_bad_force_is_a_readable_error(self):
        bad = [{"shape": "zigzag"}, {"shape": "ramp", "start": 1}, {"shape": "ramp", "start": "nan", "end": 1, "t0": 0, "t1": 1},
               {"shape": "steps", "levels": []}, {"shape": "steps", "levels": [[5, 1], [2, 1]]}, [1, 2]]
        for force in bad:
            with self.assertRaises(ValueError):
                force_spec(force)
        for spec in ("sine:1,2,1", "ramp:-1,1,0,1"):
            with self.assertRaises(ValueError):
                read_force(spec)

    def test_changing_force_matches_the_bath_it_replays(self):
        # "You are what I say to be" stays an Eclipse under a steady 0.01 and resolves under a ramp past lam_c
        lines = ["Cy>Ana: You are what I say to be.", "Ben: I am kind."]
        lam = read_force("ramp:0.01,2,0,20")
        out = run_lines(lines, lam=lam, gap=2.0, t_end=60.0)
        bath = Bath(lam=lam)
        bath.say("Cy", "You are what I say to be.", "Ana")
        bath.live(2); bath.say("Ben", "I am kind.")
        bath.live(60)
        for n, sp in bath.speakers.items():
            self.assertEqual({c["attribute"]: tuple(c["state"]) for c in out["final"][n]},
                             {a: c.state for a, c in sp.cells.items()})
        self.assertEqual(out["final"]["Ana"][0]["end"], "asis")
        self.assertEqual(run_lines(lines[:1], t_end=60.0)["final"]["Ana"][0]["end"], "eclipse")
        self.assertIsNone(out["lam"])
        self.assertEqual([s["lam"] for s in out["steps"]], [lam(0), lam(2)])
        self.assertEqual((out["force"]["lo"], out["force"]["hi"], out["force"]["horizon"]), (0.01, 2.0, 62.0))

    def test_curve_keeps_both_sides_of_a_jump(self):
        pts = curve(parse("pulse:0.01,2,1,1"), 10)
        self.assertEqual(pts[0], [0.0, 0.01])
        self.assertEqual(pts[-1], [10, 0.01])
        self.assertIn(2.0, [v for _, v in pts])
        before = max(p for p in pts if p[0] < 1)
        self.assertEqual(before[1], 0.01)
        self.assertGreater(before[0], 0.999)
        self.assertEqual(curve(0.3, 10), [[0.0, 0.3], [10, 0.3]])


class Server(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        cls.url = f"http://127.0.0.1:{cls.server.server_address[1]}"
        threading.Thread(target=cls.server.serve_forever, daemon=True).start()

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()

    def post(self, body, path="/run"):
        req = urllib.request.Request(self.url + path, json.dumps(body).encode(), {"Content-Type": "application/json"})
        return json.load(urllib.request.urlopen(req))

    def test_page_and_run(self):
        page = urllib.request.urlopen(self.url + "/").read().decode()
        self.assertIn("<title>The Objectiva</title>", page)
        self.assertNotIn('onclick = updApply;', page)  # the click event would arrive as its msg and freeze Update now
        self.assertIn('id="themeBtn"', page)  # the logo's outer ring: dark and light
        self.assertNotIn('src="app.js"', page)  # the page's parts are joined into one document
        self.assertNotIn('href="style.css"', page)
        self.assertEqual(page.count("<script>"), 2)  # the early theme line, then the page's one script
        self.assertIn('localStorage.getItem("objectiva.theme")', page)  # the choice is put back before the page shows
        out = self.post({"lines": ["Ana: I will be what I am."], "lam": 0.01, "gap": 1, "t_end": 400})
        self.assertEqual(out["final"]["Ana"][0]["end"], "asis")

    def test_run_with_a_shape(self):
        out = self.post({"lines": ["Cy>Ana: You are what I say to be."], "gap": 1, "t_end": 60,
                         "force": {"shape": "ramp", "start": 0.01, "end": 2, "t0": 0, "t1": 20}})
        self.assertEqual(out["final"]["Ana"][0]["end"], "asis")
        self.assertEqual(out["force"]["spec"], "ramp:0.01,2,0,20")

    def test_run_with_rivals(self):
        lines = ["Ana: I am kind.", "Ana: I am calm."]
        out = self.post({"lines": lines, "rivals": "kind, calm", "kappa": 2})
        self.assertEqual([c["end"] for c in out["final"]["Ana"]], ["asis", "displaced"])
        self.assertEqual(out["rivals"], [["calm", "kind"]])
        self.assertEqual([c["end"] for c in self.post({"lines": lines})["final"]["Ana"]], ["asis", "asis"])
        with self.assertRaises(urllib.error.HTTPError) as e:
            self.post({"lines": lines, "rivals": "kind"})
        self.assertIn("two different words", json.load(e.exception)["error"])

    def test_run_with_shared_hold(self):
        """Ben lets go by a shared "not"; a linked Ana who still holds brings him home (Confinite)."""
        lines = ["Ana>Ben: We are kind.", "Cy>Ben: You are not kind.", "Ben: I am not kind."]
        body = {"lines": lines, "lam": 1.5, "shared_not": True}
        self.assertEqual(self.post(body)["final"]["Ben"][0]["end"], "vanature")
        out = self.post({**body, "kappa_r": 1})
        self.assertEqual(out["final"]["Ben"][0]["end"], "asis")
        self.assertEqual(out["kappa_r"], 1)
        with self.assertRaises(urllib.error.HTTPError):
            self.post({**body, "kappa_r": -1})

    def test_shared_hold_underflow_returns_actionable_error_and_can_replay(self):
        body = {"lines": ["Ben>Ana: You are what I say to be.", "Ana>Ben: We are calm."],
                "params": [1, 1, 3, 4, 1], "lam": .1, "gap": 400, "t_end": 10, "kappa_r": 1}
        with self.assertRaises(urllib.error.HTTPError) as caught:
            self.post(body)
        self.assertEqual(caught.exception.code, 400)
        error = json.load(caught.exception)["error"]
        for fragment in ("'Ana' ('self')", "positive C underflows", "time 400",
                         "More → Advanced → Constants", "press Predict again", "from the beginning"):
            self.assertIn(fragment, error)
        self.assertNotIn("bath.kappa_r", error)
        out = self.post({**body, "kappa_r": 0})
        self.assertEqual(out["kappa_r"], 0)
        self.assertEqual(len(out["steps"]), 2)
        self.assertEqual(out["links"], {"calm": [["Ana", "Ben"]]})
        # Non-playback callers of the same replay engine are protected too.
        with self.assertRaisesRegex(ValueError, "positive C underflows"):
            run_lines(body["lines"], params=body["params"], lam=.1, gap=400, t_end=10,
                      kappa_r=1, playback=False)

    def test_run_with_shared_not(self):
        lines = ["Ana>Ben: I am kind.", "Ana>Ben: We are not kind.", "Ben>Ana: We are not kind."]
        out = self.post({"lines": lines, "shared_not": True})
        self.assertEqual(out["final"]["Ana"][0]["end"], "vanature")
        self.assertEqual(out["steps"][2]["let_go"], [{"speaker": "Ana", "attribute": "kind"}])
        self.assertTrue(out["shared_not"])
        off = self.post({"lines": lines})
        self.assertEqual(off["final"]["Ana"][0]["end"], "unresolved")
        self.assertNotIn("let_go", off["steps"][2])

    def test_force_preview(self):
        out = self.post({"force": {"shape": "sine", "mean": 1, "amp": 0.9, "omega": 0.5}, "horizon": 40}, "/force")
        self.assertEqual(out["spec"], "sine:1,0.9,0.5")
        self.assertAlmostEqual(out["hi"], 1.9)
        self.assertEqual(out["curve"][-1][0], 40)
        with self.assertRaises(urllib.error.HTTPError) as e:
            self.post({"force": {"shape": "sine", "mean": 1, "amp": 2, "omega": 1}}, "/force")
        self.assertEqual(e.exception.code, 400)
        self.assertIn("cannot use this force", json.load(e.exception)["error"])

    def test_scenarios(self):
        out = json.load(urllib.request.urlopen(self.url + "/scenarios"))
        self.assertEqual([s["id"] for s in out], [s["id"] for s in SCENARIOS])
        page = urllib.request.urlopen(self.url + "/").read().decode()
        for el in ('id="scenario"', 'id="advBtn"', 'id="piecesBtn"', 'id="pieceSave"', 'id="advanced"', 'id="preds"', 'id="score"', 'id="dlTable"', 'id="dlSeries"', 'id="dlRun"', 'data-pane="table"', 'data-pane="sweep"', 'data-pane="batch"'):
            self.assertIn(el, page)

    def test_run_with_observations(self):
        out = self.post({"lines": ["Cy>Dee: You are what I say to be."], "observed": {"Dee": {"self": "asis"}}})
        self.assertEqual((out["agreement"]["n"], out["agreement"]["matched"]), (1, 0))
        self.assertNotIn("agreement", self.post({"lines": ["Ana: I am kind."]}))
        with self.assertRaises(urllib.error.HTTPError) as e:
            self.post({"lines": ["Ana: I am kind."], "observed": {"Ana": {"kind": "happy"}}})
        self.assertIn("observed end", json.load(e.exception)["error"])

    def test_batch(self):
        template = urllib.request.urlopen(self.url + "/batch-template.csv").read().decode()
        out = self.post({"run": {"force": 0.01}, "csv": template}, "/batch")
        self.assertEqual(len(out["conversations"]), 3)
        self.assertEqual(out["pooled"]["n"], 4)
        with self.assertRaises(urllib.error.HTTPError) as e:
            self.post({"run": {}, "csv": "a,b\n1,2\n"}, "/batch")
        self.assertIn("conversation", json.load(e.exception)["error"])

    def test_sweep(self):
        body = {"run": {"lines": ["Cy>Dee: You are what I say to be."]}, "vary": "lam", "from": 0.001, "to": 2, "steps": 9, "log": True}
        out = self.post(body, "/sweep")
        self.assertEqual(len(out["values"]), 9)
        self.assertEqual([(f["from"], f["to"]) for f in out["flips"]], [("eclipse", "asis")])
        defaults = json.load(urllib.request.urlopen(self.url + "/defaults"))
        self.assertIn("lam", defaults["sweep"])
        with self.assertRaises(urllib.error.HTTPError) as e:
            self.post(dict(body, vary="zeta"), "/sweep")
        self.assertIn("can vary", json.load(e.exception)["error"])

    def test_concepts(self):
        out = json.load(urllib.request.urlopen(self.url + "/concepts"))
        self.assertIn("Axioms", out["groups"])
        self.assertIn("eclipse", [e["id"] for e in out["entries"]])

    def test_proof_map(self):
        page = urllib.request.urlopen(self.url + "/proofs").read().decode()
        self.assertNotIn('d3.min.js', page)  # no drawing library since the card redesign (PR 186)
        self.assertIn('fetch("/proofs.json")', page)
        self.assertIn('frameElement', page)  # Back closes the map's window inside the app
        main = urllib.request.urlopen(self.url + "/").read().decode()
        self.assertIn('<iframe id="proofsFrame"', main)
        self.assertNotIn('window.open("/proofs"', main)  # opens inside the app, not in a browser tab
        out = json.load(urllib.request.urlopen(self.url + "/proofs.json"))
        self.assertEqual(out["sorry"], 0)
        self.assertIn("Join", [f["id"] for f in out["files"]])

    def test_bad_line_is_a_readable_error(self):
        with self.assertRaises(urllib.error.HTTPError) as e:
            self.post({"lines": ["no colon"]})
        self.assertEqual(e.exception.code, 400)
        self.assertIn("NAME: text", json.load(e.exception)["error"])


if __name__ == "__main__":
    unittest.main()
