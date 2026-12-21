"""Step 3: continued trajectories must not confuse underflow with a zero face."""
import json
import math
import unittest
from copy import deepcopy
from dataclasses import asdict
from unittest.mock import patch

from objectiva import Checkpoint
from objectiva.bath import Bath, SharedHoldUnderflowError
from objectiva.dynamics import (Params, Trajectory, eclipse_equilibria, eigenvalues3, jacobian,
                                simulate, simulate_restored, simulate_rivals)
from objectiva.force import ramp
from objectiva.lexomorph import Cell, Lexomorph
from objectiva.paper import (_eclipse_box, _eclipse_persistence_sample, _global_return,
                             end_state, smallest_relapse_kick)


P = Params(1, 1, 3, 4, 1)
START = (.01, .9, .1)
FORCE = ramp(.1, 2, 400, 401)


def shifted(t):
    return FORCE(400 + t)


class CheckpointTests(unittest.TestCase):
    def assert_state_close(self, x, y, tol=1e-7):
        for a, b in zip(x, y):
            self.assertLessEqual(abs(a - b), tol, (x, y))

    def test_reproduce_astra_recoverability_and_json_round_trip(self):
        first = simulate(P, START, FORCE, 400)
        self.assertEqual(first.final[0], 0.0)
        self.assertLess(first.checkpoint.log_c, -1000)
        self.assertTrue(first.checkpoint.has_c)
        self.assertEqual(first.checkpoint.state, first.final)
        cp = Checkpoint(**json.loads(json.dumps(asdict(first.checkpoint), allow_nan=False)))
        self.assertEqual(cp, first.checkpoint)
        expected = simulate(P, START, FORCE, 1800)
        wrong = simulate(P, first.final, shifted, 1400)
        continued = simulate(P, cp, shifted, 1400)
        self.assertEqual(wrong.final, (0., 0., 1.))
        self.assertEqual(expected.final, (1., 0., 1.))
        self.assert_state_close(continued.final, expected.final)
        self.assertLess(continued.checkpoint.log_e, -1000)

    def test_segmented_path_preserves_recovery_timing_not_only_ending(self):
        start = START
        previous = 0.
        for t in (400., 800., 1000., 1565., 1575., 1800.):
            segment = simulate(P, start, lambda local, offset=previous: FORCE(offset + local),
                               t - previous)
            whole = simulate(P, START, FORCE, t)
            self.assertAlmostEqual(segment.checkpoint.log_c, whole.checkpoint.log_c, places=5)
            self.assert_state_close(segment.final, whole.final)
            if t == 800.:
                self.assertEqual(segment.final[0], 0.)
                self.assertLess(segment.checkpoint.log_c, -745.)
            if t == 1565.:
                self.assertGreater(segment.final[0], .001)
                self.assertLess(segment.final[0], .002)
            start = segment.checkpoint
            previous = t

    def test_exact_zero_is_not_promoted(self):
        start = simulate(P, (0., .9, .1), FORCE, 400)
        self.assertIsNone(start.checkpoint.log_c)
        self.assertFalse(start.checkpoint.has_c)
        end = simulate(P, start.checkpoint, shifted, 1400)
        self.assertEqual(end.final[0], 0.)
        self.assertIsNone(end.checkpoint.log_c)
        e_zero = simulate(P, (.1, 0., .2), 2., 10)
        self.assertIsNone(e_zero.checkpoint.log_e)
        self.assertEqual(simulate(P, e_zero.checkpoint, 2., 10).final[1], 0.)

    def test_hidden_e_keeps_its_log_and_can_be_serialized(self):
        first = simulate(P, (.8, .9, .8), 4., 400)
        self.assertEqual(first.final[1], 0.)
        self.assertLess(first.checkpoint.log_e, -1000)
        continued = simulate(P, first.checkpoint, 4., 200)
        whole = simulate(P, (.8, .9, .8), 4., 600)
        self.assertAlmostEqual(continued.checkpoint.log_e, whole.checkpoint.log_e, places=5)
        self.assertLess(continued.checkpoint.log_e, first.checkpoint.log_e)
        self.assertIsNotNone(continued.checkpoint.log_e)

    def test_checkpoint_is_actual_accepted_endpoint(self):
        tr = simulate(P, START, FORCE, 400, max_steps=1)
        self.assertLess(tr.t[-1], 400)
        self.assertEqual(tr.checkpoint.state, tr.final)
        initial = simulate(P, tr.checkpoint, FORCE, 0)
        self.assertEqual(initial.t, [0.])
        self.assertEqual(initial.checkpoint, tr.checkpoint)

    def test_rejects_invalid_checkpoint_values(self):
        for args in ((math.inf, None, .3), (-math.inf, None, .3),
                     (math.nan, None, .3), (.1, None, .3),
                     (None, math.nan, .3), (None, None, 1.1),
                     (-2., None, .3, .5), (None, None, .3, -1.)):
            with self.subTest(args=args), self.assertRaises(ValueError):
                Checkpoint(*args)

    def test_selective_coordinate_edits_preserve_hidden_components(self):
        cp = Checkpoint(-1000., -1200., .5)
        changed = cp.with_updates(a=.7)
        self.assertEqual((changed.log_c, changed.log_e), (-1000., -1200.))
        self.assertEqual(changed.a, .7)
        changed = changed.with_updates(c=0.)
        self.assertIsNone(changed.log_c)
        self.assertEqual(changed.log_e, -1200.)
        changed = changed.with_updates(e=.2)
        self.assertAlmostEqual(changed.state[1], .2)

    def test_retained_order_resolves_logarithmic_ties_in_display(self):
        for c, e, expected in (
            (-771., -793., True), (-793., -771., False),
            (-1000., -1000., False), (-1000., None, True),
            (None, -1000., False), (None, None, False),
            (-744.9, -745., True), (-745., -744.9, False),
            (-1e-17, -2e-17, True), (-2e-17, -1e-17, False),
        ):
            with self.subTest(c=c, e=e):
                cp = Checkpoint(c, e, .5)
                self.assertEqual(cp.state[0], cp.state[1])
                self.assertEqual(cp.c_exceeds_e, expected)

    def test_direct_c_order_uses_only_strict_displayed_comparison(self):
        tiny = math.nextafter(0., 1.)
        lt = math.log(tiny)
        for c, e, expected in (
            (0., None, False), (0., -1000., False),
            (tiny, None, True), (tiny, -1000., True),
            (tiny, lt - .1, False), (tiny, lt + .1, False),
            (1., -1e-17, False), (1., 0., False),
            (2 * tiny, lt, True), (tiny, math.log(2 * tiny), False),
            (tiny, lt, False), (.5, math.log(.5), False),
            (.8, math.log(.5), True), (.5, math.log(.8), False),
        ):
            with self.subTest(c=c, e=e):
                cp = Checkpoint(None, e, .5, linear_c=c)
                self.assertEqual(cp.c_exceeds_e, expected)
                self.assertEqual(cp.c_exceeds_e, cp.state[0] > cp.state[1])
        self.assertEqual(math.exp(lt - .1), tiny)
        self.assertEqual(math.exp(lt + .1), tiny)

    def test_zero_duration_solvers_keep_existing_checkpoint_in_either_mode(self):
        # A hidden positive C must not be converted or refused if no time
        # elapses. A direct-C checkpoint must not acquire a new log either.
        for cp in (Checkpoint(-1000., -1200., .4),
                   Checkpoint(None, -745., .4, linear_c=math.nextafter(0., 1.))):
            with self.subTest(cp=cp):
                def no_force(t):
                    self.fail("zero-duration advance evaluated the force")
                paths = [simulate(P, cp, no_force, 0.),
                         *simulate_rivals(P, [cp, cp], no_force, 0., [[1], [0]]),
                         *simulate_rivals(P, [cp, cp], no_force, 0., [[], []],
                                          links=[[1], [0]], kappa_r=1.),
                         *simulate_restored(P, [cp], no_force, 0., [[0.]], 1.)]
                for tr in paths:
                    self.assertEqual(tr.t, [0.])
                    self.assertIs(tr.checkpoint, cp)
                    self.assertEqual(tr.final, cp.state)

    def test_reconstructed_c_provenance_survives_all_solver_paths_and_json(self):
        tiny = math.nextafter(0., 1.)
        direct = Checkpoint(None, -745., .4, linear_c=tiny)
        cp = simulate(P, direct, 0., .01).checkpoint
        self.assertTrue(cp.c_from_direct)
        self.assertGreater(cp.log_c, cp.log_e)
        self.assertEqual(cp.state[:2], (tiny, tiny))
        self.assertFalse(cp.c_exceeds_e)
        # Checkpoint JSON is the continuation format (old files without
        # the optional field continue to load).
        cp = Checkpoint(**json.loads(json.dumps(asdict(cp), allow_nan=False)))
        self.assertTrue(cp.c_from_direct)
        self.assertFalse(cp.c_exceeds_e)
        self.assertFalse(Checkpoint(**{"log_c": -900., "log_e": -1000.,
                                        "a": .4, "linear_c": None}).c_from_direct)
        for _ in range(3):
            cp = simulate_rivals(P, [cp, cp], 0., .01, [[1], [0]])[0].checkpoint
            self.assertTrue(cp.c_from_direct)
            self.assertFalse(cp.c_exceeds_e)
            cp = simulate_restored(P, [cp], 0., .01, [[0.]], 1.)[0].checkpoint
            self.assertTrue(cp.c_from_direct)
            self.assertIsNotNone(cp.linear_c)
            self.assertFalse(cp.c_exceeds_e)
            cp = simulate_rivals(P, [cp, cp], 0., .01, [[], []],
                                  links=[[1], [0]], omega=.5)[0].checkpoint
            self.assertTrue(cp.c_from_direct)
            self.assertIsNone(cp.linear_c)
            self.assertFalse(cp.c_exceeds_e)
        # A distinct represented C still qualifies; genuinely retained
        # hidden positive ordering is still allowed on fresh log paths.
        self.assertTrue(Checkpoint(-700., -1500., .4, c_from_direct=True).c_exceeds_e)
        self.assertFalse(Checkpoint(-800., -1500., .4, c_from_direct=True).c_exceeds_e)
        self.assertTrue(Checkpoint(-800., -1500., .4).c_exceeds_e)

    def test_provenance_is_per_cell_and_unaccepted_steps_do_not_convert(self):
        retained = Checkpoint(-900., -1000., .4)
        direct = Checkpoint(None, -745., .4, linear_c=math.nextafter(0., 1.))
        # No accepted step is not evidence for a new checkpoint mode.
        stopped = simulate(P, direct, 0., 1., max_steps=0)
        self.assertIs(stopped.checkpoint, direct)
        stopped_group = simulate_rivals(P, [direct, retained], 0., 1., [[1], [0]],
                                         max_steps=0)
        self.assertIs(stopped_group[0].checkpoint, direct)
        self.assertIs(stopped_group[1].checkpoint, retained)
        stopped_direct = simulate_restored(P, [direct], 0., 1., [[0.]], 1., max_steps=0)
        self.assertIs(stopped_direct[0].checkpoint, direct)
        # Grouped log integration must not spread the marker to its neighbors.
        result = simulate_rivals(P, [direct, retained], 0., .01, [[1], [0]])
        self.assertTrue(result[0].checkpoint.c_from_direct)
        self.assertFalse(result[0].checkpoint.c_exceeds_e)
        self.assertFalse(result[1].checkpoint.c_from_direct)
        self.assertTrue(result[1].checkpoint.c_exceeds_e)

    def test_provenance_clears_only_on_intentional_c_replacement(self):
        cp = Checkpoint(-900., -1000., .4, c_from_direct=True)
        for updated in (cp.with_updates(e=.2), cp.with_updates(a=.9),
                        cp.with_updates(e=0., a=.6)):
            self.assertTrue(updated.c_from_direct)
            self.assertEqual(updated.log_c, cp.log_c)
        reset = cp.with_updates(c=.125)
        self.assertFalse(reset.c_from_direct)
        self.assertEqual(reset.log_e, cp.log_e)
        self.assertEqual(reset.a, cp.a)
        self.assertTrue(reset.c_exceeds_e)
        released = cp.with_updates(c=0.)
        self.assertFalse(released.c_from_direct)
        self.assertIsNone(released.log_c)
        self.assertEqual(released.log_e, cp.log_e)
        self.assertFalse(released.c_exceeds_e)
        with self.assertRaises(ValueError):
            Checkpoint(-900., -1000., .4, c_from_direct="false")

    def test_rival_group_continues_without_promoting_exact_zeros(self):
        states = [START, (0., .8, .2)]
        rivals = [[1], [0]]
        first = simulate_rivals(P, states, FORCE, 400, rivals)
        self.assertEqual(first[0].final[0], 0.)
        self.assertIsNotNone(first[0].checkpoint.log_c)
        self.assertIsNone(first[1].checkpoint.log_c)
        end = simulate_rivals(P, [tr.checkpoint for tr in first], shifted, 1400, rivals)
        whole = simulate_rivals(P, states, FORCE, 1800, rivals)
        for a, b in zip(end, whole):
            self.assert_state_close(a.final, b.final)
        self.assertEqual(end[0].final[0], 1.)
        self.assertEqual(end[1].final[0], 0.)

    def test_direct_restoration_keeps_e_log_but_c_is_linear(self):
        states = [(0., .9, .1), (.8, .9, .1)]
        shares = [[0., 1.], [1., 0.]]
        first = simulate_restored(P, states, 4., 400, shares, 1.)
        whole = simulate_restored(P, states, 4., 500, shares, 1.)
        end = simulate_restored(P, [tr.checkpoint for tr in first], 4., 100, shares, 1.)
        for a, b, mid in zip(end, whole, first):
            self.assertGreater(mid.checkpoint.linear_c, .9)
            self.assertIsNone(mid.checkpoint.log_c)
            self.assertEqual(mid.final[1], 0.)
            self.assertLess(mid.checkpoint.log_e, -1000)
            self.assert_state_close(a.final, b.final)
            self.assertAlmostEqual(a.checkpoint.log_e, b.checkpoint.log_e, places=5)

    def test_shared_rivals_preserve_direct_c_and_log_e(self):
        states = [(0., .9, .1), (.8, .9, .1)]
        linked = [[1], [0]]
        first = simulate_rivals(P, states, 4., 400, [[], []], links=linked, kappa_r=1.)
        end = simulate_rivals(P, [tr.checkpoint for tr in first], 4., 100, [[], []],
                              links=linked, kappa_r=1.)
        whole = simulate_rivals(P, states, 4., 500, [[], []], links=linked, kappa_r=1.)
        for a, b, mid in zip(end, whole, first):
            self.assertEqual(mid.checkpoint.linear_c, mid.final[0])
            self.assertLess(mid.checkpoint.log_e, -1000)
            self.assert_state_close(a.final, b.final)
            self.assertAlmostEqual(a.checkpoint.log_e, b.checkpoint.log_e, places=5)

    def test_direct_solver_refuses_silent_loss_at_mode_change(self):
        cp = Checkpoint(-1200., -.1, .2)
        with self.assertRaisesRegex(ValueError, "underflows"):
            simulate_restored(P, [cp], 2., 1., [[0.]], 1.)
        with self.assertRaisesRegex(ValueError, "underflows"):
            simulate_rivals(P, [cp, START], 2., 1., [[], []], links=[[1], [0]], kappa_r=1.)
        # A represented positive C or deliberate zero can enter the direct mode.
        for c in (0., .3):
            tr = simulate_restored(P, [Checkpoint.from_state((c, .9, .1))],
                                   2., .01, [[0.]], 1.)[0]
            self.assertEqual(tr.checkpoint.linear_c, tr.final[0])
            self.assertEqual(tr.checkpoint.linear_c > 0, c > 0)


class ConversationCheckpoints(unittest.TestCase):
    def speaker(self):
        return Lexomorph("Ana", P, FORCE, cells={"kind": Cell(START)})

    def test_conversation_split_is_recoverable(self):
        speaker = self.speaker()
        speaker.live(400, at=[0., 400.])
        cell = speaker.cells["kind"]
        self.assertEqual(cell.state[0], 0.)
        self.assertTrue(cell.has_hold)
        speaker.live(1400)
        self.assertEqual(cell.state, (1., 0., 1.))
        self.assertEqual(speaker.clock, 1800.)

    def test_astra_s302_rehearsal_uses_hidden_order_after_live(self):
        speaker = self.speaker()
        speaker.live(400)
        cell = speaker.cells["kind"]
        self.assertFalse(cell.c_exceeds_e)
        self.assertEqual(speaker.rehearse(), [])
        speaker.live(400)
        cp = cell.continuation
        self.assertEqual(cell.state[:2], (0., 0.))
        self.assertGreater(cp.log_c, cp.log_e)
        self.assertEqual(speaker.rehearse(), ["kind"])
        self.assertEqual(cell.told_true, 1)
        self.assertEqual(cell.state, (.5, 0., cp.a))
        self.assertEqual(cell.continuation.log_c, math.log(.5))
        self.assertEqual(cell.continuation.log_e, cp.log_e)
        self.assertEqual(cell.continuation.a, cp.a)
        self.assertEqual((speaker.clock, speaker.said, speaker.trace), (800., [], []))

    def test_bath_rehearsal_preserves_strict_selection_and_other_cells(self):
        bath = Bath(P, FORCE)
        ana, bob = bath.speaker("Ana"), bath.speaker("Bob")
        for owner, attr, cp in (
            (ana, "kind", Checkpoint(-900., -1000., .4)),
            (ana, "calm", Checkpoint(-1000., -900., .4)),
            (ana, "strong", Checkpoint(-900., -900., .4)),
            (ana, "quiet", Checkpoint(None, None, .4)),
            (bob, "kind", Checkpoint(-900., None, .3)),
            (bob, "calm", Checkpoint(None, -1000., .3)),
            (bob, "direct", Checkpoint(None, -1000., .3, linear_c=.1)),
            (bob, "reset", Checkpoint(-900., -1000., .3)),
        ):
            cell = Cell(cp.state)
            cell.finish(Trajectory([0.], [cp.state], cp))
            owner.cells[attr] = cell
        bob.cells["reset"].state = bob.cells["reset"].state
        ana.cells["ordinary"] = Cell((.6, .2, .4), told_true=1)
        ana.cells["tie"] = Cell((.5, .5, .4))
        held = {("Ana", "kind"), ("Ana", "ordinary"), ("Bob", "kind"), ("Bob", "direct")}
        before = {(n, a): (c.continuation, c.told_true, c.told_false, c.collective)
                  for n, sp in bath.speakers.items() for a, c in sp.cells.items()}
        self.assertEqual(bath.invoke_god(), {"Ana": ["kind", "ordinary"],
                                            "Bob": ["kind", "direct"]})
        for n, sp in bath.speakers.items():
            for a, cell in sp.cells.items():
                old = before[n, a]
                if (n, a) not in held:
                    self.assertEqual((cell.continuation, cell.told_true, cell.told_false,
                                      cell.collective), old)
                else:
                    self.assertEqual(cell.told_true, old[1] + 1)
                    self.assertEqual((cell.told_false, cell.collective), old[2:])
                    if isinstance(old[0], Checkpoint):
                        self.assertEqual(cell.continuation.log_e, old[0].log_e)
                        self.assertEqual(cell.continuation.a, old[0].a)
        self.assertEqual(bath.clock, 0.)

    def test_astra_s302a_linked_restoration_rounding_does_not_trigger_rehearsal(self):
        # Identical linked speakers have no net mathematical restoration.
        # Conversion rounds positive C upward to the smallest subnormal,
        # losing its original log. Reconstructing that log falsely ordered
        # C above E and made GOD raise both holds from tiny to .5.
        tiny = math.nextafter(0., 1.)
        start = Checkpoint(-745.1, -745., .4)
        self.assertLess(start.log_c, start.log_e)
        self.assertEqual(start.state[:2], (tiny, tiny))
        for kappa_r in (0., 1.):
            with self.subTest(kappa_r=kappa_r):
                bath = Bath(P, 0., kappa_r=kappa_r)
                for name in ("Ana", "Bob"):
                    cell = Cell(start.state)
                    cell.finish(Trajectory([0.], [start.state], start))
                    bath.speaker(name).cells["kind"] = cell
                bath.links["kind"] = {frozenset(("Ana", "Bob"))}
                bath.live(.01)
                cells = [sp.cells["kind"] for sp in bath.speakers.values()]
                for cell in cells:
                    cp = cell.continuation
                    self.assertEqual(cell.state[:2], (tiny, tiny))
                    if kappa_r == 0.:
                        self.assertLess(cp.log_c, cp.log_e)
                    else:
                        self.assertEqual(cp.linear_c, tiny)
                        self.assertIsNone(cp.log_c)
                        self.assertGreater(math.log(cp.linear_c), cp.log_e)
                before = [(cell.state, cell.continuation, cell.told_true,
                           cell.told_false, cell.collective) for cell in cells]
                self.assertEqual(bath.invoke_god(), {"Ana": [], "Bob": []})
                self.assertEqual([(cell.state, cell.continuation, cell.told_true,
                                   cell.told_false, cell.collective) for cell in cells], before)
                self.assertEqual(bath.clock, .01)

    def test_astra_s302b_rehearsal_survives_zero_and_positive_mode_transitions(self):
        tiny = math.nextafter(0., 1.)
        bath = Bath(P, 0., kappa_r=1.)
        start = Checkpoint(-745.1, -745., .4)
        for name in ("Ana", "Bob"):
            cell = Cell(start.state, told_true=2, told_false=3, collective=1)
            cell.finish(Trajectory([0.], [start.state], start))
            bath.speaker(name).cells["kind"] = cell
        bath.links["kind"] = {frozenset(("Ana", "Bob"))}
        bath.live(.01)
        bath.kappa_r = 0.
        for duration in (None, 0., .01):
            with self.subTest(duration=duration):
                room = deepcopy(bath)
                cells = [sp.cells["kind"] for sp in room.speakers.values()]
                before = [cell.continuation for cell in cells]
                if duration is not None:
                    seen = room.live(duration, at=[0., duration])
                    self.assertEqual(seen["Ana"]["kind"][0], before[0].state)
                if duration == 0.:
                    self.assertEqual([cell.continuation for cell in cells], before)
                if duration == .01:
                    self.assertTrue(all(cell.continuation.c_from_direct for cell in cells))
                self.assertEqual(room.invoke_god(), {"Ana": [], "Bob": []})
                self.assertEqual(room.clock, .01 + (duration or 0.))
                for cell in cells:
                    self.assertEqual(cell.state[:2], (tiny, tiny))
                    self.assertEqual((cell.told_true, cell.told_false, cell.collective), (2, 3, 1))
        # Repeated changes, including independent and linked log solvers,
        # cannot remove the restriction on ties.
        for omega in (0., .5):
            room = deepcopy(bath)
            room.omega = omega
            for k in (0., 1., 0., 1., 0.):
                room.kappa_r = k
                room.live(.01)
                for sp in room.speakers.values():
                    cp = sp.cells["kind"].continuation
                    self.assertTrue(cp.c_from_direct)
                    self.assertFalse(cp.c_exceeds_e)
                self.assertEqual(room.invoke_god(), {"Ana": [], "Bob": []})

    def test_deliberate_records_update_only_c_provenance(self):
        cp = Checkpoint(-900., -1000., .4, c_from_direct=True)
        cell = Cell(cp.state)
        cell.finish(Trajectory([0.], [cp.state], cp))
        speaker = Lexomorph("Ana", P, 0., cells={"kind": cell})
        speaker.say("I am not kind.")
        self.assertTrue(cell.continuation.c_from_direct)
        self.assertEqual(cell.continuation.log_c, cp.log_c)
        rating = cell.continuation.log_e
        speaker.say("I am kind.")
        self.assertFalse(cell.continuation.c_from_direct)
        self.assertEqual(cell.continuation.log_e, rating)
        self.assertEqual(cell.continuation.a, cp.a)
        cell.state = (.6, .2, .4)
        self.assertEqual(cell.continuation, (.6, .2, .4))
        self.assertTrue(cell.c_exceeds_e)

    def test_zero_duration_conversation_preserves_state_counts_and_playback(self):
        bath = Bath(P, FORCE, kappa_r=1.)
        hidden = Checkpoint(-900., -1000., .4)
        for name in ("Ana", "Bob"):
            sp = bath.speaker(name)
            cell = Cell(hidden.state, told_true=3, told_false=2, collective=1)
            cell.finish(Trajectory([0.], [hidden.state], hidden))
            sp.cells["kind"] = cell
            sp.cells["raw"] = Cell((.6, .2, .4))
        bath.links["kind"] = {frozenset(("Ana", "Bob"))}
        before = [(c.state, c.continuation, c.told_true, c.told_false, c.collective)
                  for sp in bath.speakers.values() for c in sp.cells.values()]
        for k in (1., 0., 1., 0.):
            bath.kappa_r = k
            seen = bath.live(0., at=[0., 0.])
            for name, sp in bath.speakers.items():
                self.assertEqual(seen[name], {a: [c.state, c.state] for a, c in sp.cells.items()})
                self.assertEqual(sp.clock, 0.)
                self.assertTrue(sp.cells["kind"].c_exceeds_e)
            self.assertEqual(bath.clock, 0.)
            self.assertEqual([(c.state, c.continuation, c.told_true, c.told_false, c.collective)
                              for sp in bath.speakers.values() for c in sp.cells.values()], before)
        self.assertEqual(bath.live(0.), {"Ana": {}, "Bob": {}})
        bath.kappa_r = 1.
        with self.assertRaises(SharedHoldUnderflowError):
            bath.live(.01)

    def test_deliberate_release_and_direct_state_assignment_clear_hidden_hold(self):
        speaker = self.speaker()
        speaker.live(400)
        self.assertTrue(speaker.release("kind"))
        self.assertFalse(speaker.release("kind"))
        self.assertIsNone(speaker.cells["kind"].continuation.log_c)
        speaker.live(1400)
        self.assertEqual(speaker.cells["kind"].state[0], 0.)

        speaker = self.speaker()
        speaker.live(400)
        cell = speaker.cells["kind"]
        cell.state = cell.state  # explicit reassignment of the rounded triple
        self.assertFalse(cell.has_hold)
        speaker.live(1400)
        self.assertEqual(cell.state[0], 0.)

    def test_record_touching_e_does_not_destroy_hidden_c(self):
        speaker = self.speaker()
        speaker.live(400)
        cell = speaker.cells["kind"]
        old = cell.continuation.log_c
        speaker.say("I am not kind.")
        self.assertEqual(cell.continuation.log_c, old)
        self.assertGreater(cell.state[1], .974)
        speaker.live(1400)
        self.assertEqual(cell.state[0], 1.)

    def test_shared_hold_refusal_names_cells_and_preserves_room_for_explicit_retry(self):
        # A later "we" on another word activates the whole-room direct-C
        # solver. Even unlinked hidden C must remain intact.
        for omega in (0., .5):
            with self.subTest(omega=omega):
                bath = Bath(P, FORCE, omega=omega, kappa_r=1.)
                for name in ("Ana", "Bob"):
                    bath.speaker(name).cells["kind"] = Cell(START)
                bath.live(400)
                bath.say("Ana", "We are calm.", "Bob")
                before = {(n, a): (c.state, c.continuation)
                          for n, sp in bath.speakers.items() for a, c in sp.cells.items()}
                self.assertTrue(before["Ana", "kind"][1].c_underflows)
                clocks = (bath.clock, *(sp.clock for sp in bath.speakers.values()))
                for _ in range(2):
                    with self.assertRaises(SharedHoldUnderflowError) as caught:
                        bath.live(1400, at=[0., 1400.])
                    e = caught.exception
                    self.assertEqual(e.blocked, (("Ana", "kind"), ("Bob", "kind")))
                    self.assertEqual(e.clock, 400.)
                    self.assertIn("bath.kappa_r = 0", str(e))
                    self.assertEqual(bath.kappa_r, 1.)
                    self.assertEqual(clocks, (bath.clock, *(sp.clock for sp in bath.speakers.values())))
                    self.assertEqual(before, {(n, a): (c.state, c.continuation)
                                             for n, sp in bath.speakers.items() for a, c in sp.cells.items()})
                bath.kappa_r = 0.
                bath.live(1400)
                for sp in bath.speakers.values():
                    self.assertEqual(sp.cells["kind"].state, (1., 0., 1.))
                    self.assertEqual(sp.clock, 1800.)
                self.assertEqual(bath.clock, 1800.)
                self.assertEqual(bath.links["calm"], {frozenset(("Ana", "Bob"))})

    def test_representable_positive_and_explicit_zero_can_enter_shared_hold(self):
        bath = Bath(P, 2., kappa_r=1.)
        bath.speaker("Ana").cells["kind"] = Cell((0., .9, .1))
        bath.speaker("Bob").cells["kind"] = Cell((.8, .9, .1))
        bath.links["kind"] = {frozenset(("Ana", "Bob"))}
        bath.live(10)
        self.assertGreater(bath.speakers["Ana"].cells["kind"].state[0], 0.)
        self.assertEqual(bath.clock, 10.)

    def test_linked_bath_keeps_checkpoint_across_live_calls(self):
        bath = Bath(P, FORCE, omega=.5)
        for name in ("Ana", "Bob"):
            bath.speaker(name).cells["kind"] = Cell(START)
        bath.links["kind"] = {frozenset(("Ana", "Bob"))}
        bath.live(400)
        for sp in bath.speakers.values():
            self.assertEqual(sp.cells["kind"].state[0], 0.)
            self.assertTrue(sp.cells["kind"].has_hold)
        bath.live(1400)
        for sp in bath.speakers.values():
            self.assertEqual(sp.cells["kind"].state, (1., 0., 1.))
        self.assertEqual(bath.clock, 1800.)


class PaperContinuation(unittest.TestCase):
    def test_paper_near_critical_extension_recovers_hidden_positive_c(self):
        # Constant force just above lambda_c=1 for these parameters.
        # The old end_state advanced by 2000 then 8000, restarting from
        # rounded C=0 at the join. Its result disagreed with a whole run.
        s0, lam = (.5, .95, .1), 1.00001
        first = simulate(P, s0, lam, 2000.)
        self.assertTrue(first.checkpoint.c_underflows)
        self.assertEqual(simulate(P, first.final, lam, 8000.).final, (0., 0., 1.))
        self.assertEqual(simulate(P, s0, lam, 10000.).final, (1., 0., 1.))
        self.assertEqual(end_state(P, s0, lam), ((1., 0., 1.), "asis"))

    def test_near_critical_stopping_rule_seven_constant_forces(self):
        # Astra:S3-01: five of these used to stop at Vanature despite
        # positive log C and the global return theorem.
        s0 = (.5, .95, .1)
        for lam in (1.000009, 1.000010, 1.0000101, 1.000011, 1.000012, 1.000015, 1.000020):
            with self.subTest(lam=lam):
                whole = simulate(P, s0, lam, 10000.).final
                self.assertEqual(whole, (1., 0., 1.))
                self.assertEqual(end_state(P, s0, lam, t_max=10000.), (whole, "asis"))

    def test_small_derivative_and_time_cap_do_not_manufacture_ending(self):
        s0, lam = (.5, .95, .1), 1.000011
        first = simulate(P, s0, lam, 2000.)
        self.assertTrue(first.checkpoint.c_underflows)
        from objectiva.dynamics import rhs
        self.assertLess(max(abs(v) for v in rhs(P, first.final, lam)), 1e-9)
        self.assertEqual(end_state(P, s0, lam, t_max=2000.), (first.final, "unresolved"))

    def test_known_moving_force_waits_for_constant_tail_and_recovery(self):
        self.assertEqual(end_state(P, START, FORCE, t_end=800., t_max=1800.),
                         ((1., 0., 1.), "asis"))
        late = ramp(.1, 2., 1000., 1001.)
        first = simulate(P, START, late, 800.)
        self.assertEqual(end_state(P, START, late, t_end=800., t_max=800.),
                         (first.final, "unresolved"))
        self.assertEqual(end_state(P, START, late, t_end=800., t_max=4200.),
                         ((1., 0., 1.), "asis"))

    def test_exact_zero_and_genuine_below_critical_vanature_remain_distinct(self):
        self.assertEqual(end_state(P, (0., .9, .1), 2.)[1], "vanature")
        self.assertEqual(end_state(P, START, .1)[1], "vanature")
        # Both positive coordinates display zero; neither makes a zero face.
        cp = Checkpoint(-900., -1000., 1.)
        self.assertEqual(end_state(P, cp, .1, t_end=100., t_max=2000.),
                         ((1., 0., 1.), "asis"))

    def test_global_return_guard_respects_strict_and_equality_branches(self):
        self.assertFalse(_global_return(P, 1.))
        self.assertTrue(_global_return(P, math.nextafter(1., math.inf)))
        q = Params(3, 1, 1, 16, 1)  # alpha > gamma, lambda_c = 3 exactly
        self.assertTrue(_global_return(q, 3.))
        self.assertFalse(_global_return(q, math.nextafter(3., 0.)))
        self.assertFalse(_global_return(Params(1, 1, 1, 4, 1), 1.))

    def test_horizon_cap_and_incomplete_integration(self):
        cp = Checkpoint(-900., -1000., 1.)
        durations = []
        def fake_simulate(p, start, force, duration):
            durations.append(duration)
            return Trajectory([0., duration], [cp.state, cp.state], cp)
        with patch("objectiva.paper.simulate", side_effect=fake_simulate):
            self.assertEqual(end_state(P, START, 2., t_end=3., t_max=8.),
                             (cp.state, "unresolved"))
        self.assertEqual(durations, [3., 5.])
        with patch("objectiva.paper.simulate", return_value=Trajectory([0., 1.], [cp.state, cp.state], cp)):
            with self.assertRaisesRegex(RuntimeError, "requested horizon"):
                end_state(P, START, 2., t_end=3., t_max=8.)

    def test_astra_s301a_near_saddle_diverging_outcomes(self):
        p, lam = Params(.3, .1, .1, .4, .1), .747
        c, e, a = eclipse_equilibria(p, lam)[0]
        self.assertIsNone(_eclipse_box(p, (c, e, a), lam))
        for dc, expected in ((1e-7, "asis"), (-1e-7, "vanature")):
            with self.subTest(dc=dc):
                start = (c + dc, e, a)
                self.assertEqual(end_state(p, start, lam, t_max=2000.)[1], "unresolved")
                self.assertEqual(end_state(p, start, lam, t_max=60000.)[1], expected)
                self.assertEqual(end_state(p, start, lam, t_end=60000., t_max=60000.)[1],
                                 expected)

    def test_attracting_eclipse_has_box_and_separate_persistence_sample(self):
        p, lam = Params(5, 1, 1, 7, 1), .03
        attractors = []
        for root in eclipse_equilibria(p, lam):
            rates = eigenvalues3(jacobian(p, root, lam))
            box = _eclipse_box(p, root, lam)
            if all(z.real < 0 for z in rates):
                self.assertIsNotNone(box)
                attractors.append(root)
            else:
                self.assertIsNone(box)
        self.assertEqual(len(attractors), 1)
        end, kind = end_state(p, attractors[0], lam, t_max=2000.)
        self.assertEqual(kind, "eclipse")
        self.assertTrue(_eclipse_persistence_sample(p, end, lam))
        # A later return to the same point is not evidence of remaining
        # near it throughout; include an outside point in a mock followup.
        with patch("objectiva.paper.simulate",
                   return_value=Trajectory([0., 1000., 2000.], [end, (1., 0., 1.), end])):
            self.assertFalse(_eclipse_persistence_sample(p, end, lam))

    def test_marginal_eclipse_candidate_cannot_get_strict_box(self):
        # Exact rational fold: E-C=3/7, alpha/gamma=7/2,
        # beta*lambda/delta=1/49. Provide a rounded root explicitly,
        # because the sign-change root search may miss a double root.
        p, lam = Params(3.5, 1, 1, 49, 1), 1.
        root = (11 / 21, 20 / 21, 4 / 7)
        with patch("objectiva.paper.eclipse_equilibria", return_value=[root]):
            self.assertIsNone(_eclipse_box(p, root, lam))

    def test_unresolved_kick_is_not_labeled_relapse(self):
        with patch("objectiva.paper.end_state", return_value=((0., 0., 1.), "unresolved")):
            with self.assertRaisesRegex(RuntimeError, "estimate unresolved"):
                smallest_relapse_kick(P, .5)

    def test_end_state_passes_checkpoint_and_shifts_force_on_extension(self):
        cp1 = Checkpoint(-900., -.1, .1)
        cp2 = Checkpoint(0., -1500., 1.)
        calls = []
        def fake_simulate(p, start, force, duration):
            calls.append((start, force(0), force(1), duration))
            cp = cp1 if len(calls) == 1 else cp2
            return Trajectory([0., duration], [cp.state, cp.state], cp)

        with patch("objectiva.paper.simulate", side_effect=fake_simulate):
            result, kind = end_state(P, START, lambda t: .1 + t, t_end=3., t_max=15.)
        self.assertEqual(calls, [(START, .1, 1.1, 3.), (cp1, 3.1, 4.1, 12.)])
        self.assertEqual(result, (1., 0., 1.))
        # A generic callback has no known constant tail. The finite
        # endpoint is returned, but not promoted to a lasting ending.
        self.assertEqual(kind, "unresolved")


if __name__ == "__main__":
    unittest.main()
