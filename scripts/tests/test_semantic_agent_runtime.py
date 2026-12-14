"""Runtime fault injection and frozen trace checks, without Lean or a server."""
from __future__ import annotations

import sqlite3
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import evaluate_semantic_agents as suite  # noqa: E402
import semantic_agent_runtime as rt  # noqa: E402
import semantic_boundary as workload  # noqa: E402


def answer(_):
    return dict(kind="answer", proposal={"op": "le", "cut": 7}, tokens=[12, 8])


class RuntimeTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "run.json"
        self.plan = rt.manifest("dev", "openai", "test")
        for key, value in (("observe", [(0, True), (8, False)]),
                           ("judge", {"status": "proved", "proof": "test"})):
            method = patch.object(workload.Task, key, return_value=value)
            self.addCleanup(method.stop)
            setattr(self, key, method.start())

    def test_pause_resume_and_read_only_evaluation(self):
        client = Mock(side_effect=answer)
        self.assertEqual(rt.run(self.path, self.plan, client, 1), {"paused_after": 1})
        with self.assertRaisesRegex(ValueError, "incomplete"):
            rt.evaluate(self.path)
        with self.assertRaisesRegex(ValueError, "configuration"):
            rt.run(self.path, dict(self.plan, model="other"), client)
        summary = rt.run(self.path, self.plan, client)
        self.assertEqual((summary["first"], summary["known_input"], summary["known_output"]), (2, 24, 16))
        before = self.path.read_bytes()
        with patch.object(rt, "infer", side_effect=AssertionError):
            self.assertEqual(rt.evaluate(self.path), summary)
        self.assertEqual(before, self.path.read_bytes())
        self.assertEqual(rt.run(self.path, self.plan, client), summary)
        self.assertEqual(client.call_count, 2)

    def test_lost_request_consumes_a_turn(self):
        with self.assertRaises(KeyboardInterrupt):
            rt.run(self.path, self.plan, Mock(side_effect=KeyboardInterrupt))
        client = Mock(side_effect=answer)
        report = rt.run(self.path, self.plan, client)
        self.assertEqual(client.call_count, 2)
        self.assertEqual(report["first"], 1)
        self.assertEqual(report["attempts"], 3)
        self.assertEqual(report["outcomes"]["interrupted"], 1)
        self.assertEqual(report["unknown_usage"], 1)
        self.assertEqual(report, rt.evaluate(self.path))

    def test_restart_after_lean_error_reuses_answer(self):
        self.judge.side_effect = RuntimeError("verifier unavailable")
        client = Mock(side_effect=answer)
        with self.assertRaises(RuntimeError):
            rt.run(self.path, self.plan, client)
        self.judge.side_effect = None
        self.assertEqual(rt.run(self.path, self.plan, client)["solved"], 2)
        self.assertEqual(client.call_count, 2)

    def test_writer_exclusion(self):
        lock = sqlite3.connect(str(self.path) + ".lock")
        self.addCleanup(lock.close)
        lock.execute("BEGIN IMMEDIATE")
        with self.assertRaises(sqlite3.OperationalError):
            rt.run(self.path, self.plan, answer)
        self.assertFalse(self.path.exists())

    def test_failures_stay_in_denominator(self):
        for kind in ("invalid", "transport"):
            path = self.path.with_name(kind)
            row = dict(kind=kind, proposal=None, tokens=None)
            report = rt.run(path, self.plan, lambda _: row)
            self.assertEqual(report["total"], 2)
            self.assertEqual(report["solved"], 0)
            self.assertEqual(report["unknown_usage"], 2 * rt.ROUNDS)
            self.assertEqual(report, rt.evaluate(path))
        self.judge.assert_not_called()

    def test_proofs_and_order_rechecked_even_with_recomputed_checksum(self):
        rt.run(self.path, self.plan, answer)
        for key, value in (("turn", True), ("prompt_sha256", "wrong"), ("task", "extra"),
                           ("verdict", {"status": "proved", "proof": "fabricated"})):
            state = rt.read(self.path)
            state["events"][0][key] = value
            with self.assertRaises(ValueError):
                rt.walk(state)
        state = rt.read(self.path)
        state["events"].append(state["events"][-1])
        rt.save(self.path, state)
        with self.assertRaisesRegex(ValueError, "extra"):
            rt.evaluate(self.path)

    def test_checksum_and_source_drift(self):
        rt.run(self.path, self.plan, answer)
        with patch.object(rt, "protocol", return_value="different"):
            with self.assertRaisesRegex(ValueError, "drift"):
                rt.evaluate(self.path)
        self.path.write_bytes(self.path.read_bytes().replace(b"test", b"edit"))
        with self.assertRaisesRegex(ValueError, "damaged"):
            rt.evaluate(self.path)


class ProtocolTests(unittest.TestCase):
    def test_protocol_tracks_the_imported_auditor(self):
        before = rt.protocol()
        with patch.object(workload, "verify_axiom_output_allowlist", answer):
            self.assertNotEqual(before, rt.protocol())

    def test_replay_bridge_is_pinned_at_both_ends(self):
        with patch.object(rt, "protocol", return_value="unexpected"):
            with self.assertRaisesRegex(ValueError, "changed replay inputs"):
                suite.score()
        with patch.object(rt, "protocol", return_value=suite.REPLAY_PROTOCOL):
            with patch.object(suite, "FROZEN_PROTOCOL", "unexpected"):
                with self.assertRaisesRegex(ValueError, "unknown frozen protocol"):
                    suite.score()

    def test_bridge_is_offline_and_keeps_the_original_plan(self):
        runs = list(suite.traces())
        with patch.object(rt, "protocol", return_value=suite.REPLAY_PROTOCOL), \
                patch.object(suite, "traces", return_value=runs), patch.object(rt, "walk") as walk:
            suite.score()
        self.assertEqual(walk.call_count, len(runs))
        for call, (_, original) in zip(walk.call_args_list, runs):
            self.assertEqual(len(call.args), 1)
            self.assertFalse(call.kwargs)
            self.assertEqual(call.args[0]["plan"]["protocol"], suite.REPLAY_PROTOCOL)
            self.assertEqual(original["plan"]["protocol"], suite.FROZEN_PROTOCOL)
            self.assertIs(call.args[0]["events"], original["events"])

    def test_adapter_contracts(self):
        message = {"content": '{"op":"ge","cut":34}'}
        a = rt.parse_response("openai", dict(choices=[dict(message=message)],
                                            usage=dict(prompt_tokens=12, completion_tokens=8)))
        b = rt.parse_response("ollama", dict(message=message, prompt_eval_count=12, eval_count=8))
        self.assertEqual(a, b)
        self.assertEqual(a["tokens"], [12, 8])
        self.assertEqual(a["proposal"]["cut"], 34)

    def test_no_model_source_or_duplicate_fields(self):
        for raw in ('{"op":"ge","cut":true}', '{"op":"le","cut":-1}', '{"op":"ge","cut":4097}',
                    '{"op":"le","cut":1,"cut":2}', '{"op":"le","cut":1,"code":"foo"}',
                    '{"op":"ge","cut":"arbitrary text"}', "not JSON"):
            val = rt.parse_response("ollama", {"message": {"content": raw}})
            self.assertEqual(val, dict(kind="invalid", tokens=None, proposal=None))

    def test_loopback_no_redirect_or_oversize(self):
        for status, data in ((302, b""), (200, b"x" * 65537)):
            with patch.object(rt.http.client, "HTTPConnection") as conn:
                response = conn.return_value.getresponse.return_value
                response.status = status
                response.read.return_value = data
                value = rt.infer(dict(model="test", adapter="ollama"), 1234, "query")
                self.assertEqual(value["kind"], "transport")
                conn.assert_called_once_with("127.0.0.1", 1234, timeout=45)
                conn.return_value.close.assert_called_once()

    def test_bounds_and_inconsistent_feedback(self):
        points = [(0, False), (32, False), (64, True)]
        feedback = [dict(verdict=dict(status="refuted", x=34, actual=True))]
        self.assertEqual(workload.bounds(points, feedback), ("ge", 33, 34))
        with self.assertRaises(ValueError):
            workload.bounds(points + [(32, True)], [])

    def test_frozen_suite_structure(self):
        self.assertFalse({t.module for t in workload.DEV} & {t.module for t in workload.HOLDOUT})
        traces = dict(suite.traces())
        self.assertEqual(set(traces), {"coder-1.5b", "general-0.5b", "midpoint"})
        for state in traces.values():
            self.assertEqual(state["plan"]["split"], "holdout")
            tasks = state["plan"]["tasks"]
            self.assertEqual(list(dict.fromkeys(e["task"] for e in state["events"])), tasks)
            for name in tasks:
                group = [e for e in state["events"] if e["task"] == name]
                self.assertEqual([e["turn"] for e in group], list(range(1, len(group) + 1)))
                self.assertLessEqual(len(group), rt.ROUNDS)
                self.assertTrue(len(group) == rt.ROUNDS or group[-1]["verdict"]["status"] == "proved")
                for event in group:
                    rt.check_answer(event["answer"])


if __name__ == "__main__":
    unittest.main()
