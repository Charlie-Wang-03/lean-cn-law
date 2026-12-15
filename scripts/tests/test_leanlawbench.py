"""Input contracts, provenance and scheduler faults. No server or Lean calls."""
from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import leanlawbench_agents as agents
import leanlawbench_tasks as spec
import semantic_agent_runtime as rt


class InputTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tasks = spec.catalog("mutation")

    def test_source_only(self):
        tasks = spec.catalog("paragraph")
        self.assertEqual(len(tasks), 1800)
        self.assertIn("paragraph/cn_08_001/17-1/1", tasks)
        for task in tasks.values():
            self.assertEqual(task["law_binding"]["status"], "unreviewed")
            ref, = task["law_binding"]["refs"]
            self.assertEqual(set(ref), {"law_id", "title", "department", "effective_date", "article",
                                        "para", "text"})
            self.assertEqual(task["target"], dict(fields=["who", "kind", "cond", "exc", "when", "amt"]))

    def test_task_schema(self):
        rows = list(reversed(self.tasks.values()))
        self.assertEqual(spec.validate(rows, self.tasks), self.tasks)
        for field, value in (("task_version", True), ("task_version", 1.0), ("schema", "unknown"),
                             ("toolchain", "other"), ("request", "weaker"), ("scope", "downstream"),
                             ("law_binding", {"status": "reviewed"}), ("split", "blind"),
                             ("target", {}), ("benchmark_sha256", "other"), ("rounds", 5)):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "drift"):
                spec.validate([dict(rows[0], **{field: value}), *rows[1:]], self.tasks)
        with self.assertRaisesRegex(ValueError, "duplicate JSON"):
            rt.decode('{"task_id":"A","task_id":"B"}')

    def test_receipt_vectors_and_revision(self):
        schema = rt.decode((spec.ROOT / "scripts/leanlawbench.schema.json").read_bytes())
        defs = schema["$defs"]
        self.assertEqual(defs["task"]["properties"]["schema"]["const"], spec.SCHEMA)
        self.assertEqual(defs["receipt"]["properties"]["schema"]["const"], spec.RECEIPT)
        self.assertEqual(set(defs["receipt"]["properties"]["profile"]["enum"]), set(spec.PINS))
        dev = spec.catalog("dev")
        self.assertEqual(dev["boundary/reviewOnTime"]["task_version"], 2)
        self.assertEqual(dev["boundary/capReached"]["task_version"], 1)
        self.assertEqual(spec.digest(dev["boundary/reviewOnTime"]),
                         "0735d21768b95347047f025aca0e4d4741c71450cad11c04aebdfa58942b268c")
        key = "semantic_mutation/constitutional-01"
        self.assertEqual(spec.digest(self.tasks[key]),
                         "6509afca887c51299a63b0b0229077e01a00bd4c9ca469fdc2ab00a5bfc918c6")

    def test_receipt_is_an_exact_bijection(self):
        ack = spec.receipt("mutation", self.tasks)
        records = ack["records"]
        records.reverse()
        spec.check_receipt(ack, "mutation", self.tasks)
        for change, reason in (
            (dict(extra=True), "invalid_receipt"), (dict(schema="future"), "schema_drift"),
            (dict(profile="dev"), "profile_drift"), (dict(tasks_sha256="0" * 64), "batch_drift"),
            (dict(records=records[:-1]), "missing_task"),
            (dict(records=records + records[:1]), "duplicate_task"),
            (dict(records=[dict(records[0], task_id="other"), *records[1:]]), "unknown_task"),
            (dict(records=[dict(records[0], task_version=True), *records[1:]]), "task_version_drift"),
            (dict(records=[dict(records[0], task_sha256=records[1]["task_sha256"]), *records[1:]]),
             "task_sha256_drift"),
        ):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                spec.check_receipt(dict(ack, **change), "mutation", self.tasks)

    def test_downstream_reselects_before_acknowledging(self):
        engine = spec.replay.engine
        rows = list(self.tasks.values())
        original = engine.run_module_mutation
        with patch.object(engine, "run_module_mutation") as start:
            with self.assertRaisesRegex(ValueError, "missing_task"):
                spec.downstream_plan(rows[:-1])
            start.assert_not_called()

        def drift(*args, **kwargs):
            data = original(*args, **kwargs)
            for item in data["selected_mutants"]:
                item["fingerprint"] = "wrong"
            return data

        with patch.object(engine, "discover_direct_importers", return_value=[]), \
                patch.object(engine, "_downstream_unchecked_sources", return_value=[]), \
                patch.object(engine, "_run_isolated_lean_compile", side_effect=AssertionError):
            plan = spec.downstream_plan(rows[::-1])
            spec.check_receipt(plan["receipt"], "mutation", self.tasks)
            self.assertEqual(plan["verification"], "plan_only")
            self.assertEqual(len(plan["modules"]), 4)
            with patch.object(engine, "run_module_mutation", side_effect=drift):
                with self.assertRaisesRegex(ValueError, "target_drift"):
                    spec.downstream_plan(rows)

    def reports(self):
        version = rt.decode(spec.replay.engine.OUT_JSON.read_bytes())["lean_version"]
        base = dict(schema_version=1, lean_version=version, benchmark_sha256=spec.BENCHMARK,
                    scope="module_local")
        rows = [dict(id=k.split("/")[1], **v["target"]) for k, v in self.tasks.items()]
        probe = dict(base, cases=[dict(row, verdict="equivalent") for row in rows])
        probe["cases"].append(dict(id="property-control", scope="synthetic"))
        search = dict(base, cohort="historical",
                      cases=[dict(row, status="no_witness") for row in reversed(rows)])
        return probe, search

    def test_input_pairing_does_not_score_reports(self):
        result = spec.join(self.tasks, *self.reports())
        self.assertEqual(result["verification"], "inputs_only")
        self.assertTrue(result["property_control_excluded"])
        self.assertEqual(len(result["pairs"]), 32)
        row = result["pairs"][0]
        self.assertEqual(row["probe"]["reported"], "equivalent")
        self.assertEqual(row["search"]["reported"], "no_witness")

    def test_bad_reports(self):
        probe, search = self.reports()
        for field in ("benchmark_sha256", "lean_version", "scope", "cohort"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "drift"):
                spec.join(self.tasks, probe, dict(search, **{field: "other"}))
        rows = search["cases"]
        for field in ("source_sha256", "mutant_sha256", "line", "before", "after", "fingerprint",
                      "module", "declaration"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, field + "_drift"):
                spec.join(self.tasks, probe, dict(search, cases=[dict(rows[0], **{field: None}), *rows[1:]]))
        for changes, code in ((rows[1:], "missing"), (rows + rows[:1], "duplicate"),
                              (rows + [dict(id="other")], "unknown")):
            with self.assertRaisesRegex(ValueError, code + "_task"):
                spec.join(self.tasks, probe, dict(search, cases=changes))


class StructuredDiagnosticTests(unittest.TestCase):
    def test_deprecated_import_cannot_supply_a_result(self):
        warning = dict(fileName="<stdin>", severity="warning", kind="Lean.deprecatedModuleExt",
                       data="[false]")
        info = dict(fileName="<stdin>", severity="information", data="[true]")
        parse = rt.workload.lean_information
        self.assertEqual(parse(rt.encode(warning) + "\n" + rt.encode(info)), "[true]")
        for messages in ([warning], [info, info], [info, dict(warning, kind="other")],
                         [info, dict(warning, severity="error")], [dict(info, fileName="elsewhere")],
                         [dict(info, data=True)], [info, "noise"]):
            with self.assertRaises(ValueError):
                parse("\n".join(map(rt.encode, messages)))


class DispatchTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.tasks = spec.catalog("dev")
        self.jobs = [("openai", "a", 10001), ("ollama", "b", 10002)]
        for name, value in (("observe", [(0, True), (8, False)]), ("judge", {"status": "proved"})):
            method = patch.object(rt.workload.Task, name, return_value=value)
            self.addCleanup(method.stop)
            method.start()

    def test_replay_resume_and_forgery(self):
        def infer(plan, port, prompt):
            return dict(kind="answer", proposal=dict(op="le", cut=4),
                        tokens=None if port == 10001 else [3, 2])

        with patch.object(rt, "infer", side_effect=infer) as client:
            report = agents.local(self.tasks, "dev", self.root, self.jobs, 2, False)
            self.assertEqual(client.call_count, 4)
            self.assertEqual(report, agents.local(self.tasks, "dev", self.root, self.jobs, 1, False))
            offline = [(a, m, 0) for a, m, _ in self.jobs]
            self.assertEqual(report, agents.local(self.tasks, "dev", self.root, offline, 2, True))
            self.assertEqual(client.call_count, 4)
            a, b = (r["records"][0] for r in report)
            self.assertEqual(a["task_sha256"], b["task_sha256"])
            self.assertEqual((a["unknown_usage"], b["known_output"]), (1, 2))
            path = next(self.root.glob("*.json"))
            state = rt.read(path)
            state["events"][0]["verdict"]["status"] = "refuted"
            rt.save(path, state)
            with self.assertRaisesRegex(ValueError, "Lean replay mismatch"):
                agents.local(self.tasks, "dev", self.root, offline, 2, True)
            self.assertEqual(client.call_count, 4)

    def test_preflight(self):
        with patch.object(rt, "run") as start:
            for jobs in (self.jobs * 2, self.jobs + [("openai", "new", 0)], self.jobs * 5):
                with self.assertRaises(ValueError):
                    agents.local(self.tasks, "dev", self.root, jobs, 2, False)
            start.assert_not_called()
        bad = deepcopy(list(self.tasks.values()))
        bad[0]["task_version"] = False
        path = self.root / "inputs.json"
        path.write_text(rt.encode(bad), encoding="utf-8")
        with patch.object(sys, "argv", ["agents", "run", "dev", str(path)]), \
                patch.object(agents.subprocess, "check_output") as launch, \
                patch("sys.stderr"), self.assertRaises(SystemExit):
            agents.main()
        launch.assert_not_called()
