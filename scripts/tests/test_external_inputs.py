"""Execution-side controls for externally computed Boolean inputs."""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import shutil
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import bench_execution_index as index
import benchmark_external_inputs as demo
import leanlawbench_tasks as spec
import semantic_agent_runtime as rt


def record(job, field, value=True, edition="a"):
    return dict(key="material-" + job, field=field, value=value,
                source=dict(law="fixture", article="gate", edition=edition),
                calculation=dict(producer="local", revision="v1", facts=job, as_of="t1"))


def endpoint(source, tasks=None):
    if tasks is None:
        tasks = spec.index([spec.spec(job, "consume", "fixture", {}) for job in source])
    # The receiver's replay state is independent of the serialized sender packet.
    bindings = {job: {r["field"]: lambda x=deepcopy(r): x for r in rows}
                for job, rows in source.items()}
    scope = index.ExternalScope("fixture", tasks, spec.digest("consumer"), bindings)
    return scope, dict(receipt=spec.receipt(scope.profile, tasks), records=deepcopy(source))


def plan(left, right, **options):
    return index.external_plan(left[0], right[0], rt.encode(left[1]).encode(),
                               rt.encode(right[1]).encode(), **options)


class ExternalTests(unittest.TestCase):
    def setUp(self):
        self.data = {"a": [record("a", "gate"), record("a", "exception")],
                     "b": [record("b", "gate")]}
        self.old = endpoint(self.data)
        self.new = endpoint(self.data)

    def test_source_change_only_keeps_watch_and_preserves_prior_selection(self):
        self.data["a"][0]["source"]["edition"] = "b"
        new = endpoint(self.data)
        result = plan(self.old, new, selected=["b"])
        self.assertEqual(result["watch"], ["a"])
        self.assertEqual(result["changed"], [])
        self.assertEqual(result["selected"], ["b"])
        self.assertEqual(result["selection_reasons"], {"b": ["prior"]})
        self.assertEqual(result["tasks"][0]["changes"], {"gate": ["source"]})
        self.assertNotEqual(*result["tasks"][0]["record_sha256"])
        self.assertNotEqual(*result["batch_sha256"])
        self.assertEqual(plan(self.old, self.new)["selected"], [])
        self.assertEqual(plan(self.old, self.new)["selection_reasons"], {})

    def test_one_changed_field_in_any_order(self):
        self.data["a"][1]["value"] = False
        self.data["a"].reverse()
        result = plan(self.old, endpoint(self.data))
        self.assertEqual(result["changed"], ["a"])
        self.assertEqual(result["selected"], ["a"])
        self.assertEqual(result["omitted"], ["b"])
        self.assertEqual(result["tasks"][0]["changes"], {"exception": ["value"]})
        self.assertEqual(result["selection_reasons"], {"a": ["value"]})

    def test_incomplete_swapped_and_duplicate_fields(self):
        one, two = self.data["a"]
        for rows in ([], [one], [one, one], [one, self.data["b"][0]], [one, None],
                     [one, dict(two, field="unexpected")], [one, two, two],
                     [one, dict(two, key="wrong")], [one, dict(two, value=1)],
                     [one, dict(two, value=False)], [one, dict(two, opinion="accepted")],
                     [one, dict(two, source=None)], [one, dict(two, calculation=None)]):
            with self.subTest(rows=rows):
                other = endpoint(self.data)
                other[1]["records"]["a"] = rows
                for first, second in ((self.old, other), (other, self.new)):
                    result = plan(first, second)
                    self.assertEqual(result["fallback"], ["a"])
                    self.assertEqual(result["selected"], ["a"])
                    self.assertEqual(result["selection_reasons"], {"a": ["unverified"]})
                    self.assertEqual(result["changed"], [])

    def test_stale_source_and_calculation_cannot_authorize_omission(self):
        row = self.new[1]["records"]["b"][0]
        for group in ("source", "calculation"):
            for key in row[group]:
                with self.subTest(key=key):
                    original = row[group][key]
                    row[group][key] = "wrong"
                    self.assertEqual(plan(self.old, self.new)["fallback"], ["b"])
                    row[group][key] = original

    def test_receiver_cannot_confirm_an_incomplete_record_even_if_bytes_match(self):
        for field in ("producer", "facts", "as_of", "revision"):
            incomplete = deepcopy(self.data)
            incomplete["b"][0]["calculation"][field] = " "
            self.assertEqual(plan(self.old, endpoint(incomplete))["fallback"], ["b"])

    def test_fact_time_and_material_change_rerun_even_with_stable_flag(self):
        for key in ("facts", "as_of", "key"):
            new = deepcopy(self.data)
            flag = new["b"][0]
            (flag if key == "key" else flag["calculation"])[key] = "different"
            result = plan(self.old, endpoint(new))
            self.assertEqual(result["selected"], ["b"])
            self.assertEqual(result["selection_reasons"], {"b": [key]})
            self.assertEqual(result["changed"], [])

    def test_reasons_accumulate_across_fields_without_disclosing_inputs(self):
        one, two = self.data["a"]
        one["calculation"].update(as_of="time-private", facts="facts-private")
        two["calculation"]["as_of"] = "other-private"
        two.update(key="key-private", value=False)
        self.data["a"].reverse()
        result = plan(self.old, endpoint(self.data), selected=["a", "a"])
        self.assertEqual(result["selection_reasons"],
                         {"a": ["as_of", "facts", "key", "prior", "value"]})
        self.assertEqual(result["selected"], ["a"])
        self.assertNotIn("-private", rt.encode(result))

    def test_revision_is_watch_only_and_unverified_time_is_not_a_change(self):
        self.data["b"][0]["calculation"].update(producer="new", revision="v2")
        result = plan(self.old, endpoint(self.data))
        self.assertEqual(result["watch"], ["b"])
        self.assertEqual(result["selection_reasons"], {})
        other = endpoint(self.data)
        other[1]["records"]["b"][0]["calculation"]["as_of"] = "unverified"
        result = plan(self.old, other, selected=["b"])
        self.assertEqual(result["selection_reasons"], {"b": ["prior", "unverified"]})
        self.assertEqual(result["changed"], [])

    def test_local_failure_does_not_leak_or_run_sender_code(self):
        def unavailable():
            raise TimeoutError("private detail")

        self.new[0].replays["b"]["gate"] = unavailable
        result = plan(self.old, self.new)
        self.assertEqual(result["fallback"], ["b"])
        self.assertNotIn("private detail", rt.encode(result))
        self.assertNotIn("material-b", rt.encode(result))
        del self.new[0].replays["b"]["gate"]
        self.assertEqual(plan(self.old, self.new)["fallback"], ["b"])

    def test_receipt_or_envelope_drift_selects_entire_local_catalog(self):
        for mutate in (lambda p: p["receipt"].update(tasks_sha256="copied"),
                       lambda p: p["receipt"]["records"].pop(),
                       lambda p: p["records"].pop("a"),
                       lambda p: p["records"].update(extra=[]),
                       lambda p: p.update(replay="untrusted")):
            other = endpoint(self.data)
            mutate(other[1])
            result = plan(self.old, other)
            self.assertEqual(result["mode"], "full")
            self.assertEqual(result["fallback"], ["a", "b"])
        for raw in (b"[]", b'{"receipt":{}, "receipt":{}}', b"bad", b"\xff"):
            result = index.external_plan(self.old[0], self.new[0], raw, rt.encode(self.new[1]).encode())
            self.assertEqual(result["selected"], ["a", "b"])

    def test_receipt_order_changes_evidence_but_not_selection(self):
        self.data["b"][0]["calculation"]["as_of"] = "t2"
        other = endpoint(self.data)
        ordered = plan(self.old, other)
        other[1]["receipt"]["records"].reverse()
        reversed_receipt = plan(self.old, other)
        self.assertNotEqual(ordered.pop("batch_sha256"), reversed_receipt.pop("batch_sha256"))
        self.assertEqual(ordered, reversed_receipt)
        self.assertEqual(ordered["selection_reasons"], {"b": ["as_of"]})

    def test_consumer_identity_and_valid_new_task_version(self):
        scope, packet = self.new
        new = replace(scope, consumer_sha256=spec.digest("updated"))
        result = plan(self.old, (new, packet))
        self.assertEqual(result["selected"], ["a", "b"])
        self.assertEqual(result["selection_reasons"], {"a": ["consumer"], "b": ["consumer"]})
        tasks = deepcopy(scope.tasks)
        tasks["b"]["task_version"] += 1
        result = plan(self.old, endpoint(self.data, tasks))
        self.assertEqual(result["selected"], ["b"])
        self.assertEqual(result["selection_reasons"], {"b": ["task"]})
        self.assertTrue(result["tasks"][1]["consumer_changed"])
        with self.assertRaises(ValueError):
            plan(self.old, self.new, selected=["lost"])

    def test_local_roster_and_field_changes(self):
        self.data["b"][0]["field"] = "replacement"
        result = plan(self.old, endpoint(self.data))
        self.assertEqual(result["fallback"], ["b"])
        self.assertEqual(result["tasks"][1]["side"], "pair")
        del self.data["b"]
        self.assertEqual(plan(self.old, endpoint(self.data))["fallback"], ["a"])
        self.assertEqual(plan(endpoint(self.data), self.old)["fallback"], ["a", "b"])

    def test_real_taskspec_receipt_and_prior_plan_compose(self):
        tasks = spec.catalog("holdout")
        rows = {job: [record(job, "fixture")] for job in tasks}
        scope, packet = endpoint(rows, tasks)
        scope = replace(scope, profile="holdout")
        packet["receipt"] = spec.receipt("holdout", tasks)
        prior = sorted(tasks)[:2]
        result = plan((scope, packet), (scope, packet), selected=prior)
        self.assertEqual(result["selected"], prior)
        self.assertEqual(result["fallback"], [])
        other = deepcopy(packet)
        other["receipt"]["records"][0]["task_sha256"] = "0" * 64
        invalid = plan((scope, packet), (scope, other), selected=prior)
        self.assertEqual(invalid["fallback"], sorted(tasks))
        self.assertEqual(invalid["selection_reasons"], {
            job: ["prior", "unbound_batch"] if job in prior else ["unbound_batch"] for job in tasks})

    @unittest.skipUnless(shutil.which("lean"), "Lean toolchain required")
    def test_full_lean_control(self):
        result, evidence = demo.benchmark()
        self.assertEqual(result["external_checks"], 2592)
        self.assertEqual(result["source_watch"], 1296)
        self.assertEqual((result["stale_fallback"], result["missing_fallback"]), (8, 1296))
        expected = [demo.task_id(i) for i in [428, 429, 430, 431, 644, 645, 646, 647]]
        self.assertEqual(evidence["changed"], expected)
        self.assertEqual(evidence["selected"], result["consumer_changes"])
        self.assertEqual(result["selection_counts"], {"value": 8})
        self.assertEqual(result["missed"], [])
        self.assertEqual(result["extra"], [])

        # The fixture consumers do not read the date. Other consumers may do so.
        moved, plan_b = demo.benchmark(as_of=("2021-02-28", "2021-03-01"))
        self.assertEqual(plan_b["watch"], evidence["watch"])
        self.assertEqual(plan_b["changed"], expected)
        self.assertEqual(plan_b["selected"], evidence["watch"])
        self.assertEqual(moved["selection_counts"], {"as_of": 1288, "as_of+value": 8})
        self.assertEqual(moved["full_sha256"], result["full_sha256"])
        self.assertEqual(moved["missed"], [])
        self.assertEqual(moved["extra"], evidence["omitted"])
        self.assertEqual(plan_b["selection_reasons"], {
            job: ["as_of", "value"] if job in expected else ["as_of"] for job in plan_b["selected"]})


if __name__ == "__main__":
    unittest.main()
