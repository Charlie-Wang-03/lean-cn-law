"""Offline graph and benchmark controls, with no build or shared cache."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import benchmark_declaration_shadow as shadow
import declaration_impact as g


def node(*edges, kind="definition", body="v"):
    return dict(module="CnLaw.Sample", private=False, kind=kind, type=g.spec.digest("T"),
                body=g.spec.digest(body), edges=[list(e) for e in edges])


def snap(nodes, version="a"):
    return g.seal(nodes, ["CnLaw.Sample"], {"version": version}, version)


class ImpactTests(unittest.TestCase):
    def setUp(self):
        self.nodes = dict(base=node(), mid=node(("definition", "base")),
                          check=node(("type", "mid"), kind="theorem"),
                          top=node(("proof", "check"), kind="theorem"), other=node())
        self.before = snap(self.nodes)
        self.jobs = {"t": ["top"], "u": ["other"]}

    def test_shortest_labeled_transitive_path(self):
        new = dict(self.nodes, base=node(body="b"))
        result = g.plan(self.before, snap(new), self.jobs)
        self.assertEqual(result["selected"], ["t"])
        self.assertEqual(result["paths"]["after"]["t"]["top"],
                         [["top", "proof", "check"], ["check", "type", "mid"],
                          ["mid", "definition", "base"]])
        self.assertEqual(result["paths"]["before"], result["paths"]["after"])
        self.assertEqual(result["delta"]["changed"], {"base": ["definition"]})

    def test_cycles_and_stable_ties(self):
        nodes = dict(a=node(("definition", "b")), b=node(("definition", "a")),
                     c=node(("type", "b"), ("type", "a")))
        self.assertEqual(g.reverse_paths(nodes, {"b", "a"})["c"], [["c", "type", "a"]])
        self.assertEqual(g.reverse_paths(nodes, {"a"})["b"], [["b", "definition", "a"]])

    def test_proof_only_change_and_type_only_change(self):
        for field in ("body", "type"):
            new = deepcopy(self.nodes)
            new["check"][field] = g.spec.digest("different")
            result = g.plan(self.before, snap(new), self.jobs)
            self.assertEqual(result["selected"], ["t"])
            self.assertEqual(result["delta"]["changed"]["check"],
                             ["proof" if field == "body" else "type"])

    def test_added_and_removed_roots_survive_ambiguous_rename(self):
        old = snap({"left": node()})
        new = snap({"right": node(), "ambiguous": node()})
        r = g.plan(old, new, {"a": ["left"], "b": ["right"]})
        self.assertEqual(r["delta"]["rename_candidates"]["left"], ["ambiguous", "right"])
        self.assertEqual(r["selected"], ["a", "b"])
        self.assertEqual(r["paths"]["before"], {"a": {"left": []}})
        self.assertEqual(r["paths"]["after"], {"b": {"right": []}})

    def test_missing_root_and_non_library_consumer_are_never_omitted(self):
        r = g.plan(self.before, self.before, dict(self.jobs, script=[], unknown=["lost"]))
        self.assertEqual(r["missing_roots"], ["script", "unknown"])
        self.assertEqual(r["selected"], ["script", "unknown"])

    def test_missing_or_corrupt_evidence_falls_back(self):
        invalid = deepcopy(self.before)
        invalid["nodes"]["top"]["edges"] = []
        for other in (None, {}, invalid, snap(self.nodes, "b"), snap({}),
                      snap(dict(self.nodes, mid=node(("definition", "absent")))),
                      snap(dict(self.nodes, mid=node(("unknown", "base"))))):
            with self.subTest(reason=str(other)[:20]):
                r = g.plan(self.before, other, self.jobs)
                self.assertEqual(r["mode"], "full")
                self.assertEqual(r["selected"], ["t", "u"])

    def test_snapshot_rejects_duplicate_lines_and_missing_proofs(self):
        row = dict(name="T", module="CnLaw.Sample", private=False, kind="theorem",
                   edges=[], type=["type"], body=["term"])
        line = g.rt.encode(row)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            g.read_nodes([line, line])
        with self.assertRaisesRegex(ValueError, "missing"):
            g.read_nodes([g.rt.encode(dict(row, body=None))])

    def test_metrics_count_real_misses_and_fallback(self):
        rows = [dict(changed=x, selected=y, fallback=z) for x, y, z in
                [(True, False, False), (True, True, False), (False, True, True), (False, False, False)]]
        r = shadow.metrics(rows)
        self.assertEqual((r["missed"], r["extra"], r["omitted"]), (1, 1, 2))
        self.assertEqual((r["miss_rate"], r["false_positive_rate"], r["fallback_rate"]),
                         (0.5, 0.5, 0.25))
        self.assertIsNone(shadow.metrics(rows[2:])["miss_rate"])
        self.assertIsNone(shadow.metrics(rows[:2])["false_positive_rate"])

    def test_incomplete_import_coverage_selects_all(self):
        group = dict(planned=["Use.lean", "Other.lean"], gaps=[["indirect"]])
        result = shadow.projected_plan(None, {}, {}, "task", "Source.lean", group)
        self.assertEqual(result, g.fallback(group["planned"], "coverage_gap"))


if __name__ == "__main__":
    unittest.main()
