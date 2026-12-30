"""Run directly with the repository Lean toolchain. Builds real .olean files."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import declaration_impact as graph
import benchmark_declaration_shadow as shadow
import benchmark_declaration_holdout as holdout


class KernelTests(unittest.TestCase):
    def test_live_auditor_and_frozen_traces_match_the_replay_bridge(self):
        self.assertEqual(graph.rt.protocol(), holdout.frozen.REPLAY_PROTOCOL)
        self.assertEqual(graph.spec.digest(dict(holdout.frozen.traces())), holdout.TRACES)

    def test_proof_edge_predicts_real_failure_before_recompilation(self):
        # Neither the theorem statement nor its consumer source changes.
        rule = "namespace Probe\ndef limit : Nat := {}\ndef unrelated : Nat := {}\nend Probe\n"
        use = """import CnLaw.Rule
namespace Probe
theorem check : 3 ≤ 4 := (by decide : 3 ≤ limit)
theorem fixed : 4 = 4 := rfl
end Probe
"""
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            lib = root / "lib"
            (lib / "CnLaw").mkdir(parents=True)
            (root / "CnLaw").mkdir()
            shutil.copy(ROOT / "lean-toolchain", root)
            compiler = SimpleNamespace(src=root, env=dict(os.environ), lean="lean", targets={})
            modules = ["CnLaw.Rule", "CnLaw.Use"]
            consumer = "CnLaw/Use.lean"
            source = "CnLaw/Rule.lean"

            def compile_file(name, text):
                (root / name).write_text(text, encoding="utf-8", newline="\n")
                obj = lib / Path(name).with_suffix(".olean")
                return subprocess.run(["lean", "-o", str(obj), name], cwd=root, capture_output=True,
                                      env=dict(os.environ, LEAN_PATH=str(lib)), text=True, encoding="utf-8")

            self.assertEqual(compile_file(source, rule.format(4, 0)).returncode, 0)
            self.assertEqual(compile_file(consumer, use).returncode, 0)
            nodes = shadow.capture(compiler, lib, modules)
            self.assertEqual(nodes["Probe.check"]["edges"], [["proof", "Probe.limit"]])
            context = {"version": "fixture"}
            baseline = graph.seal(nodes, modules, context, "original")
            without = {**nodes, "Probe.check": dict(nodes["Probe.check"], edges=[])}
            ablated = graph.seal(without, modules, context, "no-proof-edge")
            for limit, other, fails in [(4, 1, False), (2, 0, True)]:
                text = rule.format(limit, other)
                self.assertEqual(compile_file(source, text).returncode, 0)
                compiler.targets["edit"] = (root, source, graph.rt.digest(text))

                def predict(snapshot):
                    return shadow.projected_plan(compiler, context, snapshot, "edit", source,
                                                 dict(planned=[consumer], gaps=[]))

                self.assertEqual(predict(ablated)["selected"], [])
                self.assertEqual(predict(baseline)["selected"], [consumer] if fails else [])
                actual = compile_file(consumer, use)
                self.assertEqual(actual.returncode, int(fails))
                if fails:
                    self.assertIn("Type mismatch", actual.stdout + actual.stderr)

    def test_proof_only_references(self):
        module = "CnLaw.Examples.IncomeTaxRoyaltyRounding"
        snapshot = graph.snapshot([module])
        self.assertIsNone(graph.problems(snapshot))
        row = snapshot["nodes"][module + ".tax_gap"]
        for suffix in (".taxable_gap", ".tax_step"):
            self.assertIn(["proof", module + suffix], row["edges"])
            self.assertNotIn(["type", module + suffix], row["edges"])
        self.assertIn(["type", module + ".referenceBase"], row["edges"])

    def test_two_sided_kernel_diffs(self):
        source = """import Init
namespace Example
def leaf (x : Nat) := x + 1
def link (x : Nat) := leaf x
def oldName : Nat := 5
def spare : Nat := 42
theorem helper (x : Nat) : link x = x + 1 := by rfl
theorem caller (x : Nat) : link x = x + 1 := helper x
theorem finalResult (x : Nat) : link x = x + 1 := caller x
end Example
"""
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            shutil.copy(ROOT / "lean-toolchain", root)
            (root / "lakefile.toml").write_text('name = "CnLaw"\n[[lean_lib]]\nname = "CnLaw"\n')
            (root / "CnLaw").mkdir()
            path = root / "CnLaw/Pilot.lean"

            def build(text):
                path.write_text(text, encoding="utf-8", newline="\n")
                return graph.snapshot(["CnLaw.Pilot"], root)

            old = build(source)
            cosmetic = build("-- moved\n" + source.replace("x :", "q :").replace(" x", " q"))
            revised = build(source.replace(":= helper x", ":= by rfl").replace("42", "43")
                            .replace("oldName", "newName"))
            tasks = {"proof": ["Example.finalResult"], "untouched": ["Example.helper"],
                     "removed": ["Example.oldName"], "definition": ["Example.spare"]}
            self.assertFalse(graph.plan(old, cosmetic, tasks)["selected"])
            result = graph.plan(old, revised, tasks)
            self.assertEqual(result["omitted"], ["untouched"])
            self.assertEqual(result["delta"]["rename_candidates"], {"Example.oldName": ["Example.newName"]})
            self.assertEqual(result["delta"]["changed"]["Example.spare"], ["definition"])
            self.assertIn("proof", result["delta"]["changed"]["Example.caller"])
            self.assertEqual(result["paths"]["before"]["proof"]["Example.finalResult"],
                             [["Example.finalResult", "proof", "Example.caller"]])
            self.assertIn(["definition", "Example.leaf"], old["nodes"]["Example.link"]["edges"])


if __name__ == "__main__":
    unittest.main()
