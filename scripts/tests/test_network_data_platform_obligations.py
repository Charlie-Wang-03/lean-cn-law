"""Cross-check the two conditional duties against the registered Chinese text."""

from itertools import product
import json
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[2]
MODULE = "CnLaw.Semantics.Economic.NetworkData.PlatformObligations"


def lean_string(text):
    return json.dumps(text, ensure_ascii=False)


def expected_results():
    # Ordered truth values for strong Kleene conjunction and disjunction.
    states = (".negated", ".undetermined", ".established")
    for trigger, _personalized, option, refusal, deletion in product(range(3), repeat=5):
        yield states[max(2 - trigger, min(option, refusal, deletion))]


class PlatformObligationsTest(unittest.TestCase):
    def test_triggers_and_controls(self):
        lines = (ROOT / "corpus/network_data_security_regulation.md").read_text(encoding="utf-8").splitlines()
        art41, art42 = [
            next(line for line in lines if line.startswith(label + "　"))
            for label in ("第四十一条", "第四十二条")
        ]
        condition, duty = art42.split("　", 1)[1].rstrip("。").split("的，", 1)
        actor = "网络平台服务提供者"
        trigger = condition.removeprefix(actor)
        self.assertEqual(trigger, "通过自动化决策方式向个人进行信息推送")
        self.assertIn("个性化推荐关闭选项", duty)
        probe = f"""import {MODULE}
open CnLaw.Organization CnLaw.Semantics.NetworkData.PlatformObligations
#guard art41Source.quotation == {lean_string(art41)}
#guard art42Source.quotation == {lean_string(art42)}
#guard art42Projection.actor == {lean_string(actor)}
#guard art42Projection.prerequisites == [{lean_string(trigger)}]
#guard art42Projection.decode {lean_string(duty)} == some [.art42Rule]
#guard art42Projection.decode {lean_string(duty.replace("、删除针对其个人特征的用户标签", ""))} == none
def statuses : List FactStatus := [.negated, .undetermined, .established]
def results : List FactStatus :=
  statuses.flatMap fun push => statuses.flatMap fun content =>
  statuses.flatMap fun opt => statuses.flatMap fun refuse =>
  statuses.map fun delete => art42Compliance.expected
    {{ automatedDecisionPushToIndividual := push, personalizedContent := content,
       easyOptOutOption := opt, refusalFunction := refuse, tagDeletionFunction := delete }}
#guard results == [{", ".join(expected_results())}]
"""
        subprocess.run(["lake", "build", MODULE], cwd=ROOT, check=True)
        subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=probe, text=True, check=True)
