"""Check the literal role lists and independent triggers against the pinned statute."""

from pathlib import Path
import json
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[2]
ARTICLES = ROOT / "corpus/national/cn_08_004/articles"
MODULE = "CnLaw.Findings.NationalAudit.CriminalProcedural"


def paragraphs(number: int) -> list[str]:
    text = (ARTICLES / f"第{number:03}条.md").read_text(encoding="utf-8")
    return [line.strip() for line in text.splitlines() if line.strip() and not line.startswith("#")]


class PaymentMonitoringTests(unittest.TestCase):
    def test_payment_scope_from_statute(self):
        due, finance, telecom, sanction = map(paragraphs, [15, 18, 25, 43])
        financial_roles, duty18 = finance[0].split("应当", 1)
        self.assertIn("银行账户、支付账户及支付结算服务加强监测", duty18)
        self.assertTrue(due[0].startswith(financial_roles + "为客户"))
        self.assertIn("客户尽职调查制度", due[0])
        self.assertTrue(finance[2].startswith("对监测识别的异常账户和可疑交易，" + financial_roles))
        self.assertIn("应当根据风险情况", finance[2])
        telecom_roles, duty25 = telecom[-5].split("应当", 1)
        self.assertIn("利用下列业务从事涉诈支持、帮助活动进行监测识别和处置", duty25)
        self.assertEqual(telecom[-1], "（四）提供支付结算服务。")
        self.assertTrue(sanction[0].startswith("违反本法第二十五条第二款规定"))

        # Compare the actual Lean inputs with the two extracted subject lists.
        probe = f"""import {MODULE}
open {MODULE}
#guard String.intercalate "、" (art18Roles.map TelecomRole.text) == {json.dumps(financial_roles, ensure_ascii=False)}
#guard String.intercalate "、" (art25Roles.map TelecomRole.text) == {json.dumps(telecom_roles, ensure_ascii=False)}
"""
        subprocess.run(["lake", "build", MODULE], cwd=ROOT, check=True)
        subprocess.run(["lake", "env", "lean", "--stdin"], input=probe, text=True, cwd=ROOT, check=True)
