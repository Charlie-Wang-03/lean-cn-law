"""Replay the blood sale projection against the complete national Criminal Law snapshot."""

from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[2]
PROBE = """
import CnLawNormVerify.Adapter
import CnLaw.Semantics.Criminal.ForcedBloodInjury
import CnLawNational.N.Criminal.S001
open CnLaw.Semantics.Criminal.ForcedBloodInjury CnLawNormVerify
def snapshot : Snapshot :=
  { law := "cn_08_001", edition := "2023-12-29", items := CnLawNational.N.Criminal.S001.items }
#guard snapshotMatchesSource snapshot CnLawNational.S.Criminal.S001.statute "2024-03-01"
#guard CnLawNational.S.Criminal.S001.sha256 == "55d93b2d7a616768f29ec34e115c8164de4ea86157fca31a665dc066b6d568f4"

def accepts (p : CnLaw.LegalModel.EnumerationProjection art333p1Clause) : Bool :=
  let checks := enumerationProjectionRegressions art333p1Clause p snapshot
  !checks.isEmpty && checks.all id

#guard accepts art333p1Projection
#guard (fun checks : List Bool => !checks.isEmpty && checks.all id)
  (enumerationProjectionRegressions art234p1Clause art234p1Projection snapshot)
#guard !(enumerationProjectionRegressions art234p1Clause
  { art234p1Projection with quantityConstraint := some "三年以下有期徒刑" } snapshot).all id
#guard !accepts { art333p1Projection with relation := .duty, paragraphRelations := [.duty] }
#guard !accepts { art333p1Projection with prerequisites := [] }
#guard !accepts { art333p1Projection with actor := "强迫他人出卖血液者" }
#guard !accepts { art333p1Projection with quantityConstraint := some "五年以上十年以下有期徒刑，并处罚金" }
#guard !accepts { art333p1Projection with decode := fun _ => some [.forcedSale] }
#guard art333p1Projection.decode "非法组织他人出卖血液，处有期徒刑并处罚金" == some [.illegalOrganization]
#guard art333p1Projection.decode "以暴力、威胁方法强迫他人出卖血液，处有期徒刑并处罚金" == some [.forcedSale]
#guard (CnLawNational.N.Criminal.S001.i_677.rules.map (·.quote)) == [art333p2Source.quotation]
#guard (CnLawNational.N.Criminal.S001.i_435.rules.map (·.quote)) == [art234p1Source.quotation]
"""


class CriminalLawProjectionTests(unittest.TestCase):
    def test_forced_blood_injury_projection(self):
        subprocess.run(
            ["lake", "build", "CnLawNormVerify.Adapter", "CnLawNational.N.Criminal.S001",
             "CnLaw.Semantics.Criminal.ForcedBloodInjury"],
            cwd=ROOT, check=True,
        )
        subprocess.run(
            ["lake", "env", "lean", "--stdin"], cwd=ROOT, input=PROBE, text=True, check=True,
        )
