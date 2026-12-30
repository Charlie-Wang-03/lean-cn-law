"""Replay the occupational ban projection against the complete national Criminal Law snapshot."""

from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[2]
PROBE = """
import CnLawNormVerify.Adapter
import CnLaw.Semantics.Criminal.Sentencing.OccupationalBan
import CnLawNational.N.Criminal.S001
open CnLaw.Semantics.Criminal.Sentencing.OccupationalBan CnLawNormVerify
def snapshot : Snapshot :=
  { law := "cn_08_001", edition := "2023-12-29", items := CnLawNational.N.Criminal.S001.items }
#guard snapshotMatchesSource snapshot CnLawNational.S.Criminal.S001.statute "2024-03-01"
#guard CnLawNational.S.Criminal.S001.sha256 == "55d93b2d7a616768f29ec34e115c8164de4ea86157fca31a665dc066b6d568f4"

def accepts (p : CnLaw.LegalModel.EnumerationProjection art37_1Clause) : Bool :=
  let checks := enumerationProjectionRegressions art37_1Clause p snapshot
  !checks.isEmpty && checks.all id

#guard accepts art37_1Projection
#guard !accepts { art37_1Projection with relation := .duty, paragraphRelations := [.duty] }
#guard !accepts { art37_1Projection with prerequisites := [] }
#guard !accepts { art37_1Projection with proceduralTiming := none }
#guard !accepts { art37_1Projection with quantityConstraint := some "一年至三年" }
#guard art37_1Projection.decode "禁止从事相关职业" == some [.occupationalBanPower]
#guard (String.intercalate "，" (CnLawNational.N.Criminal.S001.i_131.rules.map (·.quote))) == art76Source.quotation
"""


class CriminalLawProjectionTests(unittest.TestCase):
    def test_occupational_ban_projection(self):
        subprocess.run(
            ["lake", "build", "CnLawNormVerify.Adapter", "CnLawNational.N.Criminal.S001",
             "CnLaw.Semantics.Criminal.Sentencing.OccupationalBan"],
            cwd=ROOT, check=True,
        )
        subprocess.run(
            ["lake", "env", "lean", "--stdin"], cwd=ROOT, input=PROBE, text=True, check=True,
        )
