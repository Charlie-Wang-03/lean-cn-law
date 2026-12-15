"""Closed Nat -> Bool workload. Only trusted templates reach Lean."""
from __future__ import annotations

import json
import subprocess
from dataclasses import dataclass
from pathlib import Path

from verify import verify_axiom_output_allowlist

ROOT = Path(__file__).resolve().parents[1]
LIMIT = 4096
PROBES = [0] + [2**i for i in range(13)]


def lean_information(output: str) -> str:
    """Each trusted probe emits one result. Never parse warning text as evidence."""
    results = []
    for line in output.split("\n"):
        if not line.strip():
            continue
        msg = json.loads(line)
        if not isinstance(msg, dict) or msg.get("fileName") != "<stdin>":
            raise ValueError("unexpected Lean diagnostic")
        if msg.get("severity") == "warning" and msg.get("kind") == "Lean.deprecatedModuleExt":
            continue
        if msg.get("severity") != "information" or not isinstance(msg.get("data"), str):
            raise ValueError("unexpected Lean diagnostic")
        results.append(msg["data"])
    if len(results) != 1:
        raise ValueError("expected exactly one Lean result")
    return results[0].strip()


@dataclass(frozen=True)
class Task:
    module: str
    namespace: str
    fn: str
    constant: str = ""

    @property
    def path(self):
        return ROOT / "CnLaw/Semantics" / (self.module.replace(".", "/") + ".lean")

    def lean(self, snippet):
        # Compile the target source itself. Do not certify a stale target import.
        source = self.path.read_text(encoding="utf-8")
        code = source + f"\nopen CnLaw.Semantics.{self.namespace}\n" + snippet + "\n"
        result = subprocess.run(
            ["lake", "env", "lean", "--json", "--stdin"], input=code, cwd=ROOT, timeout=60,
            text=True, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if result.returncode:
            raise RuntimeError(f"Lean check failed for {self.fn}: {result.stdout[-500:]}")
        return lean_information(result.stdout)

    def observe(self):
        values = json.loads(self.lean(f"#eval ({PROBES} : List Nat).map {self.fn}"))
        if (type(values) is not list or len(values) != len(PROBES)
                or any(type(x) is not bool for x in values) or len(set(values)) != 2):
            raise ValueError("expected positive and negative observations")
        return list(zip(PROBES, values))

    def judge(self, proposal):
        """Try to falsify near an actual transition, then prove the result."""
        op, k = validate(proposal)
        sign = {"le": "≤", "ge": "≥"}[op]
        predicate = f"{self.fn} x = true ↔ x {sign} {k}"
        search = f"""#eval (let bad := fun (x : Nat) => !decide ({predicate})
       let edge := fun x => {self.fn} x != {self.fn} (x + 1) ||
                            {self.fn} x != {self.fn} (x - 1)
       let xs := List.range {LIMIT + 1}
       ((xs.find? (fun x => bad x && edge x)).orElse (fun _ => xs.find? bad)).toList)"""
        xs = json.loads(self.lean(search))
        if xs == []:
            expand = f"  unfold {self.constant}\n" if self.constant else ""
            bridge = "beq_iff_eq" if self.fn == "recoveryClear" else "decide_eq_true_eq"
            proof = (f"theorem boundaryCheck (x : Nat) : {predicate} := by\n"
                     f"  unfold {self.fn}\n  rw [{bridge}]\n{expand}  all_goals omega")
            verdict = {"status": "proved"}
        else:
            if (type(xs) is not list or len(xs) != 1 or type(xs[0]) is not int
                    or not 0 <= xs[0] <= LIMIT):
                raise ValueError("invalid witness")
            x = xs[0]
            actual = not (x <= k if op == "le" else x >= k)
            value = str(actual).lower()
            proof = (f"theorem boundaryCheck : {self.fn} {x} = {value} ∧ "
                     f"¬ ({self.fn} {x} = true ↔ {x} {sign} {k}) := by decide")
            verdict = {"status": "refuted", "x": x, "actual": actual}
        log = self.lean(proof + "\n#print axioms boundaryCheck")
        verify_axiom_output_allowlist(log, {"boundaryCheck"})
        return dict(verdict, proof=proof)


DEV = (
    Task("CivilCommercial.Company.CompanyDeregistration", "CompanyDeregistration", "reviewOnTime"),
    Task("Administrative.AdministrativePenalty.LateSurcharge",
         "AdministrativePenaltyLateSurcharge", "capReached"),
)
HOLDOUT = (
    Task("Social.WorkInjury.FortyEightHours", "WorkInjuryFortyEightHours",
         "withinFortyEightHours", "fortyEightHoursMinutes"),
    Task("CivilCommercial.Contracts.ContractorPaymentRetention", "ContractorPaymentRetention",
         "isAgreedDefectPeriodValid", "maxDefectMonths"),
    Task("Social.WagePayment.ListCreditRepair", "WageListCreditRepair", "intakeTimely"),
    Task("Social.LaborContract.OvertimeHoursCap", "OvertimeHoursCap",
         "monthlyWithinCap", "monthlyCapMinutes"),
    Task("Social.Pension.ShanghaiResidentPensionDeath", "ShanghaiResidentPensionDeath", "recoveryClear"),
    Task("Social.Pension.PensionFifteenYearThreshold", "PensionFifteenYearThreshold",
         "meetsFifteenYearRequirement", "minimumContributionMonths"),
)
SPLITS = {"dev": DEV, "holdout": HOLDOUT}


def validate(obj):
    if (type(obj) is not dict or set(obj) != {"op", "cut"}
            or obj["op"] not in ("le", "ge") or type(obj["cut"]) is not int
            or not 0 <= obj["cut"] <= LIMIT):
        raise ValueError("expected a bounded threshold")
    return obj["op"], obj["cut"]


def bounds(samples, history):
    """Tighten the feasible interval using only data already seen by the agent."""
    points = list(samples)
    for event in history:
        v = event["verdict"]
        if v["status"] == "refuted":
            points.append((v["x"], v["actual"]))
    decreasing = points[0][1]
    left = max(x for x, y in points if y == decreasing)
    right = min(x for x, y in points if y != decreasing)
    if left >= right:
        raise ValueError("observations contradict the monotone threshold assumption")
    return ("le", left, right - 1) if decreasing else ("ge", left + 1, right)


def prompt(samples, history):
    op, lo, hi = bounds(samples, history)
    lines = [
        "Infer a Boolean rule on natural numbers. le means x <= cut, ge means x >= cut.",
        "Observations: " + ", ".join(f"{n}={str(v).lower()}" for n, v in samples),
    ]
    for event in history:
        result = event["verdict"]
        if result["status"] == "refuted":
            lines.append(f"Wrong guess {json.dumps(event['proposal'], sort_keys=True)}. "
                         f"Lean verified f({result['x']})={str(result['actual']).lower()}.")
        else:
            lines.append("No valid guess. Follow the JSON format.")
    lines.append(f"Choose an integer cut between {lo} and {hi} inclusive. "
                 f'Return only JSON with keys "op" (string "{op}") and "cut" (integer).')
    return "\n".join(lines)
