# Child abduction: elements, age ceiling and fixed-term bounds under Criminal Law Art. 262

[中文](../../../topics/criminal/criminal-child-abduction.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ChildAbductionCrime.lean) · [Mapping](../../mapping/criminal/criminal-child-abduction.md)

Article 262 of the Criminal Law provides: abducting a minor under fourteen, causing the minor to leave the family or guardian — up to five years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 262; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “abducts” and “causes leaving the family or guardian”; the calculation of age in full years; subsequent situations of the abducted child; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 262 (elements)**: victim under fourteen ∧ abducts the minor ∧ causes leaving the family or guardian → elements established.
- **Article 262 “under fourteen” age ceiling**: age in full years < 14 established (13 or below); 14 and above negated.
- **Article 262 fixed-term bounds**: up to five years is 6–60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here.

## Examples and boundaries

- Under fourteen + abducts + causes leaving the family or guardian → established; any of the three negated → negated; age undetermined with the rest established → undetermined.
- Age boundaries: 0 and 13 years established; 14 and 18 years negated.
- Month bounds: 5 negated, 6 and 60 established, 61 negated.

## Questions for legal review

1. **“Abducts” and “causes leaving the family or guardian”**: whether abduction includes deception or inducement; the assessment of leaving the family or guardian.
2. **Age**: calculation of age in full years and the birthday itself.
3. **Concurrence**: the interface with child trafficking (Article 240), kidnapping (Article 239) etc.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 262 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ChildAbductionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ChildAbductionCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
