# Unlawfully depriving religious freedom and infringing ethnic minority customs: elements and fixed-term bounds under Criminal Law Art. 251

[中文](../../../topics/criminal/criminal-religious-freedom-ethnic-customs.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ReligiousFreedomAndEthnicCustomsCrime.lean) · [Mapping](../../mapping/criminal/criminal-religious-freedom-ethnic-customs.md)

Article 251 of the Criminal Law provides: a state organ functionary who unlawfully deprives citizens of their freedom of religious belief or infringes the customs and habits of ethnic minorities, under serious circumstances — up to two years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 251; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “state organ functionary”, “unlawfully deprives citizens of their freedom of religious belief”, “infringes the customs and habits of ethnic minorities” and “serious circumstances”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 251 (elements)**: state organ functionary ∧ (unlawfully deprives citizens of religious freedom ∨ infringes ethnic minorities' customs and habits) ∧ serious circumstances → elements established.
- **Article 251 fixed-term bounds**: up to two years is 6–24 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here.

## Examples and boundaries

- State organ functionary + unlawfully deprives religious freedom + serious circumstances → established; state organ functionary + infringes ethnic minority customs + serious circumstances → established; not a state organ functionary → negated; both conducts negated → negated; serious circumstances negated → negated; one conduct undetermined with the other negated → undetermined.
- Month bounds: 5 negated, 6 and 24 established, 25 negated.

## Questions for legal review

1. **Subject**: the scope of “state organ functionary”.
2. **Two conducts**: the assessment of “unlawfully deprives citizens of religious freedom” and “infringes the customs and habits of ethnic minorities”; the boundary on combined punishment for both conducts.
3. **“Serious circumstances”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 251 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ReligiousFreedomAndEthnicCustomsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ReligiousFreedomAndEthnicCustomsCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
