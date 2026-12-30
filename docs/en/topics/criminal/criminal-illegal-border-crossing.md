# Illegally crossing the national border: elements and two fixed-term bands under Criminal Law Art. 322

[中文](../../../topics/criminal/criminal-illegal-border-crossing.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/IllegalBorderCrossingCrime.lean) · [Mapping](../../mapping/criminal/criminal-illegal-border-crossing.md)

Article 322 of the Criminal Law provides: violating the regulations on national border management and illegally crossing the border, under serious circumstances — up to one year, criminal detention or public surveillance, and a fine; where the crossing is for the purpose of joining a terrorist organization, receiving terrorist training or carrying out terrorist activities — one to three years and a fine.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 322; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “violates the regulations on national border management”, “illegally crosses the border”, “serious circumstances” and “for the purpose of joining a terrorist organization, receiving terrorist training or carrying out terrorist activities”; fine amounts; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 322 basic elements**: violates border management regulations ∧ illegally crosses the border ∧ serious circumstances → established; fixed-term 6–12 months.
- **Article 322 terrorist-purpose case**: for the purpose of joining a terrorist organization, receiving terrorist training or carrying out terrorist activities ∧ illegally crosses the border → established; fixed-term 12–36 months.

## Examples and boundaries

- Basic case: all three elements established → established; any negated → negated; one element undetermined with the rest established → undetermined.
- Terrorist-purpose case: purpose element + illegal crossing → established; either negated → negated.
- Month bounds: basic tier 5 negated, 6 and 12 established, 13 negated; terrorist-purpose tier 11 negated, 12 and 36 established, 37 negated.

## Questions for legal review

1. **“Violates the regulations on national border management” and “illegally crosses the border”**: the scope of the national border and the assessment of illegal crossing.
2. **“Serious circumstances”**: the assessment standard (including judicial interpretations).
3. **Concurrence**: the interface with organizing or transporting others to illegally cross the border.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 322 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalBorderCrossingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalBorderCrossingCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
