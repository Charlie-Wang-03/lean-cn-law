# Abuse of persons under custody or care: elements, unit crime and the heavier-provision rule under Criminal Law Art. 260-1

[中文](../../../topics/criminal/criminal-abuse-of-persons-under-care.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbuseOfPersonsUnderCareCrime.lean) · [Mapping](../../mapping/criminal/criminal-abuse-of-persons-under-care.md)

Article 260-1 of the Criminal Law provides: a person with custody or care duties toward minors, elderly persons, sick persons, persons with disabilities or the like who abuses a person under his or her custody or care, where the circumstances are flagrant, is punished with up to three years of fixed-term imprisonment or criminal detention. Where a unit commits the crime of the preceding paragraph, the unit is fined, and the persons directly in charge and other directly responsible persons are punished in accordance with the preceding paragraph. Where an act under paragraph 1 simultaneously constitutes another crime, conviction and punishment follow the provisions for the heavier punishment. This topic separates the elements, fixed-term bounds, unit crime and the heavier-provision rule.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 260-1 paragraphs 1, 2 and 3; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “minors, elderly persons, sick persons, persons with disabilities or the like”, “custody or care duty”, “abuse”, “flagrant circumstances”, “unit”, “persons directly in charge and other directly responsible persons”, “simultaneously constituting another crime” and “the heavier punishment provisions”; concurrence with Article 260 (abuse) and other crimes; fine amounts; criminal detention and other principal penalties; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 260-1 paragraph 1 (elements)**: custody or care duty toward minors, elderly persons, sick persons, persons with disabilities or the like ∧ abusing a person under custody or care ∧ flagrant circumstances → elements established.
- **Paragraph 1 fixed-term bounds**: up to three years is 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here.
- **Article 260-1 paragraph 2 (unit crime)**: a unit ∧ committing the crime of paragraph 1 → a fine on the unit, and punishment of the persons directly in charge and other directly responsible persons under paragraph 1.
- **Article 260-1 paragraph 3 (heavier-provision rule)**: an act under paragraph 1 ∧ simultaneously constituting another crime → conviction and punishment under the heavier provision; which provision is heavier is determined externally.

## Examples and boundaries

- All three elements established → elements established; custody or care duty negated, abuse negated, or circumstances not flagrant → negated; one element undetermined with the rest established → undetermined; one element negated and another undetermined → negated.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.
- Unit crime: unit and commits the crime of paragraph 1 → established; unit negated or paragraph 1 crime not committed → negated; unit undetermined while paragraph 1 crime committed → undetermined.
- Heavier-provision rule: act under paragraph 1 and simultaneously constitutes another crime → rule applies; either negated → does not apply; simultaneous crime undetermined → undetermined.

## Questions for legal review

1. **“Minors, elderly persons, sick persons, persons with disabilities or the like”**: the scope of the “or the like” category and the persons with custody or care duties (institutions for eldercare, childcare, medical care, special education, etc.).
2. **“Abuse” and “flagrant circumstances”**: the forms of conduct and the criteria for flagrant circumstances in judicial interpretations.
3. **Unit crime and the heavier-provision rule**: the scope of persons directly in charge and other directly responsible persons; concurrence between paragraph 3 and Articles 260 (abuse) and 234 (intentional injury).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 260-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbuseOfPersonsUnderCareCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbuseOfPersonsUnderCareCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第260条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-abuse-of-persons-under-care.json`](../../../../data/semantic_coverage/criminal-abuse-of-persons-under-care.json).
