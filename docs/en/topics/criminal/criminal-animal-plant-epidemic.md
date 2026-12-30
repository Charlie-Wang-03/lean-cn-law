# Impairing animal and plant epidemic prevention and quarantine: elements, fixed-term bounds and unit crime under Criminal Law Art. 337

[中文](../../../topics/criminal/criminal-animal-plant-epidemic.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AnimalPlantEpidemicCrime.lean) · [Mapping](../../mapping/criminal/criminal-animal-plant-epidemic.md)

Article 337 of the Criminal Law provides: violating the state regulations on animal and plant epidemic prevention and quarantine, causing a major animal or plant epidemic, or posing the risk of a major animal or plant epidemic under serious circumstances — up to three years or criminal detention, and/or a fine. Where a unit commits the offence of the preceding paragraph, the unit is fined and its directly responsible persons in charge and other directly responsible persons are punished under the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 337; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “violates state regulations on animal and plant epidemic prevention and quarantine”, “causes major animal or plant epidemic”, “poses risk of major animal or plant epidemic”, “serious circumstances”, “unit”, “directly responsible persons in charge and other directly responsible persons”; fine amounts; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 337(1) (elements)**: violates state regulations on animal and plant epidemic prevention and quarantine ∧ (causes major animal or plant epidemic ∨ (poses risk of major animal or plant epidemic ∧ serious circumstances)) → elements established; fixed-term 6–36 months.
- **Article 337(2) (unit crime)**: unit ∧ commits the paragraph 1 offence → the unit is fined and the directly responsible persons are punished under paragraph 1.

## Examples and boundaries

- Violates regulations + causes major epidemic → established; violates regulations + risk + serious circumstances → established; violates regulations + risk but circumstances not serious → negated; violates regulations negated → negated; one element undetermined with the rest established → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.
- Paragraph 2: unit + commits paragraph 1 offence → established; either negated → negated.

## Questions for legal review

1. **“Violates state regulations on animal and plant epidemic prevention and quarantine”**: the scope of relevant laws, administrative regulations and rules.
2. **“Major animal or plant epidemic”, “risk of major animal or plant epidemic” and “serious circumstances”**: assessment standards (including judicial interpretations).
3. **Paragraph 2**: unit crime and identifying directly responsible persons; fine amounts.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 337 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AnimalPlantEpidemicCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AnimalPlantEpidemicCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
