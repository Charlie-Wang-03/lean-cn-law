# Illegal assembly, procession or demonstration: elements and fixed-term bounds under Criminal Law Art. 296

[中文](../../../topics/criminal/criminal-assembly-procession-demonstration.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AssemblyProcessionDemonstrationCrime.lean) · [Mapping](../../mapping/criminal/criminal-assembly-procession-demonstration.md)

Article 296 of the Criminal Law provides: holding an assembly, procession or demonstration without applying in accordance with the law or where the application is not granted, or not proceeding in accordance with the permitted starting and ending time, place and route, and refusing to obey an order of dispersal, thereby seriously disrupting social order — the persons in charge and directly responsible persons of the assembly, procession or demonstration are punished with up to five years, criminal detention, public surveillance or deprivation of political rights.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 296; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “holds an assembly, procession or demonstration”, “does not apply in accordance with the law or application is not granted”, “does not proceed in accordance with the permitted time, place and route”, “refuses to obey an order of dispersal”, “seriously disrupts social order” and “persons in charge and directly responsible persons”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 296 (elements)**: holds an assembly, procession or demonstration ∧ (does not apply ∨ application not granted ∨ deviates from the permitted time, place or route) ∧ refuses to obey an order of dispersal ∧ seriously disrupts social order ∧ person in charge or directly responsible person → elements established.
- **Article 296 fixed-term bounds**: up to five years is 6–60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention, public surveillance and deprivation of political rights not modeled here.

## Examples and boundaries

- Holds + does not apply (or application not granted; the other branch negated) + refuses dispersal + seriously disrupts social order + person in charge → established; deviates from the permitted time, place or route → established; any other element negated → negated; one element undetermined with the rest established → undetermined.
- Month bounds: 5 negated, 6 and 60 established, 61 negated.

## Questions for legal review

1. **“Apply in accordance with the law” and “permit of the competent authority”**: the application and permit procedure under the Assembly, Procession and Demonstration Law.
2. **“Refuses to obey an order of dispersal” and “seriously disrupts social order”**: assessment standards.
3. **“Persons in charge and directly responsible persons”**: their scope and distinction.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 296 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AssemblyProcessionDemonstrationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AssemblyProcessionDemonstrationCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
