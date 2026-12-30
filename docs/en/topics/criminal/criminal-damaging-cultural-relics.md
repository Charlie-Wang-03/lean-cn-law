# Damaging cultural relics and scenic sites: elements, two penalty tiers and fixed-term bounds under Criminal Law Art. 324

[中文](../../../topics/criminal/criminal-damaging-cultural-relics.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DamagingCulturalRelicsCrime.lean) · [Mapping](../../mapping/criminal/criminal-damaging-cultural-relics.md)

Article 324 of the Criminal Law provides: intentionally damaging a precious cultural relic protected by the state or a relic designated as a major historical and cultural site protected at the national or provincial level — up to three years or criminal detention, and/or a fine; where the circumstances are serious — three to ten years and a fine. Intentionally damaging a scenic site protected by the state, where the circumstances are serious — up to five years or criminal detention, and/or a fine. Negligently damaging a precious cultural relic protected by the state or a relic designated as a major historical and cultural site protected at the national or provincial level, causing serious consequences — up to three years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 324; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “precious cultural relic protected by the state”, “major historical and cultural site protected at national or provincial level”, “intentionally damaging”, “negligently damaging”, “scenic site”, “serious circumstances” and “serious consequences”; fine amounts; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 324(1) (intentionally damaging cultural relics)**: intentionally damages precious relic protected by the state ∨ intentionally damages relic designated as major historical and cultural site protected at national or provincial level → elements established; two mutually exclusive tiers; fixed-term 6–36 / 36–120 months.
- **Article 324(2) (intentionally damaging scenic sites)**: intentionally damages a scenic site protected by the state ∧ serious circumstances → elements established; fixed-term 6–60 months.
- **Article 324(3) (negligently damaging cultural relics)**: negligently damages precious relic protected by the state or relic designated as major historical and cultural site protected at national or provincial level ∧ serious consequences → elements established; fixed-term 6–36 months.

## Examples and boundaries

- Paragraph 1 objects: either object → established; both negated → negated; one undetermined with the other negated → undetermined.
- Paragraph 1 tiers: circumstances negated → basic tier; circumstances established → aggravated tier.
- Month bounds: paragraph 1 basic tier 5 negated, 6 and 36 established, 37 negated; aggravated tier 35 negated, 36 and 120 established, 121 negated; paragraph 2 5 negated, 6 and 60 established, 61 negated; paragraph 3 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **Objects**: the assessment of “precious cultural relic protected by the state”, “major historical and cultural site protected at national or provincial level” and “scenic site”.
2. **Intent and circumstances**: the assessment standards for “intentionally damaging”, “negligently damaging”, “serious circumstances” and “serious consequences”.
3. **Concurrence**: the interface with intentional destruction of property and theft.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 324 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DamagingCulturalRelicsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DamagingCulturalRelicsCrime.lean --check-downstream` selected 24 of 83 candidate mutations locally. All 24 were valid and all were detected.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
