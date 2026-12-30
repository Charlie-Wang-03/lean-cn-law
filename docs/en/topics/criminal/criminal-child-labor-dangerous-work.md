# Employing child workers in dangerous or heavy labour: elements, penalty tiers and the combined punishment rule under Criminal Law Art. 244-1

[中文](../../../topics/criminal/criminal-child-labor-dangerous-work.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ChildLaborDangerousWorkCrime.lean) · [Mapping](../../mapping/criminal/criminal-child-labor-dangerous-work.md)

Article 244-1 of the Criminal Law provides: violating labour administration regulations and employing a minor under sixteen to engage in excessive physical labour, or to work at heights or underground, or to work in dangerous environments such as explosive, flammable, radioactive or toxic environments, where the circumstances are serious, the persons directly responsible are punished with up to three years of fixed-term imprisonment or criminal detention, and a fine; where the circumstances are especially serious, with fixed-term imprisonment of three to seven years, and a fine. Where an act of the preceding paragraph causes an accident and also constitutes another crime, punishment follows the provisions on combined punishment for several crimes. This topic separates the elements, the penalty tiers, the fixed-term bounds and the combined punishment rule.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 244-1 paragraphs 1 and 2; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “violating labour administration regulations”, “a minor under sixteen”, “excessive physical labour”, “working at heights or underground”, “explosive, flammable, radioactive, toxic or similar dangerous environments”, “serious circumstances”, “especially serious circumstances”, “accident” and “another crime”; the scope of “persons directly responsible”; concurrence with Article 244 (forced labour) and other crimes; criminal detention and fines; surrender, meritorious service, the specific term calculation under combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Article 244-1 paragraph 1 (elements)**: violating labour administration regulations ∧ employing a minor under sixteen ∧ (excessive physical labour ∨ working at heights ∨ working underground ∨ working in explosive, flammable, radioactive, toxic or similar dangerous environments) ∧ serious circumstances → elements established.
- **Paragraph 1 (penalty tiers)**: elements established and circumstances not especially serious → up to three years, criminal detention; elements established and circumstances especially serious → three to seven years; the two tiers are exclusive.
- **Fixed-term months**: basic 6–36 months; aggravated 36–84 months.
- **Article 244-1 paragraph 2 (combined punishment rule)**: an act under paragraph 1 ∧ causing an accident ∧ constituting another crime → combined punishment for several crimes.

## Examples and boundaries

- Any one of the four categories established, conjoined with violating labour administration regulations, employing a minor under sixteen and serious circumstances → elements established; all four categories negated, or no violation of labour administration regulations, or no employment of a minor under sixteen, or circumstances not serious → negated; one category undetermined with the rest established → undetermined; one element negated and another undetermined → negated.
- Elements established without especially serious circumstances → basic tier; especially serious circumstances → aggravated tier; especially serious circumstances undetermined → both tiers undetermined.
- Month bounds: basic 5 negated, 6 and 36 established, 37 negated; aggravated 35 negated, 36 and 84 established, 85 negated.
- Combined punishment rule: act under paragraph 1, occurrence of an accident and constitution of another crime all established → applies; any negated → does not apply; one undetermined with the rest established → undetermined; one negated while another undetermined → negated.

## Questions for legal review

1. **“Excessive physical labour”, “work at heights or underground”, and “explosive, flammable, radioactive, toxic or similar dangerous environments”**: the specific criteria for each category and the scope of “or the like”.
2. **“Serious circumstances” and “especially serious circumstances”**: the assessment criteria and relevant judicial interpretations (number of persons, duration, consequences, etc.).
3. **Paragraph 2 combined punishment and concurrence**: concurrence with Article 134 and other crimes when an accident is caused, and the scope of “persons directly responsible”.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 244-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ChildLaborDangerousWorkCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ChildLaborDangerousWorkCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第244条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-child-labor-dangerous-work.json`](../../../../data/semantic_coverage/criminal-child-labor-dangerous-work.json).
