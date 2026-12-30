# Reselling cultural relics: elements, two penalty tiers, fixed-term bounds and unit crime under Criminal Law Art. 326

[中文](../../../topics/criminal/criminal-reselling-cultural-relics.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ResellingCulturalRelicsCrime.lean) · [Mapping](../../mapping/criminal/criminal-reselling-cultural-relics.md)

Article 326 of the Criminal Law provides: whoever, for the purpose of making a profit, resells cultural relics the state prohibits from being traded, where the circumstances are serious, is punished with fixed-term imprisonment of not more than five years or criminal detention, and a fine; where the circumstances are especially serious, with fixed-term imprisonment of not less than five years and not more than ten years, and a fine. Where a unit commits the crime of the preceding paragraph, the unit is fined, and the persons directly in charge and the other persons directly responsible are punished in accordance with the preceding paragraph. This topic separates the paragraph 1 elements, two penalty tiers and fixed-term bounds of the crime of reselling cultural relics, and the paragraph 2 unit-crime rule.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 326 paragraphs 1–2; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “for the purpose of making a profit”, “reselling cultural relics the state prohibits from being traded”, “serious circumstances”, “especially serious circumstances”, “unit”, “persons directly in charge and other persons directly responsible”; criminal detention, fine amounts; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Paragraph 1 elements**: for the purpose of profit ∧ reselling cultural relics the state prohibits from being traded ∧ serious circumstances → elements of the crime of reselling cultural relics established; the elements are negated if any one of the three fails.
- **Paragraph 1 two penalty tiers**: elements established ∧ especially serious circumstances negated → fixed-term imprisonment of not more than five years or criminal detention, and a fine; elements established ∧ especially serious circumstances → fixed-term imprisonment of not less than five years and not more than ten years, and a fine; the two tiers are mutually exclusive.
- **Paragraph 1 basic tier fixed-term bounds**: not more than five years is 6–60 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention and fines are outside this model.
- **Paragraph 1 especially serious circumstances tier fixed-term bounds**: not less than five years and not more than ten years is 60–120 months (Article 99 “not less than” and “not more than” inclusive); fines are outside this model.
- **Paragraph 2 unit crime**: unit ∧ commits the crime of paragraph 1 → the unit is fined, and the persons directly in charge and the other persons directly responsible are punished in accordance with paragraph 1.

## Worked examples and edges

- Paragraph 1 elements: all three established → established; any one negated → negated; one undetermined while the rest are established → undetermined; one negated while the others are undetermined → negated.
- Paragraph 1 tiers: [elements established, especially serious circumstances negated] → basic tier established, especially serious tier negated; [elements established, especially serious circumstances established] → especially serious tier established, basic tier negated; [elements negated, especially serious circumstances established] → both tiers negated; [elements established, especially serious circumstances undetermined] → both tiers undetermined.
- Paragraph 1 month bounds: basic tier 5 negated / 6 and 60 established / 61 negated; especially serious tier 59 negated / 60 and 120 established / 121 negated.
- Paragraph 2: unit established and commission of the paragraph 1 crime established → unit-crime rule established; unit negated → negated; commission of the paragraph 1 crime negated → negated; unit established while commission of the paragraph 1 crime is undetermined → undetermined.

## Questions for legal review

1. **Paragraph 1 “cultural relics the state prohibits from being traded”**: the scope of such relics (Cultural Relics Protection Law and its implementing regulations) and the assessment of “reselling”.
2. **Paragraph 1 “for the purpose of making a profit”**: proof requirements for the profit purpose and the reselling act.
3. **Paragraph 1 “serious circumstances” and “especially serious circumstances”**: the specific judicial-interpretation standards and the boundary between the two tiers.
4. **Paragraph 2 “unit” and “persons directly in charge and other persons directly responsible”**: the assessment of unit crimes and the scope of responsible persons.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 326 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ResellingCulturalRelicsCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the two penalty tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ResellingCulturalRelicsCrime.lean --check-downstream`: 24 candidates generated (24 valid, 0 invalid), killed 24/24, 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第326条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-reselling-cultural-relics.json`](../../../data/semantic_coverage/criminal-reselling-cultural-relics.json).
