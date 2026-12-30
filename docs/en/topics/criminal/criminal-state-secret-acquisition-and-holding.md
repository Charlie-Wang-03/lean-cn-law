# Illegal acquisition of state secrets and illegal holding of top-secret or confidential documents: elements, two penalty tiers and fixed-term bounds under Criminal Law Art. 282

[中文](../../../topics/criminal/criminal-state-secret-acquisition-and-holding.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/StateSecretAcquisitionAndHoldingCrime.lean) · [Mapping](../../mapping/criminal/criminal-state-secret-acquisition-and-holding.md)

Article 282 of the Criminal Law provides: whoever, by stealing, probing or buying, illegally acquires state secrets is punished with fixed-term imprisonment of not more than three years, criminal detention, public surveillance or deprivation of political rights; where the circumstances are serious, with fixed-term imprisonment of not less than three years and not more than seven years. Whoever illegally holds documents, materials or other items that are state top secrets or state secrets and refuses to explain their source and use is punished with fixed-term imprisonment of not more than three years, criminal detention or public surveillance. This topic separates the paragraph 1 elements, two penalty tiers and fixed-term bounds of the crime of illegally acquiring state secrets, and the paragraph 2 elements and fixed-term bounds of the crime of illegally holding top-secret or confidential documents, materials or items.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 282 paragraphs 1–2; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “stealing”, “probing”, “buying”, “illegally acquiring state secrets”, “illegally holding”, “state top secrets and state secrets”, “documents, materials or other items”, “refusing to explain source and use” and “serious circumstances”; criminal detention, public surveillance, deprivation of political rights; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Paragraph 1 elements**: illegally acquiring state secrets ∧ (stealing ∨ probing ∨ buying) → elements of the crime of illegally acquiring state secrets established.
- **Paragraph 1 two penalty tiers**: elements established ∧ serious circumstances negated → fixed-term imprisonment of not more than three years, criminal detention, public surveillance or deprivation of political rights; elements established ∧ serious circumstances → fixed-term imprisonment of not less than three years and not more than seven years; the two tiers are mutually exclusive.
- **Paragraph 1 fixed-term bounds**: basic tier 6–36 months; serious circumstances tier 36–84 months (Articles 45 and 99); criminal detention, public surveillance and deprivation of political rights are outside this model.
- **Paragraph 2 elements**: (illegally holding documents, materials or other items that are state top secrets ∨ illegally holding documents, materials or other items that are state secrets) ∧ refusing to explain their source and use → elements established.
- **Paragraph 2 fixed-term bounds**: not more than three years is 6–36 months (Articles 45 and 99); criminal detention and public surveillance are outside this model.

## Worked examples and edges

- Paragraph 1 elements: acquisition established and any one of the three methods established → established; acquisition negated → negated; all three methods negated → negated; acquisition undetermined while a method is established → undetermined.
- Paragraph 1 tiers: [elements established, serious circumstances negated] → basic tier established, serious tier negated; [elements established, serious circumstances established] → serious tier established, basic tier negated; [elements negated, serious circumstances established] → both tiers negated; [elements established, serious circumstances undetermined] → both tiers undetermined.
- Paragraph 1 month bounds: basic tier 5 negated / 6 and 36 established / 37 negated; serious tier 35 negated / 36 and 84 established / 85 negated.
- Paragraph 2: holding a top-secret item established or holding a confidential item established, and refusing to explain source and use established → established; both kinds of holding negated → negated; refusal negated → negated; holding undetermined while refusal is undetermined → undetermined; both kinds of holding negated while refusal is undetermined → negated.
- Paragraph 2 month bounds: 5 negated / 6 and 36 established / 37 negated.

## Questions for legal review

1. **Paragraph 1 “state secrets” and “stealing, probing, buying”**: the classification and scope of state secrets (Law on Guarding State Secrets) and the distinction among the three methods.
2. **Paragraph 1 “serious circumstances”**: the specific judicial-interpretation standards.
3. **Paragraph 2 “state top secrets and state secrets”, “documents, materials or other items”**: the scope of classification levels and items.
4. **Paragraph 2 “refusing to explain source and use”**: the assessment standard and its concurrence with the paragraph 1 acquisition act.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 282 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.StateSecretAcquisitionAndHoldingCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the two penalty tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/StateSecretAcquisitionAndHoldingCrime.lean --check-downstream`: 24 candidates generated (24 valid, 0 invalid), killed 24/24, 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第282条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-state-secret-acquisition-and-holding.json`](../../../data/semantic_coverage/criminal-state-secret-acquisition-and-holding.json).
