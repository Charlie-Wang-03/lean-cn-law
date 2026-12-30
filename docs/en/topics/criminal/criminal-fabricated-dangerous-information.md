# Fabricating and intentionally disseminating false terrorist information and false information: elements and penalty tiers under Criminal Law Art. 291-1

[中文](../../../topics/criminal/criminal-fabricated-dangerous-information.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FabricatedDangerousInformationCrime.lean) · [Mapping](../../mapping/criminal/criminal-fabricated-dangerous-information.md)

Article 291-1 of the Criminal Law provides in paragraph 1: placing false explosive, toxic, radioactive or infectious-pathogen substances, or fabricating terrorist information such as explosive, biochemical or radiological threats, or knowingly disseminating fabricated terrorist information, thereby seriously disrupting social order, is punished with up to five years of fixed-term imprisonment, criminal detention or public surveillance; where serious consequences are caused, with fixed-term imprisonment of five years or more. Paragraph 2 provides: fabricating false information about dangers, epidemics, disasters or police alerts and disseminating it on an information network or other media, or knowingly disseminating such false information on an information network or other media, thereby seriously disrupting social order, is punished with up to three years of fixed-term imprisonment, criminal detention or public surveillance; where serious consequences are caused, with fixed-term imprisonment of three to seven years. This topic separates the elements, penalty tiers and fixed-term bounds of each paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 291-1 paragraphs 1 and 2; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “false explosive, toxic, radioactive or infectious-pathogen substances”, “terrorist information such as explosive, biochemical or radiological threats”, “intentional dissemination”, “seriously disrupting social order”, “false information about dangers, epidemics, disasters or police alerts”, “disseminating on an information network or other media”, “intent”, and “serious consequences”; the relationship with concurrence under Articles 291 and 293; criminal detention and public surveillance; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 291-1 paragraph 1 (elements)**: (placing false explosive, toxic, radioactive or infectious-pathogen substances ∨ fabricating terrorist information such as explosive, biochemical or radiological threats ∨ knowingly disseminating fabricated terrorist information) ∧ seriously disrupting social order → elements established.
- **Article 291-1 paragraph 1 (penalty tiers)**: elements established and no serious consequences → up to five years, criminal detention or public surveillance; elements established and serious consequences caused → five years or more; the two tiers are exclusive.
- **Paragraph 1 fixed-term months**: basic 6–60 months; aggravated 60–180 months.
- **Article 291-1 paragraph 2 (elements)**: (fabricating false information about dangers, epidemics, disasters or police alerts ∧ disseminating it on an information network or other media) ∨ (knowing the information is false ∧ disseminating it on an information network or other media), combined with seriously disrupting social order → elements established.
- **Article 291-1 paragraph 2 (penalty tiers)**: elements established and no serious consequences → up to three years, criminal detention or public surveillance; elements established and serious consequences caused → three to seven years; the two tiers are exclusive.
- **Paragraph 2 fixed-term months**: basic 6–36 months; aggravated 36–84 months.

## Examples and boundaries

- Paragraph 1: any one of the three conducts established plus seriously disrupting social order → elements established; all three negated or social order not seriously disrupted → negated; conduct established while social order undetermined → undetermined; one conduct undetermined while another is established → established.
- Paragraph 2: fabricating and disseminating on an information network or other media → established; knowing the information is false and disseminating it on an information network or other media → established; fabricating without dissemination → negated; disseminating without fabricating or knowing → negated; both branches undetermined with the rest established → undetermined; one branch undetermined while the other is not established → undetermined.
- Tiers: elements established without serious consequences → basic tier; serious consequences caused → aggravated tier; serious consequences undetermined → both tiers undetermined.
- Month bounds: paragraph 1 basic 5 negated, 6 and 60 established, 61 negated; paragraph 1 aggravated 59 negated, 60 and 180 established, 181 negated; paragraph 2 basic 5 negated, 6 and 36 established, 37 negated; paragraph 2 aggravated 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **“False explosive, toxic, radioactive or infectious-pathogen substances” and “terrorist information”**: the scope of the two “or the like” phrases and the criteria for terrorist information beyond explosive, biochemical and radiological threats.
2. **“Seriously disrupting social order” and “serious consequences”**: the assessment criteria and their elaboration in judicial interpretations.
3. **Boundary between the two paragraphs and concurrence**: distinguishing paragraph 1 terrorist information from paragraph 2 dangers, epidemics, disasters and police alerts (such as false epidemic information), and the relationship with concurrence under Articles 291 and 293.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 291-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FabricatedDangerousInformationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FabricatedDangerousInformationCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第291条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-fabricated-dangerous-information.json`](../../../../data/semantic_coverage/criminal-fabricated-dangerous-information.json).
