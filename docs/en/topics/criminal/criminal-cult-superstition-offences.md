# Sects, cults and superstition: elements, three penalty tiers and combined punishment under Criminal Law Art. 300

[中文](../../../topics/criminal/criminal-cult-superstition-offences.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CultAndSuperstitionCrime.lean) · [Mapping](../../mapping/criminal/criminal-cult-superstition-offences.md)

Article 300 of the Criminal Law provides: paragraph 1, organizing or using sects or cult organizations, or using superstition, to disrupt the implementation of state laws and administrative regulations — three to seven years and a fine; where the circumstances are especially serious — not less than seven years or life imprisonment, and a fine or confiscation of property; where the circumstances are relatively minor — up to three years or criminal detention, and/or public surveillance or deprivation of political rights, and/or a fine. Paragraph 2: organizing or using sects or cult organizations, or using superstition, to deceive others and cause serious injury or death — punished according to the preceding paragraph. Paragraph 3: committing the paragraph 1 crime and also committing crimes such as rape of a woman or fraud — punished according to the provisions on combined punishment for several crimes.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 300; supporting sources are Article 45 (term of fixed-term imprisonment), Article 99 (above, below and within include the number itself) and Article 300(1) (the reference in paragraph 2).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “organizing or using sects or cult organizations”, “using superstition”, “disrupting the implementation of state laws and administrative regulations”, “especially serious circumstances”, “relatively minor circumstances”, “deceiving others, causing serious injury or death” and “crimes such as rape of a woman or fraud”; fine and confiscation amounts; life imprisonment, criminal detention, public surveillance and deprivation of political rights; the detailed rules of combined punishment under Article 69; surrender, meritorious service; and sentencing discretion.

## Boundaries proved by the model

- **Article 300(1) (disrupting the implementation of law)**: (organizes or uses sects or cult organizations ∨ uses superstition) ∧ disrupts the implementation of state laws and administrative regulations → elements established; three mutually exclusive tiers (basic / especially serious / relatively minor); fixed-term 36–84 / 84–180 / 6–36 months.
- **Article 300(2) (deceiving others causing serious injury or death)**: (organizes or uses sects or cult organizations ∨ uses superstition) ∧ deceives others ∧ causes serious injury or death → elements established; punished per the three tiers of paragraph 1.
- **Article 300(3) (combined-punishment rule)**: commits the paragraph 1 crime ∧ commits crimes such as rape of a woman or fraud → punished according to the provisions on combined punishment for several crimes.

## Examples and boundaries

- Paragraph 1 means: either means established together with disrupting law implementation → established; both means negated → negated; a means undetermined while disrupting law implementation established → undetermined.
- Tiers: both circumstances negated → basic; especially serious → aggravated; relatively minor with especially serious negated → lesser; both circumstances established → aggravated (statutory order prevails).
- Month bounds: basic 35 negated, 36 and 84 established, 85 negated; aggravated 83 negated, 84 and 180 established, 181 negated; lesser 5 negated, 6 and 36 established, 37 negated.
- Paragraph 3: paragraph 1 crime established and another crime → combined-punishment rule established; paragraph 1 crime negated → negated; one undetermined with the other established → undetermined.

## Questions for legal review

1. **Means and objects**: the assessment of “organizing or using sects or cult organizations” and “using superstition”, and the relationship between Article 300 and the 1999 and 2001 judicial interpretations on cult crimes.
2. **Circumstance tiers**: the assessment standards for “especially serious circumstances” and “relatively minor circumstances” (including quantitative and consequence criteria in judicial interpretations), and whether they can coexist.
3. **Paragraph 2 consequences**: the assessment and causation of “deceiving others” and “causing serious injury or death”.
4. **Paragraph 3 and concurrence**: the scope of “crimes such as rape of a woman or fraud”, the application of Article 69 on combined punishment, and concurrence with other offences.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 300 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CultAndSuperstitionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CultAndSuperstitionCrime.lean --check-downstream` ran 24 candidate mutations, all valid and all detected, 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
