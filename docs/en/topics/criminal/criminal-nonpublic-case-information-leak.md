# Leaking non-public case information: elements, cross-reference rule and the unit crime rule under Criminal Law Art. 308-1

[中文](../../../topics/criminal/criminal-nonpublic-case-information-leak.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/NonPublicCaseInformationLeakCrime.lean) · [Mapping](../../mapping/criminal/criminal-nonpublic-case-information-leak.md)

Article 308-1 of the Criminal Law provides: judicial personnel, defenders, litigation agents or other participants in litigation who leak information that should not be made public in a case heard in camera, thereby causing the public dissemination of the information or other serious consequences, are punished with fixed-term imprisonment of up to three years, criminal detention or public surveillance, and a fine or solely a fine. Whoever commits the act of the preceding paragraph and leaks state secrets is convicted and punished in accordance with Article 398 of this Law. Whoever publicly discloses or reports the case information specified in paragraph 1, where the circumstances are serious, is punished in accordance with paragraph 1. Where a unit commits the crime of the preceding paragraph, the unit is fined, and the directly responsible persons in charge and other directly responsible persons are punished in accordance with paragraph 1. This topic separates the paragraph 1 elements and fixed-term bounds, the paragraph 2 state secret cross-reference rule, the paragraph 3 public disclosure or reporting elements and the paragraph 4 unit crime rule.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 308-1 paragraphs 1–4; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “information that should not be made public in a case heard in camera”; the scope of “judicial personnel”, “defenders”, “litigation agents” and “other participants in litigation”; “public dissemination or other serious consequences”, “state secrets”, “serious circumstances”, “unit” and “directly responsible persons”; criminal detention, public surveillance and fines; the elements and penalties of Article 398; surrender, meritorious service, combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Article 308-1 paragraph 1 (elements)**: (judicial personnel ∨ defender ∨ litigation agent ∨ other participant in litigation) ∧ leaking information that should not be made public in a case heard in camera ∧ (public dissemination ∨ other serious consequences) → elements established.
- **Paragraph 1 fixed-term bounds**: up to three years of fixed-term imprisonment is 6–36 months (Article 45 six-month floor; Article 99 “below” inclusive).
- **Article 308-1 paragraph 2 (cross-reference rule)**: act of paragraph 1 ∧ leaking state secrets → convicted and punished in accordance with Article 398 of this Law.
- **Article 308-1 paragraph 3 (public disclosure or reporting)**: publicly discloses or reports the case information specified in paragraph 1 ∧ serious circumstances → elements established, punished in accordance with paragraph 1.
- **Article 308-1 paragraph 4 (unit crime rule)**: subject is a unit ∧ the unit commits the crime of the preceding paragraph → the unit is fined, and directly responsible persons are punished in accordance with paragraph 1.

## Examples and boundaries

- Paragraph 1 elements: one of the four subjects, leaking non-public information and public dissemination or other serious consequences all established → elements established; all subjects negated, or the leak negated, or both consequences negated → negated; one undetermined with the rest established → undetermined; one negated while another undetermined → negated.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.
- Paragraph 2: act of paragraph 1 ∧ leaking state secrets → applies; either negated → does not apply; one undetermined with the other established → undetermined; one negated while the other undetermined → negated.
- Paragraph 3: publicly discloses or reports paragraph 1 case information ∧ serious circumstances → established; either negated → not established; one undetermined with the other established → undetermined; one negated while the other undetermined → negated.
- Paragraph 4: subject is a unit ∧ the unit commits the crime of the preceding paragraph → applies; either negated → does not apply; one undetermined with the other established → undetermined.

## Questions for legal review

1. **“Information that should not be made public in a case heard in camera”**: scope, criteria and relevant judicial interpretations (including minors, personal privacy and trade secrets).
2. **Paragraph 1 subjects and consequences**: scope of “other participants in litigation”; criteria for “public dissemination or other serious consequences”.
3. **Paragraphs 2, 3 and 4**: assessment of “state secrets” and distinction between intentional and negligent leaking of state secrets under Article 398; criteria for “publicly discloses or reports” and “serious circumstances”; scope of “directly responsible persons” in the unit crime rule.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 308-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.NonPublicCaseInformationLeakCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/NonPublicCaseInformationLeakCrime.lean --check-downstream`: generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第308条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-nonpublic-case-information-leak.json`](../../../../data/semantic_coverage/criminal-nonpublic-case-information-leak.json).
