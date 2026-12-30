# Obscene materials offences: producing, reproducing, publishing, selling or disseminating obscene materials for profit and providing book numbers under Criminal Law Art. 363

[中文](../../../topics/criminal/criminal-obscene-publications.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ObscenePublicationsCrimes.lean) · [Mapping](../../mapping/criminal/criminal-obscene-publications.md)

Article 363 of the Criminal Law provides: whoever, for the purpose of profit, produces, reproduces, publishes, sells or disseminates obscene materials is punished with fixed-term imprisonment of not more than three years, criminal detention or public surveillance, and a fine; where the circumstances are serious, with fixed-term imprisonment of not less than three years and not more than ten years, and a fine; where the circumstances are especially serious, with fixed-term imprisonment of not less than ten years or life imprisonment, and a fine or confiscation of property. Whoever provides a book number to another person for the publication of obscene books or periodicals is punished with fixed-term imprisonment of not more than three years, criminal detention or public surveillance, and a fine or solely a fine; whoever, knowing that another person will use it for the publication of obscene books or periodicals, provides a book number is punished in accordance with the preceding paragraph. This topic separates the paragraph 1 elements, three penalty tiers and three fixed-term ranges; the paragraph 2 first sentence elements and fixed-term range; and the paragraph 2 second sentence cross-reference rule.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 363 paragraphs 1–2; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “obscene materials”, “book number”, “purpose of profit”, “produce, reproduce, publish, sell, disseminate”, “serious circumstances”, “especially serious circumstances”, “providing a book number to another person” and “publishing obscene books or periodicals”; criminal detention, public surveillance, fines, confiscation of property and life imprisonment; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Paragraph 1 elements**: for the purpose of profit ∧ (produces ∨ reproduces ∨ publishes ∨ sells ∨ disseminates obscene materials) → elements established.
- **Paragraph 1 three penalty tiers**: elements established with serious and especially serious circumstances both negated → up-to-three-years tier; elements established with serious circumstances established and especially serious circumstances negated → three-to-ten-years tier; elements established with especially serious circumstances established → not-less-than-ten-years or life tier; the three tiers are mutually exclusive.
- **Paragraph 1 fixed-term bounds**: up to three years is 6–36 months; not less than three years and not more than ten years is 36–120 months; not less than ten years is 120–180 months (Article 45 fifteen-year ceiling; Article 99 “not less than” and “not more than” inclusive); life imprisonment is outside this model.
- **Paragraph 2 first sentence elements**: providing a book number to another person ∧ publishing obscene books or periodicals → elements established; fixed-term bounds up to three years is 6–36 months.
- **Paragraph 2 second sentence cross-reference rule**: knowing another person will use it for the publication of obscene books or periodicals ∧ providing a book number → punished in accordance with paragraph 1.

## Examples and boundaries

- Paragraph 1 elements: purpose of profit established with any of the five conducts established → established; purpose of profit negated → negated; all five conducts negated → negated; purpose of profit undetermined with a conduct established → undetermined; purpose of profit established with conducts undetermined → undetermined; one conduct established with another undetermined → established.
- Paragraph 1 tiers: [elements established, serious circumstances negated, especially serious circumstances negated] → basic tier established and the other two negated; [elements established, serious circumstances established, especially serious circumstances negated] → serious-circumstances tier established and the basic and especially-serious tiers negated; [elements established, especially serious circumstances established] → especially-serious tier established and the other two negated; [elements negated] → all three tiers negated; [elements established, serious circumstances undetermined, especially serious circumstances negated] → basic and serious-circumstances tiers both undetermined and the especially-serious tier negated.
- Paragraph 1 month bounds: basic tier 5 negated / 6 and 36 established / 37 negated; serious-circumstances tier 35 negated / 36 and 120 established / 121 negated; especially-serious tier 119 negated / 120 and 180 established / 181 negated.
- Paragraph 2 first sentence: providing a book number established and publishing obscene books or periodicals established → established; either negated → negated; one undetermined with the other established → undetermined; one negated with the other undetermined → negated; month bounds 5 negated / 6 and 36 established / 37 negated.
- Paragraph 2 second sentence: knowledge established and providing a book number established → applies; either negated → does not apply; one undetermined with the other established → undetermined; one negated with the other undetermined → negated.

## Questions for legal review

1. **“Obscene materials” and “obscene books or periodicals”**: criteria of assessment (see Article 367) and exclusions.
2. **Paragraph 1 “serious circumstances” and “especially serious circumstances”**: the amount, quantity and dissemination-range standards in the relevant judicial interpretations, and whether the two tiers are divided exclusively with especially serious circumstances taking priority.
3. **Paragraph 2 first sentence**: the scope of “book number” (ISBN etc.), the relation between “providing a book number to another person” and “publishing obscene books or periodicals”, and the required mental element (whether knowledge that another person publishes obscene materials is required).
4. **Paragraph 2 second sentence**: whether the prevailing reading that “the preceding paragraph” means paragraph 1 holds, and the assessment of knowledge.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 363 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ObscenePublicationsCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ObscenePublicationsCrimes.lean --check-downstream`: generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第363条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-obscene-publications.json`](../../../../data/semantic_coverage/criminal-obscene-publications.json).
