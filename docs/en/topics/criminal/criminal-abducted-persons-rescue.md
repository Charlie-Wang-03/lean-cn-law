# Failing to rescue and obstructing the rescue of abducted or kidnapped women and children: elements, two penalty tiers and fixed-term bounds under Criminal Law Art. 416

[中文](../../../topics/criminal/criminal-abducted-persons-rescue.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbductedPersonsRescueCrimes.lean) · [Mapping](../../mapping/criminal/criminal-abducted-persons-rescue.md)

Article 416 of the Criminal Law provides: a state organ functionary who has the duty to rescue abducted or kidnapped women or children, who receives a rescue request from such abducted or kidnapped women or children or their family members or receives a report from another person, yet fails to rescue them and causes serious consequences, is punished with fixed-term imprisonment of not more than five years or criminal detention. A state organ functionary who has the duty to rescue and uses his position to obstruct the rescue is punished with fixed-term imprisonment of not less than two years and not more than seven years; where the circumstances are relatively minor, with fixed-term imprisonment of not more than two years or criminal detention. This topic separates the paragraph 1 elements and fixed-term bounds of failing to rescue abducted or kidnapped women and children, and the paragraph 2 elements, two penalty tiers and fixed-term bounds of obstructing the rescue of abducted or kidnapped women and children.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 416 paragraphs 1–2; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “abducted or kidnapped women and children”, “duty to rescue”, “state organ functionary”, “rescue request”, “report”, “fails to rescue”, “serious consequences”, “uses his position to obstruct the rescue” and “relatively minor circumstances”; criminal detention and sentencing discretion; neither paragraph imposes a fine.

## Boundaries proved by the model

- **Paragraph 1 elements**: has the duty to rescue ∧ (receives a rescue request from abducted or kidnapped women or children or their family members ∨ receives a report from another person) ∧ fails to rescue ∧ causes serious consequences → elements of failing to rescue abducted or kidnapped women and children established.
- **Paragraph 1 fixed-term bounds**: not more than five years is 6–60 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention is outside this model; paragraph 1 imposes no fine.
- **Paragraph 2 elements**: has the duty to rescue ∧ uses his position to obstruct the rescue → elements of obstructing the rescue of abducted or kidnapped women and children established.
- **Paragraph 2 two penalty tiers**: elements established ∧ relatively minor circumstances negated → fixed-term imprisonment of not less than two years and not more than seven years; elements established ∧ relatively minor circumstances → fixed-term imprisonment of not more than two years or criminal detention; the two tiers are mutually exclusive.
- **Paragraph 2 basic tier fixed-term bounds**: not less than two years and not more than seven years is 24–84 months (Article 99 “not less than” and “not more than” inclusive).
- **Paragraph 2 relatively minor tier fixed-term bounds**: not more than two years is 6–24 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention is outside this model.

## Examples and boundaries

- Paragraph 1 elements: all four requirements established (either the rescue request or the report established) → established; duty negated → negated; both request and report negated → negated; fails to rescue negated → negated; serious consequences negated → negated; serious consequences undetermined with the rest established → undetermined; duty negated with the rest undetermined → negated.
- Paragraph 1 month bounds: 5 negated / 6 and 60 established / 61 negated.
- Paragraph 2 elements: duty established and using position to obstruct rescue established → established; either negated → negated; one undetermined with the other established → undetermined; one undetermined with the other negated → negated.
- Paragraph 2 tiers: [elements established, relatively minor circumstances negated] → basic tier established and relatively minor tier negated; [elements established, relatively minor circumstances established] → relatively minor tier established and basic tier negated; [elements negated, relatively minor circumstances established] → both tiers negated; [elements established, relatively minor circumstances undetermined] → both tiers undetermined.
- Paragraph 2 month bounds: basic tier 23 negated / 24 and 84 established / 85 negated; relatively minor tier 5 negated / 6 and 24 established / 25 negated.

## Questions for legal review

1. **Paragraph 1 “state organ functionary with the duty to rescue”**: which state organs and functionaries are included and the source of the duty to rescue.
2. **Paragraph 1 “receives a rescue request from abducted or kidnapped women or children or their family members or receives a report from another person”**: the manner of receiving requests or reports and the scope of “a report from another person”.
3. **Paragraph 1 “fails to rescue” and “causes serious consequences”**: the assessment of omission and judicial interpretation standards for serious consequences.
4. **Paragraph 2 “uses his position to obstruct the rescue” and “relatively minor circumstances”**: the assessment of using position, the boundary of serious circumstances and the application of the two tiers.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 416 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbductedPersonsRescueCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values; the two-tier models also prove exclusivity (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbductedPersonsRescueCrimes.lean --check-downstream`: generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第416条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-abducted-persons-rescue.json`](../../../../data/semantic_coverage/criminal-abducted-persons-rescue.json).
