# Group promiscuity: elements, fixed-term bounds and heavier punishment for luring a minor under Criminal Law Art. 301

[中文](../../../topics/criminal/criminal-group-promiscuity.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/GroupPromiscuityCrime.lean) · [Mapping](../../mapping/criminal/criminal-group-promiscuity.md)

Article 301 of the Criminal Law provides: engaging in a group promiscuous activity — the principal or a participant who has taken part several times is punished with up to five years, criminal detention or public surveillance. Luring a minor to join a group promiscuous activity is punished more severely under the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 301; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment and discretion of “engaging in a group promiscuous activity”, “principal”, “repeated participant”, “lures a minor” and “punished more severely”; surrender, meritorious service, combined punishment.

## Boundaries proved by the model

- **Article 301(1) (elements)**: engages in a group promiscuous activity ∧ (principal ∨ repeated participant) → elements established.
- **Article 301(1) fixed-term bounds**: up to five years is 6–60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here.
- **Article 301(2) (luring a minor, heavier punishment)**: lures a minor ∧ joins group promiscuous activity → punished more severely under paragraph 1.

## Examples and boundaries

- Group activity + principal (repeated participation negated) → established; group activity + repeated participant (principal negated) → established; group activity negated → negated; both statuses negated → negated; one status undetermined with the other negated → undetermined.
- Month bounds: 5 negated, 6 and 60 established, 61 negated.
- Paragraph 2: lures a minor + joins group promiscuous activity → heavier punishment established; either negated → negated.

## Questions for legal review

1. **“Engaging in a group promiscuous activity”**: the boundary with organizing prostitution and disseminating obscene materials.
2. **“Principal” and “repeated participant”**: the assessment standards.
3. **Paragraph 2**: the assessment of “lures a minor” and the extent of “punished more severely”.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 301 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GroupPromiscuityCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/GroupPromiscuityCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
