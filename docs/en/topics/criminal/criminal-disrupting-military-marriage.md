# Disrupting a military marriage: elements, fixed-term bounds and the paragraph 2 referral under Criminal Law Art. 259

[中文](../../../topics/criminal/criminal-disrupting-military-marriage.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DisruptingMilitaryMarriageCrime.lean) · [Mapping](../../mapping/criminal/criminal-disrupting-military-marriage.md)

Article 259 of the Criminal Law provides: knowingly cohabiting with or marrying the spouse of an active-duty serviceman — up to three years or criminal detention. Where a person exploits official authority or a subordinate relationship and, by coercion, has sexual intercourse with the wife of an active-duty serviceman, the offender is convicted and punished under Article 236 of this Law.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 259; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “knowingly”, “spouse of an active-duty serviceman”, “wife of an active-duty serviceman”, “cohabits”, “marries”, “exploits official authority or a subordinate relationship”, “coercion” and “has sexual intercourse”; the elements and statutory penalties of Article 236 (rape); surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 259(1) (elements)**: knows the person is the spouse of an active-duty serviceman ∧ (cohabits with ∨ marries that spouse) → elements established.
- **Article 259(1) fixed-term bounds**: up to three years is 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here.
- **Article 259(2) (referral to Article 236)**: (exploits official authority ∨ exploits a subordinate relationship) ∧ by coercion ∧ has sexual intercourse with the wife of an active-duty serviceman → referral conditions established; convicted and punished under Article 236.

## Examples and boundaries

- When knowledge of the spouse’s status is established, either cohabitation without marriage or marriage without cohabitation satisfies Article 259(1).
- The elements fail if knowledge is ruled out or if both cohabitation and marriage are ruled out.
- The result remains undetermined when knowledge is established, marriage is ruled out and cohabitation is uncertain. It also remains undetermined when both acts are established but knowledge is uncertain.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.
- Exploits official authority + coercion + intercourse → referral established; exploits a subordinate relationship + coercion + intercourse → established; both negated → negated; authority undetermined with subordinate relationship negated → undetermined.

## Questions for legal review

1. **“Knowingly” and “spouse of an active-duty serviceman”**: the content and assessment of knowledge; the scope of active-duty servicemen and the marital status of the spouse.
2. **Paragraph 1 conduct**: the standards for “cohabits” and “marries”; the interface between “marries” and bigamy.
3. **Paragraph 2 referral**: the assessment of “exploits official authority or a subordinate relationship”, “coercion” and “has sexual intercourse”; the interface with conviction and punishment under Article 236.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 259 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisruptingMilitaryMarriageCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisruptingMilitaryMarriageCrime.lean --check-downstream` selected 24 of 37 candidate mutations locally. All 24 were valid and all were detected.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
