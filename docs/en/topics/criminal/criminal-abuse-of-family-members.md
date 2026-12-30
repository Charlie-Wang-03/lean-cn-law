# Abuse of family members: elements, two penalty tiers and complaint-only rule under Criminal Law Art. 260

[中文](../../../topics/criminal/criminal-abuse-of-family-members.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbuseOfFamilyMembersCrime.lean) · [Mapping](../../mapping/criminal/criminal-abuse-of-family-members.md)

Article 260 of the Criminal Law provides: abusing a family member under vile circumstances — up to two years, criminal detention or public surveillance. Where the offence of the preceding paragraph causes the victim serious injury or death — two to seven years. An offence under the first paragraph is handled only upon complaint, except where the victim lacks the capacity to complain or is unable to complain because of coercion or intimidation.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 260; supporting sources are Article 45 (term of fixed-term imprisonment), Article 99 (above, below and within include the number itself) and Article 260(2).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “abusing a family member”, “vile circumstances”, “serious injury”, “death”, “lacks capacity to complain” and “unable to complain because of coercion or intimidation”; the rule that paragraph 3 applies only to paragraph 1 offences and not to paragraph 2 offences; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 260(1) (elements)**: abuses a family member ∧ vile circumstances → elements established.
- **Article 260 penalty tiers**: elements established and no serious injury or death caused → paragraph 1 basic tier (up to two years, criminal detention or public surveillance); elements established and serious injury or death caused → paragraph 2 aggravated tier (two to seven years); the tiers are mutually exclusive.
- **Fixed-term months**: basic tier 6–24 months; aggravated tier 24–84 months.
- **Article 260(3) (complaint-only)**: a paragraph 1 offence ∧ both exceptions being negated (victim lacks capacity to complain; unable to complain due to coercion or intimidation) → complaint-only holds; not a paragraph 1 offence (a paragraph 2 offence) → complaint-only fails; either exception established → complaint-only fails (public prosecution applies); that paragraph applies only to paragraph 1 offences.

## Examples and boundaries

- Abuses a family member + vile circumstances → elements established; either element negated → negated; abuse undetermined with vile circumstances established → undetermined.
- Elements established with serious injury and death both negated → basic tier; serious injury or death established → aggravated tier; elements negated → neither tier applies; the tiers are mutually exclusive.
- Month bounds: basic tier 5 negated, 6 and 24 established, 25 negated; aggravated tier 23 negated, 24 and 84 established, 85 negated.
- With both exceptions negated: paragraph 1 offence established → complaint-only holds; toggling only the “paragraph 1 offence” gate to negated (paragraph 2 offence) → fails; either exception established → fails; paragraph 1 offence with exception undetermined → undetermined.

## Questions for legal review

1. **Subjects and objects**: the scope of “family member”; forms of “abuse” (acts and omissions).
2. **Circumstances and results**: the assessment of “vile circumstances”, “serious injury”, “death” and the causal link implied by “causes”.
3. **Paragraph 3**: the assessment of “lacks capacity to complain” and “unable to complain because of coercion or intimidation”; the rule that paragraph 2 offences are not complaint-only.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 260 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbuseOfFamilyMembersCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbuseOfFamilyMembersCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
