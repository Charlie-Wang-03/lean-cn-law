# Soliciting, sheltering or introducing others into prostitution, and soliciting underage girls into prostitution: elements, two penalty tiers, fixed-term bounds and age boundary under Criminal Law Art. 359

[中文](../../../topics/criminal/criminal-soliciting-prostitution.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SolicitingProstitutionCrimes.lean) · [Mapping](../../mapping/criminal/criminal-soliciting-prostitution.md)

Article 359 of the Criminal Law provides: whoever solicits, shelters or introduces another person to prostitution is punished with fixed-term imprisonment of not more than five years, criminal detention or public surveillance and a fine; where the circumstances are serious, with fixed-term imprisonment of not less than five years and a fine. Whoever solicits a girl under the age of fourteen into prostitution is punished with fixed-term imprisonment of not less than five years and a fine. This topic separates the paragraph 1 elements, two penalty tiers and fixed-term bounds of soliciting, sheltering or introducing others into prostitution, and the paragraph 2 elements, “under the age of fourteen” age boundary and fixed-term bounds of soliciting underage girls into prostitution.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 359 paragraphs 1–2; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “solicits, shelters, introduces”, “another person to prostitution”, “serious circumstances”, “girl” and “under the age of fourteen”; the calculation of age; criminal detention, public surveillance, the fine; self-surrender or meritorious service and sentencing discretion.

## Boundaries proved by the model

- **Paragraph 1 elements**: solicits another person to prostitution ∨ shelters another person to prostitution ∨ introduces another person to prostitution → elements of soliciting, sheltering or introducing others into prostitution established.
- **Paragraph 1 two penalty tiers**: elements established ∧ serious circumstances negated → basic tier (fixed-term imprisonment of not more than five years, criminal detention or public surveillance and a fine); elements established ∧ serious circumstances → serious circumstances tier (fixed-term imprisonment of not less than five years and a fine); the two tiers are mutually exclusive.
- **Paragraph 1 basic tier fixed-term bounds**: not more than five years is 6–60 months (Article 45 six-month floor; Article 99 “not more than” inclusive).
- **Paragraph 1 serious circumstances tier fixed-term bounds**: fixed-term imprisonment of not less than five years is 60–180 months (Article 45 fifteen-year ceiling; Article 99 “not less than” inclusive).
- **Paragraph 2 elements**: solicits a girl into prostitution ∧ the solicited person is under the age of fourteen → elements of soliciting underage girls into prostitution established.
- **Paragraph 2 age boundary**: “under the age of fourteen” is strictly age in full years < 14 (13 or below established, 14 or above negated).
- **Paragraph 2 fixed-term bounds**: fixed-term imprisonment of not less than five years is 60–180 months (Article 45 fifteen-year ceiling; Article 99 “not less than” inclusive).

## Examples and boundaries

- Paragraph 1 elements: each of solicits, shelters, introduces established alone → established; all three negated → negated; only one undetermined with the others negated → undetermined; one established with another undetermined → established.
- Paragraph 1 tiers: [elements established, serious circumstances negated] → basic tier established and serious circumstances tier negated; [elements established, serious circumstances established] → serious circumstances tier established and basic tier negated; [elements negated, serious circumstances established] → both tiers negated; [elements established, serious circumstances undetermined] → both tiers undetermined.
- Paragraph 1 month bounds: basic tier 5 negated / 6 and 60 established / 61 negated; serious circumstances tier 59 negated / 60 and 180 established / 181 negated.
- Paragraph 2 elements: solicits a girl into prostitution and under fourteen both established → established; either negated → negated; under-fourteen undetermined with solicitation established → undetermined; solicitation negated with under-fourteen undetermined → negated.
- Paragraph 2 age boundary: 0 and 13 years established; 14 and 18 years negated.
- Paragraph 2 month bounds: 59 negated / 60 and 180 established / 181 negated.

## Questions for legal review

1. **Paragraph 1 “solicits, shelters or introduces another person to prostitution”**: the boundaries between the three modes and the scope of “another person to prostitution”.
2. **Paragraph 1 “serious circumstances”**: judicial interpretation standards and the boundary with paragraph 2 soliciting underage girls into prostitution.
3. **Paragraph 2 “girl” and “under the age of fourteen”**: how age in full years is computed (including whether a birthday counts as reaching that age), and whether soliciting a girl into prostitution requires her consent.
4. **Concurrence of paragraph 1 and paragraph 2**: how to apply the provisions when soliciting a girl under fourteen into prostitution satisfies both paragraph 1 and paragraph 2 (this module models them separately and does not merge them).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 359 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SolicitingProstitutionCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values; the two-tier model also proves exclusivity (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SolicitingProstitutionCrimes.lean --check-downstream`: generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第359条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-soliciting-prostitution.json`](../../../../data/semantic_coverage/criminal-soliciting-prostitution.json).
