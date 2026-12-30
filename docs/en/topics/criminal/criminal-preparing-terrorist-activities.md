# Preparing to carry out terrorist activities: four alternative acts and two penalty tiers under Criminal Law Art. 120-2

[中文](../../../topics/criminal/criminal-preparing-terrorist-activities.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PreparingTerroristActivitiesCrime.lean) · [Mapping](../../mapping/criminal/criminal-preparing-terrorist-activities.md)

Article 120-2 of the Criminal Law lists four alternative acts: preparing weapons, dangerous articles or other tools for terrorist activities; organizing or actively participating in terrorist training; contacting overseas terrorist organizations or personnel for terrorist activities; and planning or other preparation for terrorist activities. Any one of them is punishable by up to five years, criminal detention, public surveillance or deprivation of political rights, plus fine; serious circumstances — five years or more, plus fine or confiscation. This topic separates the four elements, the two tiers and the fixed-term month bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 120-2; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from `AssistingTerrorismCrime` (Art. 120-1), `TerrorismAdvocacyAndPossessionCrimes` (Arts. 120-3, 120-5, 120-6) and `ExtremismDisruptingLawCrime` (Art. 120-4); no duplication.
- Not covered: the assessment of “for terrorist activities”, “weapons, dangerous articles or other tools”, “terrorist training”, “overseas terrorist organizations or personnel”, “planning or other preparation” and “serious circumstances”; the heavier-punishment rule in paragraph 2; concurrence with Art. 120 or Art. 120-1; additional punishments and criminal detention or public surveillance; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 120-2 elements (four alternative acts)**: prepares weapons or tools ∨ organizes or actively participates in training ∨ contacts overseas terrorist organizations or personnel ∨ plans or other preparation → established.
- **Article 120-2 two tiers**: elements established without serious circumstances → up to five years, criminal detention, public surveillance or deprivation of political rights; with serious circumstances → five years or more; the tiers are mutually exclusive.
- **Fixed-term month bounds**: basic tier 6–60 months; aggravated tier 60–180 months.

## Examples and boundaries

- Any one of the four acts established → elements established; all four negated → negated; all four undetermined with the rest established → undetermined.
- Elements established without serious circumstances → basic tier; with serious circumstances → aggravated tier; serious circumstances undetermined → both tiers undetermined.
- Month bounds: basic 5 negated, 6 and 60 established, 61 negated; aggravated 59 negated, 60 and 180 established, 181 negated.

## Questions for legal review

1. **Assessment of the four acts**: the boundary of “preparing weapons, dangerous articles or other tools” and “planning or other preparation”; the threshold of “actively participating in terrorist training”.
2. **“Overseas terrorist organizations or personnel”**: the meaning of overseas; forms of “contacting”.
3. **Concurrence and heavier punishment**: the paragraph 2 rule where the act also constitutes another crime; concurrence with Art. 120 or Art. 120-1.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 120-2 on given facts; element and circumstance determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PreparingTerroristActivitiesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PreparingTerroristActivitiesCrime.lean --check-downstream` generated 24 candidates (23 valid, 1 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第120条之二.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-preparing-terrorist-activities.json`](../../../../data/semantic_coverage/criminal-preparing-terrorist-activities.json).
