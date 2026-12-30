# Organizing, leading or participating in a terrorist organization: three role-based tiers and fixed-term bounds under Criminal Law Art. 120

[中文](../../../topics/criminal/criminal-terrorist-organization.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/TerroristOrganizationCrime.lean) · [Mapping](../../mapping/criminal/criminal-terrorist-organization.md)

Article 120 of the Criminal Law establishes three role-based penalty tiers: organizing or leading a terrorist organization — ten years or more or life imprisonment, plus confiscation; actively participating — three to ten years, plus fine; other participants — up to three years, criminal detention, public surveillance or deprivation of political rights, plus fine or not. Committing the preceding offence and also homicide, explosion, kidnapping or other crimes is punished under the combined-punishment rule. This topic separates the three tiers and the fixed-term month bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 120; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from `AssistingTerrorismCrime` (Art. 120-1), `PreparingTerroristActivitiesCrime` (Art. 120-2), `TerrorismAdvocacyAndPossessionCrimes` (Arts. 120-3, 120-5, 120-6) and `ExtremismDisruptingLawCrime` (Art. 120-4); no duplication.
- Not covered: the assessment of “terrorist organization”, “organizing or leading”, “actively participating” and “otherwise participating”; the combined-punishment rule in paragraph 2; concurrence with Arts. 120-1 to 120-6; additional punishments (confiscation, fine) and life imprisonment, criminal detention, public surveillance or deprivation of political rights; surrender, meritorious service and sentencing discretion.

## Boundaries proved by the model

- **Article 120 three tiers (by role)**: organizes or leads → ten years or more or life; not organizing or leading but actively participating → three to ten years; not organizing or leading, not actively participating, but otherwise participating → up to three years, criminal detention, public surveillance or deprivation of political rights; the tiers are mutually exclusive.
- **Fixed-term month bounds**: organizer/leader tier 120–180 months (life imprisonment not modeled here); active-participant tier 36–120 months; other-participant tier 6–36 months.

## Examples and boundaries

- Organizing or leading established → tier one (ten years or more); not organizing or leading but actively participating → tier two; not organizing or leading, not actively participating, but otherwise participating → tier three; none established → no tier.
- Organizing or leading undetermined while actively participating established → tier one undetermined, tier two undetermined; other participation undetermined → tier three undetermined.
- No two tiers can hold at the same time.
- Month bounds: organizer/leader 119 negated, 120 and 180 established, 181 negated; active-participant 35 negated, 36 and 120 established, 121 negated; other-participant 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Terrorist organization” and “organizing or leading”**: the determination of a terrorist organization; the boundary between “organizing or leading” and “actively participating”.
2. **“Actively participating” versus “other participants”**: the concrete criteria; whether “other participants” presupposes participation.
3. **Combined punishment and concurrence**: application of the paragraph 2 rule (homicide, explosion, kidnapping or other crimes); concurrence with Arts. 120-1 to 120-6.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 120 on given facts; role and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TerroristOrganizationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TerroristOrganizationCrime.lean --check-downstream` generated 24 candidates (23 valid, 1 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第120条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-terrorist-organization.json`](../../../../data/semantic_coverage/criminal-terrorist-organization.json).
