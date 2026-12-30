# Organizing, leading or participating in mafia-nature organizations and related crimes: elements, penalties, combined punishment and the characteristics of a mafia-nature organization under Criminal Law Art. 294

[中文](../../../topics/criminal/criminal-mafia-organization-crimes.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/MafiaOrganizationCrimes.lean) · [Mapping](../../mapping/criminal/criminal-mafia-organization-crimes.md)

Article 294 of the Criminal Law provides: whoever organizes or leads an organization of a mafia nature is punished with fixed-term imprisonment of not less than seven years and confiscation of property; whoever actively participates is punished with fixed-term imprisonment of three to seven years and may also be fined or have property confiscated; whoever participates in other ways is punished with fixed-term imprisonment of up to three years, criminal detention, public surveillance or deprivation of political rights, and may also be fined. Personnel of an overseas mafia organization who come to the territory of the PRC to develop organization members are punished with fixed-term imprisonment of three to ten years. State organ personnel who shelter a mafia-nature organization, or tolerate the unlawful and criminal activities of a mafia-nature organization, are punished with fixed-term imprisonment of up to five years; where the circumstances are serious, with fixed-term imprisonment of not less than five years. Whoever commits the crimes of the preceding three paragraphs and also commits other crimes is punished under the provisions on combined punishment for several crimes. An organization of a mafia nature shall simultaneously possess the following characteristics: (1) it forms a relatively stable criminal organization with a relatively large number of members, clear organizers and leaders, and basically fixed core members; (2) it obtains economic benefits in an organized manner through unlawful and criminal activities or other means, possesses a certain economic strength, and uses it to support the organization's activities; (3) it uses violence, threats or other means to repeatedly conduct unlawful and criminal activities in an organized manner, acts tyrannically and bullies or harms the masses; (4) through unlawful and criminal activities, or by taking advantage of the sheltering or tolerance of state personnel, it dominates a region, forms illegal control or major influence in a certain region or industry, and seriously disrupts economic and social order. This topic separates the paragraph 1 elements, three penalty tiers and fixed-term bounds; the paragraph 2 elements and fixed-term bounds; the paragraph 3 elements, two penalty tiers and fixed-term bounds; the paragraph 4 combined punishment rule; and the paragraph 5 four characteristics.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 294 paragraphs 1–5; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “organizes or leads”, “actively participates”, “otherwise participates”, characteristics (1)–(4) of “a mafia-nature organization”, “overseas”, “develop organization members”, “state organ personnel”, “shelters”, “tolerates”, “unlawful and criminal activities”, “serious circumstances” and “other crimes”; confiscation of property, fines, criminal detention, public surveillance and deprivation of political rights; surrender, meritorious service, the specific term calculation under combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Paragraph 1 (elements)**: target is a mafia-nature organization ∧ (organizes or leads ∨ actively participates ∨ otherwise participates) → elements established.
- **Paragraph 1 (three penalty tiers)**: target ∧ organizes or leads → not less than seven years and confiscation of property; target ∧ active participant (not organizer or leader) → three to seven years; target ∧ other participant (not organizer, leader or active participant) → up to three years, criminal detention, public surveillance or deprivation of political rights; the three tiers are exclusive.
- **Paragraph 1 fixed-term months**: organize or lead 84–180 months; active participant 36–84 months; other participant 6–36 months.
- **Paragraph 2 (incoming development)**: personnel of an overseas mafia organization ∧ develops organization members within the PRC → elements established; fixed-term imprisonment 36–120 months.
- **Paragraph 3 (sheltering or tolerating)**: state organ personnel ∧ (shelters a mafia-nature organization ∨ tolerates its unlawful and criminal activities) → elements established; circumstances not serious → up to five years (6–60 months); circumstances serious → not less than five years (60–180 months); the two tiers are exclusive.
- **Paragraph 4 (combined punishment rule)**: commits the crimes of the preceding three paragraphs ∧ commits other crimes → combined punishment for several crimes.
- **Paragraph 5 (four characteristics)**: simultaneously possesses characteristics (1)–(4) (the 14 statutory elements conjoined) → a mafia-nature organization.

## Examples and boundaries

- Paragraph 1 elements: any role established with target being a mafia-nature organization → established; all roles negated or target negated → negated; role undetermined with target established → undetermined; target negated with role undetermined → negated.
- Paragraph 1 three tiers: organizes or leads with target → organize-or-lead tier; not organizer or leader ∧ active participant ∧ target → active-participant tier; not organizer or leader ∧ not active participant ∧ other participant ∧ target → other-participant tier; the three tiers are exclusive.
- Month bounds: organize-or-lead 83 negated, 84 and 180 established, 181 negated; active participant 35 negated, 36 and 84 established, 85 negated; other participant 5 negated, 6 and 36 established, 37 negated; paragraph 2 35 negated, 36 and 120 established, 121 negated; paragraph 3 basic 5 negated, 6 and 60 established, 61 negated, aggravated 59 negated, 60 and 180 established, 181 negated.
- Paragraph 2: both subject and act established → established; either negated → negated; one undetermined with the other established → undetermined; one negated while the other undetermined → negated.
- Paragraph 3: state organ personnel ∧ (shelters ∨ tolerates); the two tiers are exclusive; elements established with serious circumstances undetermined → both tiers undetermined.
- Paragraph 4: commits the crimes of the preceding three paragraphs ∧ commits other crimes → applies; either negated → does not apply; one undetermined with the other established → undetermined; one negated while the other undetermined → negated.
- Paragraph 5: all 14 elements established → a mafia-nature organization; any element negated → not; one undetermined with the rest established → undetermined; one negated while another undetermined → not.

## Questions for legal review

1. **“Organizes or leads”, “actively participates”, “otherwise participates”**: criteria and the exclusive order “organizes or leads → actively participates → otherwise participates” in practice and judicial interpretations.
2. **Paragraph 5 four characteristics**: criteria for the 14 elements, especially “relatively large number of members”, “core members basically fixed”, “certain economic strength”, “domineers a region” and “illegal control or major influence”.
3. **Paragraphs 2, 3 and 4**: criteria for “overseas”, “develop organization members”, “shelters”, “tolerates” and “serious circumstances”; characterization of the crimes and application of combined punishment when other crimes are committed.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 294 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MafiaOrganizationCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MafiaOrganizationCrimes.lean --check-downstream`: generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第294条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-mafia-organization-crimes.json`](../../../../data/semantic_coverage/criminal-mafia-organization-crimes.json).
