# Organizing and forcing prostitution and assisting organized prostitution: elements, penalty tiers, aggravated punishment for minors and combined punishment under Criminal Law Art. 358

[中文](../../../topics/criminal/criminal-organizing-prostitution.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/OrganizingProstitutionCrimes.lean) · [Mapping](../../mapping/criminal/criminal-organizing-prostitution.md)

Article 358 of the Criminal Law provides: whoever organizes or forces another person to engage in prostitution is punished with fixed-term imprisonment of not less than five years and not more than ten years, and a fine; where the circumstances are serious, with fixed-term imprisonment of not less than ten years or life imprisonment, and a fine or confiscation of property. Whoever organizes or forces a minor to engage in prostitution is punished more severely in accordance with the preceding paragraph. Whoever commits the crimes of the preceding two paragraphs and also commits crimes such as killing, injury, rape or kidnapping is punished in accordance with the rules on combined punishment for several crimes. Whoever recruits or transports persons for a person organizing prostitution, or otherwise assists in organizing prostitution, is punished with fixed-term imprisonment of not more than five years and a fine; where the circumstances are serious, with fixed-term imprisonment of not less than five years and not more than ten years and a fine. This topic separates the paragraph 1 crimes, the paragraph 2 aggravated punishment rule for minors, the paragraph 3 combined punishment rule, and the paragraph 4 elements, two penalty tiers and fixed-term bounds of assisting organized prostitution.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 358 paragraphs 1–4; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “organizing”, “forcing”, “another person to engage in prostitution”, “minor”, “serious circumstances”, “crimes such as killing, injury, rape or kidnapping”, “recruiting or transporting persons for an organizer of prostitution” and “other acts assisting in organizing prostitution”; life imprisonment, fines, confiscation of property; the specific measure of more severe punishment and combined punishment; surrender, meritorious service; and sentencing discretion.

## Boundaries proved by the model

- **Paragraph 1 elements**: organizing another person to engage in prostitution ∨ forcing another person to engage in prostitution → elements of organizing prostitution and forcing prostitution established.
- **Paragraph 1 two penalty tiers**: elements established ∧ serious circumstances negated → fixed-term imprisonment of not less than five years and not more than ten years, and a fine; elements established ∧ serious circumstances → fixed-term imprisonment of not less than ten years or life imprisonment, and a fine or confiscation of property; the two tiers are mutually exclusive.
- **Paragraph 1 fixed-term bounds**: basic tier 60–120 months; serious circumstances tier 120–180 months (Article 45 fifteen-year ceiling; Article 99 “not less than” and “not more than” inclusive); life imprisonment is outside this model.
- **Paragraph 2 aggravated punishment rule for minors**: organizing a minor to engage in prostitution ∨ forcing a minor to engage in prostitution → punished more severely in accordance with paragraph 1.
- **Paragraph 3 combined punishment rule**: commits the crimes of the preceding two paragraphs ∧ (killing ∨ injury ∨ rape ∨ kidnapping ∨ other such crimes) → combined punishment for several crimes; “other such crimes” is kept as a residual category.
- **Paragraph 4 elements**: recruiting persons for an organizer of prostitution ∨ transporting persons for an organizer of prostitution ∨ other acts assisting in organizing prostitution → elements of assisting organized prostitution established.
- **Paragraph 4 two penalty tiers**: elements established ∧ serious circumstances negated → fixed-term imprisonment of not more than five years and a fine; elements established ∧ serious circumstances → fixed-term imprisonment of not less than five years and not more than ten years and a fine; the two tiers are mutually exclusive.
- **Paragraph 4 fixed-term bounds**: basic tier 6–60 months; serious circumstances tier 60–120 months.

## Examples and boundaries

- Paragraph 1 elements: organizing established or forcing established → established; both negated → negated; one undetermined with the other negated → undetermined; one undetermined with the other established → established.
- Paragraph 1 tiers: [elements established, serious circumstances negated] → basic tier established and serious tier negated; [elements established, serious circumstances established] → serious tier established and basic tier negated; [elements negated, serious circumstances established] → both tiers negated; [elements established, serious circumstances undetermined] → both tiers undetermined.
- Paragraph 1 month bounds: basic tier 59 negated / 60 and 120 established / 121 negated; serious tier 119 negated / 120 and 180 established / 181 negated.
- Paragraph 2: organizing a minor established or forcing a minor established → the aggravation rule established; both negated → not established; one undetermined with the other negated → undetermined; one established with the other undetermined → established.
- Paragraph 3: commits the preceding two paragraphs established with any listed crime established → the rule established; commits the preceding two paragraphs negated → negated; all listed crimes negated → negated; commits the preceding two paragraphs established with listed crimes undetermined → undetermined; one crime established with another undetermined → established.
- Paragraph 4: any of the three assisting acts established → elements established; all three negated → negated; one undetermined with the rest negated → undetermined; one undetermined with another established → established.
- Paragraph 4 month bounds: basic tier 5 negated / 6 and 60 established / 61 negated; serious tier 59 negated / 60 and 120 established / 121 negated.

## Questions for legal review

1. **Paragraph 1 “organizing”, “forcing”, “another person to engage in prostitution” and “serious circumstances”**: the distinction between organizing and forcing and the judicial interpretation standards for serious circumstances.
2. **Paragraph 2 “minor”**: the age range and the specific measure of “punished more severely in accordance with paragraph 1”.
3. **Paragraph 3 “other such crimes”**: the residual scope of crimes beyond the four listed and the computation of combined punishment.
4. **Paragraph 4 “recruiting or transporting persons for an organizer of prostitution or other acts assisting in organizing prostitution”**: the distinction from complicity in organizing prostitution under paragraph 1 and the assessment of serious circumstances.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 358 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingProstitutionCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values; the two-tier models also prove exclusivity (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/OrganizingProstitutionCrimes.lean --check-downstream`: generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第358条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-organizing-prostitution.json`](../../../../data/semantic_coverage/criminal-organizing-prostitution.json).
