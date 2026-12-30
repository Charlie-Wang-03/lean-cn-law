# Illegally producing or selling special espionage equipment or special eavesdropping or photographing equipment: elements, two penalty tiers, fixed-term bounds and unit crime rule under Criminal Law Art. 283

[中文](../../../topics/criminal/criminal-spy-and-eavesdropping-equipment.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/SpyAndEavesdroppingEquipmentCrimes.lean) · [Mapping](../../mapping/criminal/criminal-spy-and-eavesdropping-equipment.md)

Article 283 of the Criminal Law provides: whoever illegally produces or sells special espionage equipment or special eavesdropping or photographing equipment is punished with fixed-term imprisonment of not more than three years, criminal detention or public surveillance and a fine, or a fine only; where the circumstances are serious, with fixed-term imprisonment of not less than three years and not more than seven years and a fine. Where a unit commits the crime of the preceding paragraph, the unit is fined, and the person directly in charge and other persons directly responsible are punished according to the preceding paragraph. This topic separates the paragraph 1 elements, two penalty tiers and fixed-term bounds of illegally producing or selling special espionage equipment or special eavesdropping or photographing equipment, and the paragraph 2 unit crime rule.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 283 paragraphs 1–2; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “illegally”, “special espionage equipment”, “special eavesdropping or photographing equipment”, “serious circumstances”, “unit” and “the person directly in charge and other persons directly responsible”; criminal detention, public surveillance, fines, a fine only and sentencing discretion.

## Boundaries proved by the model

- **Paragraph 1 elements**: illegally produces special espionage equipment ∨ illegally sells special espionage equipment ∨ illegally produces special eavesdropping or photographing equipment ∨ illegally sells special eavesdropping or photographing equipment → elements of illegally producing or selling special espionage equipment or special eavesdropping or photographing equipment established.
- **Paragraph 1 two penalty tiers**: elements established ∧ serious circumstances negated → basic tier (fixed-term imprisonment of not more than three years, criminal detention or public surveillance and a fine or a fine only); elements established ∧ serious circumstances → serious circumstances tier (fixed-term imprisonment of not less than three years and not more than seven years and a fine); the two tiers are mutually exclusive.
- **Paragraph 1 basic tier fixed-term bounds**: not more than three years is 6–36 months (Article 45 six-month floor; Article 99 “not more than” inclusive).
- **Paragraph 1 serious circumstances tier fixed-term bounds**: not less than three years and not more than seven years is 36–84 months (Article 99 “not less than” and “not more than” inclusive).
- **Paragraph 2 unit crime rule**: unit ∧ the unit commits the crime of paragraph 1 → unit crime rule established: the unit is fined, and the person directly in charge and other persons directly responsible are punished according to paragraph 1.

## Examples and boundaries

- Paragraph 1 elements: each of the four conduct modes established alone → established; all four negated → negated; only one undetermined with the others negated → undetermined; one established with another undetermined → established.
- Paragraph 1 tiers: [elements established, serious circumstances negated] → basic tier established and serious circumstances tier negated; [elements established, serious circumstances established] → serious circumstances tier established and basic tier negated; [elements negated, serious circumstances established] → both tiers negated; [elements established, serious circumstances undetermined] → both tiers undetermined.
- Paragraph 1 month bounds: basic tier 5 negated / 6 and 36 established / 37 negated; serious circumstances tier 35 negated / 36 and 84 established / 85 negated.
- Paragraph 2 unit crime rule: unit and the unit commits the crime of the preceding paragraph both established → established; unit negated → negated; the unit commits the crime negated → negated; unit undetermined with the unit commits the crime established → undetermined; unit established with the unit commits the crime undetermined → undetermined.

## Questions for legal review

1. **Paragraph 1 “special espionage equipment” and “special eavesdropping or photographing equipment”**: the scope of the two categories and the authority determining them (whether identified under state security and confidentiality management rules).
2. **Paragraph 1 “illegally” and “produce or sell”**: the basis for assessing illegality, and whether “sell” includes paid provision such as leasing.
3. **Paragraph 1 “serious circumstances”**: judicial interpretation standards and the boundary with paragraph 2 unit crime.
4. **Paragraph 2 “unit” and “the person directly in charge and other persons directly responsible”**: the assessment of unit crime and the scope of responsible persons, and the concrete application of “punished according to the preceding paragraph”.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 283 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SpyAndEavesdroppingEquipmentCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values; the two-tier model also proves exclusivity (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SpyAndEavesdroppingEquipmentCrimes.lean --check-downstream`: generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第283条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-spy-and-eavesdropping-equipment.json`](../../../../data/semantic_coverage/criminal-spy-and-eavesdropping-equipment.json).
