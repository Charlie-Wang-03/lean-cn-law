# Organizing others to illegally cross the national border: elements, seven aggravating circumstances, two penalty tiers and the combined punishment rule under Criminal Law Art. 318

[中文](../../../topics/criminal/criminal-organize-illegal-border-crossing.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/OrganizeIllegalBorderCrossingCrime.lean) · [Mapping](../../mapping/criminal/criminal-organize-illegal-border-crossing.md)

Article 318 of the Criminal Law provides: whoever organizes others to illegally cross the national border is punished with fixed-term imprisonment of two to seven years and a fine; in any of the following circumstances, with fixed-term imprisonment of not less than seven years or life imprisonment, and a fine or confiscation of property: (1) being the ringleader of a group organizing others to illegally cross the national border; (2) repeatedly organizing others to illegally cross the national border or organizing a large number of persons to do so; (3) causing serious injury or death to the organized persons; (4) depriving or restricting the personal freedom of the organized persons; (5) resisting inspection by violence or threats; (6) obtaining huge illegal proceeds; (7) other especially serious circumstances. Whoever commits the crime of the preceding paragraph and commits crimes such as killing, injuring, raping or trafficking the organized persons, or commits crimes such as killing or injuring inspection personnel, is punished under the provisions on combined punishment for several crimes. This topic separates the elements, the seven aggravating circumstances, the two penalty tiers, the fixed-term bounds and the combined punishment rule.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 318 paragraphs 1 and 2; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “illegally crossing the national border”, “ringleader of a group”, “repeatedly”, “a large number of persons”, “serious injury or death”, “depriving or restricting personal freedom”, “violence or threats”, “huge illegal proceeds”, “other especially serious circumstances” and “crimes such as killing, injuring, raping or trafficking”; fines, confiscation of property and life imprisonment; surrender, meritorious service, the specific term calculation under combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Article 318 paragraph 1 (elements)**: organizing others ∧ the organized persons illegally cross the national border → elements established.
- **Paragraph 1 (seven aggravating circumstances)**: any one of items (1)–(7) established → aggravating circumstances established; item (2) is “repeatedly ∨ a large number of persons”; item (7) is a catch-all.
- **Paragraph 1 (penalty tiers)**: elements established and no aggravating circumstance → two to seven years and a fine; elements established with an aggravating circumstance → not less than seven years or life imprisonment, with a fine or confiscation of property; the two tiers are exclusive.
- **Fixed-term months**: basic 24–84 months; aggravated 84–180 months (life imprisonment is outside this model).
- **Article 318 paragraph 2 (combined punishment rule)**: committing the crime of the preceding paragraph ∧ (crimes such as killing, injuring, raping or trafficking the organized persons ∨ crimes such as killing or injuring inspection personnel) → combined punishment for several crimes.

## Examples and boundaries

- Organizing others and the organized persons illegally crossing the national border → elements established; either negated → negated; one undetermined with the other established → undetermined; one negated while the other undetermined → negated.
- Seven aggravating circumstances: any one established → aggravated; only all seven negated → negated; one undetermined with the rest negated → undetermined; one established with the rest undetermined → aggravated.
- Two penalty tiers: elements established without aggravating circumstances → basic tier; with aggravating circumstances → aggravated tier; aggravating circumstances undetermined → both tiers undetermined.
- Month bounds: basic 23 negated, 24 and 84 established, 85 negated; aggravated 83 negated, 84 and 180 established, 181 negated.
- Combined punishment rule: crime of the preceding paragraph with qualifying crimes against the organized persons or inspection personnel → applies; preceding crime negated or both crime branches negated → does not apply; one undetermined with the rest established → undetermined; preceding crime negated while another branch undetermined → negated.

## Questions for legal review

1. **“Illegally crossing the national border” and the organizing act**: criteria for the organizing act and the organized persons' crossing, and relevant judicial interpretations.
2. **Seven aggravating circumstances**: criteria for “ringleader of a group”, “repeatedly”, “a large number of persons”, “serious injury or death”, “depriving or restricting personal freedom”, “violence or threats”, “huge illegal proceeds” and “other especially serious circumstances (catch-all)”.
3. **Paragraph 2 combined punishment**: characterization of the crimes against the organized persons and inspection personnel, concurrence with Articles 232 and 234 and other crimes, and the specific application of combined punishment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 318 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganizeIllegalBorderCrossingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/OrganizeIllegalBorderCrossingCrime.lean --check-downstream`: generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第318条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-organize-illegal-border-crossing.json`](../../../../data/semantic_coverage/criminal-organize-illegal-border-crossing.json).
