# Impairing infectious disease prevention and control: elements, two penalty tiers and unit crime under Criminal Law Art. 330

[中文](../../../topics/criminal/criminal-infectious-disease-control.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/InfectiousDiseaseControlCrime.lean) · [Mapping](../../mapping/criminal/criminal-infectious-disease-control.md)

Article 330 of the Criminal Law provides: paragraph 1, violating the provisions of the Law on the Prevention and Treatment of Infectious Diseases, in any of five circumstances, thereby causing the spread of a Class A infectious disease or an infectious disease for which Class A prevention and control measures are lawfully adopted, or creating a serious risk of such spread — up to three years or criminal detention; where the consequences are especially serious — three to seven years. Paragraph 2: where a unit commits the crime of the preceding paragraph, the unit shall be fined, and the directly responsible persons in charge and other directly responsible personnel shall be punished according to the preceding paragraph. Paragraph 3: the scope of Class A infectious diseases is determined according to the Law on the Prevention and Treatment of Infectious Diseases and the relevant provisions of the State Council.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 330; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication (Article 331 on spreading strains of infectious disease pathogens and Article 332 on impairing frontier health quarantine are verified by their own modules).
- Not covered: the assessment of “violating the provisions of the Law on the Prevention and Treatment of Infectious Diseases”, items (1)–(5), “Class A infectious disease or an infectious disease for which Class A prevention and control measures are lawfully adopted”, “spread or serious risk of spread” and “especially serious consequences”; fine amounts; criminal detention; the scope of Class A infectious diseases under paragraph 3; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 330(1) (impairing infectious disease prevention and control)**: violates the Law on the Prevention and Treatment of Infectious Diseases ∧ (any one of items (1)–(5)) ∧ (causes spread ∨ serious risk of spread) → elements established; two mutually exclusive tiers (basic / especially serious consequences); fixed-term 6–36 / 36–84 months.
- **Article 330(2) (unit-crime rule)**: actor is a unit ∧ the unit commits the paragraph 1 crime → unit-crime rule established (fine on the unit and punishment of the directly responsible personnel according to paragraph 1).

## Examples and boundaries

- Paragraph 1: any one of the five items established with violation and spread or serious risk → elements established; all five negated → negated; violation negated → negated; both spread and serious risk negated → negated; spread negated with serious risk established → established; one item undetermined with the rest established → undetermined.
- Tiers: especially serious consequences negated → basic tier; established → aggravated tier.
- Month bounds: basic 5 negated, 6 and 36 established, 37 negated; aggravated 35 negated, 36 and 84 established, 85 negated.
- Paragraph 2: unit and paragraph 1 crime → rule established; not a unit or no paragraph 1 crime → negated; one undetermined with the other established → undetermined.

## Questions for legal review

1. **Five items**: the assessment of “water supply unit”, “state hygiene standards”, “hygiene requirements raised by a disease prevention and control institution” and “work prohibited by the health administration department of the State Council” (in the wording after the 2020 amendment).
2. **Result requirements**: the scope of “Class A infectious disease or an infectious disease for which Class A prevention and control measures are lawfully adopted” (paragraph 3 refers to the Law on the Prevention and Treatment of Infectious Diseases and State Council provisions), and the assessment of “spread or serious risk of spread” and “especially serious consequences”.
3. **Unit crime**: the separate punishment of the unit and the directly responsible personnel and the interface with paragraph 2.
4. **Concurrence**: the interface with Article 331 (spreading strains of infectious disease pathogens), Article 332 (impairing frontier health quarantine) and offences such as endangering public safety by dangerous means.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 330 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InfectiousDiseaseControlCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InfectiousDiseaseControlCrime.lean --check-downstream` ran 24 candidate mutations, all valid and all detected, 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
