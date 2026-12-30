# Bribery by non-state functionaries: elements, three penalty tiers, rebates and the state-unit referral under Criminal Law Art. 163

[中文](../../../topics/criminal/criminal-non-state-staff-bribery.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/NonStateStaffBriberyCrime.lean) · [Mapping](../../mapping/criminal/criminal-non-state-staff-bribery.md)

Article 163 of the Criminal Law provides: paragraph 1, a staff member of a company, enterprise or other unit who, taking advantage of his office, solicits property from another or illegally accepts property from another and seeks benefits for another, where the amount is relatively large — up to three years or criminal detention, and a fine; where the amount is huge or other serious circumstances exist — three to ten years and a fine; where the amount is especially huge or other especially serious circumstances exist — not less than ten years or life imprisonment, and a fine. Paragraph 2: a staff member of a company, enterprise or other unit who, in economic dealings, taking advantage of his office and in violation of state regulations, accepts rebates or handling fees under various names and keeps them for himself — punished according to the preceding paragraph. Paragraph 3: public-duty personnel in state-owned companies, enterprises or other state-owned units, and personnel dispatched by a state-owned company, enterprise or other state-owned unit to a non-state company, enterprise or other unit to perform public duties, who commit the acts of the preceding two paragraphs — convicted and punished according to Articles 385 and 386.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 163; supporting sources are Article 45 (term of fixed-term imprisonment), Article 99 (above, below and within include the number itself), Article 163(1) (the reference in paragraph 2) and Articles 385 and 386 (the referral in paragraph 3).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment and quantitative thresholds of “staff member of a company, enterprise or other unit”, “taking advantage of office”, “seeks benefits for another”, “amount relatively large”, “amount huge or other serious circumstances”, “amount especially huge or other especially serious circumstances”, “economic dealings”, “in violation of state regulations”, “rebates or handling fees”, “keeps them for himself” and “public-duty personnel in state-owned companies, enterprises or other state-owned units”; fine amounts; life imprisonment and criminal detention; the substantive punishment of bribery under Articles 385 and 386; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 163(1) (bribery by non-state functionaries)**: staff member of a company, enterprise or other unit ∧ taking advantage of office ∧ (solicits property ∨ illegally accepts property) ∧ seeks benefits for another ∧ amount relatively large → elements established; three mutually exclusive tiers (basic / amount huge or other serious circumstances / amount especially huge or other especially serious circumstances); fixed-term 6–36 / 36–120 / 120–180 months.
- **Article 163(2) (rebates or handling fees in economic dealings)**: staff member of a company, enterprise or other unit ∧ in economic dealings ∧ taking advantage of office ∧ in violation of state regulations ∧ accepts rebates or handling fees under various names ∧ keeps them for himself → elements established; punished per paragraph 1's three tiers.
- **Article 163(3) (state-unit referral)**: (public-duty personnel in state-owned companies, enterprises or other state-owned units ∨ personnel dispatched by such units to a non-state company, enterprise or other unit to perform public duties) ∧ commits the acts of the preceding two paragraphs → convicted and punished according to Articles 385 and 386.

## Examples and boundaries

- Paragraph 1 means: solicitation or illegal acceptance established with the remaining elements → elements established; both means negated → negated; one undetermined while the other negated → undetermined.
- Tiers: both aggravating sets negated → basic; amount huge or other serious circumstances with the third tier negated → second; amount especially huge or other especially serious circumstances → third; both established → third (the latter prevails).
- Month bounds: basic 5 negated, 6 and 36 established, 37 negated; second 35 negated, 36 and 120 established, 121 negated; third 119 negated, 120 and 180 established, 181 negated.
- Paragraph 3: either category of state-unit public-duty personnel established together with the preceding-two-paragraph acts → referral established; both categories negated → negated; a category undetermined while the acts established → undetermined.

## Questions for legal review

1. **Subject and “seeks benefits for another”**: the scope of “staff member of a company, enterprise or other unit” (including non-enterprise units and village grassroots organization personnel); whether “seeks benefits for another” is also required for solicitation-type bribery.
2. **Amount and circumstance standards**: the specific thresholds for “amount relatively large”, “amount huge or other serious circumstances” and “amount especially huge or other especially serious circumstances” (the 2022 prosecutorial filing and prosecution standards and related judicial interpretations).
3. **Paragraph 2**: the assessment of “economic dealings”, “in violation of state regulations” and “rebates or handling fees under various names”.
4. **Paragraph 3 and concurrence**: identification of dispatched personnel of state-owned units, and the interface with acceptance of bribes (Articles 385, 386), embezzlement by employees (Article 271) and other adjacent offences.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 163 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.NonStateStaffBriberyCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/NonStateStaffBriberyCrime.lean --check-downstream` ran 24 candidate mutations, all valid and all detected, 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
