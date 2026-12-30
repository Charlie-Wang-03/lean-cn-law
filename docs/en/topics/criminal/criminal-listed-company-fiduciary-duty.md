# Breaching fiduciary duty to the detriment of a listed company: elements, two penalty tiers, the instigation rule and the unit crime rule under Criminal Law Art. 169-1

[中文](../../../topics/criminal/criminal-listed-company-fiduciary-duty.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ListedCompanyFiduciaryDutyCrime.lean) · [Mapping](../../mapping/criminal/criminal-listed-company-fiduciary-duty.md)

Article 169-1 of the Criminal Law provides: directors, supervisors or senior managers of a listed company who breach their fiduciary duty to the company, take advantage of their office and manipulate the listed company into any of the following acts, thereby causing major loss to the interests of the listed company, are punished with fixed-term imprisonment of up to three years or criminal detention, and a fine or solely a fine; where especially major loss is caused, with fixed-term imprisonment of three to seven years and a fine: (1) providing funds, commodities, services or other assets to other units or individuals free of charge; (2) providing or accepting funds, commodities, services or other assets on obviously unfair terms; (3) providing funds, commodities, services or other assets to units or individuals obviously lacking capacity to repay; (4) providing a guarantee for units or individuals obviously lacking capacity to repay, or providing a guarantee for other units or individuals without good reason; (5) waiving claims or assuming debts without good reason; (6) harming the interests of the listed company by other means. Where the controlling shareholder or actual controller of a listed company instigates the directors, supervisors or senior managers of the listed company to commit the act of the preceding paragraph, punishment is in accordance with the preceding paragraph. Where the controlling shareholder or actual controller of the listed company that commits the crime of the preceding paragraph is a unit, the unit is fined, and the directly responsible persons in charge and other directly responsible persons are punished in accordance with paragraph 1. This topic separates the elements, the two penalty tiers, the fixed-term bounds, the controlling shareholder / actual controller instigation rule and the unit crime rule.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 169-1 paragraphs 1, 2 and 3; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “director, supervisor or senior manager of a listed company”, “breaching fiduciary duty”, “taking advantage of office”, “manipulating the listed company”, items (1)–(6), “major loss” and “especially major loss”; the scope of “controlling shareholder”, “actual controller”, “instigation”, “unit” and “directly responsible persons”; fines and criminal detention; surrender, meritorious service, combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Article 169-1 paragraph 1 (elements)**: director, supervisor or senior manager of a listed company ∧ breaching fiduciary duty ∧ taking advantage of office ∧ manipulating the listed company ∧ (any act in items (1)–(6)) ∧ causing major loss → elements established.
- **Paragraph 1 (penalty tiers)**: elements established without especially major loss → up to three years or criminal detention, and a fine or solely a fine; elements established with especially major loss → three to seven years and a fine; the two tiers are exclusive.
- **Fixed-term months**: basic 6–36 months; especially-major-loss tier 36–84 months.
- **Article 169-1 paragraph 2 (instigation rule)**: controlling shareholder or actual controller ∧ instigating directors, supervisors or senior managers ∧ committing the paragraph 1 act → punishment in accordance with paragraph 1.
- **Article 169-1 paragraph 3 (unit crime rule)**: controlling shareholder or actual controller committing the preceding paragraph's crime is a unit ∧ committing the crime of the preceding paragraph → the unit is fined, and directly responsible persons are punished in accordance with paragraph 1.

## Examples and boundaries

- Any one of the six acts established, conjoined with subject, fiduciary duty, office, manipulation and major loss → elements established; all six acts negated, or any other element negated → negated; one undetermined with the rest established → undetermined; one negated while another undetermined → negated.
- Elements established without especially major loss → basic tier; with especially major loss → aggravated tier; especially major loss undetermined → both tiers undetermined.
- Month bounds: basic 5 negated, 6 and 36 established, 37 negated; especially-major-loss tier 35 negated, 36 and 84 established, 85 negated.
- Instigation rule: controlling shareholder or actual controller, instigation and paragraph 1 act all established → applies; any negated → does not apply; one undetermined with the rest established → undetermined; one negated while another undetermined → negated.
- Unit crime rule: controlling shareholder or actual controller is a unit ∧ committing the preceding paragraph's crime → applies; any negated → does not apply; one undetermined with the other established → undetermined.

## Questions for legal review

1. **“Breaching fiduciary duty”, “taking advantage of office”, “manipulating the listed company”**: criteria and relevant judicial interpretations.
2. **Items (1)–(6)**: criteria for “obviously unfair terms”, “obviously lacking capacity to repay”, “without good reason” and “other means”.
3. **“Major loss” and “especially major loss”**: amount or ratio thresholds and relevant judicial interpretations; the scope of “controlling shareholder”, “actual controller”, “instigation” and “unit”.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 169-1 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ListedCompanyFiduciaryDutyCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ListedCompanyFiduciaryDutyCrime.lean --check-downstream`: generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第169条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-listed-company-fiduciary-duty.json`](../../../../data/semantic_coverage/criminal-listed-company-fiduciary-duty.json).
