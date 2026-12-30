# Forced transaction: the five statutory acts, elements, two penalty tiers and fixed-term bounds under Criminal Law Art. 226

[中文](../../../topics/criminal/criminal-forced-transaction.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ForcedTransactionCrime.lean) · [Mapping](../../mapping/criminal/criminal-forced-transaction.md)

Article 226 of the Criminal Law provides: whoever, by violence or threat, commits any of the following acts and the circumstances are serious, is punished with fixed-term imprisonment of not more than three years or criminal detention, and a fine, or a fine alone; where the circumstances are especially serious, with fixed-term imprisonment of not less than three years and not more than seven years, and a fine: (1) buying or selling goods by force; (2) forcing another person to provide or accept services; (3) forcing another person to participate in or withdraw from bidding or auction; (4) forcing another person to transfer or acquire shares, bonds or other assets of a company or enterprise; (5) forcing another person to participate in or withdraw from a specific business activity. This topic separates the alternative relationship of the five statutory acts, the elements, the two penalty tiers, and the fixed-term bounds of the basic and especially serious tiers.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 226; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “violence or threat”, “buying or selling goods by force”, “forcing another person to provide or accept services”, “forcing another person to participate in or withdraw from bidding or auction”, “forcing another person to transfer or acquire shares, bonds or other assets of a company or enterprise”, “forcing another person to participate in or withdraw from a specific business activity”, “serious circumstances” and “especially serious circumstances”; criminal detention, fines and “a fine alone”; surrender, meritorious service; and sentencing discretion.

## Boundaries proved by the model

- **Five statutory acts**: buying or selling goods by force ∨ forcing another person to provide or accept services ∨ forcing another person to participate in or withdraw from bidding or auction ∨ forcing another person to transfer or acquire shares, bonds or other assets of a company or enterprise ∨ forcing another person to participate in or withdraw from a specific business activity → meets “any of the following acts”.
- **Elements**: by violence or threat ∧ commits one of the five statutory acts ∧ serious circumstances → elements of the crime established.
- **Two penalty tiers**: elements established ∧ especially serious circumstances negated → fixed-term imprisonment of not more than three years or criminal detention, and a fine or a fine alone; elements established ∧ especially serious circumstances → fixed-term imprisonment of not less than three years and not more than seven years, and a fine; the two tiers are mutually exclusive.
- **Basic tier fixed-term bounds**: 6–36 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention, fines and “a fine alone” are outside this model.
- **Especially serious tier fixed-term bounds**: 36–84 months (Article 99 “not less than” and “not more than” inclusive); fines are outside this model.

## Examples and boundaries

- Five statutory acts: any item established → established; all five negated → negated; first four negated with item (5) undetermined → undetermined; one item established with item (5) undetermined → established.
- Elements: violence or threat, one of the listed acts and serious circumstances all established → established; any negated → negated; serious circumstances undetermined with the other two established → undetermined; serious circumstances negated with the others undetermined → negated.
- Tiers: [elements established, especially serious circumstances negated] → basic tier established and especially serious tier negated; [elements established, especially serious circumstances established] → especially serious tier established and basic tier negated; [elements negated, especially serious circumstances established] → both tiers negated; [elements established, especially serious circumstances undetermined] → both tiers undetermined.
- Month bounds: basic tier 5 negated / 6 and 36 established / 37 negated; especially serious tier 35 negated / 36 and 84 established / 85 negated.

## Questions for legal review

1. **“Violence or threat” and “serious circumstances”**: judicial interpretation standards for the degree of violence or threat and serious circumstances, and the boundary with extortion and robbery.
2. **Paragraph 1 item (4) “shares, bonds or other assets of a company or enterprise”**: the scope of assets and the residual scope of “other assets”.
3. **Paragraph 1 item (5) “a specific business activity”**: the assessment of “specific” and the residual application.
4. **“Especially serious circumstances”**: judicial interpretation standards and the relationship with “a fine or a fine alone”.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 226 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ForcedTransactionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values; the two-tier models also prove exclusivity (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ForcedTransactionCrime.lean --check-downstream`: generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第226条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-forced-transaction.json`](../../../../data/semantic_coverage/criminal-forced-transaction.json).
