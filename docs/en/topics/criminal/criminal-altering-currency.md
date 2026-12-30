# Altering currency: elements, two penalty tiers, fixed-term bounds and fine ranges under Criminal Law Art. 173

[中文](../../../topics/criminal/criminal-altering-currency.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AlteringCurrencyCrime.lean) · [Mapping](../../mapping/criminal/criminal-altering-currency.md)

Article 173 of the Criminal Law provides: whoever alters currency, where the amount is relatively large, is punished with fixed-term imprisonment of not more than three years or criminal detention, and with a fine of 10,000 to 100,000 yuan imposed in addition or alone; where the amount is huge, with fixed-term imprisonment of not less than three years and not more than ten years, and a fine of 20,000 to 200,000 yuan. This topic verifies the elements, the two penalty tiers, the fixed-term bounds and the two fine ranges of the crime of altering currency.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 173; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same section; no duplication.
- Not covered: the assessment of “alters currency”, “amount relatively large” and “amount huge” (including the specific amount standards); criminal detention; the specific application of fines; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Elements**: alters currency ∧ amount relatively large → elements of the crime of altering currency established; the elements are negated if either fails.
- **Two penalty tiers**: elements established ∧ amount huge negated → fixed-term imprisonment of not more than three years or criminal detention, and a fine of 10,000 to 100,000 yuan imposed in addition or alone; elements established ∧ amount huge → fixed-term imprisonment of not less than three years and not more than ten years, and a fine of 20,000 to 200,000 yuan; the two tiers are mutually exclusive.
- **Basic tier fixed-term bounds**: not more than three years is 6–36 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention and fines are outside this model.
- **Huge amount tier fixed-term bounds**: not less than three years and not more than ten years is 36–120 months (Article 99 “not less than” and “not more than” inclusive); fines are outside this model.
- **Basic tier fine range**: 10,000 to 100,000 yuan, i.e. 1_000_000 to 10_000_000 fen inclusive.
- **Huge amount tier fine range**: 20,000 to 200,000 yuan, i.e. 2_000_000 to 20_000_000 fen inclusive.

## Worked examples and edges

- Elements: alters currency and amount relatively large → established; alters currency negated → negated; amount relatively large negated → negated; alters currency undetermined while amount relatively large established → undetermined.
- Tiers: [elements established, amount huge negated] → basic tier established, huge tier negated; [elements established, amount huge established] → huge tier established, basic tier negated; [elements negated, amount huge established] → both tiers negated; [elements established, amount huge undetermined] → both tiers undetermined.
- Month bounds: basic tier 5 negated / 6 and 36 established / 37 negated; huge tier 35 negated / 36 and 120 established / 121 negated.
- Fine edges: basic tier 999_999 fen negated / 1_000_000 fen established / 10_000_000 fen established / 10_000_001 fen negated; huge tier 1_999_999 fen negated / 2_000_000 fen established / 20_000_000 fen established / 20_000_001 fen negated.

## Questions for legal review

1. **“Alters currency”**: the boundary between altering, counterfeiting and imitating currency, and the scope of acts.
2. **“Amount relatively large” and “amount huge”**: the specific amount standards (including face value, number of notes and their relation to genuine currency) and the current judicial interpretation.
3. **Fine application**: the difference between “in addition or alone” (basic tier) and “in addition” (huge tier), and discretion.
4. **Relation to the crime of counterfeiting currency (Article 170)**: counts of crimes and concurrence.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 173 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AlteringCurrencyCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the two penalty tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AlteringCurrencyCrime.lean --check-downstream`: 24 candidates generated (24 valid, 0 invalid), killed 24/24 (100%), 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第173条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-altering-currency.json`](../../../data/semantic_coverage/criminal-altering-currency.json).
