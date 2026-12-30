# Organizing an obscene performance: elements, two penalty tiers and fixed-term bounds under Criminal Law Art. 365

[中文](../../../topics/criminal/criminal-organizing-obscene-performance.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/OrganizingObscenePerformanceCrime.lean) · [Mapping](../../mapping/criminal/criminal-organizing-obscene-performance.md)

Article 365 of the Criminal Law provides: whoever organizes an obscene performance is punished with fixed-term imprisonment of not more than three years, criminal detention or public surveillance, and a fine; where the circumstances are serious, with fixed-term imprisonment of not less than three years and not more than ten years, and a fine. This topic verifies the elements, the two penalty tiers and the fixed-term bounds of the crime of organizing an obscene performance.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 365; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “organizing”, “organizing an obscene performance”, “obscene performance” and “serious circumstances”; criminal detention, public surveillance, fine amounts; surrender, meritorious service, combined punishment for several crimes and sentencing discretion.

## Boundaries proved by the model

- **Elements**: organizing a performance ∧ the performance is an obscene performance → elements of the crime of organizing an obscene performance established; the elements are negated if organizing fails or the performance is not obscene.
- **Two penalty tiers**: elements established ∧ serious circumstances negated → fixed-term imprisonment of not more than three years, criminal detention or public surveillance, and a fine; elements established ∧ serious circumstances → fixed-term imprisonment of not less than three years and not more than ten years, and a fine; the two tiers are mutually exclusive.
- **Basic tier fixed-term bounds**: not more than three years is 6–36 months (Article 45 six-month floor; Article 99 “not more than” inclusive); criminal detention, public surveillance and fines are outside this model.
- **Serious circumstances tier fixed-term bounds**: not less than three years and not more than ten years is 36–120 months (Article 99 “not less than” and “not more than” inclusive); fines are outside this model.

## Worked examples and edges

- Elements: organizing established and the performance is obscene → established; organizing negated → negated; the performance is not obscene → negated; organizing undetermined while the performance is obscene → undetermined.
- Tiers: [elements established, serious circumstances negated] → basic tier established, serious tier negated; [elements established, serious circumstances established] → serious tier established, basic tier negated; [elements negated, serious circumstances established] → both tiers negated; [elements established, serious circumstances undetermined] → both tiers undetermined.
- Month bounds: basic tier 5 negated / 6 and 36 established / 37 negated; serious tier 35 negated / 36 and 120 established / 121 negated.

## Questions for legal review

1. **“Obscene performance”**: the assessment standard for an obscene performance (and its relation to the scope of obscene items in Article 367).
2. **“Organizing”**: the scope of the organizing act and its boundary with joint crime.
3. **“Serious circumstances”**: the specific judicial-interpretation standards.

## Scope and verification

- The model proves the logical consequences of the conditions written in Article 365 for given factual inputs; the assessment of elements and facts, and sentencing discretion, are determined externally and the model does not replace adjudication of individual cases.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingObscenePerformanceCrime`: passed.
- `python scripts/check_semantics_conformance.py --base origin/main`: 0 structural issues for this module.
- Every model carries both `.established` and `.negated` characterizations (`*_negated_iff`), which together exhaust the three values; the two penalty tiers are also proved mutually exclusive (`*_exclusive`).
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/OrganizingObscenePerformanceCrime.lean --check-downstream`: 24 candidates generated (24 valid, 0 invalid), killed 24/24, 0 survivors.
- `#print axioms` on the public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第365条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-organizing-obscene-performance.json`](../../../data/semantic_coverage/criminal-organizing-obscene-performance.json).
