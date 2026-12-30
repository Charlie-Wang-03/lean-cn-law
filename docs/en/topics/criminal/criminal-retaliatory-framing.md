# Retaliatory framing: elements, two penalty tiers and fixed-term bounds under Criminal Law Art. 254

[中文](../../../topics/criminal/criminal-retaliatory-framing.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatoryFramingCrime.lean) · [Mapping](../../mapping/criminal/criminal-retaliatory-framing.md)

Article 254 of the Criminal Law provides: a state functionary who abuses power or uses public office for private gain to retaliate against or frame a complainant, petitioner, critic or informant — up to two years or criminal detention; serious circumstances — two to seven years. This topic separates the elements, the two tiers and the fixed-term bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 254; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “state functionary”, “abusing power or using public office for private gain”, “complainant, petitioner, critic, informant”, “retaliation or framing” and “serious circumstances”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 254 elements**: state functionary ∧ abuses power or uses public office for private gain ∧ retaliates against or frames a complainant, petitioner, critic or informant → established.
- **Article 254 two tiers**: elements established without serious circumstances → up to two years or criminal detention; with serious circumstances → two to seven years; the tiers are mutually exclusive.
- **Fixed-term month bounds**: basic tier 6–24 months; aggravated tier 24–84 months.

## Examples and boundaries

- State functionary + abusing power or public office for private gain + retaliation/framing → elements established; any element negated → negated.
- Elements established without serious circumstances → basic tier; with serious circumstances → aggravated tier; the tiers are mutually exclusive.
- Month bounds: basic 5 negated, 6 and 24 established, 25 negated; aggravated 23 negated, 24 and 84 established, 85 negated.

## Questions for legal review

1. **Subject and conduct**: the scope of “state functionary”; the assessment of “abusing power or using public office for private gain” and “retaliation or framing”.
2. **Objects**: the scope of “complainant, petitioner, critic, informant” (whether close relatives are included).
3. **“Serious circumstances”**: the standard and aggravating factors.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 254 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatoryFramingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatoryFramingCrime.lean --check-downstream` generated 24 candidates (23 valid, 1 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第254条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-retaliatory-framing.json`](../../../../data/semantic_coverage/criminal-retaliatory-framing.json).
