# Impersonation swindling: elements, two penalty tiers and heavier punishment for police impersonation under Criminal Law Art. 279

[中文](../../../topics/criminal/criminal-impersonation-swindling.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ImpersonationSwindlingCrime.lean) · [Mapping](../../mapping/criminal/criminal-impersonation-swindling.md)

Article 279 of the Criminal Law provides: falsely posing as personnel of a state organ to swindle — up to three years, criminal detention, public surveillance or deprivation of political rights; where the circumstances are serious — three to ten years. Falsely posing as people's police to swindle is punished more severely under the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 279; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment and discretion of “falsely poses as state organ personnel”, “swindles”, “serious circumstances”, “falsely poses as people's police” and “punished more severely”; the concurrence with fraud (Article 266); surrender, meritorious service, combined punishment.

## Boundaries proved by the model

- **Article 279(1) (elements)**: falsely poses as state organ personnel ∧ swindles → elements established.
- **Article 279(1) two penalty tiers**: elements established and circumstances not serious → basic tier; elements established and circumstances serious → aggravated tier; the tiers are mutually exclusive.
- **Fixed-term months**: basic tier 6–36 months; aggravated tier 36–120 months.
- **Article 279(2) (police impersonation, heavier punishment)**: falsely poses as people's police ∧ swindles → punished more severely under paragraph 1.

## Examples and boundaries

- Falsely poses as state organ personnel + swindles → established; either negated → negated; impersonation undetermined with swindling established → undetermined.
- Tier selection: circumstances negated → basic tier; circumstances established → aggravated tier; elements negated → neither tier applies.
- Month bounds: basic tier 5 negated, 6 and 36 established, 37 negated; aggravated tier 35 negated, 36 and 120 established, 121 negated.
- Falsely poses as people's police + swindles → heavier punishment established; either negated → negated.

## Questions for legal review

1. **“Falsely poses as state organ personnel”**: the scope of state organ personnel; the assessment of “falsely poses” (whether reliance is required).
2. **“Swindles”**: the assessment of the benefit obtained; the concurrence with fraud (Article 266).
3. **Paragraph 2**: the scope of “falsely poses as people's police” and the extent of heavier punishment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 279 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ImpersonationSwindlingCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ImpersonationSwindlingCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
