# Three terrorism- and extremism-related offences: elements and penalty tiers under Criminal Law Arts. 120-3, 120-5 and 120-6

[中文](../../../topics/criminal/criminal-terrorism-advocacy-possession.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/TerrorismAdvocacyAndPossessionCrimes.lean) · [Mapping](../../mapping/criminal/criminal-terrorism-advocacy-possession.md)

Articles 120-3 (advocating terrorism or extremism / inciting terrorist activities), 120-5 (coercing others to wear or display advocacy clothing or symbols) and 120-6 (unlawfully possessing advocacy materials) of the Criminal Law are three terrorism- and extremism-related offences. This topic separates their elements, penalty tiers and fixed-term month bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 120-3, 120-5 and 120-6; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from other articles of the same chapter (Arts. 121–126, 129–132); no duplication.
- Not covered: the assessment of “terrorism/extremism”, “advocating”, “inciting”, “public place”, “clothing or symbols”, “knowingly” and “serious circumstances”; concurrence with the terrorist organization offence (Art. 120); surrender, meritorious service, combined punishment; additional punishments (fine, deprivation of political rights, confiscation) and criminal detention or public surveillance; and sentencing discretion.

## Boundaries proved by the model

- **Article 120-3 (elements, three alternative acts)**: makes or distributes advocacy items ∨ advocates by teaching or publishing ∨ incites terrorist activities → established.
- **Article 120-3 (two tiers)**: elements established without serious circumstances → up to five years, criminal detention, public surveillance or deprivation of political rights; with serious circumstances → five years or more; the tiers are mutually exclusive.
- **Article 120-5**: coerces others by violence or coercion ∧ in a public place ∧ wears or displays advocacy clothing or symbols → established; up to three years.
- **Article 120-6**: knows the material is terrorist/extremist advocacy material ∧ unlawfully possesses it ∧ serious circumstances → established; up to three years.
- **Fixed-term month bounds**: Article 120-3 basic 6–60 months, aggravated 60–180 months; Articles 120-5 and 120-6 6–36 months each.

## Examples and boundaries

- Article 120-3: any one of the three acts established → elements established; all three negated → negated; all undetermined with the rest established → undetermined; no serious circumstances → basic tier; serious → aggravated tier.
- Article 120-5: all three elements established → established; public-place element negated → negated.
- Article 120-6: all three elements established → established; “knowingly” negated → negated; serious circumstances undetermined → undetermined.
- Month bounds: Article 120-3 basic 5 negated, 6 and 60 established, 61 negated; aggravated 59 negated, 60 and 180 established, 181 negated; Articles 120-5 and 120-6: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **Definition of “terrorism/extremism”, “advocating”, “inciting”**: the boundary with academic discussion, religious expression, news reporting and other speech; the overlap of “making/distributing” and “teaching/publishing”.
2. **Assessment of “public place”, “clothing or symbols”, “knowingly”**: the scope of “others” in coercive wearing; proof and inference of “knowingly” in the possession offence.
3. **Concurrence and additional punishments**: concurrence with the terrorist organization offence (Art. 120); application of fines, deprivation of political rights and confiscation.

## Scope and verification

- Proofs establish logical consequences of the conditions in Articles 120-3, 120-5 and 120-6 on given facts; element and circumstance determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TerrorismAdvocacyAndPossessionCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TerrorismAdvocacyAndPossessionCrimes.lean --check-downstream` generated 24 candidates (21 valid, 3 invalid), killed 21/21 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第120条之三.md`, `第120条之五.md`, `第120条之六.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-terrorism-advocacy-possession.json`](../../../../data/semantic_coverage/criminal-terrorism-advocacy-possession.json).
