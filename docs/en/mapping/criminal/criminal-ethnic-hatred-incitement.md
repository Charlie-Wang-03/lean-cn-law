## Criminal Law Art. 249: inciting ethnic hatred or ethnic discrimination

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 249: inciting ethnic hatred or ethnic discrimination, under serious circumstances — up to three years, criminal detention, public surveillance or deprivation of political rights; where the circumstances are especially serious — three to ten years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.EthnicHatredIncitementCrime` · namespace `CnLaw.Semantics.CriminalEthnicHatredIncitement`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 249 (elements) | (Incitement of ethnic hatred ∨ incitement of ethnic discrimination) ∧ serious circumstances → elements established. | `art249_ethnic_hatred_incitement_elements_iff`, `art249_ethnic_hatred_incitement_elements_negated_iff`, `art249_ethnic_hatred_incitement_elements_edges` |
| Article 249 two penalty tiers | Elements established and circumstances not especially serious → basic tier (up to three years, criminal detention, public surveillance or deprivation of political rights); elements established and circumstances especially serious → aggravated tier (three to ten years); the tiers are mutually exclusive. | `art249_penalty_tiers_iff`, `art249_penalty_tiers_negated_iff`, `art249_penalty_tiers_exclusive`, `art249_penalty_tiers_edges` |
| Article 249 basic-tier fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention, public surveillance and deprivation of political rights not modeled here. | `art249_basic_fixed_term_bounds_iff`, `art249_basic_fixed_term_bounds_negated_iff`, `art249_basic_fixed_term_bounds_edges` |
| Article 249 aggravated-tier fixed-term bounds | Three to ten years is 36 to 120 months (Article 99 inclusive). | `art249_aggravated_fixed_term_bounds_iff`, `art249_aggravated_fixed_term_bounds_negated_iff`, `art249_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “incitement of ethnic hatred”, “incitement of ethnic discrimination”, “serious circumstances” and “especially serious circumstances”; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 249 are “(incitement of ethnic hatred ∨ incitement of ethnic discrimination) ∧ serious circumstances”; the two penalty tiers are the basic tier and the aggravated tier for especially serious circumstances, mutually exclusive; fixed-term months follow Articles 45 and 99 (6–36 / 36–120). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EthnicHatredIncitementCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EthnicHatredIncitementCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第249条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-ethnic-hatred-incitement.json`](../../../../data/semantic_coverage/criminal-ethnic-hatred-incitement.json).
