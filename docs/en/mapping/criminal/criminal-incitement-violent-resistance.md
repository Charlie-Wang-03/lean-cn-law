## Criminal Law Art. 278: inciting violent resistance to the implementation of law

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 278: inciting the masses to violently resist the implementation of national laws or administrative regulations — up to three years, criminal detention, public surveillance or deprivation of political rights; where serious consequences are caused — three to seven years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.IncitementViolentResistanceCrime` · namespace `CnLaw.Semantics.CriminalIncitementViolentResistance`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 278 (elements) | Incites the masses ∧ violently resists the implementation of national laws or administrative regulations → elements established. | `art278_incitement_violent_resistance_elements_iff`, `art278_incitement_violent_resistance_elements_negated_iff`, `art278_incitement_violent_resistance_elements_edges` |
| Article 278 two penalty tiers | Elements established and no serious consequences → basic tier (up to three years, criminal detention, public surveillance or deprivation of political rights); elements established and serious consequences caused → aggravated tier (three to seven years); the tiers are mutually exclusive. | `art278_penalty_tiers_iff`, `art278_penalty_tiers_negated_iff`, `art278_penalty_tiers_exclusive`, `art278_penalty_tiers_edges` |
| Article 278 basic-tier fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention, public surveillance and deprivation of political rights not modeled here. | `art278_basic_fixed_term_bounds_iff`, `art278_basic_fixed_term_bounds_negated_iff`, `art278_basic_fixed_term_bounds_edges` |
| Article 278 aggravated-tier fixed-term bounds | Three to seven years is 36 to 84 months (Article 99 inclusive). | `art278_aggravated_fixed_term_bounds_iff`, `art278_aggravated_fixed_term_bounds_negated_iff`, `art278_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “incites the masses”, “violently resists the implementation of national laws or administrative regulations” and “serious consequences”; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 278 are “incites the masses ∧ violently resists the implementation of national laws or administrative regulations”; the two penalty tiers are the basic tier and the aggravated tier for serious consequences, mutually exclusive; fixed-term months follow Articles 45 and 99 (6–36 / 36–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IncitementViolentResistanceCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IncitementViolentResistanceCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第278条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-incitement-violent-resistance.json`](../../../../data/semantic_coverage/criminal-incitement-violent-resistance.json).
