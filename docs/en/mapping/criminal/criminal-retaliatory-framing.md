## Criminal Law Art. 254: retaliatory framing

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 254: a state functionary who abuses power or uses public office for private gain to retaliate against or frame a complainant, petitioner, critic or informant — up to two years or criminal detention; serious circumstances — two to seven years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatoryFramingCrime` · namespace `CnLaw.Semantics.CriminalRetaliatoryFraming`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 254 (elements) | State functionary ∧ abuses power or uses public office for private gain ∧ retaliates against or frames a complainant, petitioner, critic or informant → elements established. | `art254_retaliatory_framing_elements_iff`, `art254_retaliatory_framing_elements_negated_iff`, `art254_retaliatory_framing_elements_edges` |
| Article 254 (two penalty tiers) | Elements established without serious circumstances → up to two years or criminal detention; with serious circumstances → two to seven years; the tiers are mutually exclusive. | `art254_penalty_tiers_iff`, `art254_penalty_tiers_negated_iff`, `art254_penalty_tiers_exclusive`, `art254_penalty_tiers_edges` |
| Basic-tier fixed-term bounds | Up to two years is 6 to 24 months (Article 45 six-month floor; Article 99 inclusive). | `art254_basic_fixed_term_bounds_iff`, `art254_basic_fixed_term_bounds_negated_iff`, `art254_basic_fixed_term_bounds_edges` |
| Aggravated-tier fixed-term bounds | Two to seven years is 24 to 84 months (inclusive). | `art254_aggravated_fixed_term_bounds_iff`, `art254_aggravated_fixed_term_bounds_negated_iff`, `art254_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “state functionary”, “abusing power or using public office for private gain”, “complainant, petitioner, critic, informant”, “retaliation or framing” and “serious circumstances”; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 254 are “state functionary ∧ abuses power or uses public office for private gain ∧ retaliates against or frames a complainant, petitioner, critic or informant”; the two tiers separated by “serious circumstances” are mutually exclusive; fixed-term months follow Articles 45 and 99 (6–24 / 24–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatoryFramingCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatoryFramingCrime.lean --check-downstream` (24 candidates: 23 valid, 1 invalid; killed 23/23, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第254条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-retaliatory-framing.json`](../../../../data/semantic_coverage/criminal-retaliatory-framing.json).
