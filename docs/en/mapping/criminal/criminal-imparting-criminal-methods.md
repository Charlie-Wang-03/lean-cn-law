## Criminal Law Art. 295: imparting criminal methods

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 295: imparting criminal methods — up to five years, criminal detention or public surveillance; where the circumstances are serious — five to ten years; where the circumstances are especially serious — ten years or more or life imprisonment. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ImpartingCriminalMethodsCrime` · namespace `CnLaw.Semantics.CriminalImpartingCriminalMethods`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 295 (elements) | Imparts ∧ criminal methods → elements established. | `art295_imparting_methods_elements_iff`, `art295_imparting_methods_elements_negated_iff`, `art295_imparting_methods_elements_edges` |
| Article 295 basic tier (conditions) | Elements established and neither serious nor especially serious circumstances → basic tier (up to five years, criminal detention or public surveillance). | `art295_basic_tier_iff`, `art295_basic_tier_negated_iff`, `art295_basic_tier_edges` |
| Article 295 serious-circumstances tier (conditions) | Elements established, serious circumstances established and especially serious circumstances negated → serious-circumstances tier (five to ten years). | `art295_serious_tier_iff`, `art295_serious_tier_negated_iff`, `art295_serious_tier_edges` |
| Article 295 especially-serious tier (conditions) | Elements established and especially serious circumstances → especially-serious tier (ten years or more or life imprisonment). | `art295_especially_serious_tier_iff`, `art295_especially_serious_tier_negated_iff`, `art295_especially_serious_tier_edges` |
| Article 295 tier exclusivity | The three tiers are pairwise mutually exclusive. | `art295_tiers_exclusive` |
| Article 295 basic-tier fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here. | `art295_basic_fixed_term_bounds_iff`, `art295_basic_fixed_term_bounds_negated_iff`, `art295_basic_fixed_term_bounds_edges` |
| Article 295 serious-circumstances tier fixed-term bounds | Five to ten years is 60 to 120 months (Article 99 inclusive). | `art295_serious_fixed_term_bounds_iff`, `art295_serious_fixed_term_bounds_negated_iff`, `art295_serious_fixed_term_bounds_edges` |
| Article 295 especially-serious tier fixed-term bounds | The fixed-term part is 120 to 180 months (Article 45 fifteen-year ceiling; Article 99 inclusive); life imprisonment not modeled here. | `art295_especially_serious_fixed_term_bounds_iff`, `art295_especially_serious_fixed_term_bounds_negated_iff`, `art295_especially_serious_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “imparts”, “criminal methods”, “serious circumstances” and “especially serious circumstances”; the application of life imprisonment; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 295 are “imparts ∧ criminal methods”; the three penalty tiers are layered by the seriousness of circumstances (basic / serious / especially serious), pairwise mutually exclusive; fixed-term months follow Articles 45 and 99 (6–60 / 60–120 / 120–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ImpartingCriminalMethodsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ImpartingCriminalMethodsCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第295条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-imparting-criminal-methods.json`](../../../../data/semantic_coverage/criminal-imparting-criminal-methods.json).
