## Criminal Law Art. 279: impersonation swindling

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 279: falsely posing as personnel of a state organ to swindle — up to three years, criminal detention, public surveillance or deprivation of political rights; where the circumstances are serious — three to ten years. Falsely posing as people's police to swindle is punished more severely under the preceding paragraph. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ImpersonationSwindlingCrime` · namespace `CnLaw.Semantics.CriminalImpersonationSwindling`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 279(1) (elements) | Falsely poses as state organ personnel ∧ swindles → elements established. | `art279_impersonation_swindling_elements_iff`, `art279_impersonation_swindling_elements_negated_iff`, `art279_impersonation_swindling_elements_edges` |
| Article 279(1) two penalty tiers | Elements established and circumstances not serious → basic tier (up to three years, criminal detention, public surveillance or deprivation of political rights); elements established and circumstances serious → aggravated tier (three to ten years); the tiers are mutually exclusive. | `art279_penalty_tiers_iff`, `art279_penalty_tiers_negated_iff`, `art279_penalty_tiers_exclusive`, `art279_penalty_tiers_edges` |
| Article 279(1) basic-tier fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention, public surveillance and deprivation of political rights not modeled here. | `art279_basic_fixed_term_bounds_iff`, `art279_basic_fixed_term_bounds_negated_iff`, `art279_basic_fixed_term_bounds_edges` |
| Article 279(1) aggravated-tier fixed-term bounds | Three to ten years is 36 to 120 months (Article 99 inclusive). | `art279_aggravated_fixed_term_bounds_iff`, `art279_aggravated_fixed_term_bounds_negated_iff`, `art279_aggravated_fixed_term_bounds_edges` |
| Article 279(2) (police impersonation, heavier punishment) | Falsely poses as people's police ∧ swindles → punished more severely under paragraph 1. | `art279_police_impersonation_aggravation_iff`, `art279_police_impersonation_aggravation_negated_iff`, `art279_police_impersonation_aggravation_edges` |

**Outside this module.** The assessment and discretion of “falsely poses as state organ personnel”, “swindles”, “serious circumstances”, “falsely poses as people's police” and “punished more severely”; the concurrence with fraud (Article 266); surrender, meritorious service, combined punishment — all determined by external norms or facts.

**Scope note.** The elements of Article 279(1) are “falsely poses as state organ personnel ∧ swindles”, with mutually exclusive basic and aggravated tiers; paragraph 2 conditions heavier punishment under paragraph 1 on “falsely poses as people's police ∧ swindles”; fixed-term months follow Articles 45 and 99 (6–36 / 36–120). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ImpersonationSwindlingCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ImpersonationSwindlingCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第279条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-impersonation-swindling.json`](../../../../data/semantic_coverage/criminal-impersonation-swindling.json).
