## Criminal Law Art. 316: escape from custody; seizing an escorted detainee

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 316: a prisoner, defendant or criminal suspect lawfully detained who escapes — up to five years or criminal detention. Seizing a prisoner, defendant or criminal suspect being escorted — three to seven years; where the circumstances are serious — seven years or more. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.EscapeAndSeizureCrime` · namespace `CnLaw.Semantics.CriminalEscapeAndSeizure`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 316(1) (escape elements) | Lawfully detained prisoner, defendant or criminal suspect ∧ escapes → elements established. | `art316_escape_elements_iff`, `art316_escape_elements_negated_iff`, `art316_escape_elements_edges` |
| Article 316(1) fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art316_escape_fixed_term_bounds_iff`, `art316_escape_fixed_term_bounds_negated_iff`, `art316_escape_fixed_term_bounds_edges` |
| Article 316(2) (seizure elements) | Seizes ∧ target is a prisoner, defendant or criminal suspect in transit under escort → elements established. | `art316_seizure_elements_iff`, `art316_seizure_elements_negated_iff`, `art316_seizure_elements_edges` |
| Article 316(2) two penalty tiers | Elements established and circumstances not serious → basic tier (three to seven years); elements established and circumstances serious → aggravated tier (seven years or more); the tiers are mutually exclusive. | `art316_seizure_penalty_tiers_iff`, `art316_seizure_penalty_tiers_negated_iff`, `art316_seizure_penalty_tiers_exclusive`, `art316_seizure_penalty_tiers_edges` |
| Article 316(2) basic-tier fixed-term bounds | Three to seven years is 36 to 84 months (Article 99 inclusive). | `art316_seizure_basic_fixed_term_bounds_iff`, `art316_seizure_basic_fixed_term_bounds_negated_iff`, `art316_seizure_basic_fixed_term_bounds_edges` |
| Article 316(2) aggravated-tier fixed-term bounds | Seven years or more is 84 to 180 months (Article 45 fifteen-year ceiling; Article 99 inclusive). | `art316_seizure_aggravated_fixed_term_bounds_iff`, `art316_seizure_aggravated_fixed_term_bounds_negated_iff`, `art316_seizure_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “lawfully detained”, “escapes”, “seizes”, “in transit under escort”, “prisoner, defendant or criminal suspect” and “serious circumstances”; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 316(1) are “lawfully detained prisoner, defendant or criminal suspect ∧ escapes”, with fixed-term months 6–60; paragraph 2 elements are “seizes ∧ target is a prisoner, defendant or criminal suspect in transit under escort”, with mutually exclusive basic (three to seven years) and aggravated (seven years or more) tiers; fixed-term months follow Articles 45 and 99 (36–84 / 84–180). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EscapeAndSeizureCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EscapeAndSeizureCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第316条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-escape-and-seizure.json`](../../../../data/semantic_coverage/criminal-escape-and-seizure.json).
