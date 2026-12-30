## Criminal Law Art. 332: impairing frontier health quarantine

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 332: violating the regulations on frontier health quarantine and causing the spread of a quarantinable infectious disease or a serious risk of such spread — up to three years or criminal detention, and/or a fine. Where a unit commits the offence of the preceding paragraph, the unit is fined and its directly responsible persons in charge and other directly responsible persons are punished under the preceding paragraph. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.FrontierHealthQuarantineCrime` · namespace `CnLaw.Semantics.CriminalFrontierHealthQuarantine`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 332(1) (elements) | Violates frontier health quarantine regulations ∧ (causes spread of a quarantinable infectious disease ∨ serious risk of such spread) → elements established. | `art332_frontier_quarantine_elements_iff`, `art332_frontier_quarantine_elements_negated_iff`, `art332_frontier_quarantine_elements_edges` |
| Article 332 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and fine not modeled here. | `art332_fixed_term_bounds_iff`, `art332_fixed_term_bounds_negated_iff`, `art332_fixed_term_bounds_edges` |
| Article 332(2) (unit crime) | Unit ∧ commits the paragraph 1 offence → the unit is fined and the directly responsible persons are punished under paragraph 1. | `art332_unit_crime_iff`, `art332_unit_crime_negated_iff`, `art332_unit_crime_edges` |

**Outside this module.** The assessment of “violates frontier health quarantine regulations”, “quarantinable infectious disease”, “spread”, “serious risk of spread”, “unit”, “directly responsible persons in charge and other directly responsible persons”; fine amounts; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 332(1) are “violates frontier health quarantine regulations ∧ (causes spread of a quarantinable infectious disease ∨ serious risk of such spread)”, fixed-term 6–36; paragraph 2 conditions unit liability on “unit ∧ commits the paragraph 1 offence”. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FrontierHealthQuarantineCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FrontierHealthQuarantineCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第332条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-frontier-health-quarantine.json`](../../../../data/semantic_coverage/criminal-frontier-health-quarantine.json).
