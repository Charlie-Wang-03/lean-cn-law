## Criminal Law Art. 301: group promiscuity

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 301: engaging in a group promiscuous activity — the principal or a participant who has taken part several times is punished with up to five years, criminal detention or public surveillance. Luring a minor to join a group promiscuous activity is punished more severely under the preceding paragraph. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.GroupPromiscuityCrime` · namespace `CnLaw.Semantics.CriminalGroupPromiscuity`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 301(1) (elements) | Engages in a group promiscuous activity ∧ (principal ∨ repeated participant) → elements established. | `art301_group_promiscuity_elements_iff`, `art301_group_promiscuity_elements_negated_iff`, `art301_group_promiscuity_elements_edges` |
| Article 301(1) fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here. | `art301_fixed_term_bounds_iff`, `art301_fixed_term_bounds_negated_iff`, `art301_fixed_term_bounds_edges` |
| Article 301(2) (luring a minor, heavier punishment) | Lures a minor ∧ joins group promiscuous activity → punished more severely under paragraph 1. | `art301_luring_minor_aggravation_iff`, `art301_luring_minor_aggravation_negated_iff`, `art301_luring_minor_aggravation_edges` |

**Outside this module.** The assessment and discretion of “engaging in a group promiscuous activity”, “principal”, “repeated participant”, “lures a minor” and “punished more severely”; surrender, meritorious service, combined punishment — all determined by external norms or facts.

**Scope note.** The elements of Article 301(1) are “engages in a group promiscuous activity ∧ (principal ∨ repeated participant)”, with fixed-term months 6–60; paragraph 2 conditions heavier punishment under paragraph 1 on “lures a minor ∧ joins group promiscuous activity”. Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GroupPromiscuityCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/GroupPromiscuityCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第301条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-group-promiscuity.json`](../../../../data/semantic_coverage/criminal-group-promiscuity.json).
