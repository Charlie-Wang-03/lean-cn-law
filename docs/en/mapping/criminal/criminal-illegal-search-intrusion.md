## Criminal Law Art. 245: unlawful search and unlawful intrusion into a residence

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 245: unlawfully searching a person's body or residence, or unlawfully intruding into another's residence — up to three years or criminal detention. Where a judicial officer abuses power to commit the preceding offence, a heavier punishment within the statutory range applies. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.IllegalSearchAndIntrusionCrime` · namespace `CnLaw.Semantics.CriminalIllegalSearchIntrusion`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 245(1) (elements, two alternative acts) | Unlawfully searches a person's body or residence ∨ unlawfully intrudes into another's residence → elements established; both failing defeats it. | `art245_illegal_search_or_intrusion_elements_iff`, `art245_illegal_search_or_intrusion_elements_negated_iff`, `art245_illegal_search_or_intrusion_elements_edges` |
| Article 245 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art245_fixed_term_bounds_iff`, `art245_fixed_term_bounds_negated_iff`, `art245_fixed_term_bounds_edges` |
| Article 245(2) (judicial officer abuse, heavier punishment) | Judicial officer ∧ abuses power ∧ commits the preceding offence → the paragraph 2 heavier-punishment condition holds. | `art245_judicial_officer_abuse_from_heavy_iff`, `art245_judicial_officer_abuse_from_heavy_negated_iff`, `art245_judicial_officer_abuse_from_heavy_edges` |

**Outside this module.** The scope of “unlawful search”, “unlawful intrusion”, “residence” and the meaning of “unlawful”; the assessment of “judicial officer” and “abuse of power”; the concrete degree of the heavier punishment; the boundary with related acts; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The two acts in Article 245(1) (unlawful search of a person's body or residence / unlawful intrusion into another's residence) are disjunctive; paragraph 2 sets the “judicial officer ∧ abuse of power ∧ commits the preceding offence” condition for a heavier punishment within the statutory range (still within up to three years or criminal detention). Fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalSearchAndIntrusionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalSearchAndIntrusionCrime.lean --check-downstream` (24 candidates: 23 valid, 1 invalid; killed 23/23, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第245条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-illegal-search-intrusion.json`](../../../../data/semantic_coverage/criminal-illegal-search-intrusion.json).
