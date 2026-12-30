## Criminal Law Art. 258: bigamy

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 258: a person who, having a spouse, commits bigamy, or who knowingly marries a person who has a spouse — up to two years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.BigamyCrime` · namespace `CnLaw.Semantics.CriminalBigamy`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 258 (elements, two alternative branches) | (Has a spouse ∧ commits bigamy) ∨ (knowingly marries a person who has a spouse) → elements established. | `art258_bigamy_elements_iff`, `art258_bigamy_elements_negated_iff`, `art258_bigamy_elements_edges` |
| Article 258 fixed-term bounds | Up to two years is 6 to 24 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art258_fixed_term_bounds_iff`, `art258_fixed_term_bounds_negated_iff`, `art258_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “has a spouse”, “commits bigamy”, “knowingly”, “a person who has a spouse” and “marries”; the civil consequence of bigamy (invalidity of the marriage); surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 258 are “(has a spouse ∧ commits bigamy) ∨ (knowingly marries a person who has a spouse)”, alternative branches; fixed-term months follow Articles 45 and 99 (6–24). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BigamyCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BigamyCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第258条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-bigamy.json`](../../../../data/semantic_coverage/criminal-bigamy.json).
