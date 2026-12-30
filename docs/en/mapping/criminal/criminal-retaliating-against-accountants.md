## Criminal Law Art. 255: retaliating against accountants and statisticians

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 255: a leader of a company, enterprise, public institution, state organ or organization who retaliates against an accountant or statistician for lawfully performing duties or resisting violations of the Accounting Law or Statistics Law, under egregious circumstances — up to three years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatingAgainstAccountantsCrime` · namespace `CnLaw.Semantics.CriminalRetaliatingAgainstAccountants`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 255 (elements) | Leader of a company, enterprise, public institution, state organ or organization ∧ retaliates against an accountant or statistician for lawfully performing duties or resisting violations of the Accounting Law or Statistics Law ∧ egregious circumstances → elements established. | `art255_retaliating_against_accountants_elements_iff`, `art255_retaliating_against_accountants_elements_negated_iff`, `art255_retaliating_against_accountants_elements_edges` |
| Article 255 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art255_fixed_term_bounds_iff`, `art255_fixed_term_bounds_negated_iff`, `art255_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “leader of a company, enterprise, public institution, state organ or organization”, “lawfully performing duties or resisting violations of the Accounting Law or Statistics Law”, “accountant, statistician”, “retaliation” and “egregious circumstances”; surrender, meritorious service, combined punishment; criminal detention and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 255 are “unit leader ∧ retaliates against an accountant or statistician for lawfully performing duties or resisting violations of the Accounting Law or Statistics Law ∧ egregious circumstances”; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatingAgainstAccountantsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatingAgainstAccountantsCrime.lean --check-downstream` (23 candidates: 22 valid, 1 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第255条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-retaliating-against-accountants.json`](../../../../data/semantic_coverage/criminal-retaliating-against-accountants.json).
