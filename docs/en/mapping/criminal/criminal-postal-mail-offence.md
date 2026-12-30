## Criminal Law Art. 253: privately opening, concealing or destroying mail or telegrams

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 253: a postal worker who privately opens, conceals or destroys mail or telegrams — up to two years or criminal detention. Committing the preceding offence and stealing property is convicted and punished under Article 264 with a heavier punishment. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PostalMailOffenceCrime` · namespace `CnLaw.Semantics.CriminalPostalMailOffence`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 253(1) (elements) | Postal worker ∧ privately opens, conceals or destroys mail or telegrams → elements established; any one failing defeats it. | `art253_postal_mail_offence_elements_iff`, `art253_postal_mail_offence_elements_negated_iff`, `art253_postal_mail_offence_elements_edges` |
| Article 253 fixed-term bounds | Up to two years is 6 to 24 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art253_fixed_term_bounds_iff`, `art253_fixed_term_bounds_negated_iff`, `art253_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “postal worker”, “privately opens”, “conceals, destroys”, “mail, telegrams”; the conversion clause in paragraph 2 (stealing property → Art. 264 with heavier punishment); surrender, meritorious service, combined punishment; criminal detention and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 253(1) are “postal worker ∧ privately opens, conceals or destroys mail or telegrams”; fixed-term months follow Articles 45 and 99 (6–24). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PostalMailOffenceCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PostalMailOffenceCrime.lean --check-downstream` (19 candidates: 19 valid, 0 invalid; killed 19/19, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第253条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-postal-mail-offence.json`](../../../../data/semantic_coverage/criminal-postal-mail-offence.json).
