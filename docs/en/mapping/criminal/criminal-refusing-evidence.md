## Criminal Law Art. 311: refusing to provide evidence of espionage, terrorism or extremism crimes

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 311: knowingly, when a judicial organ investigates relevant circumstances or collects relevant evidence from the person, refusing to provide evidence of another person's espionage crime or terrorism or extremism crime, under serious circumstances — up to three years, criminal detention or public surveillance. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.RefusingEvidenceCrime` · namespace `CnLaw.Semantics.CriminalRefusingEvidence`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 311 (elements) | (Knows of another's espionage crime ∨ knows of another's terrorism or extremism crime) ∧ during a judicial organ's investigation of relevant circumstances or collection of relevant evidence ∧ refuses to provide ∧ serious circumstances → elements established. | `art311_refusing_evidence_elements_iff`, `art311_refusing_evidence_elements_negated_iff`, `art311_refusing_evidence_elements_edges` |
| Article 311 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here. | `art311_fixed_term_bounds_iff`, `art311_fixed_term_bounds_negated_iff`, `art311_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “knowingly”, “espionage crime”, “terrorism or extremism crime”, “judicial organ”, “investigates relevant circumstances or collects relevant evidence”, “refuses to provide” and “serious circumstances”; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 311 are “(knows of another's espionage crime ∨ knows of another's terrorism or extremism crime) ∧ during a judicial organ's investigation of relevant circumstances or collection of relevant evidence ∧ refuses to provide ∧ serious circumstances”; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RefusingEvidenceCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RefusingEvidenceCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第311条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-refusing-evidence.json`](../../../../data/semantic_coverage/criminal-refusing-evidence.json).
