## Criminal Law Art. 252: infringing the freedom of correspondence

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 252: concealing, destroying or unlawfully opening another's letters, infringing the citizen's freedom of correspondence, under serious circumstances — up to one year of fixed-term imprisonment or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.CommunicationFreedomCrime` · namespace `CnLaw.Semantics.CriminalCommunicationFreedom`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 252 (elements) | (Conceals or destroys another's letters ∨ unlawfully opens another's letters) ∧ infringes the freedom of correspondence ∧ serious circumstances → elements established. | `art252_communication_freedom_elements_iff`, `art252_communication_freedom_elements_negated_iff`, `art252_communication_freedom_elements_edges` |
| Article 252 fixed-term bounds | Up to one year is 6 to 12 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art252_fixed_term_bounds_iff`, `art252_fixed_term_bounds_negated_iff`, `art252_fixed_term_bounds_edges` |

**Outside this module.** The scope of “letters”; the assessment of “concealing, destroying, unlawfully opening”, “infringing the freedom of correspondence” and “serious circumstances”; the boundary with the offence of privately opening, concealing or destroying mail or telegrams (Art. 253); surrender, meritorious service, combined punishment; criminal detention and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 252 are “(conceals or destroys letters ∨ unlawfully opens letters) ∧ infringes the freedom of correspondence ∧ serious circumstances”; fixed-term months follow Articles 45 and 99 (6–12). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CommunicationFreedomCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CommunicationFreedomCrime.lean --check-downstream` (24 candidates: 22 valid, 2 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第252条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-communication-freedom.json`](../../../../data/semantic_coverage/criminal-communication-freedom.json).
