## Criminal Law Art. 250: publishing works discriminating against or insulting ethnic minorities

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 250: publishing in a publication content that discriminates against or insults ethnic minorities, under vile circumstances and causing serious consequences — the persons directly responsible are punished with up to three years, criminal detention or public surveillance. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PublicationDiscriminationCrime` · namespace `CnLaw.Semantics.CriminalPublicationDiscrimination`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 250 (elements) | Publishes in a publication ∧ content discriminates against or insults ethnic minorities ∧ vile circumstances ∧ serious consequences ∧ directly responsible person → elements established. | `art250_publication_discrimination_elements_iff`, `art250_publication_discrimination_elements_negated_iff`, `art250_publication_discrimination_elements_edges` |
| Article 250 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here. | `art250_fixed_term_bounds_iff`, `art250_fixed_term_bounds_negated_iff`, `art250_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “publication”, “publishing”, “content that discriminates against or insults ethnic minorities”, “vile circumstances”, “serious consequences” and “directly responsible person”; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 250 are “publishes in a publication ∧ content discriminates against or insults ethnic minorities ∧ vile circumstances ∧ serious consequences ∧ directly responsible person”; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicationDiscriminationCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicationDiscriminationCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第250条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-publication-discrimination.json`](../../../../data/semantic_coverage/criminal-publication-discrimination.json).
