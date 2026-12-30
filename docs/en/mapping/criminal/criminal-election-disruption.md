## Criminal Law Art. 256: disrupting elections

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 256: during elections of deputies to people's congresses at various levels or of state organ leading personnel, using violence, threat, deception, bribery, forged election documents, false reporting of votes or other means to disrupt the election or impede voters and deputies in freely exercising their right to vote and stand for election, under serious circumstances — up to three years, criminal detention or deprivation of political rights. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ElectionDisruptionCrime` · namespace `CnLaw.Semantics.CriminalElectionDisruption`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 256 (elements) | During elections of deputies or state organ leading personnel ∧ uses statutory means ∧ disrupts the election or impedes free exercise of the right to vote and stand for election ∧ serious circumstances → elements established. | `art256_election_disruption_elements_iff`, `art256_election_disruption_elements_negated_iff`, `art256_election_disruption_elements_edges` |
| Article 256 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and deprivation of political rights not modeled here. | `art256_fixed_term_bounds_iff`, `art256_fixed_term_bounds_negated_iff`, `art256_fixed_term_bounds_edges` |

**Outside this module.** The assessment of the means, the disruption or impediment, “serious circumstances”; surrender, meritorious service, combined punishment; criminal detention, deprivation of political rights and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 256 are “during the election ∧ statutory means ∧ disrupts the election or impedes free exercise of the right to vote and stand for election ∧ serious circumstances”; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ElectionDisruptionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ElectionDisruptionCrime.lean --check-downstream` (24 candidates: 22 valid, 2 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第256条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-election-disruption.json`](../../../../data/semantic_coverage/criminal-election-disruption.json).
