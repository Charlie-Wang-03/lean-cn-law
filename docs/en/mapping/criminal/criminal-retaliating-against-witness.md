## Criminal Law Art. 308: retaliating against a witness

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 308: retaliating against a witness — up to three years or criminal detention; serious circumstances — three to seven years. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatingAgainstWitnessCrime` · namespace `CnLaw.Semantics.CriminalRetaliatingAgainstWitness`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 308 (elements) | Witness ∧ retaliates against the witness → elements established; any one failing defeats it. | `art308_retaliating_against_witness_elements_iff`, `art308_retaliating_against_witness_elements_negated_iff`, `art308_retaliating_against_witness_elements_edges` |
| Article 308 (two penalty tiers) | Elements established without serious circumstances → up to three years or criminal detention; with serious circumstances → three to seven years; the tiers are mutually exclusive. | `art308_penalty_tiers_iff`, `art308_penalty_tiers_negated_iff`, `art308_penalty_tiers_exclusive`, `art308_penalty_tiers_edges` |
| Basic-tier fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive). | `art308_basic_fixed_term_bounds_iff`, `art308_basic_fixed_term_bounds_negated_iff`, `art308_basic_fixed_term_bounds_edges` |
| Aggravated-tier fixed-term bounds | Three to seven years is 36 to 84 months (inclusive). | `art308_aggravated_fixed_term_bounds_iff`, `art308_aggravated_fixed_term_bounds_negated_iff`, `art308_aggravated_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “witness”, “retaliation” and “serious circumstances”; surrender, meritorious service, combined punishment; criminal detention and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 308 are “witness ∧ retaliates against the witness”; the two tiers separated by “serious circumstances” are mutually exclusive; fixed-term months follow Articles 45 and 99 (6–36 / 36–84). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatingAgainstWitnessCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatingAgainstWitnessCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第308条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-retaliating-against-witness.json`](../../../../data/semantic_coverage/criminal-retaliating-against-witness.json).
