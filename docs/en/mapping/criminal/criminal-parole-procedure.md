## Criminal Law Arts. 80 and 82–84: life-sentence reduction start date, parole procedure, probation period and supervision duties

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 80 and 82–84: the fixed-term sentence substituted for life imprisonment runs from the date of the commutation ruling; parole follows the Article 79 procedure and no parole without statutory procedure; the parole probation period is the unserved fixed-term sentence or ten years for life imprisonment and runs from the parole date; parolees shall observe four specified duties.

Module `CnLaw.Semantics.Criminal.Sentencing.ParoleProcedure` · namespace `CnLaw.Semantics.CriminalParoleProcedure`. Complements `CommutationParole` (substantive commutation and parole conditions in Articles 78, 79 and 81) and `Recidivism` (time since successful expiry under Article 85, assuming no revocation under Article 86) without duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 80 | The fixed-term sentence substituted for life imprisonment runs from the date of the commutation ruling; the recorded start date must equal that date. | `art80_life_reduction_start_iff`, `art80_life_reduction_start_edges` |
| Article 82 | Parole follows the Article 79 procedure: the executing organ submits a recommendation to an intermediate or higher court, which forms a collegial panel and rules; no parole without statutory procedure. | `art82_parole_procedure_iff`, `art82_parole_procedure_negated_iff`, `art82_parole_procedure_edges` |
| Article 83(1) | For a fixed-term sentence, use the confirmed unserved months. If unknown, the caller records the uncertainty outside the function and postpones the call. Passing 0 returns 0 months. Life imprisonment gives ten years (120 months). | `parole_sentence_kinds_exact`, `art83_parole_term_fixed`, `art83_parole_term_life` |
| Article 83(2) | The parole probation period runs from the date of parole; the recorded start date must equal the parole date. | `art83_parole_start_iff`, `art83_parole_start_edges` |
| Article 84 | A parolee shall simultaneously observe four duties: comply with laws and regulations and accept supervision; report activities as required by the supervising organ; observe meeting rules; obtain approval before leaving the city/county or moving. | `art84_compliance_iff`, `art84_compliance_negated_iff`, `art84_compliance_edges` |

Articles 82 and 84 each test four facts. The result is affirmative exactly when all four are confirmed. A confirmed failure of any one item gives a negative result even if another is unknown. In all other cases the result remains undetermined.

**Outside this module.** Substantive commutation conditions (Article 78), substantive parole conditions (Article 81) and expiry of parole (Article 85) and revocation (Article 86); the specific recommending organ, jurisdiction of intermediate or higher courts, panel composition and hearing method; calculation of the unserved term; interaction of the ten-year life parole period with commutation; specific supervision rules, leave/move approval procedure, consequences of breach and individual discretion.

**Scope note.** Article 82 transposes only the procedural steps of Article 79 and does not merge Article 79's substantive commutation conditions or Article 81's substantive parole conditions into the procedure model; Article 83 limits original sentence kinds to fixed-term and life imprisonment with an enumeration mapping; Article 84 treats the four duties as a conjunction. None of these are stated as legislative defects.

**Verification.** `lake build CnLaw.Semantics.Criminal.Sentencing.ParoleProcedure`; `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module. `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/Sentencing/ParoleProcedure.lean --max-mutants-per-module 0 --check-downstream` The uncapped local run generated 28 candidates (0 invalid, 28 valid), killed 28 and left 0 survivors. `#print axioms` for its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/criminal_law_general.md`; national coverage entries are in [`data/semantic_coverage/criminal-parole-procedure.json`](../../../../data/semantic_coverage/criminal-parole-procedure.json).
