# Limitation start for a general guarantor

Module `CnLaw.Semantics.CivilCommercial.Contracts.GuaranteeLimitationStart`, namespace `CnLaw.Semantics.Contracts.GuaranteeLimitationStart`. Source: Article 28 of the Supreme People's Court's [security interpretation](https://www.court.gov.cn/zixun/xiangqing/282721.html), Fa Shi [2020] No. 28, effective 1 January 2021. The source uses the registered corpus identity `civil_code_security_interp`; registration does not imply completed article-level verification.

`rulingRule` returns the date a qualifying ruling is served on the creditor; `yearRule` calculates the calendar anniversary if the legal year has elapsed, no qualifying ruling was made within that year, and the guarantor has not proved executable assets remain. `provisoRule` uses the date the creditor knew or should have known when timely proceedings and proof of the statutory proviso are established. `combined` retains all three outputs without resolving concurrence. `ruling_spec`, `year_spec`, and `proviso_spec` specify each component; `resolve_classification` lists the result forms. Unknown facts or missing or invalid dates cannot produce a definite date.

These are candidate dates, not findings of liability or expiry. The calendar calculation clamps the day to the end of the month; leap-day treatment, holidays, temporal applicability, and concurrence require independent legal review. The historical civil procedure cross-reference and current numbering also require verification. Facts and evidence are externally determined.

| Provision | Scope and limits | Theorems |
| --- | --- | --- |
| Article 28, paragraph 1, items 1–2, and paragraph 2 | The three candidate paths remain separate; unresolved facts or dates remain pending. | `ruling_spec`, `year_spec`, `proviso_spec` |
| Result forms | Excluded, pending, or a date; no liability finding follows. | `resolve_classification` |

`yearElapsed` is an externally determined status for expiry of the legal year, distinct from calendar anniversary arithmetic. Before expiry the anniversary path is excluded at that point in time; an undetermined expiry remains pending. Exclusion does not settle future eligibility. The arithmetic does not automatically apply holiday extensions or decide whether civil-law period rules govern this particular starting point.

`ruling_outcomes`, `year_outcomes`, and `proviso_outcomes` give fact-level necessary and sufficient conditions for excluded, pending, and each valid date at their respective combined outputs. Four source-locking theorems fix the interpretation's registered identity, adoption date, position and quotation; `combined_source_order` fixes the sequence after the opening paragraph. Independent evidence for the internal provision positions is still required.

| Verification | Theorems |
| --- | --- |
| Three-state factual conditions for each candidate | `ruling_outcomes`, `year_outcomes`, `proviso_outcomes` |
| Source quotations and ordering | `combined_source_locked`, `rulingRule_source_locked`, `yearRule_source_locked`, `provisoRule_source_locked`, `combined_source_order` |
