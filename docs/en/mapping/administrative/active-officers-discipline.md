## When must post-grade benefits be determined after removal from office?

Module `CnLaw.Semantics.Administrative.ActiveOfficers.Discipline`, namespace `CnLaw.Semantics.Administrative.ActiveOfficers.Discipline`.

[Articles 34–36 of the PRC Law on Officers in Active Service](https://tyjrt.jl.gov.cn/gk/zcfg2022/zh_415516/202207/t20220712_8508043.html) (`cn_04_014`) follow the second amendment promulgated and effective on 2000-12-28 under [Presidential Order 43](https://zfgb.fujian.gov.cn//7308). Article 54 retains the original regulations’ effective date of 1989-01-01. The [temporary adjustment decision](https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3523309.html), effective 2017-01-01, covers grades, appointments and benefits among other matters. Check implementation rules and pilot scope separately before applying this edition.

Removal without a new appointment requires a determination of benefits by post grade even if criminal liability also arises. A completed determination clears the outstanding item while leaving the trigger intact. Demotion or rank reduction alone does not establish removal.

| Provision and projection | Test | Proof |
| --- | --- | --- |
| 34(1) `disciplineProjection` | A breach calls for discipline under Central Military Commission rules. Distinguish no sanction from uncertain compliance. | `discipline_status` |
| 34(1) `disciplineProjection` | A breach calls for discipline under Central Military Commission rules. Distinguish no sanction from uncertain compliance. | `discipline_gap_iff` |
| 34(1) `disciplineProjection` | A breach calls for discipline under Central Military Commission rules. Distinguish no sanction from uncertain compliance. | `missing_and_uncertain` |
| 34(1) `disciplineProjection` | A breach calls for discipline under Central Military Commission rules. Distinguish no sanction from uncertain compliance. | `discipline_binding_status` |
| 34(1) `disciplineProjection` | A breach calls for discipline under Central Military Commission rules. Distinguish no sanction from uncertain compliance. | `model_provisions` |
| 34(2) `kindsProjection` | Among single sanctions, only removal triggers Article 35; the residual category requires Commission rules. | `sole_sanction` |
| 35 `followUpProjection` | After removal, assess the basis for appointment or, without appointment, determine post-grade benefits. | `appointment_status` |
| 35 `followUpProjection` | After removal, assess the basis for appointment or, without appointment, determine post-grade benefits. | `grade_status` |
| 35 `followUpProjection` | After removal, assess the basis for appointment or, without appointment, determine post-grade benefits. | `removal_binding_status` |
| 35 `followUpProjection` | After removal, assess the basis for appointment or, without appointment, determine post-grade benefits. | `binding_sources` |
| 35 | The binding specifies established, negated and undetermined separately for appointment basis and grade treatment. | `removal_binding_assessment_complete` |
| 35 | Check whether the applicable appointment basis or benefits determination is missing. | `omission_iff` |
| 35 | Check whether the applicable appointment basis or benefits determination is missing. | `review_status` |
| 35 | Check whether the applicable appointment basis or benefits determination is missing. | `fulfilled_without_crime` |
| 35 | Keep removal and appointment facts within each alternative. An omission can be certain even when the applicable branch is uncertain. | `correlated_alternatives` |
| 35 | Keep removal and appointment facts within each alternative. An omission can be certain even when the applicable branch is uncertain. | `split_but_outstanding` |
| 36 `liabilityProjection` | Unlawful conduct must constitute a crime for criminal liability to arise. The Article 35 duty can arise at the same time. | `criminal_status` |
| 36 `liabilityProjection` | Unlawful conduct must constitute a crime for criminal liability to arise. The Article 35 duty can arise at the same time. | `concurrent_tracks` |
| 36 `liabilityProjection` | Unlawful conduct must constitute a crime for criminal liability to arise. The Article 35 duty can arise at the same time. | `crime_binding_status` |

The universal theorems `discipline_binding_status`, `removal_binding_status`, and `crime_binding_status` constrain the public binding outputs for disciplinary omissions, removal follow-up, and criminal liability. `model_provisions` fixes the law, edition and paragraph of all four sources; `binding_sources` checks the bindings against the corresponding models. Empty or conflicting alternatives remain undetermined.

Each `Record` describes one complete alternative for the same officer and time. An empty sanction list means confirmed absence of sanctions. Supply all compatible alternatives. With removal confirmed but appointment unresolved, include both possibilities. An empty list of alternatives or disagreement on the question leaves `review` undetermined. Article 35 specifies no number of days for the determination.

Run `python3 -B scripts/normverify_scaffold.py diagnose --law-id cn_04_014 --articles 34 35 36 --file CnLaw/Semantics/Administrative/ActiveOfficers/Discipline.lean` and check proofs with `lake env lean CnLaw/Semantics/Administrative/ActiveOfficers/Discipline.lean`. The model selects no sanction, post or benefit amount and decides no validity, delay, remedy or criminal charge.
