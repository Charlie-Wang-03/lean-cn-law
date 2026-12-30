## Data Security Law · Chapter 3 Data Security Regimes (Articles 22–26)

[Data Security Law of the People's Republic of China](https://www.npc.gov.cn/npc/c2/c30834/202106/t20210610_311888.html) (adopted 10 June 2021, effective 1 September 2021, `cn_05_061`).
New module `CnLaw.Semantics.Economic.DataSecurity.SecurityRegimes`, theorem prefix `CnLaw.Semantics.Economic.DataSecurity.SecurityRegimes`. Each fact has three states: established, negated and undetermined.

| Clause | Verifiable judgment | Theorems |
| --- | --- | --- |
| Article 22 | Mechanisms for data security risk assessment, reporting, information sharing, monitoring and early warning. | `art22_risk_assessment_and_warning_mechanisms_mechanism_scope_iff`、`art22_risk_assessment_and_warning_mechanisms_mechanism_scope_negated_iff`、`art22_risk_assessment_and_warning_mechanisms_mechanism_scope_undetermined_iff` |
| Article 23 | The State establishes a data security emergency response mechanism. Duty of competent authorities to activate emergency plans, respond, prevent harm, eliminate risks and issue warnings during incidents. | `art23_emergency_response_mechanism_mechanism_scope_iff`、`art23_emergency_response_mechanism_mechanism_scope_negated_iff`、`art23_emergency_response_mechanism_mechanism_scope_undetermined_iff`、`art23_incident_response_duty_duty_iff`、`art23_incident_response_duty_duty_negated_iff`、`art23_incident_response_duty_duty_undetermined_iff`、`art23_incident_response_duty_violation_iff`、`art23_incident_response_duty_violation_negated_iff`、`art23_incident_response_duty_violation_undetermined_iff` |
| Article 24(1) | Conditions for applying the data security review system to processing affecting national security. | `art24_data_security_review_review_iff`、`art24_data_security_review_review_negated_iff`、`art24_data_security_review_review_undetermined_iff` |
| Article 24(2) | Data security review decisions made in accordance with law are final. | `art24_review_decision_finality_finality_iff`、`art24_review_decision_finality_finality_negated_iff`、`art24_review_decision_finality_finality_undetermined_iff` |
| Article 25 | Scope of export control over data related to national security and interests. | `art25_data_export_control_export_control_iff`、`art25_data_export_control_export_control_negated_iff`、`art25_data_export_control_export_control_undetermined_iff` |
| Article 26 | Authorization of reciprocal measures against discriminatory foreign measures on data-related investment and trade. | `art26_reciprocal_measures_reciprocal_measures_iff`、`art26_reciprocal_measures_reciprocal_measures_negated_iff`、`art26_reciprocal_measures_reciprocal_measures_undetermined_iff` |

This module covers risk assessment and warning, emergency response and incident handling, data security review, export control and reciprocal measures; Article 21 is covered by the `TieredLiability` module.

