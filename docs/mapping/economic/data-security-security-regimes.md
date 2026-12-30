## 数据安全法 · 第三章 数据安全制度（第 22–26 条）

[《中华人民共和国数据安全法》](https://www.npc.gov.cn/npc/c2/c30834/202106/t20210610_311888.html)（2021年6月10日通过，2021年9月1日起施行，`cn_05_061`）。
新模块 `CnLaw.Semantics.Economic.DataSecurity.SecurityRegimes`，定理前缀 `CnLaw.Semantics.Economic.DataSecurity.SecurityRegimes`。各事实分成立、否定、待定三种状态。

| 条款 | 可复核的判断 | 定理 |
| --- | --- | --- |
| 第22条 | 第22条：数据安全风险评估、报告、信息共享、监测预警机制。 国家建立数据安全风险评估、报告、信息共享、监测预警机制；属于四类机制之一即落入本条机制范围。 | `art22_risk_assessment_and_warning_mechanisms_mechanism_scope_iff`、`art22_risk_assessment_and_warning_mechanisms_mechanism_scope_negated_iff`、`art22_risk_assessment_and_warning_mechanisms_mechanism_scope_undetermined_iff` |
| 第23条 | 第23条：国家建立数据安全应急处置机制。 国家建立数据安全应急处置机制；属于该机制即落入本条的机制范围。 第23条：数据安全事件中主管部门的应急处置与警示义务。 发生数据安全事件，有关主管部门应当依法启动应急预案，采取应急处置措施，防止危害扩大，消除安全隐患，并及时向社会发布与公众有关的警示信息。事件发生且主管部门适格时义务成立；启动预案、应急处置、防止危害扩大并消除隐患、发布警示信息四项任一未履行时违反成立。 | `art23_emergency_response_mechanism_mechanism_scope_iff`、`art23_emergency_response_mechanism_mechanism_scope_negated_iff`、`art23_emergency_response_mechanism_mechanism_scope_undetermined_iff`、`art23_incident_response_duty_duty_iff`、`art23_incident_response_duty_duty_negated_iff`、`art23_incident_response_duty_duty_undetermined_iff`、`art23_incident_response_duty_violation_iff`、`art23_incident_response_duty_violation_negated_iff`、`art23_incident_response_duty_violation_undetermined_iff` |
| 第24条第1款 | 第24条第1款：数据安全审查制度的适用要件。 国家建立数据安全审查制度，对影响或者可能影响国家安全的数据处理活动进行国家安全审查；活动属于数据处理并且影响或可能影响国家安全时，安全审查适用。 | `art24_data_security_review_review_iff`、`art24_data_security_review_review_negated_iff`、`art24_data_security_review_review_undetermined_iff` |
| 第24条第2款 | 第24条第2款：安全审查决定的终局性。 依法作出的安全审查决定为最终决定；依法作出的审查决定具有终局性。 | `art24_review_decision_finality_finality_iff`、`art24_review_decision_finality_finality_negated_iff`、`art24_review_decision_finality_finality_undetermined_iff` |
| 第25条 | 第25条：数据出口管制的适用范围。 国家对与维护国家安全和利益、履行国际义务相关的属于管制物项的数据依法实施出口管制；数据属于管制物项且与国家安全利益或国际义务相关时，出口管制适用。 | `art25_data_export_control_export_control_iff`、`art25_data_export_control_export_control_negated_iff`、`art25_data_export_control_export_control_undetermined_iff` |
| 第26条 | 第26条：数据领域的对等措施授权。 任何国家或者地区在与数据和数据开发利用技术等有关的投资、贸易等方面对我国采取歧视性的禁止、限制或者其他类似措施的，我国可以根据实际情况对该国家或者地区采取对等措施；歧视性措施与相关领域同时成立时，采取对等措施的授权成立。 | `art26_reciprocal_measures_reciprocal_measures_iff`、`art26_reciprocal_measures_reciprocal_measures_negated_iff`、`art26_reciprocal_measures_reciprocal_measures_undetermined_iff` |

本模块覆盖风险评估与预警、应急处置与事件响应、数据安全审查、出口管制与对等措施；第21条由 `TieredLiability` 模块覆盖。

