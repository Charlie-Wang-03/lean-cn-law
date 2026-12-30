## 数据处理者未建立全流程安全管理制度、发现漏洞未立即补救、重要数据未定期风险评估、向外国执法机构提供数据未经批准，何时违法？

[《中华人民共和国数据安全法》](http://www.npc.gov.cn/npc/c30834/202106/7c9af12f51334a73b56d7938f99a788a.shtml)（cn_05_061）于 2021-06-10 通过，2021-09-01 起施行。本专题审查数据处理活动的数据安全管理制度、教育培训和技术措施义务，发现风险时的补救义务，发生数据安全事件时的处置、告知和报告义务，重要数据处理者的定期风险评估和报告报送义务，数据收集方式与目的范围限制，数据交易中介机构的来源说明、身份审核和记录留存义务，向外国司法或者执法机构提供境内数据的批准要件，以及国家机关对履职中知悉数据的保密义务。

模块 `CnLaw.Semantics.Economic.DataSecurity.ProtectionAndReporting`，命名空间 `CnLaw.Semantics.Economic.DataSecurity.ProtectionAndReporting`。

某公司开展数据处理活动但未建立全流程数据安全管理制度；其安全团队发现系统漏洞后未立即采取补救措施；某重要数据处理者未向主管部门报送年度风险评估报告；某数据交易中介机构未要求数据提供方说明数据来源；某境内企业应外国执法机构要求直接提供存储于境内的数据而未报请主管机关批准。各条义务的主体、触发事实与违反要件需要分别核对。

| 条款 | 事实如何影响结论 | 定理 |
|---|---|---|
| 第 27 条第 1 款 | 开展数据处理活动（`carriesOutDataProcessing`）时，建立健全全流程数据安全管理制度、组织实施数据安全教育培训并采取相应技术措施和其他必要措施的义务成立；义务成立而上述三项中任一项明确未履行的，违反成立；义务成立而三项均未明确否定且至少一项未定的，未定；未开展数据处理活动的，不设该义务。 | `art27_security_management_duty_iff`, `art27_security_management_duty_negated_iff`, `art27_security_management_duty_undetermined_iff`, `art27_security_management_violation_iff`, `art27_security_management_violation_negated_iff`, `art27_security_management_violation_undetermined_iff` |
| 第 29 条前段 | 发现数据安全缺陷、漏洞等风险（`riskDiscovered`）时，立即采取补救措施的义务成立；义务成立而补救措施被明确否定的，违反成立；义务成立而补救情况未定的，未定；发现风险被否定的，不设该义务。 | `art29_risk_remediation_duty_iff`, `art29_risk_remediation_duty_negated_iff`, `art29_risk_remediation_duty_undetermined_iff`, `art29_risk_remediation_violation_iff`, `art29_risk_remediation_violation_negated_iff`, `art29_risk_remediation_violation_undetermined_iff` |
| 第 29 条后段 | 发生数据安全事件（`incidentOccurred`）时，立即采取处置措施、按照规定及时告知用户并向有关主管部门报告的义务成立；义务成立而三项中任一项明确未履行的，违反成立；义务成立而三项均未明确否定且至少一项未定的，未定；未发生数据安全事件的，不设该义务。 | `art29_incident_duty_iff`, `art29_incident_duty_negated_iff`, `art29_incident_duty_undetermined_iff`, `art29_incident_violation_iff`, `art29_incident_violation_negated_iff`, `art29_incident_violation_undetermined_iff` |
| 第 30 条第 1 款 | 重要数据的处理者（`isImportantDataProcessor`）定期开展风险评估并向有关主管部门报送风险评估报告的义务成立；义务成立而未定期开展或者未报送任一明确的，违反成立；义务成立而两项均未明确否定且至少一项未定的，未定；非重要数据处理者的，不设该义务。 | `art30_risk_assessment_duty_iff`, `art30_risk_assessment_duty_negated_iff`, `art30_risk_assessment_duty_undetermined_iff`, `art30_risk_assessment_violation_iff`, `art30_risk_assessment_violation_negated_iff`, `art30_risk_assessment_violation_undetermined_iff` |
| 第 32 条第 1 款 | 收集数据（`collectedData`）且以窃取或者以其他非法方式获取数据（`byTheftOrOtherIllegalMeans`）的，违反禁止成立；收集数据或者非法方式任一被明确否定的，违反否定；无明确否定而仍有未核实项的，未定。 | `art32_unlawful_collection_iff`, `art32_unlawful_collection_negated_iff`, `art32_unlawful_collection_undetermined_iff`, `art32_unlawful_collection_boundaries`, `art32_unlawful_collection_unknown_boundaries` |
| 第 32 条第 2 款 | 法律、行政法规对收集、使用数据的目的、范围有规定（`legalPurposeScopeRestriction`）、存在收集或者使用行为（`collectedOrUsedData`）且超出规定目的和范围（`withinSpecifiedPurposeAndScope` 被否定）的，违反成立；规定不适用、无收集使用行为或者在目的和范围内的，违反否定。 | `art32_out_of_scope_iff`, `art32_out_of_scope_negated_iff`, `art32_out_of_scope_undetermined_iff`, `art32_out_of_scope_boundaries`, `art32_out_of_scope_unknown_boundaries` |
| 第 33 条 | 从事数据交易中介服务的机构提供服务（`providesDataTradingIntermediaryService`）时，要求数据提供方说明数据来源、审核交易双方身份并留存审核、交易记录的义务成立；义务成立而三项中任一项明确未履行的，违反成立；义务成立而三项均未明确否定且至少一项未定的，未定；未提供中介服务的，不设该义务。 | `art33_intermediary_duty_iff`, `art33_intermediary_duty_negated_iff`, `art33_intermediary_duty_undetermined_iff`, `art33_intermediary_violation_iff`, `art33_intermediary_violation_negated_iff`, `art33_intermediary_violation_undetermined_iff` |
| 第 36 条 | 提供数据的主体属于中华人民共和国境内的组织、个人（`domesticSubject`）、向外国司法或者执法机构提供存储于境内的数据（`providedDataToForeignAuthority`）且未经中华人民共和国主管机关批准（`approvedByChineseAuthority` 被否定）的，违反成立；主体不属于境内组织、个人、提供行为被否定或者已获批准的，违反否定；无明确否定而仍有未核实项的，未定。 | `art36_foreign_provision_iff`, `art36_foreign_provision_negated_iff`, `art36_foreign_provision_undetermined_iff`, `art36_foreign_provision_boundaries`, `art36_foreign_provision_unknown_boundaries` |
| 第 38 条（分号后） | 国家机关（见同条分号前半句主语）在履行职责中知悉相关数据（`learnedInDutyPerformance`）且泄露或者非法向他人提供（`disclosedOrIllegallyProvided`）的，违反禁止成立；知悉被否定或者不存在泄露、非法提供的，违反否定。设准原文取分号后的完整句子。 | `art38_disclosure_iff`, `art38_disclosure_negated_iff`, `art38_disclosure_undetermined_iff`, `art38_disclosure_boundaries`, `art38_disclosure_unknown_boundaries` |

第 27 条第 1 款第 2 句利用互联网等信息网络开展数据处理活动应当在网络安全等级保护制度基础上履行义务的规则、第 27 条第 2 款重要数据处理者明确数据安全负责人和管理机构的义务，不在本专题模型范围。第 30 条第 2 款风险评估报告应当包括的内容不在本专题模型范围。第 31 条重要数据出境安全管理（适用《中华人民共和国网络安全法》及其他管理办法）、第 35 条公安机关、国家安全机关调取数据的程序、第 38 条分号前半句国家机关为履行法定职责收集、使用数据应当在法定职责范围内依照法律、行政法规规定的条件和程序进行的要求，以及第 37 条、第 39 条至第 43 条政务数据安全、委托建设与维护、政务数据公开和开放的配套规则，不在本模型展开。

各项结论区分成立、不成立和待核。例如发生数据安全事件成立而是否立即处置待核、未及时告知用户明确否定时，违反义务仍可能成立；未开展数据处理活动的，第 27 条义务否定，即使相关制度、培训或技术措施情况待核也不产生违反义务；数据交易中介机构是否提供服务待核时，即使未留存记录，违反结论仍待核。

### 示例

- E1：`carriesOutDataProcessing = .established`，`establishedFullProcessSystem = .negated`，`organizedSecurityTraining = .established`，`tookTechnicalAndOtherMeasures = .established` ⇒ 第 27 条第 1 款违反成立。
- E2：`incidentOccurred = .established`，`immediateHandling = .established`，`timelyUserNotice = .negated`，`reportedToAuthority = .established` ⇒ 第 29 条后段违反成立。
- E3：`isImportantDataProcessor = .established`，`conductedPeriodicAssessment = .established`，`submittedAssessmentReport = .negated` ⇒ 第 30 条第 1 款违反成立。
- E4：`domesticSubject = .established`，`providedDataToForeignAuthority = .established`，`approvedByChineseAuthority = .negated` ⇒ 第 36 条违反成立。
- E5：`legalPurposeScopeRestriction = .established`，`collectedOrUsedData = .established`，`withinSpecifiedPurposeAndScope = .negated` ⇒ 第 32 条第 2 款违反成立。
- E6：`domesticSubject = .undetermined`，`providedDataToForeignAuthority = .established`，`approvedByChineseAuthority = .negated` ⇒ 第 36 条违反待核（主体是否属于境内组织、个人未核实）。
- E7：`learnedInDutyPerformance = .established`，`disclosedOrIllegallyProvided = .established` ⇒ 第 38 条违反成立。

### 反例

- S1：`riskDiscovered = .negated`，其余任取 ⇒ 第 29 条前段义务与违反均否定（未发现风险，不触发立即补救义务）。
- S2：`carriesOutDataProcessing = .established`，`establishedFullProcessSystem = .established`，`organizedSecurityTraining = .established`，`tookTechnicalAndOtherMeasures = .established` ⇒ 第 27 条第 1 款违反否定（三项均履行）。
- S3：`providesDataTradingIntermediaryService = .negated`，其余任取 ⇒ 第 33 条义务与违反均否定（未从事或者未提供中介服务）。
- S4：`domesticSubject = .established`，`providedDataToForeignAuthority = .established`，`approvedByChineseAuthority = .established` ⇒ 第 36 条违反否定（已经主管机关批准）。
- S5：`collectedData = .established`，`byTheftOrOtherIllegalMeans = .negated` ⇒ 第 32 条第 1 款违反否定（收集方式合法）。
- S6：`domesticSubject = .negated`，`providedDataToForeignAuthority = .established`，`approvedByChineseAuthority = .negated` ⇒ 第 36 条违反否定（提供主体不属于境内组织、个人）。
- S7：`providedDataToForeignAuthority = .negated`，`approvedByChineseAuthority = .negated`，`domesticSubject = .established` ⇒ 第 36 条违反否定（未向外国司法或者执法机构提供）。

三态说明：模型对每项事实取成立、否定、待核三值。当触发义务的事实被明确否定时（如未开展数据处理活动、未发现风险、未发生数据安全事件、非重要数据处理者、未提供中介服务），义务和违反均直接否定；当触发事实成立而部分履行要件待核且其余要件均未被明确否定时，违反结论待核；履行要件中任一项被明确否定且触发事实成立时，即使其他要件待核，违反也已经成立。
