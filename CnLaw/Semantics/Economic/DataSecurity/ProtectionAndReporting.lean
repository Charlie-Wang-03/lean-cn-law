import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国数据安全法》：数据安全保护义务、风险处置、风险评估与提供限制

2021 年 6 月 10 日通过，2021 年 9 月 1 日施行。全国库经济法 `cn_05_061`。

第 27 条第 1 款数据处理活动全流程数据安全管理制度、教育培训与技术措施义务；
第 29 条发现数据安全缺陷、漏洞等风险立即补救义务与发生数据安全事件立即处置、及时告知用户并报告主管部门义务；
第 30 条重要数据处理者定期风险评估并报送风险评估报告义务；
第 32 条第 1 款不得窃取或者以其他非法方式获取数据，第 32 条第 2 款法律、行政法规有规定时在目的和范围内收集、使用数据；
第 33 条数据交易中介机构要求说明数据来源、审核双方身份并留存记录义务；
第 36 条非经主管机关批准不得向外国司法或者执法机构提供境内存储的数据；
第 38 条国家机关对履职中知悉数据的保密义务。
-/

namespace CnLaw.Semantics.Economic.DataSecurity.ProtectionAndReporting
open CnLaw CnLaw.Organization

/-- 第27条第1款：开展数据处理活动应当建立健全全流程数据安全管理制度，组织开展数据安全教育培训，采取相应的技术措施和其他必要措施，保障数据安全。 -/
@[legal_model] structure Art27SecurityManagementOutcome where
  /-- 开展数据处理活动时，全流程数据安全管理制度、数据安全教育培训及相应技术措施和其他必要措施义务成立 -/
  dutyApplies : FactStatus
  /-- 未建立健全全流程数据安全管理制度、未组织开展数据安全教育培训或者未采取相应的技术措施和其他必要措施 -/
  violated : FactStatus

@[legal_model] def art27SecurityManagementDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art27SecurityManagementOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 27 "1"
        "开展数据处理活动应当依照法律、法规的规定，建立健全全流程数据安全管理制度，组织开展数据安全教育培训，采取相应的技术措施和其他必要措施，保障数据安全。"
     methods := [.literal]
     conclusion := "开展数据处理活动（`carriesOutDataProcessing`）时，建立健全全流程数据安全管理制度（`establishedFullProcessSystem`）、组织开展数据安全教育培训（`organizedSecurityTraining`）并采取相应技术措施和其他必要措施（`tookTechnicalAndOtherMeasures`）的义务（`dutyApplies`）成立；义务成立而上述三项中任一项未履行的，违反（`violated`）成立；义务成立而三项均未明确否定且至少一项未定的，未定；未开展数据处理活动的，本模型不设该义务。"
     scopeNote := "只核第27条第1款数据处理活动全流程数据安全管理制度、数据安全教育培训以及相应技术措施和其他必要措施义务。同款第2句利用互联网等信息网络开展数据处理活动应当在网络安全等级保护制度基础上履行义务的规则，以及第27条第2款重要数据处理者明确数据安全负责人和管理机构的义务，不在本专题模型范围。三项履行情况均作为外部事实提供，不审查制度内容、培训课时或者技术措施的具体标准。"
     externalFacts := [
       "是否开展数据处理活动（`carriesOutDataProcessing`）",
       "是否建立健全全流程数据安全管理制度（`establishedFullProcessSystem`）",
       "是否组织开展数据安全教育培训（`organizedSecurityTraining`）",
       "是否采取相应的技术措施和其他必要措施（`tookTechnicalAndOtherMeasures`）"
     ] },
   fun carriesOutDataProcessing establishedFullProcessSystem organizedSecurityTraining tookTechnicalAndOtherMeasures =>
     let duty := carriesOutDataProcessing
     { dutyApplies := duty
       violated := duty.and (establishedFullProcessSystem.and (organizedSecurityTraining.and tookTechnicalAndOtherMeasures)).not }⟩

-- `carriesOutDataProcessing`：开展数据处理活动
-- `establishedFullProcessSystem`：建立健全全流程数据安全管理制度
-- `organizedSecurityTraining`：组织开展数据安全教育培训
-- `tookTechnicalAndOtherMeasures`：采取相应的技术措施和其他必要措施

theorem art27_security_management_duty_iff (a b c d : FactStatus) :
    (art27SecurityManagementDuty.expected a b c d).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art27_security_management_duty_negated_iff (a b c d : FactStatus) :
    (art27SecurityManagementDuty.expected a b c d).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art27_security_management_duty_undetermined_iff (a b c d : FactStatus) :
    (art27SecurityManagementDuty.expected a b c d).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art27_security_management_violation_iff (a b c d : FactStatus) :
    (art27SecurityManagementDuty.expected a b c d).violated = .established ↔
      a = .established ∧ (b = .negated ∨ c = .negated ∨ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art27_security_management_violation_negated_iff (a b c d : FactStatus) :
    (art27SecurityManagementDuty.expected a b c d).violated = .negated ↔
      a = .negated ∨ (b = .established ∧ c = .established ∧ d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art27_security_management_violation_undetermined_iff (a b c d : FactStatus) :
    (art27SecurityManagementDuty.expected a b c d).violated = .undetermined ↔
      ¬ (a = .established ∧ (b = .negated ∨ c = .negated ∨ d = .negated)) ∧
        ¬ (a = .negated ∨ (b = .established ∧ c = .established ∧ d = .established)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第29条：开展数据处理活动应当加强风险监测，发现数据安全缺陷、漏洞等风险时，应当立即采取补救措施。 -/
@[legal_model] structure Art29RiskRemediationOutcome where
  /-- 发现数据安全缺陷、漏洞等风险时，立即采取补救措施的义务成立 -/
  dutyApplies : FactStatus
  /-- 发现数据安全缺陷、漏洞等风险而未立即采取补救措施 -/
  violated : FactStatus

@[legal_model] def art29RiskRemediationDuty :
    LegalModel (FactStatus → FactStatus → Art29RiskRemediationOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 29 "1"
        "开展数据处理活动应当加强风险监测，发现数据安全缺陷、漏洞等风险时，应当立即采取补救措施；发生数据安全事件时，应当立即采取处置措施，按照规定及时告知用户并向有关主管部门报告。"
     methods := [.literal]
     conclusion := "发现数据安全缺陷、漏洞等风险（`riskDiscovered`）时，立即采取补救措施（`immediateRemediation`）的义务（`dutyApplies`）成立；义务成立而未立即采取补救措施的，违反（`violated`）成立；义务成立而补救措施情况未定的，未定。"
     scopeNote := "只核第29条前段发现数据安全缺陷、漏洞等风险时应当立即采取补救措施的义务。第29条后段发生数据安全事件时立即处置、及时告知用户并向有关主管部门报告的义务另设模型。`riskDiscovered` 记录是否发现数据安全缺陷、漏洞等风险；是否立即、补救措施是否充分作为外部事实提供。"
     externalFacts := [
       "是否发现数据安全缺陷、漏洞等风险（`riskDiscovered`）",
       "发现风险后是否立即采取补救措施（`immediateRemediation`）"
     ] },
   fun riskDiscovered immediateRemediation =>
     let duty := riskDiscovered
     { dutyApplies := duty
       violated := duty.and immediateRemediation.not }⟩

-- `riskDiscovered`：发现数据安全缺陷、漏洞等风险
-- `immediateRemediation`：立即采取补救措施

theorem art29_risk_remediation_duty_iff (a b : FactStatus) :
    (art29RiskRemediationDuty.expected a b).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> decide

theorem art29_risk_remediation_duty_negated_iff (a b : FactStatus) :
    (art29RiskRemediationDuty.expected a b).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> decide

theorem art29_risk_remediation_duty_undetermined_iff (a b : FactStatus) :
    (art29RiskRemediationDuty.expected a b).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art29_risk_remediation_violation_iff (a b : FactStatus) :
    (art29RiskRemediationDuty.expected a b).violated = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem art29_risk_remediation_violation_negated_iff (a b : FactStatus) :
    (art29RiskRemediationDuty.expected a b).violated = .negated ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem art29_risk_remediation_violation_undetermined_iff (a b : FactStatus) :
    (art29RiskRemediationDuty.expected a b).violated = .undetermined ↔
      (a = .undetermined ∧ b ≠ .established) ∨ (a ≠ .negated ∧ b = .undetermined) := by
  cases a <;> cases b <;> decide

/-- 第29条：发生数据安全事件时，应当立即采取处置措施，按照规定及时告知用户并向有关主管部门报告。 -/
@[legal_model] structure Art29IncidentReportOutcome where
  /-- 发生数据安全事件时，立即处置、及时告知用户并向有关主管部门报告的义务成立 -/
  dutyApplies : FactStatus
  /-- 未立即采取处置措施、未及时告知用户或者未向有关主管部门报告 -/
  violated : FactStatus

@[legal_model] def art29IncidentHandlingAndReportingDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art29IncidentReportOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 29 "1"
        "发生数据安全事件时，应当立即采取处置措施，按照规定及时告知用户并向有关主管部门报告。"
     methods := [.literal]
     conclusion := "发生数据安全事件（`incidentOccurred`）时，立即采取处置措施（`immediateHandling`）、按照规定及时告知用户（`timelyUserNotice`）并向有关主管部门报告（`reportedToAuthority`）的义务（`dutyApplies`）成立；义务成立而上述三项中任一项未履行的，违反（`violated`）成立；义务成立而三项均未明确否定且至少一项未定的，未定；未发生数据安全事件的，本模型不设该义务。"
     scopeNote := "只核第29条后段发生数据安全事件时立即采取处置措施、按照规定及时告知用户并向有关主管部门报告的义务。第29条前段发现风险时立即采取补救措施的义务另设模型。`incidentOccurred` 记录是否发生数据安全事件；是否立即、是否按照规定及时、报告内容是否完整作为外部事实提供。"
     externalFacts := [
       "是否发生数据安全事件（`incidentOccurred`）",
       "是否立即采取处置措施（`immediateHandling`）",
       "是否按照规定及时告知用户（`timelyUserNotice`）",
       "是否向有关主管部门报告（`reportedToAuthority`）"
     ] },
   fun incidentOccurred immediateHandling timelyUserNotice reportedToAuthority =>
     let duty := incidentOccurred
     { dutyApplies := duty
       violated := duty.and (immediateHandling.and (timelyUserNotice.and reportedToAuthority)).not }⟩

-- `incidentOccurred`：发生数据安全事件
-- `immediateHandling`：立即采取处置措施
-- `timelyUserNotice`：按照规定及时告知用户
-- `reportedToAuthority`：向有关主管部门报告

theorem art29_incident_duty_iff (a b c d : FactStatus) :
    (art29IncidentHandlingAndReportingDuty.expected a b c d).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art29_incident_duty_negated_iff (a b c d : FactStatus) :
    (art29IncidentHandlingAndReportingDuty.expected a b c d).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art29_incident_duty_undetermined_iff (a b c d : FactStatus) :
    (art29IncidentHandlingAndReportingDuty.expected a b c d).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art29_incident_violation_iff (a b c d : FactStatus) :
    (art29IncidentHandlingAndReportingDuty.expected a b c d).violated = .established ↔
      a = .established ∧ (b = .negated ∨ c = .negated ∨ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art29_incident_violation_negated_iff (a b c d : FactStatus) :
    (art29IncidentHandlingAndReportingDuty.expected a b c d).violated = .negated ↔
      a = .negated ∨ (b = .established ∧ c = .established ∧ d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art29_incident_violation_undetermined_iff (a b c d : FactStatus) :
    (art29IncidentHandlingAndReportingDuty.expected a b c d).violated = .undetermined ↔
      ¬ (a = .established ∧ (b = .negated ∨ c = .negated ∨ d = .negated)) ∧
        ¬ (a = .negated ∨ (b = .established ∧ c = .established ∧ d = .established)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第30条第1款：重要数据的处理者应当按照规定对其数据处理活动定期开展风险评估，并向有关主管部门报送风险评估报告。 -/
@[legal_model] structure Art30RiskAssessmentOutcome where
  /-- 重要数据处理者定期开展风险评估并报送风险评估报告的义务成立 -/
  dutyApplies : FactStatus
  /-- 重要数据处理者未定期开展风险评估或者未报送风险评估报告 -/
  violated : FactStatus

@[legal_model] def art30RiskAssessmentDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → Art30RiskAssessmentOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 30 "1"
        "重要数据的处理者应当按照规定对其数据处理活动定期开展风险评估，并向有关主管部门报送风险评估报告。"
     methods := [.literal]
     conclusion := "作为重要数据的处理者（`isImportantDataProcessor`）时，按照规定定期开展风险评估（`conductedPeriodicAssessment`）并向有关主管部门报送风险评估报告（`submittedAssessmentReport`）的义务（`dutyApplies`）成立；义务成立而上述两项中任一项未履行的，违反（`violated`）成立；义务成立而两项均未明确否定且至少一项未定的，未定；非重要数据处理者的，本模型不设该义务。"
     scopeNote := "只核第30条第1款重要数据处理者定期开展风险评估并向有关主管部门报送风险评估报告的义务。第30条第2款风险评估报告应当包括的内容不在本专题模型范围。是否属于重要数据的处理者、是否按照规定定期开展、报告是否报送均作为外部事实提供。"
     externalFacts := [
       "是否属于重要数据的处理者（`isImportantDataProcessor`）",
       "是否按照规定定期开展风险评估（`conductedPeriodicAssessment`）",
       "是否向有关主管部门报送风险评估报告（`submittedAssessmentReport`）"
     ] },
   fun isImportantDataProcessor conductedPeriodicAssessment submittedAssessmentReport =>
     let duty := isImportantDataProcessor
     { dutyApplies := duty
       violated := duty.and (conductedPeriodicAssessment.and submittedAssessmentReport).not }⟩

-- `isImportantDataProcessor`：属于重要数据的处理者
-- `conductedPeriodicAssessment`：按照规定定期开展风险评估
-- `submittedAssessmentReport`：向有关主管部门报送风险评估报告

theorem art30_risk_assessment_duty_iff (a b c : FactStatus) :
    (art30RiskAssessmentDuty.expected a b c).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem art30_risk_assessment_duty_negated_iff (a b c : FactStatus) :
    (art30RiskAssessmentDuty.expected a b c).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem art30_risk_assessment_duty_undetermined_iff (a b c : FactStatus) :
    (art30RiskAssessmentDuty.expected a b c).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> decide

theorem art30_risk_assessment_violation_iff (a b c : FactStatus) :
    (art30RiskAssessmentDuty.expected a b c).violated = .established ↔
      a = .established ∧ (b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art30_risk_assessment_violation_negated_iff (a b c : FactStatus) :
    (art30RiskAssessmentDuty.expected a b c).violated = .negated ↔
      a = .negated ∨ (b = .established ∧ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art30_risk_assessment_violation_undetermined_iff (a b c : FactStatus) :
    (art30RiskAssessmentDuty.expected a b c).violated = .undetermined ↔
      (a = .undetermined ∧ ¬ (b = .established ∧ c = .established)) ∨
        (a ≠ .negated ∧ ((b = .undetermined ∧ c ≠ .negated) ∨ (b ≠ .negated ∧ c = .undetermined))) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第32条第1款：任何组织、个人收集数据，应当采取合法、正当的方式，不得窃取或者以其他非法方式获取数据。 -/
@[legal_model] def art32UnlawfulCollection :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 32 "1"
        "任何组织、个人收集数据，应当采取合法、正当的方式，不得窃取或者以其他非法方式获取数据。"
     methods := [.literal]
     conclusion := "收集数据（`collectedData` 确认）且以窃取或者以其他非法方式获取数据（`byTheftOrOtherIllegalMeans` 确认）时，违反第32条第1款禁止成立；收集数据被明确否定或者获取方式明确合法时，违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第32条第1款收集数据不得窃取或者以其他非法方式获取数据的禁止。第32条第2款法律、行政法规对收集、使用数据的目的、范围有规定时应当在目的和范围内收集、使用的规则另设模型。方式是否合法、是否属于窃取或者以其他非法方式由适用者作为外部事实认定。"
     externalFacts := [
       "是否收集数据（`collectedData`）",
       "是否以窃取或者以其他非法方式获取数据（`byTheftOrOtherIllegalMeans`）"
     ] },
   fun collectedData byTheftOrOtherIllegalMeans =>
     collectedData.and byTheftOrOtherIllegalMeans⟩

-- `collectedData`：收集数据
-- `byTheftOrOtherIllegalMeans`：以窃取或者以其他非法方式获取数据

theorem art32_unlawful_collection_iff (a b : FactStatus) :
    art32UnlawfulCollection.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem art32_unlawful_collection_negated_iff (a b : FactStatus) :
    art32UnlawfulCollection.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem art32_unlawful_collection_undetermined_iff (a b : FactStatus) :
    art32UnlawfulCollection.expected a b = .undetermined ↔
      (a = .undetermined ∧ b ≠ .negated) ∨ (a ≠ .negated ∧ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art32_unlawful_collection_boundaries :
    art32UnlawfulCollection.expected .established .established = .established ∧
      art32UnlawfulCollection.expected .established .negated = .negated ∧
      art32UnlawfulCollection.expected .negated .established = .negated ∧
      art32UnlawfulCollection.expected .negated .negated = .negated := by
  decide

theorem art32_unlawful_collection_unknown_boundaries :
    art32UnlawfulCollection.expected .undetermined .established = .undetermined ∧
      art32UnlawfulCollection.expected .established .undetermined = .undetermined ∧
      art32UnlawfulCollection.expected .undetermined .negated = .negated ∧
      art32UnlawfulCollection.expected .negated .undetermined = .negated := by
  decide

/-- 第32条第2款：法律、行政法规对收集、使用数据的目的、范围有规定的，应当在法律、行政法规规定的目的和范围内收集、使用数据。 -/
@[legal_model] def art32OutOfScopeCollection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 32 "2"
        "法律、行政法规对收集、使用数据的目的、范围有规定的，应当在法律、行政法规规定的目的和范围内收集、使用数据。"
     methods := [.literal]
     conclusion := "法律、行政法规对收集、使用数据的目的、范围有规定（`legalPurposeScopeRestriction` 确认）、存在收集或者使用数据的行为（`collectedOrUsedData` 确认），且超出法律、行政法规规定的目的和范围（`withinSpecifiedPurposeAndScope` 明确否定）时，违反第32条第2款成立；规定不适用、收集使用行为被明确否定或者收集使用在目的和范围内时，违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第32条第2款法律、行政法规对收集、使用数据的目的、范围有规定时应当在规定目的和范围内收集、使用的义务。第32条第1款不得以窃取或者其他非法方式获取数据的禁止另设模型。法律、行政法规是否设有目的范围规定以及是否在范围内作为外部事实提供。"
     externalFacts := [
       "法律、行政法规对收集、使用数据的目的、范围是否有规定（`legalPurposeScopeRestriction`）",
       "是否存在收集或者使用数据的行为（`collectedOrUsedData`）",
       "收集、使用数据是否在法律、行政法规规定的目的和范围内（`withinSpecifiedPurposeAndScope`）"
     ] },
   fun legalPurposeScopeRestriction collectedOrUsedData withinSpecifiedPurposeAndScope =>
     (legalPurposeScopeRestriction.and collectedOrUsedData).and withinSpecifiedPurposeAndScope.not⟩

-- `legalPurposeScopeRestriction`：法律、行政法规对收集、使用数据的目的、范围有规定
-- `collectedOrUsedData`：收集或者使用数据
-- `withinSpecifiedPurposeAndScope`：在法律、行政法规规定的目的和范围内收集、使用数据

theorem art32_out_of_scope_iff (a b c : FactStatus) :
    art32OutOfScopeCollection.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem art32_out_of_scope_negated_iff (a b c : FactStatus) :
    art32OutOfScopeCollection.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem art32_out_of_scope_undetermined_iff (a b c : FactStatus) :
    art32OutOfScopeCollection.expected a b c = .undetermined ↔
      ¬ (a = .established ∧ b = .established ∧ c = .negated) ∧
        ¬ (a = .negated ∨ b = .negated ∨ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art32_out_of_scope_boundaries :
    art32OutOfScopeCollection.expected .established .established .negated = .established ∧
      art32OutOfScopeCollection.expected .established .established .established = .negated ∧
      art32OutOfScopeCollection.expected .negated .established .negated = .negated ∧
      art32OutOfScopeCollection.expected .established .negated .negated = .negated := by
  decide

theorem art32_out_of_scope_unknown_boundaries :
    art32OutOfScopeCollection.expected .undetermined .established .negated = .undetermined ∧
      art32OutOfScopeCollection.expected .established .established .undetermined = .undetermined ∧
      art32OutOfScopeCollection.expected .undetermined .established .established = .negated ∧
      art32OutOfScopeCollection.expected .negated .established .undetermined = .negated := by
  decide

/-- 第33条：从事数据交易中介服务的机构提供服务，应当要求数据提供方说明数据来源，审核交易双方的身份，并留存审核、交易记录。 -/
@[legal_model] structure Art33IntermediaryServiceOutcome where
  /-- 数据交易中介服务机构提供服务时，要求说明数据来源、审核双方身份并留存记录义务成立 -/
  dutyApplies : FactStatus
  /-- 未要求数据提供方说明数据来源、未审核交易双方身份或者未留存审核、交易记录 -/
  violated : FactStatus

@[legal_model] def art33IntermediaryServiceDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art33IntermediaryServiceOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 33 "1"
        "从事数据交易中介服务的机构提供服务，应当要求数据提供方说明数据来源，审核交易双方的身份，并留存审核、交易记录。"
     methods := [.literal]
     conclusion := "从事数据交易中介服务的机构提供服务（`providesDataTradingIntermediaryService`）时，要求数据提供方说明数据来源（`requiredSourceExplanation`）、审核交易双方身份（`verifiedBothPartiesIdentity`）并留存审核、交易记录（`retainedReviewAndTransactionRecords`）的义务（`dutyApplies`）成立；义务成立而上述三项中任一项未履行的，违反（`violated`）成立；义务成立而三项均未明确否定且至少一项未定的，未定；未提供中介服务的，本模型不设该义务。"
     scopeNote := "只核第33条数据交易中介服务机构提供服务时要求说明数据来源、审核交易双方身份并留存审核、交易记录的义务。是否属于数据交易中介服务机构、是否要求说明、是否审核、是否留存记录均作为外部事实提供，不审查记录保存期限或者审核标准。"
     externalFacts := [
       "是否从事数据交易中介服务并对外提供服务（`providesDataTradingIntermediaryService`）",
       "是否要求数据提供方说明数据来源（`requiredSourceExplanation`）",
       "是否审核交易双方的身份（`verifiedBothPartiesIdentity`）",
       "是否留存审核、交易记录（`retainedReviewAndTransactionRecords`）"
     ] },
   fun providesDataTradingIntermediaryService requiredSourceExplanation verifiedBothPartiesIdentity retainedReviewAndTransactionRecords =>
     let duty := providesDataTradingIntermediaryService
     { dutyApplies := duty
       violated := duty.and (requiredSourceExplanation.and (verifiedBothPartiesIdentity.and retainedReviewAndTransactionRecords)).not }⟩

-- `providesDataTradingIntermediaryService`：从事数据交易中介服务机构提供服务
-- `requiredSourceExplanation`：要求数据提供方说明数据来源
-- `verifiedBothPartiesIdentity`：审核交易双方的身份
-- `retainedReviewAndTransactionRecords`：留存审核、交易记录

theorem art33_intermediary_duty_iff (a b c d : FactStatus) :
    (art33IntermediaryServiceDuty.expected a b c d).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art33_intermediary_duty_negated_iff (a b c d : FactStatus) :
    (art33IntermediaryServiceDuty.expected a b c d).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art33_intermediary_duty_undetermined_iff (a b c d : FactStatus) :
    (art33IntermediaryServiceDuty.expected a b c d).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art33_intermediary_violation_iff (a b c d : FactStatus) :
    (art33IntermediaryServiceDuty.expected a b c d).violated = .established ↔
      a = .established ∧ (b = .negated ∨ c = .negated ∨ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art33_intermediary_violation_negated_iff (a b c d : FactStatus) :
    (art33IntermediaryServiceDuty.expected a b c d).violated = .negated ↔
      a = .negated ∨ (b = .established ∧ c = .established ∧ d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art33_intermediary_violation_undetermined_iff (a b c d : FactStatus) :
    (art33IntermediaryServiceDuty.expected a b c d).violated = .undetermined ↔
      ¬ (a = .established ∧ (b = .negated ∨ c = .negated ∨ d = .negated)) ∧
        ¬ (a = .negated ∨ (b = .established ∧ c = .established ∧ d = .established)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第36条：非经中华人民共和国主管机关批准，境内的组织、个人不得向外国司法或者执法机构提供存储于中华人民共和国境内的数据。 -/
@[legal_model] def art36ForeignProvision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 36 "1"
        "非经中华人民共和国主管机关批准，境内的组织、个人不得向外国司法或者执法机构提供存储于中华人民共和国境内的数据。"
     methods := [.literal]
     conclusion := "提供数据的主体属于境内的组织、个人（`domesticSubject` 确认），且向外国司法或者执法机构提供存储于中华人民共和国境内的数据（`providedDataToForeignAuthority` 确认），且未经中华人民共和国主管机关批准（`approvedByChineseAuthority` 明确否定）时，违反第36条禁止成立；主体不属于境内的组织、个人、未提供数据或者经主管机关批准时，违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第36条非经主管机关批准不得向外国司法或者执法机构提供境内存储数据的禁止。主管机关对设在境外的司法或者执法机构通过条约、协定等途径提出的数据请求进行处理的前段规则不在本专题模型范围。主体是否为境内的组织、个人，数据是否存储于境内，提供对象是否为外国司法或者执法机构，以及是否获批，均作为外部事实提供。"
     externalFacts := [
       "提供数据的主体是否属于中华人民共和国境内的组织、个人（`domesticSubject`）",
       "是否向外国司法或者执法机构提供存储于境内的数据（`providedDataToForeignAuthority`）",
       "是否经中华人民共和国主管机关批准（`approvedByChineseAuthority`）"
     ] },
   fun domesticSubject providedDataToForeignAuthority approvedByChineseAuthority =>
     domesticSubject.and (providedDataToForeignAuthority.and approvedByChineseAuthority.not)⟩

-- `domesticSubject`：提供数据的主体属于中华人民共和国境内的组织、个人
-- `providedDataToForeignAuthority`：向外国司法或者执法机构提供存储于境内的数据
-- `approvedByChineseAuthority`：经中华人民共和国主管机关批准

theorem art36_foreign_provision_iff (a b c : FactStatus) :
    art36ForeignProvision.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem art36_foreign_provision_negated_iff (a b c : FactStatus) :
    art36ForeignProvision.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem art36_foreign_provision_undetermined_iff (a b c : FactStatus) :
    art36ForeignProvision.expected a b c = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art36_foreign_provision_boundaries :
    art36ForeignProvision.expected .established .established .negated = .established ∧
      art36ForeignProvision.expected .negated .established .negated = .negated ∧
      art36ForeignProvision.expected .established .negated .negated = .negated ∧
      art36ForeignProvision.expected .established .established .established = .negated := by
  decide

theorem art36_foreign_provision_unknown_boundaries :
    art36ForeignProvision.expected .undetermined .established .negated = .undetermined ∧
      art36ForeignProvision.expected .established .undetermined .negated = .undetermined ∧
      art36ForeignProvision.expected .established .established .undetermined = .undetermined ∧
      art36ForeignProvision.expected .negated .undetermined .undetermined = .negated ∧
      art36ForeignProvision.expected .undetermined .established .established = .negated := by
  decide

/-- 第38条：国家机关为履行法定职责的需要收集、使用数据，应当在其履行法定职责的范围内依照法律、行政法规规定的条件和程序进行；对在履行职责中知悉的个人隐私、个人信息、商业秘密、保密商务信息等数据应当依法予以保密，不得泄露或者非法向他人提供。
设准原文取分号后完整句子；主语“国家机关”见同条分号前前半句。 -/
@[legal_model] def art38UnlawfulDisclosure :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 38 "1"
        "对在履行职责中知悉的个人隐私、个人信息、商业秘密、保密商务信息等数据应当依法予以保密，不得泄露或者非法向他人提供。"
     methods := [.literal]
     conclusion := "国家机关（第38条分号前半句主语）在履行职责中知悉相关数据（`learnedInDutyPerformance` 确认），且泄露或者非法向他人提供该等数据（`disclosedOrIllegallyProvided` 确认）时，违反第38条禁止成立；知悉事实被明确否定或者不存在泄露、非法提供时，违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第38条分号后国家机关对在履行职责中知悉的数据应当依法予以保密、不得泄露或者非法向他人提供的禁止；主体国家机关由同条分号前半句载明。分号前半句国家机关为履行法定职责收集、使用数据应当在法定职责范围内依照法律、行政法规规定的条件和程序进行的要求不在本专题模型范围。数据是否属于在履行职责中知悉以及是否属于泄露或者非法提供由适用者作为外部事实认定。"
     externalFacts := [
       "国家机关是否在履行职责中知悉相关数据（`learnedInDutyPerformance`）",
       "是否泄露或者非法向他人提供该等数据（`disclosedOrIllegallyProvided`）"
     ] },
   fun learnedInDutyPerformance disclosedOrIllegallyProvided =>
     learnedInDutyPerformance.and disclosedOrIllegallyProvided⟩

-- `learnedInDutyPerformance`：国家机关在履行职责中知悉相关数据
-- `disclosedOrIllegallyProvided`：泄露或者非法向他人提供该等数据

theorem art38_disclosure_iff (a b : FactStatus) :
    art38UnlawfulDisclosure.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem art38_disclosure_negated_iff (a b : FactStatus) :
    art38UnlawfulDisclosure.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem art38_disclosure_undetermined_iff (a b : FactStatus) :
    art38UnlawfulDisclosure.expected a b = .undetermined ↔
      (a = .undetermined ∧ b ≠ .negated) ∨ (a ≠ .negated ∧ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem art38_disclosure_boundaries :
    art38UnlawfulDisclosure.expected .established .established = .established ∧
      art38UnlawfulDisclosure.expected .established .negated = .negated ∧
      art38UnlawfulDisclosure.expected .negated .established = .negated ∧
      art38UnlawfulDisclosure.expected .negated .negated = .negated := by
  decide

theorem art38_disclosure_unknown_boundaries :
    art38UnlawfulDisclosure.expected .undetermined .established = .undetermined ∧
      art38UnlawfulDisclosure.expected .established .undetermined = .undetermined ∧
      art38UnlawfulDisclosure.expected .undetermined .negated = .negated ∧
      art38UnlawfulDisclosure.expected .negated .undetermined = .negated := by
  decide

end CnLaw.Semantics.Economic.DataSecurity.ProtectionAndReporting
