import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国数据安全法》第三章 数据安全制度（第 22–26 条）

本章覆盖风险评估与监测预警机制、应急处置、国家安全审查、数据出口管制与对等措施。
第 21 条的分类分级保护、核心数据特别管理制度与重要数据目录见 `TieredLiability` 模块。
-/

namespace CnLaw.Semantics.Economic.DataSecurity.SecurityRegimes
open CnLaw CnLaw.Organization

/-- 第22条：数据安全风险评估、报告、信息共享、监测预警机制。 -/
@[legal_model] structure Art22RiskAssessmentAndWarningMechanismsOutcome where
  /-- withinMechanismScope -/
  withinMechanismScope : FactStatus

@[legal_model] def art22RiskAssessmentAndWarningMechanisms :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art22RiskAssessmentAndWarningMechanismsOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 22 "1" "国家建立集中统一、高效权威的数据安全风险评估、报告、信息共享、监测预警机制。国家数据安全工作协调机制统筹协调有关部门加强数据安全风险信息的获取、分析、研判、预警工作。"
     methods := [.literal]
     conclusion := "国家建立数据安全风险评估、报告、信息共享、监测预警机制；属于四类机制之一即落入本条机制范围。"
     scopeNote := "本条为机制建设条款，不设针对个人或组织的行为义务；四类机制的建立主体为国家。"
     externalFacts := ["是否属于数据安全风险评估机制；是否属于报告机制；是否属于信息共享机制；是否属于监测预警机制。"] }, 
   fun riskAssessment riskReporting informationSharing monitoringEarlyWarning => { withinMechanismScope := (((riskAssessment).or (riskReporting)).or (informationSharing)).or (monitoringEarlyWarning) }⟩

theorem art22_risk_assessment_and_warning_mechanisms_mechanism_scope_iff (a b c d : FactStatus) :
    (art22RiskAssessmentAndWarningMechanisms.expected a b c d).withinMechanismScope = .established ↔
      (a = .established ∨ b = .established ∨ c = .established ∨ d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art22_risk_assessment_and_warning_mechanisms_mechanism_scope_negated_iff (a b c d : FactStatus) :
    (art22RiskAssessmentAndWarningMechanisms.expected a b c d).withinMechanismScope = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art22_risk_assessment_and_warning_mechanisms_mechanism_scope_undetermined_iff (a b c d : FactStatus) :
    (art22RiskAssessmentAndWarningMechanisms.expected a b c d).withinMechanismScope = .undetermined ↔
      (¬(a = .established ∨ b = .established ∨ c = .established ∨ d = .established) ∧ ¬(a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第23条：国家建立数据安全应急处置机制。 -/
@[legal_model] structure Art23EmergencyResponseMechanismOutcome where
  /-- withinMechanismScope -/
  withinMechanismScope : FactStatus

@[legal_model] def art23EmergencyResponseMechanism :
    LegalModel (FactStatus → Art23EmergencyResponseMechanismOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 23 "1" "国家建立数据安全应急处置机制。发生数据安全事件，有关主管部门应当依法启动应急预案，采取相应的应急处置措施，防止危害扩大，消除安全隐患，并及时向社会发布与公众有关的警示信息。"
     methods := [.literal]
     conclusion := "国家建立数据安全应急处置机制；属于该机制即落入本条的机制范围。"
     scopeNote := "本条为机制建设条款，不设针对个人或组织的直接行为义务；“国家”为建立主体。"
     externalFacts := ["是否属于数据安全应急处置机制。"] }, 
   fun emergencyResponseMechanism => { withinMechanismScope := emergencyResponseMechanism }⟩

theorem art23_emergency_response_mechanism_mechanism_scope_iff (a : FactStatus) :
    (art23EmergencyResponseMechanism.expected a).withinMechanismScope = .established ↔
      a = .established := by
  cases a <;> decide

theorem art23_emergency_response_mechanism_mechanism_scope_negated_iff (a : FactStatus) :
    (art23EmergencyResponseMechanism.expected a).withinMechanismScope = .negated ↔
      a = .negated := by
  cases a <;> decide

theorem art23_emergency_response_mechanism_mechanism_scope_undetermined_iff (a : FactStatus) :
    (art23EmergencyResponseMechanism.expected a).withinMechanismScope = .undetermined ↔
      a = .undetermined := by
  cases a <;> decide

/-- 第23条：数据安全事件中主管部门的应急处置与警示义务。 -/
@[legal_model] structure Art23IncidentResponseDutyOutcome where
  /-- dutyApplies -/
  dutyApplies : FactStatus
  /-- violated -/
  violated : FactStatus

@[legal_model] def art23IncidentResponseDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art23IncidentResponseDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 23 "1" "发生数据安全事件，有关主管部门应当依法启动应急预案，采取相应的应急处置措施，防止危害扩大，消除安全隐患，并及时向社会发布与公众有关的警示信息。"
     methods := [.literal]
     conclusion := "发生数据安全事件，有关主管部门应当依法启动应急预案，采取应急处置措施，防止危害扩大，消除安全隐患，并及时向社会发布与公众有关的警示信息。事件发生且主管部门适格时义务成立；启动预案、应急处置、防止危害扩大并消除隐患、发布警示信息四项任一未履行时违反成立。"
     scopeNote := "本条为应急处置义务条款，主体是“有关主管部门”；具体负责部门依第6条等职权配置确定。“及时”的具体期限由裁量确定。"
     externalFacts := ["是否发生数据安全事件；是否由有关主管部门负责；是否依法启动应急预案；是否采取应急处置措施；是否防止危害扩大并消除安全隐患；是否及时发布与公众有关的警示信息。"] }, 
   fun dataSecurityIncident competentDepartment launchesEmergencyPlan takesEmergencyMeasures preventsHarmAndEliminatesHazards issuesPublicWarning => { dutyApplies := (dataSecurityIncident).and (competentDepartment), violated := ((dataSecurityIncident).and (competentDepartment)).and (((((launchesEmergencyPlan).and (takesEmergencyMeasures)).and (preventsHarmAndEliminatesHazards)).and (issuesPublicWarning)).not) }⟩

theorem art23_incident_response_duty_duty_iff (a b c d e f : FactStatus) :
    (art23IncidentResponseDuty.expected a b c d e f).dutyApplies = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art23_incident_response_duty_duty_negated_iff (a b c d e f : FactStatus) :
    (art23IncidentResponseDuty.expected a b c d e f).dutyApplies = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art23_incident_response_duty_duty_undetermined_iff (a b c d e f : FactStatus) :
    (art23IncidentResponseDuty.expected a b c d e f).dutyApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art23_incident_response_duty_violation_iff (a b c d e f : FactStatus) :
    (art23IncidentResponseDuty.expected a b c d e f).violated = .established ↔
      (a = .established ∧ b = .established ∧ ((c = .negated ∨ d = .negated ∨ e = .negated ∨ f = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art23_incident_response_duty_violation_negated_iff (a b c d e f : FactStatus) :
    (art23IncidentResponseDuty.expected a b c d e f).violated = .negated ↔
      (a = .negated ∨ b = .negated ∨ ((c = .established ∧ d = .established ∧ e = .established ∧ f = .established))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art23_incident_response_duty_violation_undetermined_iff (a b c d e f : FactStatus) :
    (art23IncidentResponseDuty.expected a b c d e f).violated = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ ((c = .negated ∨ d = .negated ∨ e = .negated ∨ f = .negated))) ∧ ¬(a = .negated ∨ b = .negated ∨ ((c = .established ∧ d = .established ∧ e = .established ∧ f = .established)))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- 第24条第1款：数据安全审查制度的适用要件。 -/
@[legal_model] structure Art24DataSecurityReviewOutcome where
  /-- reviewApplies -/
  reviewApplies : FactStatus

@[legal_model] def art24DataSecurityReview :
    LegalModel (FactStatus → FactStatus → FactStatus → Art24DataSecurityReviewOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 24 "1" "国家建立数据安全审查制度，对影响或者可能影响国家安全的数据处理活动进行国家安全审查。"
     methods := [.literal]
     conclusion := "国家建立数据安全审查制度，对影响或者可能影响国家安全的数据处理活动进行国家安全审查；活动属于数据处理并且影响或可能影响国家安全时，安全审查适用。"
     scopeNote := "本条为审查制度条款，仅确认审查适用的要件；审查的主体、程序与后果由相关制度另行规定。"
     externalFacts := ["是否属于数据处理活动；是否影响国家安全；是否可能影响国家安全。"] }, 
   fun dataProcessingActivity affectsNationalSecurity mayAffectNationalSecurity => { reviewApplies := (dataProcessingActivity).and ((affectsNationalSecurity).or (mayAffectNationalSecurity)) }⟩

theorem art24_data_security_review_review_iff (a b c : FactStatus) :
    (art24DataSecurityReview.expected a b c).reviewApplies = .established ↔
      (a = .established ∧ (b = .established ∨ c = .established)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art24_data_security_review_review_negated_iff (a b c : FactStatus) :
    (art24DataSecurityReview.expected a b c).reviewApplies = .negated ↔
      (a = .negated ∨ (b = .negated ∧ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art24_data_security_review_review_undetermined_iff (a b c : FactStatus) :
    (art24DataSecurityReview.expected a b c).reviewApplies = .undetermined ↔
      (¬(a = .established ∧ (b = .established ∨ c = .established)) ∧ ¬(a = .negated ∨ (b = .negated ∧ c = .negated))) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第24条第2款：安全审查决定的终局性。 -/
@[legal_model] structure Art24ReviewDecisionFinalityOutcome where
  /-- finalityApplies -/
  finalityApplies : FactStatus

@[legal_model] def art24ReviewDecisionFinality :
    LegalModel (FactStatus → Art24ReviewDecisionFinalityOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 24 "2" "依法作出的安全审查决定为最终决定。"
     methods := [.literal]
     conclusion := "依法作出的安全审查决定为最终决定；依法作出的审查决定具有终局性。"
     scopeNote := "本条只确认终局性，不涉及审查决定的内容审查；决定依法作出为前提。"
     externalFacts := ["是否依法作出的安全审查决定。"] }, 
   fun decisionMadeAccordingToLaw => { finalityApplies := decisionMadeAccordingToLaw }⟩

theorem art24_review_decision_finality_finality_iff (a : FactStatus) :
    (art24ReviewDecisionFinality.expected a).finalityApplies = .established ↔
      a = .established := by
  cases a <;> decide

theorem art24_review_decision_finality_finality_negated_iff (a : FactStatus) :
    (art24ReviewDecisionFinality.expected a).finalityApplies = .negated ↔
      a = .negated := by
  cases a <;> decide

theorem art24_review_decision_finality_finality_undetermined_iff (a : FactStatus) :
    (art24ReviewDecisionFinality.expected a).finalityApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> decide



-- 第一款规定审查适用范围，第二款才规定决定的终局性。
example :
    art24DataSecurityReview.reading.source.provision.paragraph = "1" ∧
    art24ReviewDecisionFinality.reading.source.provision.paragraph = "2" :=
  ⟨rfl, rfl⟩


/-- 第25条：数据出口管制的适用范围。 -/
@[legal_model] structure Art25DataExportControlOutcome where
  /-- exportControlApplies -/
  exportControlApplies : FactStatus

@[legal_model] def art25DataExportControl :
    LegalModel (FactStatus → FactStatus → FactStatus → Art25DataExportControlOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 25 "1" "国家对与维护国家安全和利益、履行国际义务相关的属于管制物项的数据依法实施出口管制。"
     methods := [.literal]
     conclusion := "国家对与维护国家安全和利益、履行国际义务相关的属于管制物项的数据依法实施出口管制；数据属于管制物项且与国家安全利益或国际义务相关时，出口管制适用。"
     scopeNote := "本条为出口管制条款；管制物项目录与许可程序由出口管制法等另行规定，本模型不判断具体管制措施。"
     externalFacts := ["是否属于管制物项的数据；是否与维护国家安全和利益相关；是否与履行国际义务相关。"] }, 
   fun controlledItemData nationalSecurityAndInterests internationalObligations => { exportControlApplies := (controlledItemData).and ((nationalSecurityAndInterests).or (internationalObligations)) }⟩

theorem art25_data_export_control_export_control_iff (a b c : FactStatus) :
    (art25DataExportControl.expected a b c).exportControlApplies = .established ↔
      (a = .established ∧ (b = .established ∨ c = .established)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art25_data_export_control_export_control_negated_iff (a b c : FactStatus) :
    (art25DataExportControl.expected a b c).exportControlApplies = .negated ↔
      (a = .negated ∨ (b = .negated ∧ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art25_data_export_control_export_control_undetermined_iff (a b c : FactStatus) :
    (art25DataExportControl.expected a b c).exportControlApplies = .undetermined ↔
      (¬(a = .established ∧ (b = .established ∨ c = .established)) ∧ ¬(a = .negated ∨ (b = .negated ∧ c = .negated))) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第26条：数据领域的对等措施授权。 -/
@[legal_model] structure Art26ReciprocalMeasuresOutcome where
  /-- reciprocalMeasuresAuthorized -/
  reciprocalMeasuresAuthorized : FactStatus

@[legal_model] def art26ReciprocalMeasures :
    LegalModel (FactStatus → FactStatus → Art26ReciprocalMeasuresOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 26 "1" "任何国家或者地区在与数据和数据开发利用技术等有关的投资、贸易等方面对中华人民共和国采取歧视性的禁止、限制或者其他类似措施的，中华人民共和国可以根据实际情况对该国家或者地区对等采取措施。"
     methods := [.literal]
     conclusion := "任何国家或者地区在与数据和数据开发利用技术等有关的投资、贸易等方面对我国采取歧视性的禁止、限制或者其他类似措施的，我国可以根据实际情况对该国家或者地区采取对等措施；歧视性措施与相关领域同时成立时，采取对等措施的授权成立。"
     scopeNote := "本条为授权条款；“根据实际情况”属裁量要件，不在模型中形式化为要件。是否实际采取对等措施由有权机关决定。"
     externalFacts := ["外国是否针对我国采取歧视性的禁止、限制或类似措施；该措施是否发生在与数据和数据开发利用技术等有关的投资、贸易等方面。"] }, 
   fun discriminatoryForeignMeasures relatedToDataInvestmentTrade => { reciprocalMeasuresAuthorized := (discriminatoryForeignMeasures).and (relatedToDataInvestmentTrade) }⟩

theorem art26_reciprocal_measures_reciprocal_measures_iff (a b : FactStatus) :
    (art26ReciprocalMeasures.expected a b).reciprocalMeasuresAuthorized = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> decide

theorem art26_reciprocal_measures_reciprocal_measures_negated_iff (a b : FactStatus) :
    (art26ReciprocalMeasures.expected a b).reciprocalMeasuresAuthorized = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art26_reciprocal_measures_reciprocal_measures_undetermined_iff (a b : FactStatus) :
    (art26ReciprocalMeasures.expected a b).reciprocalMeasuresAuthorized = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> decide

end CnLaw.Semantics.Economic.DataSecurity.SecurityRegimes
