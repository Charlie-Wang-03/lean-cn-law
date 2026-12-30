import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国数据安全法》第一章 总则（第 1–12 条）

2021 年 6 月 10 日第十三届全国人民代表大会常务委员会第二十九次会议通过，2021 年 9 月 1 日施行。全国库经济法 `cn_05_061`。

本章覆盖第 1 条立法目的与适用范围、第 3 条定义、第 4–8 条国家与数据处理者的基本义务、
第 9–11 条国家支持与行业自律、第 12 条投诉举报与保密。
-/

namespace CnLaw.Semantics.Economic.DataSecurity.GeneralProvisions
open CnLaw CnLaw.Organization

/-- 第1条：立法目的（五项法定目的的任一成立即落入目的射程）。 -/
@[legal_model] structure Art1LegislativePurposeOutcome where
  /-- safeguardsLegislativePurpose -/
  safeguardsLegislativePurpose : FactStatus

@[legal_model] def art1LegislativePurpose :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art1LegislativePurposeOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 1 "1" "为了规范数据处理活动，保障数据安全，促进数据开发利用，保护个人、组织的合法权益，维护国家主权、安全和发展利益，制定本法。"
     methods := [.literal]
     conclusion := "第一条五项立法目的并列：规范数据处理活动、保障数据安全、促进数据开发利用、保护个人组织的合法权益、维护国家主权安全和发展利益。任一目的成立即认定该措施落入第一条立法目的的射程；五项全部否定才否定。"
     scopeNote := "本条为目的条款，不单独设定行为义务或罚则；本模型仅用于识别规则解释所服务的目的射程，不对具体行为的合法性作判断。"
     externalFacts := ["该规则或措施是否服务于规范数据处理活动；是否服务于保障数据安全；是否服务于促进数据开发利用；是否服务于保护个人、组织的合法权益；是否服务于维护国家主权、安全和发展利益。"] }, 
   fun regulateProcessing safeguardDataSecurity promoteDataUse protectRightsInterests safeguardSovereignty => { safeguardsLegislativePurpose := ((((regulateProcessing).or (safeguardDataSecurity)).or (promoteDataUse)).or (protectRightsInterests)).or (safeguardSovereignty) }⟩

theorem art1_legislative_purpose_legislative_purpose_iff (a b c d e : FactStatus) :
    (art1LegislativePurpose.expected a b c d e).safeguardsLegislativePurpose = .established ↔
      (a = .established ∨ b = .established ∨ c = .established ∨ d = .established ∨ e = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art1_legislative_purpose_legislative_purpose_negated_iff (a b c d e : FactStatus) :
    (art1LegislativePurpose.expected a b c d e).safeguardsLegislativePurpose = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated ∧ e = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art1_legislative_purpose_legislative_purpose_undetermined_iff (a b c d e : FactStatus) :
    (art1LegislativePurpose.expected a b c d e).safeguardsLegislativePurpose = .undetermined ↔
      (¬(a = .established ∨ b = .established ∨ c = .established ∨ d = .established ∨ e = .established) ∧ ¬(a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated ∧ e = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 第2条第1款：属人属地适用范围（境内数据处理活动及其安全监管）。 -/
@[legal_model] structure Art2TerritorialApplicationOutcome where
  /-- lawApplies -/
  lawApplies : FactStatus

@[legal_model] def art2TerritorialApplication :
    LegalModel (FactStatus → FactStatus → FactStatus → Art2TerritorialApplicationOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 2 "1" "在中华人民共和国境内开展数据处理活动及其安全监管，适用本法。"
     methods := [.literal]
     conclusion := "在中华人民共和国境内开展数据处理活动，或者对数据处理活动实施安全监管的，本法适用；境内与（数据处理活动或安全监管）同时成立时适用成立。"
     scopeNote := "仅确认属地适用范围，不判断具体行为是否合法或是否违反其他法律。"
     externalFacts := ["行为地或监管地是否在中华人民共和国境内；是否在开展数据处理活动；是否在实施数据安全监管。"] }, 
   fun inChina dataProcessingActivity securitySupervision => { lawApplies := (inChina).and ((dataProcessingActivity).or (securitySupervision)) }⟩

theorem art2_territorial_application_law_applies_iff (a b c : FactStatus) :
    (art2TerritorialApplication.expected a b c).lawApplies = .established ↔
      (a = .established ∧ (b = .established ∨ c = .established)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art2_territorial_application_law_applies_negated_iff (a b c : FactStatus) :
    (art2TerritorialApplication.expected a b c).lawApplies = .negated ↔
      (a = .negated ∨ (b = .negated ∧ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art2_territorial_application_law_applies_undetermined_iff (a b c : FactStatus) :
    (art2TerritorialApplication.expected a b c).lawApplies = .undetermined ↔
      (¬(a = .established ∧ (b = .established ∨ c = .established)) ∧ ¬(a = .negated ∨ (b = .negated ∧ c = .negated))) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第2条第2款：域外适用（境外数据处理活动损害我国法益的追责连接点）。 -/
@[legal_model] structure Art2ExtraterritorialLiabilityOutcome where
  /-- liabilityApplies -/
  liabilityApplies : FactStatus

@[legal_model] def art2ExtraterritorialLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art2ExtraterritorialLiabilityOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 2 "2" "在中华人民共和国境外开展数据处理活动，损害中华人民共和国国家安全、公共利益或者公民、组织合法权益的，依法追究法律责任。"
     methods := [.literal]
     conclusion := "在境外开展数据处理活动，损害国家安全、公共利益或公民、组织合法权益之一的，依法追究法律责任；地点、活动与法益损害三类要件同时成立时责任成立。"
     scopeNote := "仅确认域外适用与责任成立的要件；具体责任种类与幅度由其他相关法律确定。"
     externalFacts := ["是否在中华人民共和国境外开展数据处理活动；是否损害国家安全；是否损害公共利益；是否损害公民、组织合法权益。"] }, 
   fun outsideChina dataProcessingActivity harmsNationalSecurity harmsPublicInterest harmsCitizenOrgRights => { liabilityApplies := ((outsideChina).and (dataProcessingActivity)).and (((harmsNationalSecurity).or (harmsPublicInterest)).or (harmsCitizenOrgRights)) }⟩

theorem art2_extraterritorial_liability_liability_applies_iff (a b c d e : FactStatus) :
    (art2ExtraterritorialLiability.expected a b c d e).liabilityApplies = .established ↔
      (a = .established ∧ b = .established ∧ (c = .established ∨ d = .established ∨ e = .established)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art2_extraterritorial_liability_liability_applies_negated_iff (a b c d e : FactStatus) :
    (art2ExtraterritorialLiability.expected a b c d e).liabilityApplies = .negated ↔
      (a = .negated ∨ b = .negated ∨ (c = .negated ∧ d = .negated ∧ e = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art2_extraterritorial_liability_liability_applies_undetermined_iff (a b c d e : FactStatus) :
    (art2ExtraterritorialLiability.expected a b c d e).liabilityApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ (c = .established ∨ d = .established ∨ e = .established)) ∧ ¬(a = .negated ∨ b = .negated ∨ (c = .negated ∧ d = .negated ∧ e = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 第3条第1款：数据的法定定义（电子或其他方式对信息的记录）。 -/
@[legal_model] structure Art3DataDefinitionOutcome where
  /-- qualifiesAsData -/
  qualifiesAsData : FactStatus

@[legal_model] def art3DataDefinition :
    LegalModel (FactStatus → FactStatus → Art3DataDefinitionOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 3 "1" "本法所称数据，是指任何以电子或者其他方式对信息的记录。"
     methods := [.literal]
     conclusion := "本法所称数据，是任何以电子或者其他方式对信息的记录；两类记录方式任一成立即构成数据。"
     scopeNote := "仅为定义条款的构成要件；不涉及数据权属或合法性评价。"
     externalFacts := ["该对象是否以电子方式对信息的记录；是否以其他方式对信息的记录。"] }, 
   fun electronicRecord otherRecord => { qualifiesAsData := (electronicRecord).or (otherRecord) }⟩

theorem art3_data_definition_qualifies_as_data_iff (a b : FactStatus) :
    (art3DataDefinition.expected a b).qualifiesAsData = .established ↔
      (a = .established ∨ b = .established) := by
  cases a <;> cases b <;> decide

theorem art3_data_definition_qualifies_as_data_negated_iff (a b : FactStatus) :
    (art3DataDefinition.expected a b).qualifiesAsData = .negated ↔
      (a = .negated ∧ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art3_data_definition_qualifies_as_data_undetermined_iff (a b : FactStatus) :
    (art3DataDefinition.expected a b).qualifiesAsData = .undetermined ↔
      (¬(a = .established ∨ b = .established) ∧ ¬(a = .negated ∧ b = .negated)) := by
  cases a <;> cases b <;> decide

/-- 第3条第2款：数据处理的法定范围（七类明列行为，开放式列举）。 -/
@[legal_model] structure Art3DataProcessingScopeOutcome where
  /-- fallsWithinDataProcessing -/
  fallsWithinDataProcessing : FactStatus

@[legal_model] def art3DataProcessingScope :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art3DataProcessingScopeOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 3 "2" "数据处理，包括数据的收集、存储、使用、加工、传输、提供、公开等。"
     methods := [.literal]
     conclusion := "数据处理包括数据的收集、存储、使用、加工、传输、提供、公开等；七类明列行为任一成立即落入数据处理范围。"
     scopeNote := "本条为开放式列举（等）；未列为明列行为但同质的活动，由外部事实补充认定，本模型只对七类明列行为给出机器可核的判定。"
     externalFacts := ["该活动是否属于收集、存储、使用、加工、传输、提供、公开之一。"] }, 
   fun collection storage use processing transmission provision disclosure => { fallsWithinDataProcessing := ((((((collection).or (storage)).or (use)).or (processing)).or (transmission)).or (provision)).or (disclosure) }⟩

theorem art3_data_processing_scope_processing_scope_iff (a b c d e f g : FactStatus) :
    (art3DataProcessingScope.expected a b c d e f g).fallsWithinDataProcessing = .established ↔
      (a = .established ∨ b = .established ∨ c = .established ∨ d = .established ∨ e = .established ∨ f = .established ∨ g = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

theorem art3_data_processing_scope_processing_scope_negated_iff (a b c d e f g : FactStatus) :
    (art3DataProcessingScope.expected a b c d e f g).fallsWithinDataProcessing = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated ∧ e = .negated ∧ f = .negated ∧ g = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

theorem art3_data_processing_scope_processing_scope_undetermined_iff (a b c d e f g : FactStatus) :
    (art3DataProcessingScope.expected a b c d e f g).fallsWithinDataProcessing = .undetermined ↔
      (¬(a = .established ∨ b = .established ∨ c = .established ∨ d = .established ∨ e = .established ∨ f = .established ∨ g = .established) ∧ ¬(a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated ∧ e = .negated ∧ f = .negated ∧ g = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

/-- 第3条第3款：数据安全的法定定义（必要措施＋有效保护＋合法利用＋持续保障能力）。 -/
@[legal_model] structure Art3DataSecurityDefinitionOutcome where
  /-- satisfiesDataSecurity -/
  satisfiesDataSecurity : FactStatus

@[legal_model] def art3DataSecurityDefinition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art3DataSecurityDefinitionOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 3 "3" "数据安全，是指通过采取必要措施，确保数据处于有效保护和合法利用的状态，以及具备保障持续安全状态的能力。"
     methods := [.literal]
     conclusion := "数据安全是指通过采取必要措施，确保数据处于有效保护和合法利用的状态，以及具备保障持续安全状态的能力；四项要件同时成立时数据安全成立。"
     scopeNote := "本条为定义条款；“以及”读为并列要件（有效保护、合法利用与持续保障能力均需具备），不读为选择关系。"
     externalFacts := ["是否采取必要措施；数据是否处于有效保护状态；是否处于合法利用状态；是否具备保障持续安全状态的能力。"] }, 
   fun necessaryMeasures effectiveProtection lawfulUse sustainedCapability => { satisfiesDataSecurity := (((necessaryMeasures).and (effectiveProtection)).and (lawfulUse)).and (sustainedCapability) }⟩

theorem art3_data_security_definition_data_security_iff (a b c d : FactStatus) :
    (art3DataSecurityDefinition.expected a b c d).satisfiesDataSecurity = .established ↔
      (a = .established ∧ b = .established ∧ c = .established ∧ d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art3_data_security_definition_data_security_negated_iff (a b c d : FactStatus) :
    (art3DataSecurityDefinition.expected a b c d).satisfiesDataSecurity = .negated ↔
      (a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art3_data_security_definition_data_security_undetermined_iff (a b c d : FactStatus) :
    (art3DataSecurityDefinition.expected a b c d).satisfiesDataSecurity = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ c = .established ∧ d = .established) ∧ ¬(a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第4条：维护数据安全的总体要求（总体国家安全观、治理体系、保障能力）。 -/
@[legal_model] structure Art4GovernanceDutyOutcome where
  /-- dutyApplies -/
  dutyApplies : FactStatus
  /-- violated -/
  violated : FactStatus

@[legal_model] def art4GovernanceDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art4GovernanceDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 4 "1" "维护数据安全，应当坚持总体国家安全观，建立健全数据安全治理体系，提高数据安全保障能力。"
     methods := [.literal]
     conclusion := "维护数据安全应当坚持总体国家安全观、建立健全数据安全治理体系、提高数据安全保障能力。维护数据安全的活动发生时义务成立；三项要求任一被明确否定时违反成立；三项要求全部成立时违反否定；义务成立且无明确否定事实、存在未查明要求时违反未定；义务不成立时违反否定。"
     scopeNote := "本条为原则性义务条款，不含具体罚则；违反的后果由本法及其他法律按相应规则处理。"
     externalFacts := ["是否从事维护数据安全的活动；是否坚持总体国家安全观；是否建立健全数据安全治理体系；是否提高数据安全保障能力。"] }, 
   fun maintainsDataSecurity upholdsOverallNationalSecurityConcept buildsGovernanceSystem improvesSafeguardCapability => { dutyApplies := maintainsDataSecurity, violated := (maintainsDataSecurity).and ((((upholdsOverallNationalSecurityConcept).and (buildsGovernanceSystem)).and (improvesSafeguardCapability)).not) }⟩

theorem art4_governance_duty_duty_iff (a b c d : FactStatus) :
    (art4GovernanceDuty.expected a b c d).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art4_governance_duty_duty_negated_iff (a b c d : FactStatus) :
    (art4GovernanceDuty.expected a b c d).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art4_governance_duty_duty_undetermined_iff (a b c d : FactStatus) :
    (art4GovernanceDuty.expected a b c d).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art4_governance_duty_violation_iff (a b c d : FactStatus) :
    (art4GovernanceDuty.expected a b c d).violated = .established ↔
      (a = .established ∧ ((b = .negated ∨ c = .negated ∨ d = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art4_governance_duty_violation_negated_iff (a b c d : FactStatus) :
    (art4GovernanceDuty.expected a b c d).violated = .negated ↔
      (a = .negated ∨ ((b = .established ∧ c = .established ∧ d = .established))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art4_governance_duty_violation_undetermined_iff (a b c d : FactStatus) :
    (art4GovernanceDuty.expected a b c d).violated = .undetermined ↔
      (¬(a = .established ∧ ((b = .negated ∨ c = .negated ∨ d = .negated))) ∧ ¬(a = .negated ∨ ((b = .established ∧ c = .established ∧ d = .established)))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide



-- 第4条回归：主体成立、两项要求成立而第三项待核时，义务成立、违反待核
theorem art4_violation_undetermined_when_requirement_unknown :
    (art4GovernanceDuty.expected .established .established .established .undetermined).dutyApplies = .established ∧
    (art4GovernanceDuty.expected .established .established .established .undetermined).violated = .undetermined := by
  decide

-- 第4条回归：义务成立且任一要求被明确否定时，违反成立
theorem art4_violation_established_when_requirement_negated :
    (art4GovernanceDuty.expected .established .established .established .negated).violated = .established := by
  decide


/-- 第5条：中央国家安全领导机构的数据安全职责。 -/
@[legal_model] structure Art5CentralLeadershipMandateOutcome where
  /-- withinCentralLeadershipMandate -/
  withinCentralLeadershipMandate : FactStatus

@[legal_model] def art5CentralLeadershipMandate :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art5CentralLeadershipMandateOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 5 "1" "中央国家安全领导机构负责国家数据安全工作的决策和议事协调，研究制定、指导实施国家数据安全战略和有关重大方针政策，统筹协调国家数据安全的重大事项和重要工作，建立国家数据安全工作协调机制。"
     methods := [.literal]
     conclusion := "中央国家安全领导机构负责国家数据安全工作的决策和议事协调，研究制定、指导实施国家数据安全战略和有关重大方针政策，统筹协调重大事项和重要工作，建立国家数据安全工作协调机制；属于四项职责之一即落入本条职责范围。"
     scopeNote := "本条为职责配置条款，只判定事项是否属于中央国家安全领导机构的法定职责射程，不创设针对个人的义务。"
     externalFacts := ["该事项是否属于决策和议事协调；是否属于战略方针政策的制定实施；是否属于重大事项和重要工作的统筹协调；是否属于建立协调机制。"] }, 
   fun decisionAndDeliberation strategyAndPolicy majorMattersCoordination coordinationMechanism => { withinCentralLeadershipMandate := (((decisionAndDeliberation).or (strategyAndPolicy)).or (majorMattersCoordination)).or (coordinationMechanism) }⟩

theorem art5_central_leadership_mandate_mandate_iff (a b c d : FactStatus) :
    (art5CentralLeadershipMandate.expected a b c d).withinCentralLeadershipMandate = .established ↔
      (a = .established ∨ b = .established ∨ c = .established ∨ d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art5_central_leadership_mandate_mandate_negated_iff (a b c d : FactStatus) :
    (art5CentralLeadershipMandate.expected a b c d).withinCentralLeadershipMandate = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art5_central_leadership_mandate_mandate_undetermined_iff (a b c d : FactStatus) :
    (art5CentralLeadershipMandate.expected a b c d).withinCentralLeadershipMandate = .undetermined ↔
      (¬(a = .established ∨ b = .established ∨ c = .established ∨ d = .established) ∧ ¬(a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第6条第1款：各地区、各部门对工作中收集、产生数据的责任。 -/
@[legal_model] structure Art6RegionalDepartmentResponsibilityOutcome where
  /-- responsibilityApplies -/
  responsibilityApplies : FactStatus

@[legal_model] def art6RegionalDepartmentResponsibility :
    LegalModel (FactStatus → FactStatus → Art6RegionalDepartmentResponsibilityOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 6 "1" "各地区、各部门对本地区、本部门工作中收集和产生的数据及数据安全负责。"
     methods := [.literal]
     conclusion := "各地区、各部门对本地区、本部门工作中收集和产生的数据及数据安全负责；数据属于该地区、该部门工作中收集、产生时，属地主体的数据安全责任成立。"
     scopeNote := "本条为责任主体配置条款，不设定行为罚则；责任的具体承担方式依职权范围及有关规定。"
     externalFacts := ["数据是否来自本地区、本部门工作；数据是否由本地区、本部门工作中收集或产生。"] }, 
   fun withinOwnWork dataCollectedOrProduced => { responsibilityApplies := (withinOwnWork).and (dataCollectedOrProduced) }⟩

theorem art6_regional_department_responsibility_responsibility_iff (a b : FactStatus) :
    (art6RegionalDepartmentResponsibility.expected a b).responsibilityApplies = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> decide

theorem art6_regional_department_responsibility_responsibility_negated_iff (a b : FactStatus) :
    (art6RegionalDepartmentResponsibility.expected a b).responsibilityApplies = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art6_regional_department_responsibility_responsibility_undetermined_iff (a b : FactStatus) :
    (art6RegionalDepartmentResponsibility.expected a b).responsibilityApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> decide

/-- 第6条第2款：行业主管部门对本行业、本领域的数据安全监管职责。 -/
@[legal_model] structure Art6SectorRegulatorResponsibilityOutcome where
  /-- regulatoryDutyApplies -/
  regulatoryDutyApplies : FactStatus

@[legal_model] def art6SectorRegulatorResponsibility :
    LegalModel (FactStatus → FactStatus → Art6SectorRegulatorResponsibilityOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 6 "2" "工业、电信、交通、金融、自然资源、卫生健康、教育、科技等主管部门承担本行业、本领域数据安全监管职责。"
     methods := [.literal]
     conclusion := "工业、电信、交通、金融、自然资源、卫生健康、教育、科技等主管部门承担本行业、本领域数据安全监管职责；主体与行业领域同时成立时监管职责成立。"
     scopeNote := "本条为监管职责配置条款；“等主管部门”为开放式列举，未列举的同类行业主管部门由外部事实认定。"
     externalFacts := ["该机关是否属于列明行业主管部门之一；该事项是否属于本行业、本领域的数据安全监管。"] }, 
   fun isSectorCompetentAuthority withinSectorOrField => { regulatoryDutyApplies := (isSectorCompetentAuthority).and (withinSectorOrField) }⟩

theorem art6_sector_regulator_responsibility_regulatory_duty_iff (a b : FactStatus) :
    (art6SectorRegulatorResponsibility.expected a b).regulatoryDutyApplies = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> decide

theorem art6_sector_regulator_responsibility_regulatory_duty_negated_iff (a b : FactStatus) :
    (art6SectorRegulatorResponsibility.expected a b).regulatoryDutyApplies = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art6_sector_regulator_responsibility_regulatory_duty_undetermined_iff (a b : FactStatus) :
    (art6SectorRegulatorResponsibility.expected a b).regulatoryDutyApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> decide

/-- 第6条第3款：公安机关、国家安全机关等在各自职责范围内的数据安全监管职责。 -/
@[legal_model] structure Art6SecurityAuthorityResponsibilityOutcome where
  /-- regulatoryDutyApplies -/
  regulatoryDutyApplies : FactStatus

@[legal_model] def art6SecurityAuthorityResponsibility :
    LegalModel (FactStatus → FactStatus → FactStatus → Art6SecurityAuthorityResponsibilityOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 6 "3" "公安机关、国家安全机关等依照本法和有关法律、行政法规的规定，在各自职责范围内承担数据安全监管职责。"
     methods := [.literal]
     conclusion := "公安机关、国家安全机关等依照本法和有关法律、行政法规的规定，在各自职责范围内承担数据安全监管职责；主体、职责范围与法定依据同时成立时监管职责成立。"
     scopeNote := "本条为监管职责配置条款，不取代第35条等具体职权的另行规定。"
     externalFacts := ["该机关是否属于公安机关、国家安全机关等；是否在各自职责范围内；是否有本法和有关法律、行政法规的依据。"] }, 
   fun isPublicSecurityOrStateSecurityAuthority withinOwnDutyScope asProvidedByLaw => { regulatoryDutyApplies := ((isPublicSecurityOrStateSecurityAuthority).and (withinOwnDutyScope)).and (asProvidedByLaw) }⟩

theorem art6_security_authority_responsibility_regulatory_duty_iff (a b c : FactStatus) :
    (art6SecurityAuthorityResponsibility.expected a b c).regulatoryDutyApplies = .established ↔
      (a = .established ∧ b = .established ∧ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art6_security_authority_responsibility_regulatory_duty_negated_iff (a b c : FactStatus) :
    (art6SecurityAuthorityResponsibility.expected a b c).regulatoryDutyApplies = .negated ↔
      (a = .negated ∨ b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art6_security_authority_responsibility_regulatory_duty_undetermined_iff (a b c : FactStatus) :
    (art6SecurityAuthorityResponsibility.expected a b c).regulatoryDutyApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ c = .established) ∧ ¬(a = .negated ∨ b = .negated ∨ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第6条第4款：国家网信部门统筹协调网络数据安全和相关监管工作。 -/
@[legal_model] structure Art6CyberspaceDepartmentCoordinationOutcome where
  /-- coordinationDutyApplies -/
  coordinationDutyApplies : FactStatus

@[legal_model] def art6CyberspaceDepartmentCoordination :
    LegalModel (FactStatus → FactStatus → FactStatus → Art6CyberspaceDepartmentCoordinationOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 6 "4" "国家网信部门依照本法和有关法律、行政法规的规定，负责统筹协调网络数据安全和相关监管工作。"
     methods := [.literal]
     conclusion := "国家网信部门依照本法和有关法律、行政法规的规定，负责统筹协调网络数据安全和相关监管工作；主体、事项与法定依据同时成立时统筹协调职责成立。"
     scopeNote := "本条为职责配置条款；仅确认国家网信部门的统筹协调职责范围。"
     externalFacts := ["该机关是否为国家网信部门；事项是否属于网络数据安全和相关监管工作；是否有本法和有关法律、行政法规的依据。"] }, 
   fun isCyberspaceAdministration cyberspaceDataSecurityMatter asProvidedByLaw => { coordinationDutyApplies := ((isCyberspaceAdministration).and (cyberspaceDataSecurityMatter)).and (asProvidedByLaw) }⟩

theorem art6_cyberspace_department_coordination_coordination_duty_iff (a b c : FactStatus) :
    (art6CyberspaceDepartmentCoordination.expected a b c).coordinationDutyApplies = .established ↔
      (a = .established ∧ b = .established ∧ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art6_cyberspace_department_coordination_coordination_duty_negated_iff (a b c : FactStatus) :
    (art6CyberspaceDepartmentCoordination.expected a b c).coordinationDutyApplies = .negated ↔
      (a = .negated ∨ b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art6_cyberspace_department_coordination_coordination_duty_undetermined_iff (a b c : FactStatus) :
    (art6CyberspaceDepartmentCoordination.expected a b c).coordinationDutyApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ c = .established) ∧ ¬(a = .negated ∨ b = .negated ∨ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第7条：国家数据政策取向（权益保护、鼓励利用、有序流动、数字经济）。 -/
@[legal_model] structure Art7StateDataPolicyOutcome where
  /-- withinStatePolicyScope -/
  withinStatePolicyScope : FactStatus

@[legal_model] def art7StateDataPolicy :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art7StateDataPolicyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 7 "1" "国家保护个人、组织与数据有关的权益，鼓励数据依法合理有效利用，保障数据依法有序自由流动，促进以数据为关键要素的数字经济发展。"
     methods := [.literal]
     conclusion := "国家保护个人、组织与数据有关的权益，鼓励数据依法合理有效利用，保障数据依法有序自由流动，促进以数据为关键要素的数字经济发展；落入四项政策取向之一即属本条政策射程。"
     scopeNote := "本条为国家政策取向条款，不设行为义务和罚则；用于目的解释与体系定位。"
     externalFacts := ["该措施是否属于保护数据权益、鼓励数据利用、保障有序自由流动或促进数字经济发展之一。"] }, 
   fun protectsDataRights encouragesDataUse guaranteesOrderlyFreeFlow promotesDigitalEconomy => { withinStatePolicyScope := (((protectsDataRights).or (encouragesDataUse)).or (guaranteesOrderlyFreeFlow)).or (promotesDigitalEconomy) }⟩

theorem art7_state_data_policy_policy_scope_iff (a b c d : FactStatus) :
    (art7StateDataPolicy.expected a b c d).withinStatePolicyScope = .established ↔
      (a = .established ∨ b = .established ∨ c = .established ∨ d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art7_state_data_policy_policy_scope_negated_iff (a b c d : FactStatus) :
    (art7StateDataPolicy.expected a b c d).withinStatePolicyScope = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art7_state_data_policy_policy_scope_undetermined_iff (a b c d : FactStatus) :
    (art7StateDataPolicy.expected a b c d).withinStatePolicyScope = .undetermined ↔
      (¬(a = .established ∨ b = .established ∨ c = .established ∨ d = .established) ∧ ¬(a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第8条：开展数据处理活动的一般义务与禁止性要求。 -/
@[legal_model] structure Art8LawfulDataProcessingDutyOutcome where
  /-- obligationApplies -/
  obligationApplies : FactStatus
  /-- violated -/
  violated : FactStatus

@[legal_model] def art8LawfulDataProcessingDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art8LawfulDataProcessingDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 8 "1" "开展数据处理活动，应当遵守法律、法规，尊重社会公德和伦理，遵守商业道德和职业道德，诚实守信，履行数据安全保护义务，承担社会责任，不得危害国家安全、公共利益，不得损害个人、组织的合法权益。"
     methods := [.literal]
     conclusion := "开展数据处理活动应当依照法律、法规，遵守社会公德和伦理、商业道德和职业道德，诚实守信，履行数据安全保护义务，承担社会责任，不得危害国家安全、公共利益，不得损害个人、组织的合法权益。开展数据处理活动时义务成立；合规、履约两项要求任一被否定，或两类法益损害任一成立时违反成立；义务不成立时违反不成立。"
     scopeNote := "本条为一般原则性义务条款；具体罚则见第六章及分则条文。条文中的“等”与弹性表述由外部事实认定，不在模型内细化。"
     externalFacts := ["是否开展数据处理活动；是否依法依规并遵守公德伦理、职业道德、诚实守信；是否履行数据安全保护义务并承担社会责任；是否危害国家安全、公共利益；是否损害个人、组织合法权益。"] }, 
   fun conductsDataProcessing compliesWithLawsAndEthics performsSecurityObligationAndSocialResponsibility harmsStateOrPublicInterest harmsIndividualOrgRights => { obligationApplies := conductsDataProcessing, violated := (conductsDataProcessing).and (((((compliesWithLawsAndEthics).not).or ((performsSecurityObligationAndSocialResponsibility).not)).or (harmsStateOrPublicInterest)).or (harmsIndividualOrgRights)) }⟩

theorem art8_lawful_data_processing_duty_duty_iff (a b c d e : FactStatus) :
    (art8LawfulDataProcessingDuty.expected a b c d e).obligationApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art8_lawful_data_processing_duty_duty_negated_iff (a b c d e : FactStatus) :
    (art8LawfulDataProcessingDuty.expected a b c d e).obligationApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art8_lawful_data_processing_duty_duty_undetermined_iff (a b c d e : FactStatus) :
    (art8LawfulDataProcessingDuty.expected a b c d e).obligationApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art8_lawful_data_processing_duty_violation_iff (a b c d e : FactStatus) :
    (art8LawfulDataProcessingDuty.expected a b c d e).violated = .established ↔
      (a = .established ∧ (b = .negated ∨ c = .negated ∨ d = .established ∨ e = .established)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art8_lawful_data_processing_duty_violation_negated_iff (a b c d e : FactStatus) :
    (art8LawfulDataProcessingDuty.expected a b c d e).violated = .negated ↔
      (a = .negated ∨ (b = .established ∧ c = .established ∧ d = .negated ∧ e = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art8_lawful_data_processing_duty_violation_undetermined_iff (a b c d e : FactStatus) :
    (art8LawfulDataProcessingDuty.expected a b c d e).violated = .undetermined ↔
      (¬(a = .established ∧ (b = .negated ∨ c = .negated ∨ d = .established ∨ e = .established)) ∧ ¬(a = .negated ∨ (b = .established ∧ c = .established ∧ d = .negated ∧ e = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 第9条：数据安全宣传普及与全社会共同参与的共同支持。 -/
@[legal_model] structure Art9AwarenessAndParticipationSupportOutcome where
  /-- withinStateSupportScope -/
  withinStateSupportScope : FactStatus

@[legal_model] def art9AwarenessAndParticipationSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → Art9AwarenessAndParticipationSupportOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 9 "1" "国家支持开展数据安全知识宣传普及，提高全社会的数据安全保护意识和水平，推动有关部门、行业组织、科研机构、企业、个人等共同参与数据安全保护工作，形成全社会共同维护数据安全和促进发展的良好环境。"
     methods := [.literal]
     conclusion := "国家支持开展数据安全知识宣传普及工作，提高全社会数据安全保护意识和水平，推动有关部门、行业组织、科研机构、企业、个人等共同参与数据安全保护工作；属于三项活动之一即落入国家支持范围。"
     scopeNote := "本条为国家支持条款，不设罚则；只判定活动是否落入国家支持的政策范围。"
     externalFacts := ["是否为数据安全知识宣传普及；是否旨在提高全社会数据安全保护意识和水平；是否推动多方共同参与数据安全保护。"] }, 
   fun awarenessDissemination awarenessImprovement multiStakeholderParticipation => { withinStateSupportScope := ((awarenessDissemination).or (awarenessImprovement)).or (multiStakeholderParticipation) }⟩

theorem art9_awareness_and_participation_support_support_scope_iff (a b c : FactStatus) :
    (art9AwarenessAndParticipationSupport.expected a b c).withinStateSupportScope = .established ↔
      (a = .established ∨ b = .established ∨ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art9_awareness_and_participation_support_support_scope_negated_iff (a b c : FactStatus) :
    (art9AwarenessAndParticipationSupport.expected a b c).withinStateSupportScope = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art9_awareness_and_participation_support_support_scope_undetermined_iff (a b c : FactStatus) :
    (art9AwarenessAndParticipationSupport.expected a b c).withinStateSupportScope = .undetermined ↔
      (¬(a = .established ∨ b = .established ∨ c = .established) ∧ ¬(a = .negated ∧ b = .negated ∧ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第10条：行业组织的自律与会员指导义务。 -/
@[legal_model] structure Art10IndustryOrganizationDutyOutcome where
  /-- dutyApplies -/
  dutyApplies : FactStatus
  /-- violated -/
  violated : FactStatus

@[legal_model] def art10IndustryOrganizationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art10IndustryOrganizationDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 10 "1" "相关行业组织按照章程，依法制定数据安全行为规范和团体标准，加强行业自律，指导会员加强数据安全保护，提高数据安全保护水平，促进行业健康发展。"
     methods := [.literal]
     conclusion := "相关行业组织按照章程，依法制定数据安全行为规范和团体标准，加强行业自律，指导会员加强数据安全保护，提高数据安全保护水平。行业组织按章程活动时义务成立；制定规范标准、行业自律、指导会员三项要求任一未履行时违反成立。"
     scopeNote := "本条为行业组织自律义务条款，不含直接罚则；违反者由行业管理或其他规范处理。"
     externalFacts := ["是否相关行业组织；是否按照章程；是否依法制定行为规范和团体标准；是否加强行业自律；是否指导会员加强保护。"] }, 
   fun isIndustryOrganization actsPerCharter formulatesNormsAndStandards strengthensSelfDiscipline guidesMembers => { dutyApplies := (isIndustryOrganization).and (actsPerCharter), violated := ((isIndustryOrganization).and (actsPerCharter)).and ((((formulatesNormsAndStandards).and (strengthensSelfDiscipline)).and (guidesMembers)).not) }⟩

theorem art10_industry_organization_duty_duty_iff (a b c d e : FactStatus) :
    (art10IndustryOrganizationDuty.expected a b c d e).dutyApplies = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art10_industry_organization_duty_duty_negated_iff (a b c d e : FactStatus) :
    (art10IndustryOrganizationDuty.expected a b c d e).dutyApplies = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art10_industry_organization_duty_duty_undetermined_iff (a b c d e : FactStatus) :
    (art10IndustryOrganizationDuty.expected a b c d e).dutyApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art10_industry_organization_duty_violation_iff (a b c d e : FactStatus) :
    (art10IndustryOrganizationDuty.expected a b c d e).violated = .established ↔
      (a = .established ∧ b = .established ∧ ((c = .negated ∨ d = .negated ∨ e = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art10_industry_organization_duty_violation_negated_iff (a b c d e : FactStatus) :
    (art10IndustryOrganizationDuty.expected a b c d e).violated = .negated ↔
      (a = .negated ∨ b = .negated ∨ ((c = .established ∧ d = .established ∧ e = .established))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art10_industry_organization_duty_violation_undetermined_iff (a b c d e : FactStatus) :
    (art10IndustryOrganizationDuty.expected a b c d e).violated = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ ((c = .negated ∨ d = .negated ∨ e = .negated))) ∧ ¬(a = .negated ∨ b = .negated ∨ ((c = .established ∧ d = .established ∧ e = .established)))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 第11条：数据安全国际交流合作与规则参与。 -/
@[legal_model] structure Art11InternationalCooperationOutcome where
  /-- withinInternationalCooperationScope -/
  withinInternationalCooperationScope : FactStatus

@[legal_model] def art11InternationalCooperation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art11InternationalCooperationOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 11 "1" "国家积极开展数据安全治理、数据开发利用等领域的国际交流与合作，参与数据安全相关国际规则和标准的制定，促进数据跨境安全、自由流动。"
     methods := [.literal]
     conclusion := "国家积极开展数据安全治理、数据开发利用等领域的国际交流与合作，参与数据安全相关国际规则和标准的制定，促进数据安全跨境流动；属于四项国际合作事项之一即落入本条范围。"
     scopeNote := "本条为国家对外合作政策条款，不设罚则。"
     externalFacts := ["是否属于数据安全治理领域国际交流合作；是否属于数据开发利用领域国际交流合作；是否参与国际规则标准制定；是否促进数据安全跨境流动。"] }, 
   fun governanceExchange useExchange internationalRuleMaking crossBorderFlowPromotion => { withinInternationalCooperationScope := (((governanceExchange).or (useExchange)).or (internationalRuleMaking)).or (crossBorderFlowPromotion) }⟩

theorem art11_international_cooperation_cooperation_scope_iff (a b c d : FactStatus) :
    (art11InternationalCooperation.expected a b c d).withinInternationalCooperationScope = .established ↔
      (a = .established ∨ b = .established ∨ c = .established ∨ d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art11_international_cooperation_cooperation_scope_negated_iff (a b c d : FactStatus) :
    (art11InternationalCooperation.expected a b c d).withinInternationalCooperationScope = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art11_international_cooperation_cooperation_scope_undetermined_iff (a b c d : FactStatus) :
    (art11InternationalCooperation.expected a b c d).withinInternationalCooperationScope = .undetermined ↔
      (¬(a = .established ∨ b = .established ∨ c = .established ∨ d = .established) ∧ ¬(a = .negated ∧ b = .negated ∧ c = .negated ∧ d = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第12条第1款：任何个人、组织的投诉举报权及其行使（权利成立不以已经投诉举报为前提）。 -/
@[legal_model] structure Art12ComplaintReportingRightOutcome where
  /-- rightApplies -/
  rightApplies : FactStatus
  /-- rightExercised -/
  rightExercised : FactStatus

@[legal_model] def art12ComplaintReportingRight :
    LegalModel (FactStatus → FactStatus → FactStatus → Art12ComplaintReportingRightOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 12 "1" "任何个人、组织都有权对违反本法规定的行为向有关主管部门投诉、举报。收到投诉、举报的部门应当及时依法处理。"
     methods := [.literal]
     conclusion := "任何个人、组织都有权对违反本法规定的行为向有关主管部门投诉、举报。权利成立只要求主体为个人、组织且存在违反本法规定的行为，不依赖是否已经实际投诉、举报；在权利成立的基础上，向有关主管部门实际提出投诉、举报时，权利行使成立。未实际投诉举报只否定权利行使，不否定投诉举报权本身。"
     scopeNote := "本条为权利赋予条款：投诉举报权的成立与权利的实际行使分列两个字段判定；未行使权利不等于没有权利，亦不判断投诉处理结果。投诉对象须为有关主管部门，向其他机关或个人反映不落入权利行使字段。"
     externalFacts := ["是否为个人或组织；是否存在违反本法规定的行为；是否向有关主管部门投诉、举报。"] }, 
   fun isIndividualOrOrganization violationOfThisLaw complaintToCompetentDepartment => { rightApplies := (isIndividualOrOrganization).and (violationOfThisLaw), rightExercised := ((isIndividualOrOrganization).and (violationOfThisLaw)).and (complaintToCompetentDepartment) }⟩

theorem art12_complaint_reporting_right_right_iff (a b c : FactStatus) :
    (art12ComplaintReportingRight.expected a b c).rightApplies = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art12_complaint_reporting_right_right_negated_iff (a b c : FactStatus) :
    (art12ComplaintReportingRight.expected a b c).rightApplies = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art12_complaint_reporting_right_right_undetermined_iff (a b c : FactStatus) :
    (art12ComplaintReportingRight.expected a b c).rightApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art12_complaint_reporting_right_exercise_iff (a b c : FactStatus) :
    (art12ComplaintReportingRight.expected a b c).rightExercised = .established ↔
      (a = .established ∧ b = .established ∧ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art12_complaint_reporting_right_exercise_negated_iff (a b c : FactStatus) :
    (art12ComplaintReportingRight.expected a b c).rightExercised = .negated ↔
      (a = .negated ∨ b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art12_complaint_reporting_right_exercise_undetermined_iff (a b c : FactStatus) :
    (art12ComplaintReportingRight.expected a b c).rightExercised = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ c = .established) ∧ ¬(a = .negated ∨ b = .negated ∨ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide



-- 第12条反例回归：主体与违法行为成立、尚未投诉举报时，投诉举报权仍成立而行使否定
theorem art12_right_holds_without_exercise :
    (art12ComplaintReportingRight.expected .established .established .negated).rightApplies = .established ∧
    (art12ComplaintReportingRight.expected .established .established .negated).rightExercised = .negated := by
  decide

-- 第12条反例回归：向有关主管部门提出投诉举报时，权利行使成立
theorem art12_exercise_holds_when_complaint_to_competent_department :
    (art12ComplaintReportingRight.expected .established .established .established).rightExercised = .established := by
  decide


/-- 第12条第1款后段：收到投诉举报部门的及时依法处理义务。 -/
@[legal_model] structure Art12ComplaintHandlingDutyOutcome where
  /-- dutyApplies -/
  dutyApplies : FactStatus
  /-- violated -/
  violated : FactStatus

@[legal_model] def art12ComplaintHandlingDuty :
    LegalModel (FactStatus → FactStatus → Art12ComplaintHandlingDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 12 "1" "任何个人、组织都有权对违反本法规定的行为向有关主管部门投诉、举报。收到投诉、举报的部门应当及时依法处理。"
     methods := [.literal]
     conclusion := "收到投诉、举报的部门应当及时依法处理；收到投诉、举报时处理义务成立；未及时依法处理的，违反成立。"
     scopeNote := "本条为受理部门处理义务条款；“及时”的具体期限由其他规定或裁量确定，模型只判断是否明确未依法及时处理。"
     externalFacts := ["是否收到投诉、举报；是否及时依法处理。"] }, 
   fun receivesComplaint timelyLawfulHandling => { dutyApplies := receivesComplaint, violated := (receivesComplaint).and ((timelyLawfulHandling).not) }⟩

theorem art12_complaint_handling_duty_duty_iff (a b : FactStatus) :
    (art12ComplaintHandlingDuty.expected a b).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> decide

theorem art12_complaint_handling_duty_duty_negated_iff (a b : FactStatus) :
    (art12ComplaintHandlingDuty.expected a b).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> decide

theorem art12_complaint_handling_duty_duty_undetermined_iff (a b : FactStatus) :
    (art12ComplaintHandlingDuty.expected a b).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> decide

theorem art12_complaint_handling_duty_violation_iff (a b : FactStatus) :
    (art12ComplaintHandlingDuty.expected a b).violated = .established ↔
      (a = .established ∧ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art12_complaint_handling_duty_violation_negated_iff (a b : FactStatus) :
    (art12ComplaintHandlingDuty.expected a b).violated = .negated ↔
      (a = .negated ∨ b = .established) := by
  cases a <;> cases b <;> decide

theorem art12_complaint_handling_duty_violation_undetermined_iff (a b : FactStatus) :
    (art12ComplaintHandlingDuty.expected a b).violated = .undetermined ↔
      (¬(a = .established ∧ b = .negated) ∧ ¬(a = .negated ∨ b = .established)) := by
  cases a <;> cases b <;> decide

/-- 第12条第2款：投诉举报人信息保密与权益保护义务。 -/
@[legal_model] structure Art12ReporterConfidentialityDutyOutcome where
  /-- dutyApplies -/
  dutyApplies : FactStatus
  /-- violated -/
  violated : FactStatus

@[legal_model] def art12ReporterConfidentialityDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → Art12ReporterConfidentialityDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 12 "2" "有关主管部门应当对投诉、举报人的相关信息予以保密，保护投诉、举报人的合法权益。"
     methods := [.literal]
     conclusion := "有关主管部门应当对投诉、举报人的相关信息予以保密，保护投诉、举报人的合法权益；主管部门掌握投诉、举报人信息时义务成立；未予保密或未保护其合法权益的，违反成立。"
     scopeNote := "本条为投诉举报人信息保护的义务条款，不设独立罚则。"
     externalFacts := ["是否掌握投诉、举报人相关信息；是否予以保密；是否保护投诉、举报人的合法权益。"] }, 
   fun holdsReporterInformation keepsInformationConfidential protectsReporterRights => { dutyApplies := holdsReporterInformation, violated := (holdsReporterInformation).and (((keepsInformationConfidential).and (protectsReporterRights)).not) }⟩

theorem art12_reporter_confidentiality_duty_duty_iff (a b c : FactStatus) :
    (art12ReporterConfidentialityDuty.expected a b c).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem art12_reporter_confidentiality_duty_duty_negated_iff (a b c : FactStatus) :
    (art12ReporterConfidentialityDuty.expected a b c).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem art12_reporter_confidentiality_duty_duty_undetermined_iff (a b c : FactStatus) :
    (art12ReporterConfidentialityDuty.expected a b c).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> decide

theorem art12_reporter_confidentiality_duty_violation_iff (a b c : FactStatus) :
    (art12ReporterConfidentialityDuty.expected a b c).violated = .established ↔
      (a = .established ∧ ((b = .negated ∨ c = .negated))) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art12_reporter_confidentiality_duty_violation_negated_iff (a b c : FactStatus) :
    (art12ReporterConfidentialityDuty.expected a b c).violated = .negated ↔
      (a = .negated ∨ ((b = .established ∧ c = .established))) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art12_reporter_confidentiality_duty_violation_undetermined_iff (a b c : FactStatus) :
    (art12ReporterConfidentialityDuty.expected a b c).violated = .undetermined ↔
      (¬(a = .established ∧ ((b = .negated ∨ c = .negated))) ∧ ¬(a = .negated ∨ ((b = .established ∧ c = .established)))) := by
  cases a <;> cases b <;> cases c <;> decide

end CnLaw.Semantics.Economic.DataSecurity.GeneralProvisions
