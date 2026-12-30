import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国数据安全法》第五章 政务数据安全与开放（第 37、39–43 条）

本章规定国家机关的政务数据安全义务与政务数据开放要求：

- 第37条：国家推进电子政务建设、提高政务数据质量与服务能力；
- 第39条：国家机关建立数据安全管理制度、落实保护责任；
- 第40条：委托建设运维与存储加工政务数据的批准、监督与受托方义务；
- 第41条：政务数据公开的原则、及时准确要求与法定例外；
- 第42条：政务数据开放目录与统一开放平台；
- 第43条：法律、法规授权的公共管理组织的准用。

第38条（国家机关收集使用数据的法定职责范围与保密义务）已由 `ProtectionAndReporting` 模块覆盖。
-/

namespace CnLaw.Semantics.Economic.DataSecurity.GovernmentData
open CnLaw CnLaw.Organization

/-- 第37条：国家推进电子政务建设，提高政务数据质量与服务能力。 -/
@[legal_model] structure Art37EGovernmentDataQualityOutcome where
  /-- 是否落入国家大力推进电子政务建设的范围 -/
  inPromotionScope : FactStatus
  /-- 政务数据是否同时满足科学性、准确性、时效性并提升服务能力 -/
  meetsQualityAndServiceGoals : FactStatus

@[legal_model] def art37EGovernmentDataQuality :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art37EGovernmentDataQualityOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 37 "1" "国家大力推进电子政务建设，提高政务数据的科学性、准确性、时效性，提升运用数据服务经济社会发展的能力。"
     methods := [.literal]
     conclusion := "本条为国家的政务数据建设推进条款：国家大力推进电子政务建设即落入本条范围；政务数据达到科学性、准确性、时效性并提升运用数据服务经济社会发展的能力时，符合本条设定的质量与服务目标。"
     scopeNote := "本条是促进型条款，未对个人或组织设定可直接强制执行的义务，亦不设罚则；四项质量与服务目标为并列要求，本模型不对任何单一指标作程度判断。"
     externalFacts := ["是否在推进电子政务建设；政务数据是否具有科学性；是否具有准确性；是否具有时效性；是否提升运用数据服务经济社会发展的能力。"] }, 
   fun promotesEGovernment improvesScientificity improvesAccuracy improvesTimeliness improvesServiceCapacity => { inPromotionScope := promotesEGovernment, meetsQualityAndServiceGoals := (((improvesScientificity).and (improvesAccuracy)).and (improvesTimeliness)).and (improvesServiceCapacity) }⟩

theorem art37_egovernment_data_quality_scope_iff (a b c d e : FactStatus) :
    (art37EGovernmentDataQuality.expected a b c d e).inPromotionScope = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art37_egovernment_data_quality_scope_negated_iff (a b c d e : FactStatus) :
    (art37EGovernmentDataQuality.expected a b c d e).inPromotionScope = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art37_egovernment_data_quality_scope_undetermined_iff (a b c d e : FactStatus) :
    (art37EGovernmentDataQuality.expected a b c d e).inPromotionScope = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art37_egovernment_data_quality_quality_service_iff (a b c d e : FactStatus) :
    (art37EGovernmentDataQuality.expected a b c d e).meetsQualityAndServiceGoals = .established ↔
      (b = .established ∧ c = .established ∧ d = .established ∧ e = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art37_egovernment_data_quality_quality_service_negated_iff (a b c d e : FactStatus) :
    (art37EGovernmentDataQuality.expected a b c d e).meetsQualityAndServiceGoals = .negated ↔
      (b = .negated ∨ c = .negated ∨ d = .negated ∨ e = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art37_egovernment_data_quality_quality_service_undetermined_iff (a b c d e : FactStatus) :
    (art37EGovernmentDataQuality.expected a b c d e).meetsQualityAndServiceGoals = .undetermined ↔
      (¬(b = .established ∧ c = .established ∧ d = .established ∧ e = .established) ∧ ¬(b = .negated ∨ c = .negated ∨ d = .negated ∨ e = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 第39条：国家机关建立健全数据安全管理制度、落实保护责任、保障政务数据安全。 -/
@[legal_model] structure Art39GovernmentDataSecurityManagementDutyOutcome where
  /-- 第39条义务是否适用于该主体（国家机关） -/
  dutyApplies : FactStatus
  /-- 是否违反第39条（主体适格且三项要求至少一项未达成） -/
  violated : FactStatus

@[legal_model] def art39GovernmentDataSecurityManagementDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art39GovernmentDataSecurityManagementDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 39 "1" "国家机关应当依照法律、行政法规的规定，建立健全数据安全管理制度，落实数据安全保护责任，保障政务数据安全。"
     methods := [.literal]
     conclusion := "国家机关是第39条义务主体，须依照法律、行政法规建立健全数据安全管理制度、落实数据安全保护责任并保障政务数据安全。主体为国家机关时义务成立；主体成立且三项要求任一被明确否定时违反成立；主体成立、三项要求全部成立时违反否定；主体成立且无否定事实、存在未查明要求时违反未定；主体被否定时义务与违反均否定；主体未查明、但三项要求全部成立时违反否定（不因主体未查明而称违反未定），三项要求存在未查明项时违反未定。"
     scopeNote := "只判定第39条义务的适用范围与违反是否成立；国家机关责任人的处分依第49条处理，本条本身不设罚则。“依照法律、行政法规”要求具体制度另循上位法依据。"
     externalFacts := ["行为主体是否为国家机关；是否依照法律、行政法规建立健全数据安全管理制度；是否落实数据安全保护责任；是否保障政务数据安全。"] }, 
   fun stateOrgan establishesManagementSystem implementsProtectionResponsibility safeguardsGovernmentData => { dutyApplies := stateOrgan, violated := (stateOrgan).and ((((establishesManagementSystem).and (implementsProtectionResponsibility)).and (safeguardsGovernmentData)).not) }⟩

theorem art39_government_data_security_management_duty_duty_iff (a b c d : FactStatus) :
    (art39GovernmentDataSecurityManagementDuty.expected a b c d).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art39_government_data_security_management_duty_duty_negated_iff (a b c d : FactStatus) :
    (art39GovernmentDataSecurityManagementDuty.expected a b c d).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art39_government_data_security_management_duty_duty_undetermined_iff (a b c d : FactStatus) :
    (art39GovernmentDataSecurityManagementDuty.expected a b c d).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art39_government_data_security_management_duty_violation_iff (a b c d : FactStatus) :
    (art39GovernmentDataSecurityManagementDuty.expected a b c d).violated = .established ↔
      (a = .established ∧ ((b = .negated ∨ c = .negated ∨ d = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art39_government_data_security_management_duty_violation_negated_iff (a b c d : FactStatus) :
    (art39GovernmentDataSecurityManagementDuty.expected a b c d).violated = .negated ↔
      (a = .negated ∨ ((b = .established ∧ c = .established ∧ d = .established))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art39_government_data_security_management_duty_violation_undetermined_iff (a b c d : FactStatus) :
    (art39GovernmentDataSecurityManagementDuty.expected a b c d).violated = .undetermined ↔
      (¬(a = .established ∧ ((b = .negated ∨ c = .negated ∨ d = .negated))) ∧ ¬(a = .negated ∨ ((b = .established ∧ c = .established ∧ d = .established)))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide



-- 第39条回归：主体待核而三项履行要求成立时，义务待核、违反否定
theorem art39_subject_unknown_duty_undetermined_violation_negated :
    (art39GovernmentDataSecurityManagementDuty.expected .undetermined .established .established .established).dutyApplies = .undetermined ∧
    (art39GovernmentDataSecurityManagementDuty.expected .undetermined .established .established .established).violated = .negated := by
  decide

-- 第39条回归：主体成立且任一要求被明确否定时，违反成立
theorem art39_violation_established_when_requirement_negated :
    (art39GovernmentDataSecurityManagementDuty.expected .established .established .negated .established).violated = .established := by
  decide


/-- 第40条前段：国家机关委托他人处理政务数据时的严格批准程序与监督义务。 -/
@[legal_model] structure Art40EntrustmentApprovalAndSupervisionOutcome where
  /-- 第40条前段义务是否启动（是否存在法定委托情形） -/
  dutyApplies : FactStatus
  /-- 是否违反批准与监督义务 -/
  violated : FactStatus

@[legal_model] def art40EntrustmentApprovalAndSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus → Art40EntrustmentApprovalAndSupervisionOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 40 "1" "国家机关委托他人建设、维护电子政务系统，存储、加工政务数据，应当经过严格的批准程序，并应当监督受托方履行相应的数据安全保护义务。"
     methods := [.literal]
     conclusion := "国家机关委托他人建设、维护电子政务系统或存储、加工政务数据的，应当经过严格的批准程序并监督受托方履行相应的数据安全保护义务；委托关系存在而批准程序与监督义务任一未履行时，违反成立。"
     scopeNote := "只判定国家机关一侧的委托批准与监督义务；受托方一侧的义务见第40条后半段模型（art40TrusteeObligations）。“严格”的程序标准由有权机关依相关规定具体化，本模型仅确认是否经过该类程序。"
     externalFacts := ["是否存在国家机关委托他人建设、维护电子政务系统或存储、加工政务数据的情形；是否经过严格的批准程序；是否监督受托方履行相应的数据安全保护义务。"] }, 
   fun entrustsEGovernmentOrGovData strictApprovalProcedure supervisesTrustee => { dutyApplies := entrustsEGovernmentOrGovData, violated := (entrustsEGovernmentOrGovData).and (((strictApprovalProcedure).and (supervisesTrustee)).not) }⟩

theorem art40_entrustment_approval_supervision_duty_iff (a b c : FactStatus) :
    (art40EntrustmentApprovalAndSupervision.expected a b c).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem art40_entrustment_approval_supervision_duty_negated_iff (a b c : FactStatus) :
    (art40EntrustmentApprovalAndSupervision.expected a b c).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem art40_entrustment_approval_supervision_duty_undetermined_iff (a b c : FactStatus) :
    (art40EntrustmentApprovalAndSupervision.expected a b c).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> decide

theorem art40_entrustment_approval_supervision_violation_iff (a b c : FactStatus) :
    (art40EntrustmentApprovalAndSupervision.expected a b c).violated = .established ↔
      (a = .established ∧ ((b = .negated ∨ c = .negated))) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art40_entrustment_approval_supervision_violation_negated_iff (a b c : FactStatus) :
    (art40EntrustmentApprovalAndSupervision.expected a b c).violated = .negated ↔
      (a = .negated ∨ ((b = .established ∧ c = .established))) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art40_entrustment_approval_supervision_violation_undetermined_iff (a b c : FactStatus) :
    (art40EntrustmentApprovalAndSupervision.expected a b c).violated = .undetermined ↔
      (¬(a = .established ∧ ((b = .negated ∨ c = .negated))) ∧ ¬(a = .negated ∨ ((b = .established ∧ c = .established)))) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第40条后段：受托方的数据安全保护义务与擅自处置禁止。 -/
@[legal_model] structure Art40TrusteeObligationsOutcome where
  /-- 第40条后段义务是否适用于该主体（受托方） -/
  dutyApplies : FactStatus
  /-- 是否违反受托方义务（未履行保护义务或实施任一擅自处置行为） -/
  violated : FactStatus

@[legal_model] def art40TrusteeObligations :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art40TrusteeObligationsOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 40 "1" "受托方应当依照法律、法规的规定和合同约定履行数据安全保护义务，不得擅自留存、使用、泄露或者向他人提供政务数据。"
     methods := [.literal]
     conclusion := "受托方应当依照法律、法规的规定和合同约定履行数据安全保护义务，不得擅自留存、使用、泄露或者向他人提供政务数据；受托方未履行保护义务或者实施任一擅自处置行为的，违反成立。"
     scopeNote := "只判定受托方一侧的义务与违反；国家机关一侧的批准与监督义务见 art40EntrustmentApprovalAndSupervision。“擅自”以是否取得委托方或有权机关授权为事实判断；义务内容以法律、法规和合同约定为准。"
     externalFacts := ["是否属于受托方；是否依照法律、法规的规定和合同约定履行数据安全保护义务；是否擅自留存、使用、泄露或向他人提供政务数据。"] }, 
   fun trustee performsDataSecurityObligations retainsWithoutAuthorization usesWithoutAuthorization disclosesWithoutAuthorization providesToOthersWithoutAuthorization => { dutyApplies := trustee, violated := (trustee).and ((((((performsDataSecurityObligations).not).or (retainsWithoutAuthorization)).or (usesWithoutAuthorization)).or (disclosesWithoutAuthorization)).or (providesToOthersWithoutAuthorization)) }⟩

theorem art40_trustee_obligations_duty_iff (a b c d e f : FactStatus) :
    (art40TrusteeObligations.expected a b c d e f).dutyApplies = .established ↔
      a = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art40_trustee_obligations_duty_negated_iff (a b c d e f : FactStatus) :
    (art40TrusteeObligations.expected a b c d e f).dutyApplies = .negated ↔
      a = .negated := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art40_trustee_obligations_duty_undetermined_iff (a b c d e f : FactStatus) :
    (art40TrusteeObligations.expected a b c d e f).dutyApplies = .undetermined ↔
      a = .undetermined := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art40_trustee_obligations_violation_iff (a b c d e f : FactStatus) :
    (art40TrusteeObligations.expected a b c d e f).violated = .established ↔
      (a = .established ∧ (b = .negated ∨ c = .established ∨ d = .established ∨ e = .established ∨ f = .established)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art40_trustee_obligations_violation_negated_iff (a b c d e f : FactStatus) :
    (art40TrusteeObligations.expected a b c d e f).violated = .negated ↔
      (a = .negated ∨ (b = .established ∧ c = .negated ∧ d = .negated ∧ e = .negated ∧ f = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art40_trustee_obligations_violation_undetermined_iff (a b c d e f : FactStatus) :
    (art40TrusteeObligations.expected a b c d e f).violated = .undetermined ↔
      (¬(a = .established ∧ (b = .negated ∨ c = .established ∨ d = .established ∨ e = .established ∨ f = .established)) ∧ ¬(a = .negated ∨ (b = .established ∧ c = .negated ∧ d = .negated ∧ e = .negated ∧ f = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- 第41条：政务数据公开的原则、及时准确要求与法定不公开例外。 -/
@[legal_model] structure Art41GovernmentDataDisclosureDutyOutcome where
  /-- 公开义务是否适用（国家机关且不属于依法不予公开的情形） -/
  dutyApplies : FactStatus
  /-- 是否违反政务数据公开义务 -/
  violated : FactStatus

@[legal_model] def art41GovernmentDataDisclosureDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art41GovernmentDataDisclosureDutyOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 41 "1" "国家机关应当遵循公正、公平、便民的原则，按照规定及时、准确地公开政务数据。依法不予公开的除外。"
     methods := [.literal]
     conclusion := "国家机关应当遵循公正、公平、便民的原则，按照规定及时、准确地公开政务数据；依法不予公开的除外。主体适格且不存在法定不公开事由时公开义务适用；原则与及时准确公开要求任一未满足时违反成立。存在法定不公开事由时，公开义务及违反均被否定。"
     scopeNote := "只判定第41条公开义务的适用与违反；“依法不予公开”指向其他法律、行政法规规定的例外情形，其具体范围由该等规定确定。公开的具体方式、期限依“按照规定”所指向的规定认定。"
     externalFacts := ["主体是否为国家机关；是否属于依法不予公开的情形；是否遵循公正、公平、便民的原则；是否按照规定及时、准确地公开政务数据。"] }, 
   fun stateOrgan lawfullyExemptFromDisclosure followsFairJustConvenientPrinciples disclosesTimelyAccuratelyPerRules => { dutyApplies := (stateOrgan).and ((lawfullyExemptFromDisclosure).not), violated := ((stateOrgan).and ((lawfullyExemptFromDisclosure).not)).and (((followsFairJustConvenientPrinciples).and (disclosesTimelyAccuratelyPerRules)).not) }⟩

theorem art41_government_data_disclosure_duty_duty_iff (a b c d : FactStatus) :
    (art41GovernmentDataDisclosureDuty.expected a b c d).dutyApplies = .established ↔
      (a = .established ∧ b = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art41_government_data_disclosure_duty_duty_negated_iff (a b c d : FactStatus) :
    (art41GovernmentDataDisclosureDuty.expected a b c d).dutyApplies = .negated ↔
      (a = .negated ∨ b = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art41_government_data_disclosure_duty_duty_undetermined_iff (a b c d : FactStatus) :
    (art41GovernmentDataDisclosureDuty.expected a b c d).dutyApplies = .undetermined ↔
      (¬(a = .established ∧ b = .negated) ∧ ¬(a = .negated ∨ b = .established)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art41_government_data_disclosure_duty_violation_iff (a b c d : FactStatus) :
    (art41GovernmentDataDisclosureDuty.expected a b c d).violated = .established ↔
      (a = .established ∧ b = .negated ∧ ((c = .negated ∨ d = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art41_government_data_disclosure_duty_violation_negated_iff (a b c d : FactStatus) :
    (art41GovernmentDataDisclosureDuty.expected a b c d).violated = .negated ↔
      (a = .negated ∨ b = .established ∨ ((c = .established ∧ d = .established))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art41_government_data_disclosure_duty_violation_undetermined_iff (a b c d : FactStatus) :
    (art41GovernmentDataDisclosureDuty.expected a b c d).violated = .undetermined ↔
      (¬(a = .established ∧ b = .negated ∧ ((c = .negated ∨ d = .negated))) ∧ ¬(a = .negated ∨ b = .established ∨ ((c = .established ∧ d = .established)))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第42条：政务数据开放目录与统一规范、互联互通、安全可控的开放平台。 -/
@[legal_model] structure Art42GovernmentDataOpenCatalogAndPlatformOutcome where
  /-- 制定开放目录并构建开放平台是否落入本条范围 -/
  initiativeApplies : FactStatus
  /-- 开放平台与开放利用是否同时满足四项要求 -/
  meetsPlatformAndUtilizationRequirements : FactStatus

@[legal_model] def art42GovernmentDataOpenCatalogAndPlatform :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art42GovernmentDataOpenCatalogAndPlatformOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 42 "1" "国家制定政务数据开放目录，构建统一规范、互联互通、安全可控的政务数据开放平台，推动政务数据开放利用。"
     methods := [.literal]
     conclusion := "国家制定政务数据开放目录并构建政务数据开放平台即落入本条的开放举措范围；开放平台同时达到统一规范、互联互通、安全可控并推动政务数据开放利用时，满足本条对平台与开放效果的要求。"
     scopeNote := "本条为国家和平台建设层面的促进型条款，不直接对个人或组织设定义务；四项平台及利用要求为并列要求，具体目录编制与平台技术标准另依相关规定认定。"
     externalFacts := ["是否制定政务数据开放目录；是否构建政务数据开放平台；平台是否统一规范；是否互联互通；是否安全可控；是否推动政务数据开放利用。"] }, 
   fun formulatesOpenCatalog buildsOpenPlatform unifiedAndStandardized interconnected secureAndControllable promotesOpenUtilization => { initiativeApplies := (formulatesOpenCatalog).and (buildsOpenPlatform), meetsPlatformAndUtilizationRequirements := (((unifiedAndStandardized).and (interconnected)).and (secureAndControllable)).and (promotesOpenUtilization) }⟩

theorem art42_government_data_open_catalog_platform_initiative_iff (a b c d e f : FactStatus) :
    (art42GovernmentDataOpenCatalogAndPlatform.expected a b c d e f).initiativeApplies = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art42_government_data_open_catalog_platform_initiative_negated_iff (a b c d e f : FactStatus) :
    (art42GovernmentDataOpenCatalogAndPlatform.expected a b c d e f).initiativeApplies = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art42_government_data_open_catalog_platform_initiative_undetermined_iff (a b c d e f : FactStatus) :
    (art42GovernmentDataOpenCatalogAndPlatform.expected a b c d e f).initiativeApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art42_government_data_open_catalog_platform_requirements_iff (a b c d e f : FactStatus) :
    (art42GovernmentDataOpenCatalogAndPlatform.expected a b c d e f).meetsPlatformAndUtilizationRequirements = .established ↔
      (c = .established ∧ d = .established ∧ e = .established ∧ f = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art42_government_data_open_catalog_platform_requirements_negated_iff (a b c d e f : FactStatus) :
    (art42GovernmentDataOpenCatalogAndPlatform.expected a b c d e f).meetsPlatformAndUtilizationRequirements = .negated ↔
      (c = .negated ∨ d = .negated ∨ e = .negated ∨ f = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art42_government_data_open_catalog_platform_requirements_undetermined_iff (a b c d e f : FactStatus) :
    (art42GovernmentDataOpenCatalogAndPlatform.expected a b c d e f).meetsPlatformAndUtilizationRequirements = .undetermined ↔
      (¬(c = .established ∧ d = .established ∧ e = .established ∧ f = .established) ∧ ¬(c = .negated ∨ d = .negated ∨ e = .negated ∨ f = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- 第43条：法律、法规授权的公共管理组织准用第五章规定。 -/
@[legal_model] structure Art43AuthorizedPublicAffairsOrganizationsOutcome where
  /-- 第五章是否准用于该授权组织 -/
  chapterApplies : FactStatus

@[legal_model] def art43AuthorizedPublicAffairsOrganizations :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art43AuthorizedPublicAffairsOrganizationsOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 43 "1" "法律、法规授权的具有管理公共事务职能的组织为履行法定职责开展数据处理活动，适用本章规定。"
     methods := [.literal]
     conclusion := "法律、法规授权的具有管理公共事务职能的组织，为履行法定职责开展数据处理活动的，适用第五章政务数据安全与开放的规定；授权依据、公共事务职能、数据处理活动与法定职责目的四项同时成立时准用成立。"
     scopeNote := "仅判定第五章对授权组织的准用是否成立，不判断该组织在其他章节或本法之外的其他义务；授权须以法律、法规为据，行政机关的内部委托不在本条射程之内。"
     externalFacts := ["是否由法律、法规授权；是否具有管理公共事务职能；是否开展数据处理活动；是否为了履行法定职责。"] }, 
   fun authorizedByLawOrRegulation managesPublicAffairs carriesOutDataProcessing forStatutoryDuty => { chapterApplies := (((authorizedByLawOrRegulation).and (managesPublicAffairs)).and (carriesOutDataProcessing)).and (forStatutoryDuty) }⟩

theorem art43_authorized_public_affairs_organizations_chapter_applies_iff (a b c d : FactStatus) :
    (art43AuthorizedPublicAffairsOrganizations.expected a b c d).chapterApplies = .established ↔
      (a = .established ∧ b = .established ∧ c = .established ∧ d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art43_authorized_public_affairs_organizations_chapter_applies_negated_iff (a b c d : FactStatus) :
    (art43AuthorizedPublicAffairsOrganizations.expected a b c d).chapterApplies = .negated ↔
      (a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art43_authorized_public_affairs_organizations_chapter_applies_undetermined_iff (a b c d : FactStatus) :
    (art43AuthorizedPublicAffairsOrganizations.expected a b c d).chapterApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ c = .established ∧ d = .established) ∧ ¬(a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end CnLaw.Semantics.Economic.DataSecurity.GovernmentData
