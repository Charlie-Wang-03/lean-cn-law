import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国数据安全法》第六章 法律责任（第 44、47–52 条）

本章覆盖监管约谈与第 47–52 条的责任配置：

- 第44条：主管部门对较大安全风险主体的约谈与整改要求；
- 第47条：数据交易中介服务机构违反第33条义务的罚则（含违法所得倍数与定额罚款的分流）；
- 第48条：拒不配合数据调取（违反第35条）与未经批准向外国司法/执法机构提供数据（违反第36条）的罚则；
- 第49条：国家机关不履行数据安全保护义务时对直接责任人员的处分；
- 第50条：监管人员玩忽职守、滥用职权、徇私舞弊的处分；
- 第51条：窃取数据、排除限制竞争、损害合法权益行为转致其他法律处罚；
- 第52条：民事责任、治安管理处罚与刑事责任的衔接。

第45条（违反第27、29、30条数据安全保护义务的阶梯罚则）与第46条（违反第31条向境外提供重要数据的罚则）由 `TieredLiability` 模块覆盖；第48条第2款以第36条关于境内组织、个人未经批准向外国司法或者执法机构提供境内存储数据的禁止为前置。
-/

namespace CnLaw.Semantics.Economic.DataSecurity.LiabilityAndSupervision
open CnLaw CnLaw.Organization

/-- 第44条：主管部门对较大安全风险的约谈权限与整改要求。 -/
@[legal_model] structure Art44RegulatoryInterviewAndRectificationOutcome where
  /-- 约谈权限是否适用（主体、监管职责与较大风险三项同时成立） -/
  interviewPowerApplies : FactStatus
  /-- 约谈与整改要求的作出是否合法（权限、程序与行为同时具备） -/
  interviewAndRectificationLawful : FactStatus

@[legal_model] def art44RegulatoryInterviewAndRectification :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art44RegulatoryInterviewAndRectificationOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 44 "1" "有关主管部门在履行数据安全监管职责中，发现数据处理活动存在较大安全风险的，可以按照规定的权限和程序对有关组织、个人进行约谈，并要求有关组织、个人采取措施进行整改，消除隐患。"
     methods := [.literal]
     conclusion := "有关主管部门在履行数据安全监管职责中发现数据处理活动存在较大安全风险的，可以按照规定的权限和程序对有关组织、个人进行约谈并要求整改、消除隐患。主体、监管职责与较大风险三项同时成立时约谈权限适用；约谈与整改要求同时符合法定权限和程序并实际作出时，属于合法行使。"
     scopeNote := "本条是监管权限条款，“可以”不构成应当约谈的义务，亦不可直接作为处罚依据；约谈是否构成强制措施、整改期限与后果由相关规定另定。本模型只判定权限要件与行使合法性，不判断整改是否完成。"
     externalFacts := ["是否为有关主管部门；是否在履行数据安全监管职责；是否发现数据处理活动存在较大安全风险；是否按照规定的权限和程序；是否进行了约谈；是否要求采取措施整改、消除隐患。"] }, 
   fun competentDepartment inDataSecuritySupervision findsMajorSecurityRisk withinAuthorityAndProcedure conductsInterview requiresRectification => { interviewPowerApplies := ((competentDepartment).and (inDataSecuritySupervision)).and (findsMajorSecurityRisk), interviewAndRectificationLawful := (((((competentDepartment).and (inDataSecuritySupervision)).and (findsMajorSecurityRisk)).and (withinAuthorityAndProcedure)).and (conductsInterview)).and (requiresRectification) }⟩

theorem art44_regulatory_interview_rectification_power_iff (a b c d e f : FactStatus) :
    (art44RegulatoryInterviewAndRectification.expected a b c d e f).interviewPowerApplies = .established ↔
      (a = .established ∧ b = .established ∧ c = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art44_regulatory_interview_rectification_power_negated_iff (a b c d e f : FactStatus) :
    (art44RegulatoryInterviewAndRectification.expected a b c d e f).interviewPowerApplies = .negated ↔
      (a = .negated ∨ b = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art44_regulatory_interview_rectification_power_undetermined_iff (a b c d e f : FactStatus) :
    (art44RegulatoryInterviewAndRectification.expected a b c d e f).interviewPowerApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ c = .established) ∧ ¬(a = .negated ∨ b = .negated ∨ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art44_regulatory_interview_rectification_lawful_exercise_iff (a b c d e f : FactStatus) :
    (art44RegulatoryInterviewAndRectification.expected a b c d e f).interviewAndRectificationLawful = .established ↔
      (a = .established ∧ b = .established ∧ c = .established ∧ d = .established ∧ e = .established ∧ f = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art44_regulatory_interview_rectification_lawful_exercise_negated_iff (a b c d e f : FactStatus) :
    (art44RegulatoryInterviewAndRectification.expected a b c d e f).interviewAndRectificationLawful = .negated ↔
      (a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated ∨ e = .negated ∨ f = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem art44_regulatory_interview_rectification_lawful_exercise_undetermined_iff (a b c d e f : FactStatus) :
    (art44RegulatoryInterviewAndRectification.expected a b c d e f).interviewAndRectificationLawful = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ c = .established ∧ d = .established ∧ e = .established ∧ f = .established) ∧ ¬(a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated ∨ e = .negated ∨ f = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- 第47条：数据交易中介服务机构违反第33条义务的罚则与定额罚款分流。 -/
@[legal_model] structure Art47DataTransactionIntermediaryLiabilityOutcome where
  /-- 违反第33条的罚则是否适用 -/
  liabilityApplies : FactStatus
  /-- 是否适用没有违法所得或不足十万元的定额罚款档 -/
  fixedFineApplies : FactStatus

@[legal_model] def art47DataTransactionIntermediaryLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art47DataTransactionIntermediaryLiabilityOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 47 "1" "从事数据交易中介服务的机构未履行本法第三十三条规定的义务的，由有关主管部门责令改正，没收违法所得，处违法所得一倍以上十倍以下罚款，没有违法所得或者违法所得不足十万元的，处十万元以上一百万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照；对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"
     methods := [.literal]
     conclusion := "从事数据交易中介服务的机构未履行第33条规定的义务的，责任成立；其中没有违法所得或者违法所得不足十万元的，适用十万元以上一百万元以下的定额罚款；其余情形按违法所得一倍以上十倍以下罚款。"
     scopeNote := "只判定责任成立与定额罚款档的适用；责令改正、没收违法所得、暂停业务、停业整顿、吊销证照、对直接责任人员一万元以上十万元以下罚款等后果另依本条处理。第33条义务的具体内容由该条及其模型确定。"
     externalFacts := ["是否为从事数据交易中介服务的机构；是否未履行第33条规定的义务；是否没有违法所得；违法所得是否不足十万元。"] }, 
   fun dataTransactionIntermediary failsArt33Obligations noIllegalGains gainsBelowOneHundredThousand => { liabilityApplies := (dataTransactionIntermediary).and (failsArt33Obligations), fixedFineApplies := ((dataTransactionIntermediary).and (failsArt33Obligations)).and ((noIllegalGains).or (gainsBelowOneHundredThousand)) }⟩

theorem art47_data_transaction_intermediary_liability_liability_iff (a b c d : FactStatus) :
    (art47DataTransactionIntermediaryLiability.expected a b c d).liabilityApplies = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art47_data_transaction_intermediary_liability_liability_negated_iff (a b c d : FactStatus) :
    (art47DataTransactionIntermediaryLiability.expected a b c d).liabilityApplies = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art47_data_transaction_intermediary_liability_liability_undetermined_iff (a b c d : FactStatus) :
    (art47DataTransactionIntermediaryLiability.expected a b c d).liabilityApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art47_data_transaction_intermediary_liability_fixed_fine_iff (a b c d : FactStatus) :
    (art47DataTransactionIntermediaryLiability.expected a b c d).fixedFineApplies = .established ↔
      (a = .established ∧ b = .established ∧ (c = .established ∨ d = .established)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art47_data_transaction_intermediary_liability_fixed_fine_negated_iff (a b c d : FactStatus) :
    (art47DataTransactionIntermediaryLiability.expected a b c d).fixedFineApplies = .negated ↔
      (a = .negated ∨ b = .negated ∨ (c = .negated ∧ d = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art47_data_transaction_intermediary_liability_fixed_fine_undetermined_iff (a b c d : FactStatus) :
    (art47DataTransactionIntermediaryLiability.expected a b c d).fixedFineApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ (c = .established ∨ d = .established)) ∧ ¬(a = .negated ∨ b = .negated ∨ (c = .negated ∧ d = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第48条第1款：违反第35条拒不配合数据调取的责任。 -/
@[legal_model] structure Art48RefusalOfDataRetrievalOutcome where
  /-- 第48条第1款的责任是否成立 -/
  liabilityApplies : FactStatus

@[legal_model] def art48RefusalOfDataRetrieval :
    LegalModel (FactStatus → FactStatus → FactStatus → Art48RefusalOfDataRetrievalOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 48 "1" "违反本法第三十五条规定，拒不配合数据调取的，由有关主管部门责令改正，给予警告，并处五万元以上五十万元以下罚款，对直接负责的主管人员和其他直接责任人员处一万元以上十万元以下罚款。"
     methods := [.literal]
     conclusion := "开展数据处理活动的组织、个人违反第35条规定，拒不配合数据调取的，由有关主管部门责令改正、给予警告并处罚款，对直接负责的主管人员和其他直接责任人员并处罚款；主体适格、违反第35条且拒不配合三项同时成立时责任成立。"
     scopeNote := "只判定第48条第1款的责任成立；罚款幅度（单位五万元以上五十万元以下、直接责任人员一万元以上十万元以下）与责令改正、警告等后果另依本条处理。第35条调取的合法性（维护国家安全或侦查犯罪、经严格批准）由第35条及其模型确定。"
     externalFacts := ["是否属于开展数据处理活动的组织、个人；是否违反第35条规定；是否拒不配合数据调取。"] }, 
   fun dataProcessor refusesDataRetrieval violatesArt35 => { liabilityApplies := ((dataProcessor).and (violatesArt35)).and (refusesDataRetrieval) }⟩

theorem art48_refusal_of_data_retrieval_liability_iff (a b c : FactStatus) :
    (art48RefusalOfDataRetrieval.expected a b c).liabilityApplies = .established ↔
      (a = .established ∧ c = .established ∧ b = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art48_refusal_of_data_retrieval_liability_negated_iff (a b c : FactStatus) :
    (art48RefusalOfDataRetrieval.expected a b c).liabilityApplies = .negated ↔
      (a = .negated ∨ c = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art48_refusal_of_data_retrieval_liability_undetermined_iff (a b c : FactStatus) :
    (art48RefusalOfDataRetrieval.expected a b c).liabilityApplies = .undetermined ↔
      (¬(a = .established ∧ c = .established ∧ b = .established) ∧ ¬(a = .negated ∨ c = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第48条第2款：违反第36条未经批准向外国司法或执法机构提供境内存储数据的责任与加重档。 -/
@[legal_model] structure Art48ForeignJudicialLawEnforcementProvisionOutcome where
  /-- 第48条第2款基本责任是否成立 -/
  liabilityApplies : FactStatus
  /-- 造成严重后果的加重档是否适用 -/
  aggravatedLiabilityApplies : FactStatus

@[legal_model] def art48ForeignJudicialLawEnforcementProvision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art48ForeignJudicialLawEnforcementProvisionOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 48 "2" "违反本法第三十六条规定，未经主管机关批准向外国司法或者执法机构提供数据的，由有关主管部门给予警告，可以并处十万元以上一百万元以下罚款，对直接负责的主管人员和其他直接责任人员可以处一万元以上十万元以下罚款；造成严重后果的，处一百万元以上五百万元以下罚款，并可以责令暂停相关业务、停业整顿、吊销相关业务许可证或者吊销营业执照，对直接负责的主管人员和其他直接责任人员处五万元以上五十万元以下罚款。"
     methods := [.literal]
     conclusion := "违反第36条规定，境内的组织、个人未经中华人民共和国主管机关批准，向外国司法或者执法机构提供存储于中华人民共和国境内的数据的，责任成立，由有关主管部门给予警告并可并处罚款；造成严重后果的，适用加重档（一百万元以上五百万元以下罚款并可责令暂停业务、停业整顿、吊销证照），对直接责任人员适用五万元以上五十万元以下罚款。境内的组织、个人、向外国司法或执法机构提供数据、境内存储、未经批准四项同时成立时基本责任成立；在此基础上造成严重后果时加重档成立。存储地否定（仅境外存储）时两项均否定；仅存储地或其他必要要件待核时基本责任与加重档均为待核（严重后果成立亦不能越过基本要件）；仅将严重后果否定时基本责任仍成立而加重档否定。"
     scopeNote := "只判定第48条第2款基本责任与加重档的成立要件；警告、罚款、暂停业务、停业整顿、吊销证照的具体裁量另依本条处理。“严重后果”的认定标准由执法与司法实践确定。四项基本要件与第36条第二款的禁止构成（境内组织、个人；向外国司法或执法机构提供；境内存储；未经主管机关批准）保持一致；位于境外的数据或非境内主体不落入本款。"
     externalFacts := ["是否为境内的组织、个人；是否向外国司法或者执法机构提供数据；数据是否存储于中华人民共和国境内；是否未经中华人民共和国主管机关批准；是否造成严重后果。"] }, 
   fun domesticOrganizationOrIndividual providesDataToForeignJudicialOrLawEnforcement dataStoredWithinChina withoutCompetentAuthorityApproval causesSeriousConsequences => { liabilityApplies := (((domesticOrganizationOrIndividual).and (providesDataToForeignJudicialOrLawEnforcement)).and (dataStoredWithinChina)).and (withoutCompetentAuthorityApproval), aggravatedLiabilityApplies := ((((domesticOrganizationOrIndividual).and (providesDataToForeignJudicialOrLawEnforcement)).and (dataStoredWithinChina)).and (withoutCompetentAuthorityApproval)).and (causesSeriousConsequences) }⟩

theorem art48_foreign_judicial_law_enforcement_provision_liability_iff (a b c d e : FactStatus) :
    (art48ForeignJudicialLawEnforcementProvision.expected a b c d e).liabilityApplies = .established ↔
      (a = .established ∧ b = .established ∧ c = .established ∧ d = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art48_foreign_judicial_law_enforcement_provision_liability_negated_iff (a b c d e : FactStatus) :
    (art48ForeignJudicialLawEnforcementProvision.expected a b c d e).liabilityApplies = .negated ↔
      (a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art48_foreign_judicial_law_enforcement_provision_liability_undetermined_iff (a b c d e : FactStatus) :
    (art48ForeignJudicialLawEnforcementProvision.expected a b c d e).liabilityApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ c = .established ∧ d = .established) ∧ ¬(a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art48_foreign_judicial_law_enforcement_provision_aggravated_iff (a b c d e : FactStatus) :
    (art48ForeignJudicialLawEnforcementProvision.expected a b c d e).aggravatedLiabilityApplies = .established ↔
      (a = .established ∧ b = .established ∧ c = .established ∧ d = .established ∧ e = .established) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art48_foreign_judicial_law_enforcement_provision_aggravated_negated_iff (a b c d e : FactStatus) :
    (art48ForeignJudicialLawEnforcementProvision.expected a b c d e).aggravatedLiabilityApplies = .negated ↔
      (a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated ∨ e = .negated) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art48_foreign_judicial_law_enforcement_provision_aggravated_undetermined_iff (a b c d e : FactStatus) :
    (art48ForeignJudicialLawEnforcementProvision.expected a b c d e).aggravatedLiabilityApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established ∧ c = .established ∧ d = .established ∧ e = .established) ∧ ¬(a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated ∨ e = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide



-- 第48条第2款回归：境内存储且其余要件成立时，基本责任与加重档均成立
theorem art48_foreign_domestic_storage_both_established :
    (art48ForeignJudicialLawEnforcementProvision.expected .established .established .established .established .established).liabilityApplies = .established ∧
    (art48ForeignJudicialLawEnforcementProvision.expected .established .established .established .established .established).aggravatedLiabilityApplies = .established := by
  decide

-- 第48条第2款回归：仅境外存储时，基本责任与加重档均否定
theorem art48_foreign_only_overseas_storage_negated :
    (art48ForeignJudicialLawEnforcementProvision.expected .established .established .negated .established .established).liabilityApplies = .negated ∧
    (art48ForeignJudicialLawEnforcementProvision.expected .established .established .negated .established .established).aggravatedLiabilityApplies = .negated := by
  decide

-- 第48条第2款回归：存储地待核时，基本责任与加重档均待核
theorem art48_foreign_storage_undetermined :
    (art48ForeignJudicialLawEnforcementProvision.expected .established .established .undetermined .established .established).liabilityApplies = .undetermined ∧
    (art48ForeignJudicialLawEnforcementProvision.expected .established .established .undetermined .established .established).aggravatedLiabilityApplies = .undetermined := by
  decide

-- 第48条第2款回归：排除严重后果仅排除加重档，不否定基本责任
theorem art48_foreign_serious_consequences_negated_only_excludes_aggravated :
    (art48ForeignJudicialLawEnforcementProvision.expected .established .established .established .established .negated).liabilityApplies = .established ∧
    (art48ForeignJudicialLawEnforcementProvision.expected .established .established .established .established .negated).aggravatedLiabilityApplies = .negated := by
  decide


/-- 第49条：国家机关不履行数据安全保护义务时对直接责任人员的处分。 -/
@[legal_model] structure Art49StateOrganPersonnelDisciplineOutcome where
  /-- 第49条的处分责任是否成立 -/
  disciplineApplies : FactStatus

@[legal_model] def art49StateOrganPersonnelDiscipline :
    LegalModel (FactStatus → FactStatus → Art49StateOrganPersonnelDisciplineOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 49 "1" "国家机关不履行本法规定的数据安全保护义务的，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "国家机关不履行本法规定的数据安全保护义务的，对直接负责的主管人员和其他直接责任人员依法给予处分；主体为国家机关且未履行本法规定的保护义务时，处分责任成立。"
     scopeNote := "本条只针对机关中直接负责的主管人员和其他直接责任人员的处分责任，不规定对机关的罚款；所违反的义务分布于本法各章，具体违反的判定依相应义务模型。处分的种类与程序依照相关法律、行政法规确定。"
     externalFacts := ["是否为国家机关；是否不履行本法规定的数据安全保护义务。"] }, 
   fun stateOrgan failsDataSecurityProtectionObligations => { disciplineApplies := (stateOrgan).and (failsDataSecurityProtectionObligations) }⟩

theorem art49_state_organ_personnel_discipline_discipline_iff (a b : FactStatus) :
    (art49StateOrganPersonnelDiscipline.expected a b).disciplineApplies = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> decide

theorem art49_state_organ_personnel_discipline_discipline_negated_iff (a b : FactStatus) :
    (art49StateOrganPersonnelDiscipline.expected a b).disciplineApplies = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art49_state_organ_personnel_discipline_discipline_undetermined_iff (a b : FactStatus) :
    (art49StateOrganPersonnelDiscipline.expected a b).disciplineApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> decide

/-- 第50条：数据安全监管人员玩忽职守、滥用职权、徇私舞弊的处分。 -/
@[legal_model] structure Art50SupervisoryOfficialDisciplineOutcome where
  /-- 第50条的处分责任是否成立 -/
  disciplineApplies : FactStatus

@[legal_model] def art50SupervisoryOfficialDiscipline :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art50SupervisoryOfficialDisciplineOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 50 "1" "履行数据安全监管职责的国家工作人员玩忽职守、滥用职权、徇私舞弊的，依法给予处分。"
     methods := [.literal]
     conclusion := "履行数据安全监管职责的国家工作人员玩忽职守、滥用职权、徇私舞弊的，依法给予处分；主体为承担数据安全监管职责的国家工作人员且实施三类行为之一时，处分责任成立。"
     scopeNote := "只判定处分责任成立；三类行为为选择性要件，任一成立即可。是否同时构成犯罪由刑事法律评价；处分种类与程序依照相关法律、行政法规确定。"
     externalFacts := ["是否属于履行数据安全监管职责的国家工作人员；是否玩忽职守；是否滥用职权；是否徇私舞弊。"] }, 
   fun supervisoryOfficial derelictionOfDuty abuseOfPower favoritismAndFraud => { disciplineApplies := (supervisoryOfficial).and (((derelictionOfDuty).or (abuseOfPower)).or (favoritismAndFraud)) }⟩

theorem art50_supervisory_official_discipline_discipline_iff (a b c d : FactStatus) :
    (art50SupervisoryOfficialDiscipline.expected a b c d).disciplineApplies = .established ↔
      (a = .established ∧ (b = .established ∨ c = .established ∨ d = .established)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art50_supervisory_official_discipline_discipline_negated_iff (a b c d : FactStatus) :
    (art50SupervisoryOfficialDiscipline.expected a b c d).disciplineApplies = .negated ↔
      (a = .negated ∨ (b = .negated ∧ c = .negated ∧ d = .negated)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art50_supervisory_official_discipline_discipline_undetermined_iff (a b c d : FactStatus) :
    (art50SupervisoryOfficialDiscipline.expected a b c d).disciplineApplies = .undetermined ↔
      (¬(a = .established ∧ (b = .established ∨ c = .established ∨ d = .established)) ∧ ¬(a = .negated ∨ (b = .negated ∧ c = .negated ∧ d = .negated))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第51条：三类违法行为转致其他法律、行政法规处罚。 -/
@[legal_model] structure Art51OtherLawsPenaltyReferralOutcome where
  /-- 转致其他法律、行政法规处罚的条件是否成立 -/
  otherLawPenaltyApplies : FactStatus

@[legal_model] def art51OtherLawsPenaltyReferral :
    LegalModel (FactStatus → FactStatus → FactStatus → Art51OtherLawsPenaltyReferralOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 51 "1" "窃取或者以其他非法方式获取数据，开展数据处理活动排除、限制竞争，或者损害个人、组织合法权益的，依照有关法律、行政法规的规定处罚。"
     methods := [.literal]
     conclusion := "窃取或者以其他非法方式获取数据、开展数据处理活动排除或限制竞争、或者损害个人和组织合法权益的，依照有关法律、行政法规的规定处罚；三类行为任一成立即触发转致本条以外其他法律、行政法规的处罚。"
     scopeNote := "本条为转致条款，不自行设定处罚种类和幅度，须结合被转致的法律、行政法规适用；本模型只判定转致条件是否成立，不判断具体处罚。"
     externalFacts := ["是否窃取或者以其他非法方式获取数据；是否在开展数据处理活动中排除、限制竞争；是否损害个人、组织合法权益。"] }, 
   fun stealsOrIllegallyObtainsData restrictsCompetitionViaDataProcessing harmsIndividualOrOrganizationalRights => { otherLawPenaltyApplies := ((stealsOrIllegallyObtainsData).or (restrictsCompetitionViaDataProcessing)).or (harmsIndividualOrOrganizationalRights) }⟩

theorem art51_other_laws_penalty_referral_referred_liability_iff (a b c : FactStatus) :
    (art51OtherLawsPenaltyReferral.expected a b c).otherLawPenaltyApplies = .established ↔
      (a = .established ∨ b = .established ∨ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art51_other_laws_penalty_referral_referred_liability_negated_iff (a b c : FactStatus) :
    (art51OtherLawsPenaltyReferral.expected a b c).otherLawPenaltyApplies = .negated ↔
      (a = .negated ∧ b = .negated ∧ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art51_other_laws_penalty_referral_referred_liability_undetermined_iff (a b c : FactStatus) :
    (art51OtherLawsPenaltyReferral.expected a b c).otherLawPenaltyApplies = .undetermined ↔
      (¬(a = .established ∨ b = .established ∨ c = .established) ∧ ¬(a = .negated ∧ b = .negated ∧ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第52条第1款：违反本法造成他人损害的民事责任。 -/
@[legal_model] structure Art52CivilLiabilityOutcome where
  /-- 第52条第1款的民事责任是否成立 -/
  civilLiabilityApplies : FactStatus

@[legal_model] def art52CivilLiability :
    LegalModel (FactStatus → FactStatus → Art52CivilLiabilityOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 52 "1" "违反本法规定，给他人造成损害的，依法承担民事责任。"
     methods := [.literal]
     conclusion := "违反本法规定，给他人造成损害的，依法承担民事责任；违法行为与损害结果同时成立时民事责任成立。"
     scopeNote := "只判定民事责任的规范前提（违反本法且造成损害）；归责原则、责任形式与损害赔偿范围依民事法律确定。"
     externalFacts := ["是否违反本法规定；是否给他人造成损害。"] }, 
   fun violatesThisLaw causesDamageToOthers => { civilLiabilityApplies := (violatesThisLaw).and (causesDamageToOthers) }⟩

theorem art52_civil_liability_civil_liability_iff (a b : FactStatus) :
    (art52CivilLiability.expected a b).civilLiabilityApplies = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> decide

theorem art52_civil_liability_civil_liability_negated_iff (a b : FactStatus) :
    (art52CivilLiability.expected a b).civilLiabilityApplies = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> decide

theorem art52_civil_liability_civil_liability_undetermined_iff (a b : FactStatus) :
    (art52CivilLiability.expected a b).civilLiabilityApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> decide

/-- 第52条第2款：违反本法的治安管理处罚与刑事责任衔接。 -/
@[legal_model] structure Art52PublicSecurityAndCriminalLiabilityOutcome where
  /-- 是否成立治安管理处罚责任 -/
  publicSecurityPenaltyApplies : FactStatus
  /-- 是否成立刑事责任 -/
  criminalLiabilityApplies : FactStatus

@[legal_model] def art52PublicSecurityAndCriminalLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → Art52PublicSecurityAndCriminalLiabilityOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_05_061", "2021-06-10"⟩ 52 "2" "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。违反本法且构成违反治安管理行为时治安处罚成立；违反本法且构成犯罪时刑事责任成立。"
     scopeNote := "只判定治安管理处罚与刑事责任的衔接前提；具体处罚与罪名、刑罚依《治安管理处罚法》和《刑法》等确定。同一行为可能同时触发两类责任，本模型允许两项同时成立。"
     externalFacts := ["是否违反本法规定；是否构成违反治安管理行为；是否构成犯罪。"] }, 
   fun violatesThisLaw violatesPublicSecurityManagement constitutesCrime => { publicSecurityPenaltyApplies := (violatesThisLaw).and (violatesPublicSecurityManagement), criminalLiabilityApplies := (violatesThisLaw).and (constitutesCrime) }⟩

theorem art52_public_security_criminal_liability_public_security_iff (a b c : FactStatus) :
    (art52PublicSecurityAndCriminalLiability.expected a b c).publicSecurityPenaltyApplies = .established ↔
      (a = .established ∧ b = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art52_public_security_criminal_liability_public_security_negated_iff (a b c : FactStatus) :
    (art52PublicSecurityAndCriminalLiability.expected a b c).publicSecurityPenaltyApplies = .negated ↔
      (a = .negated ∨ b = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art52_public_security_criminal_liability_public_security_undetermined_iff (a b c : FactStatus) :
    (art52PublicSecurityAndCriminalLiability.expected a b c).publicSecurityPenaltyApplies = .undetermined ↔
      (¬(a = .established ∧ b = .established) ∧ ¬(a = .negated ∨ b = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art52_public_security_criminal_liability_criminal_iff (a b c : FactStatus) :
    (art52PublicSecurityAndCriminalLiability.expected a b c).criminalLiabilityApplies = .established ↔
      (a = .established ∧ c = .established) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art52_public_security_criminal_liability_criminal_negated_iff (a b c : FactStatus) :
    (art52PublicSecurityAndCriminalLiability.expected a b c).criminalLiabilityApplies = .negated ↔
      (a = .negated ∨ c = .negated) := by
  cases a <;> cases b <;> cases c <;> decide

theorem art52_public_security_criminal_liability_criminal_undetermined_iff (a b c : FactStatus) :
    (art52PublicSecurityAndCriminalLiability.expected a b c).criminalLiabilityApplies = .undetermined ↔
      (¬(a = .established ∧ c = .established) ∧ ¬(a = .negated ∨ c = .negated)) := by
  cases a <;> cases b <;> cases c <;> decide

end CnLaw.Semantics.Economic.DataSecurity.LiabilityAndSupervision
