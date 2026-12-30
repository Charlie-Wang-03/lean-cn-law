import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《网络数据安全管理条例》第十八至二十条：自动化访问、生成式人工智能与投诉举报

《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，
已入库 `network_data_security_regulation`）第十八至二十条。仅核条文列明的合规状态；
是否影响网络服务、是否非法侵入、风险防范是否有效、投诉举报是否及时等由外部事实核定。
-/

namespace CnLaw.Semantics.NetworkData.SecurityDuties
open CnLaw CnLaw.Organization

@[legal_source] def art18Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 18, "1"⟩
  quotation := "第十八条　网络数据处理者使用自动化工具访问、收集网络数据，应当评估对网络服务带来的影响，不得非法侵入他人网络，不得干扰网络服务正常运行。"

@[legal_source] def art19Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 19, "1"⟩
  quotation := "第十九条　提供生成式人工智能服务的网络数据处理者应当加强对训练数据和训练数据处理活动的安全管理，采取有效措施防范和处置网络数据安全风险。"

@[legal_source] def art20Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 20, "1"⟩
  quotation := "第二十条　面向社会提供产品、服务的网络数据处理者应当接受社会监督，建立便捷的网络数据安全投诉、举报渠道，公布投诉、举报方式等信息，及时受理并处理网络数据安全投诉、举报。"

@[legal_model] structure AutomatedAccessFacts where
  assessedServiceImpact : FactStatus
  illegallyIntrudes : FactStatus
  interferesNormalOperation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18Compliance : LegalModel (AutomatedAccessFacts → FactStatus) :=
  ⟨{ source := art18Source
     methods := [.literal]
     conclusion := "使用自动化工具访问、收集网络数据，须评估对网络服务的影响，不得非法侵入他人网络，不得干扰网络服务正常运行。"
     scopeNote := "只核评估、非法侵入与干扰三项；影响程度、侵入与干扰认定由外部核定。"
     externalFacts := ["是否评估对网络服务的影响，是否非法侵入他人网络，是否干扰网络服务正常运行。"] },
   fun f => f.assessedServiceImpact.and (f.illegallyIntrudes.not.and f.interferesNormalOperation.not)⟩

theorem art18_exact (f : AutomatedAccessFacts) :
    art18Compliance.expected f =
      f.assessedServiceImpact.and (f.illegallyIntrudes.not.and f.interferesNormalOperation.not) := rfl

theorem art18_established_iff (f : AutomatedAccessFacts) :
    art18Compliance.expected f = .established ↔
      f.assessedServiceImpact = .established ∧
      f.illegallyIntrudes = .negated ∧
      f.interferesNormalOperation = .negated := by
  simp [art18Compliance, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art18_negated_iff (f : AutomatedAccessFacts) :
    art18Compliance.expected f = .negated ↔
      f.assessedServiceImpact = .negated ∨
      f.illegallyIntrudes = .established ∨
      f.interferesNormalOperation = .established := by
  simp [art18Compliance, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art18_edges :
    art18Compliance.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art18Compliance.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art18Compliance.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art18Compliance.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure GenerativeAiFacts where
  trainingDataSecurityManaged : FactStatus
  effectiveRiskMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19Compliance : LegalModel (GenerativeAiFacts → FactStatus) :=
  ⟨{ source := art19Source
     methods := [.literal]
     conclusion := "提供生成式人工智能服务的网络数据处理者应加强训练数据和训练数据处理活动的安全管理，并采取有效措施防范和处置网络数据安全风险。"
     scopeNote := "只核安全管理与风险措施两项；具体训练数据范围、措施有效性与风险认定由外部核定。"
     externalFacts := ["训练数据及处理活动是否得到安全管理，是否采取有效措施防范和处置网络数据安全风险。"] },
   fun f => f.trainingDataSecurityManaged.and f.effectiveRiskMeasures⟩

theorem art19_exact (f : GenerativeAiFacts) :
    art19Compliance.expected f =
      f.trainingDataSecurityManaged.and f.effectiveRiskMeasures := rfl

theorem art19_established_iff (f : GenerativeAiFacts) :
    art19Compliance.expected f = .established ↔
      f.trainingDataSecurityManaged = .established ∧ f.effectiveRiskMeasures = .established := by
  simp [art19Compliance, FactStatus.and_eq_established_iff]

theorem art19_negated_iff (f : GenerativeAiFacts) :
    art19Compliance.expected f = .negated ↔
      f.trainingDataSecurityManaged = .negated ∨ f.effectiveRiskMeasures = .negated := by
  simp [art19Compliance, FactStatus.and_eq_negated_iff]

theorem art19_edges :
    art19Compliance.expected ⟨.established, .established⟩ = .established ∧
    art19Compliance.expected ⟨.negated, .established⟩ = .negated ∧
    art19Compliance.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure PublicServiceFacts where
  acceptsSocialSupervision : FactStatus
  convenientChannel : FactStatus
  publishesChannelInfo : FactStatus
  handlesTimely : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art20Compliance : LegalModel (PublicServiceFacts → FactStatus) :=
  ⟨{ source := art20Source
     methods := [.literal]
     conclusion := "面向社会提供产品、服务的网络数据处理者应接受社会监督，建立便捷投诉举报渠道，公布投诉举报方式，并及时受理处理投诉举报。"
     scopeNote := "只核四项义务的合规状态；渠道便捷性、信息公布方式与及时处理认定由外部核定。"
     externalFacts := ["是否接受社会监督，是否建立便捷投诉举报渠道，是否公布投诉举报方式，是否及时受理并处理投诉举报。"] },
   fun f =>
     f.acceptsSocialSupervision.and
       (f.convenientChannel.and (f.publishesChannelInfo.and f.handlesTimely))⟩

theorem art20_exact (f : PublicServiceFacts) :
    art20Compliance.expected f =
      f.acceptsSocialSupervision.and
        (f.convenientChannel.and (f.publishesChannelInfo.and f.handlesTimely)) := rfl

theorem art20_established_iff (f : PublicServiceFacts) :
    art20Compliance.expected f = .established ↔
      f.acceptsSocialSupervision = .established ∧
      f.convenientChannel = .established ∧
      f.publishesChannelInfo = .established ∧
      f.handlesTimely = .established := by
  simp [art20Compliance, FactStatus.and_eq_established_iff]

theorem art20_negated_iff (f : PublicServiceFacts) :
    art20Compliance.expected f = .negated ↔
      f.acceptsSocialSupervision = .negated ∨
      f.convenientChannel = .negated ∨
      f.publishesChannelInfo = .negated ∨
      f.handlesTimely = .negated := by
  simp [art20Compliance, FactStatus.and_eq_negated_iff]

theorem art20_edges :
    art20Compliance.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art20Compliance.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art20Compliance.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide


/-- 第18至20条 NormVerify 文本对照标记。 -/
@[legal_model, legal_non_action] inductive NetworkSecurityClause where
  | art18Rule
  | art19Rule
  | art20Rule
  deriving DecidableEq, Repr

@[legal_model] def art18Clause : LegalModel (List NetworkSecurityClause) :=
  art18Compliance.withExpected [.art18Rule]
    "第18条：自动化工具访问网络数据应评估影响、不得非法侵入、不得干扰网络服务。"
    "对照第18条原文投影；实体三值判断见 art18Compliance。"

@[legal_model] def art19Clause : LegalModel (List NetworkSecurityClause) :=
  art19Compliance.withExpected [.art19Rule]
    "第19条：生成式人工智能服务提供者应加强训练数据安全管理并采取有效措施。"
    "对照第19条原文投影；实体三值判断见 art19Compliance。"

@[legal_model] def art20Clause : LegalModel (List NetworkSecurityClause) :=
  art20Compliance.withExpected [.art20Rule]
    "第20条：面向社会提供产品服务的处理者应接受监督、建立投诉举报渠道、公布方式并及时处理。"
    "对照第20条原文投影；实体三值判断见 art20Compliance。"

@[legal_model] def art18ClauseMapping : LegalModel.EnumerationMapping art18Clause :=
  art18Clause.mapSingleExplicit "网络数据处理者使用自动化工具访问、收集网络数据，应当评估对网络服务带来的影响，不得非法侵入他人网络，不得干扰网络服务正常运行。" [.art18Rule]

@[norm_projection] def art18Projection : LegalModel.EnumerationProjection art18Clause :=
  { relation := .duty
    actor := "网络数据处理者"
    decode := fun text =>
      if text == "应当评估对网络服务带来的影响，不得非法侵入他人网络，不得干扰网络服务正常运行" then
        some [.art18Rule]
      else none }

@[legal_model] def art19ClauseMapping : LegalModel.EnumerationMapping art19Clause :=
  art19Clause.mapSingleExplicit "提供生成式人工智能服务的网络数据处理者应当加强对训练数据和训练数据处理活动的安全管理，采取有效措施防范和处置网络数据安全风险。" [.art19Rule]

@[norm_projection] def art19Projection : LegalModel.EnumerationProjection art19Clause :=
  { relation := .duty
    actor := "提供生成式人工智能服务的网络数据处理者"
    decode := fun text =>
      if text == "应当加强对训练数据和训练数据处理活动的安全管理，采取有效措施防范和处置网络数据安全风险" then
        some [.art19Rule]
      else none }

@[legal_model] def art20ClauseMapping : LegalModel.EnumerationMapping art20Clause :=
  art20Clause.mapSingleExplicit "面向社会提供产品、服务的网络数据处理者应当接受社会监督，建立便捷的网络数据安全投诉、举报渠道，公布投诉、举报方式等信息，及时受理并处理网络数据安全投诉、举报。" [.art20Rule]

@[norm_projection] def art20Projection : LegalModel.EnumerationProjection art20Clause :=
  { relation := .duty
    actor := "面向社会提供产品、服务的网络数据处理者"
    decode := fun text =>
      if text == "应当接受社会监督，建立便捷的网络数据安全投诉、举报渠道，公布投诉、举报方式等信息，及时受理并处理网络数据安全投诉、举报" then
        some [.art20Rule]
      else none }

end CnLaw.Semantics.NetworkData.SecurityDuties
