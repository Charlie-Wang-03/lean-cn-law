import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《网络数据安全管理条例》第四十一至四十二条：应用程序分发核验与自动化推送选择权

《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，
已入库 `network_data_security_regulation`）第四十一至四十二条。只核条文列明的合规状态；
应用是否不合规、措施选择、是否通过自动化决策向个人推送信息及功能是否易于理解等由外部事实核定。
-/

namespace CnLaw.Semantics.NetworkData.PlatformObligations
open CnLaw CnLaw.Organization

@[legal_source] def art41Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 41, "1"⟩
  quotation := "第四十一条　提供应用程序分发服务的网络平台服务提供者，应当建立应用程序核验规则并开展网络数据安全相关核验。发现待分发或者已分发的应用程序不符合法律、行政法规的规定或者国家标准的强制性要求的，应当采取警示、不予分发、暂停分发或者终止分发等措施。"

@[legal_source] def art42Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 42, "1"⟩
  quotation := "第四十二条　网络平台服务提供者通过自动化决策方式向个人进行信息推送的，应当设置易于理解、便于访问和操作的个性化推荐关闭选项，为用户提供拒绝接收推送信息、删除针对其个人特征的用户标签等功能。"

@[legal_model] structure AppDistributionFacts where
  establishedVerificationRules : FactStatus
  conductsSecurityVerification : FactStatus
  foundNonCompliantApp : FactStatus
  tookRequiredMeasure : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41Compliance : LegalModel (AppDistributionFacts → FactStatus) :=
  ⟨{ source := art41Source
     methods := [.literal]
     conclusion := "提供应用程序分发服务的网络平台服务提供者应建立应用核验规则并开展网络数据安全相关核验；发现应用不符合规定或强制性国家标准时，应采取警示、不予分发、暂停分发或终止分发等措施。"
     scopeNote := "只核核验规则、核验行为与发现不合规后的措施；应用是否不合规、具体措施选择是否适当由外部事实核定。"
     externalFacts := ["是否建立应用核验规则，是否开展网络数据安全核验，是否发现不符合规定或强制性标准的应用，是否采取法定措施之一。"] },
   fun f =>
     (f.establishedVerificationRules.and f.conductsSecurityVerification).and
       (f.foundNonCompliantApp.not.or f.tookRequiredMeasure)⟩

theorem art41_exact (f : AppDistributionFacts) :
    art41Compliance.expected f =
      (f.establishedVerificationRules.and f.conductsSecurityVerification).and
        (f.foundNonCompliantApp.not.or f.tookRequiredMeasure) := rfl

theorem art41_established_iff (f : AppDistributionFacts) :
    art41Compliance.expected f = .established ↔
      f.establishedVerificationRules = .established ∧
      f.conductsSecurityVerification = .established ∧
      (f.foundNonCompliantApp = .negated ∨ f.tookRequiredMeasure = .established) := by
  simp [art41Compliance, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff, and_assoc]

theorem art41_negated_iff (f : AppDistributionFacts) :
    art41Compliance.expected f = .negated ↔
      f.establishedVerificationRules = .negated ∨
      f.conductsSecurityVerification = .negated ∨
      (f.foundNonCompliantApp = .established ∧ f.tookRequiredMeasure = .negated) := by
  simp [art41Compliance, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff, or_assoc]

theorem art41_edges :
    art41Compliance.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art41Compliance.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art41Compliance.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art41Compliance.expected ⟨.established, .undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure AutomatedPushFacts where
  automatedDecisionPushToIndividual : FactStatus
  /-- 记录信息是否个性化，以核查该属性的变化不影响第42条的适用。 -/
  personalizedContent : FactStatus
  easyOptOutOption : FactStatus
  refusalFunction : FactStatus
  tagDeletionFunction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42Compliance : LegalModel (AutomatedPushFacts → FactStatus) :=
  ⟨{ source := art42Source
     methods := [.literal]
     conclusion := "通过自动化决策向个人进行信息推送的，应设置易于理解、便于访问和操作的个性化推荐关闭选项，并提供拒绝接收推送与删除个人特征标签等功能。"
     scopeNote := "推送内容是否个性化不影响触发。只核关闭选项、拒绝接收与删除标签功能。是否通过自动化决策向个人推送信息、是否易于理解便于访问操作由外部事实核定。"
     externalFacts := ["是否通过自动化决策向个人推送信息，是否设置易于理解便于访问操作的关闭选项，是否提供拒绝接收功能，是否提供删除个人特征标签功能。"] },
   fun f =>
     f.automatedDecisionPushToIndividual.not.or
       (f.easyOptOutOption.and (f.refusalFunction.and f.tagDeletionFunction))⟩

theorem art42_exact (f : AutomatedPushFacts) :
    art42Compliance.expected f =
      f.automatedDecisionPushToIndividual.not.or
        (f.easyOptOutOption.and (f.refusalFunction.and f.tagDeletionFunction)) := rfl

theorem art42_established_iff (f : AutomatedPushFacts) :
    art42Compliance.expected f = .established ↔
      f.automatedDecisionPushToIndividual = .negated ∨
      (f.easyOptOutOption = .established ∧
       f.refusalFunction = .established ∧
       f.tagDeletionFunction = .established) := by
  simp [art42Compliance, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art42_negated_iff (f : AutomatedPushFacts) :
    art42Compliance.expected f = .negated ↔
      f.automatedDecisionPushToIndividual = .established ∧
      (f.easyOptOutOption = .negated ∨ f.refusalFunction = .negated ∨ f.tagDeletionFunction = .negated) := by
  simp [art42Compliance, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 第42条限定关闭选项的对象。改变推送内容的个性化状态不改变任何一项合规判断。 -/
theorem art42_independent_of_personalization (f : AutomatedPushFacts) (p : FactStatus) :
    art42Compliance.expected { f with personalizedContent := p } =
      art42Compliance.expected f := rfl

/-- 同一条非个性化消息、三项功能均缺失，只改变是否通过自动化决策向个人推送。 -/
theorem art42_nonpersonalized_trigger :
    art42Compliance.expected ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art42Compliance.expected ⟨.negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art42Compliance.expected ⟨.undetermined, .negated, .negated, .negated, .negated⟩ = .undetermined := by
  decide

theorem art42_edges :
    art42Compliance.expected ⟨.negated, .established, .negated, .negated, .negated⟩ = .established ∧
    art42Compliance.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art42Compliance.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art42Compliance.expected ⟨.established, .negated, .undetermined, .established, .established⟩ = .undetermined ∧
    art42Compliance.expected ⟨.undetermined, .negated, .established, .established, .established⟩ = .established := by
  decide

@[legal_model, legal_non_action] inductive PlatformNormClause where
  | art41Rule
  | art42Rule
  deriving DecidableEq, Repr

@[legal_model] def art41Clause : LegalModel (List PlatformNormClause) :=
  art41Compliance.withExpected [.art41Rule]
    "第41条：应用分发平台应建立核验规则并开展网络数据安全核验，发现不合规应用时采取法定措施。"
    "对照第41条原文投影；实体判断见 art41Compliance。"

@[legal_model] def art42Clause : LegalModel (List PlatformNormClause) :=
  art42Compliance.withExpected [.art42Rule]
    "第42条：网络平台服务提供者通过自动化决策向个人推送信息时应提供个性化推荐关闭选项、拒绝接收与删除个人特征标签等功能。"
    "对照第42条原文投影；实体判断见 art42Compliance。"

@[legal_model] def art41ClauseMapping : LegalModel.EnumerationMapping art41Clause :=
  art41Clause.mapSingleExplicit "提供应用程序分发服务的网络平台服务提供者，应当建立应用程序核验规则并开展网络数据安全相关核验。发现待分发或者已分发的应用程序不符合法律、行政法规的规定或者国家标准的强制性要求的，应当采取警示、不予分发、暂停分发或者终止分发等措施。" [.art41Rule]

@[norm_projection] def art41Projection : LegalModel.EnumerationProjection art41Clause :=
  { relation := .duty
    actor := "提供应用程序分发服务的网络平台服务提供者"
    decode := fun text =>
      if text == "应当建立应用程序核验规则并开展网络数据安全相关核验" || text == "应当采取警示、不予分发、暂停分发或者终止分发等措施" then some [.art41Rule] else none }

@[legal_model] def art42ClauseMapping : LegalModel.EnumerationMapping art42Clause :=
  art42Clause.mapSingleExplicit "网络平台服务提供者通过自动化决策方式向个人进行信息推送的，应当设置易于理解、便于访问和操作的个性化推荐关闭选项，为用户提供拒绝接收推送信息、删除针对其个人特征的用户标签等功能。" [.art42Rule]

@[norm_projection] def art42Projection : LegalModel.EnumerationProjection art42Clause :=
  { relation := .duty
    actor := "网络平台服务提供者"
    prerequisites := ["通过自动化决策方式向个人进行信息推送"]
    decode := fun text =>
      if text == "应当设置易于理解、便于访问和操作的个性化推荐关闭选项，为用户提供拒绝接收推送信息、删除针对其个人特征的用户标签等功能" then some [.art42Rule] else none }

set_option maxRecDepth 4096 in
/-- 分别核对两条法源定位、分发核验的两项义务以及推送义务的前提和完整事项。 -/
theorem platform_projection_boundaries :
    art41Source.provision.article = ArticleId.ordinary 41 ∧
    art42Source.provision.article = ArticleId.ordinary 42 ∧
    art41Projection.decode "应当建立应用程序核验规则并开展网络数据安全相关核验" = some [.art41Rule] ∧
    art41Projection.decode "应当采取警示、不予分发、暂停分发或者终止分发等措施" = some [.art41Rule] ∧
    art41Projection.decode "应当建立应用程序核验规则" = none ∧
    art42Projection.prerequisites = ["通过自动化决策方式向个人进行信息推送"] ∧
    art42Projection.decode "应当设置易于理解、便于访问和操作的个性化推荐关闭选项，为用户提供拒绝接收推送信息、删除针对其个人特征的用户标签等功能" = some [.art42Rule] ∧
    art42Projection.decode "应当设置易于理解、便于访问和操作的个性化推荐关闭选项" = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.NetworkData.PlatformObligations
