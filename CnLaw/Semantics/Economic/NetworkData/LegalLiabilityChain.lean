import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《网络数据安全管理条例》第六十一条：民事责任、治安管理处罚与刑事责任并行

《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，
已入库 `network_data_security_regulation`）第六十一条。只核违反条例造成损害、构成违反治安管理
行为、构成犯罪三类法定责任触发要件；责任范围与处罚幅度由相关法律另行确定。
-/

namespace CnLaw.Semantics.NetworkData.LegalLiabilityChain
open CnLaw CnLaw.Organization

@[legal_source] def art61Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 61, "1"⟩
  quotation := "第六十一条　违反本条例规定，给他人造成损害的，依法承担民事责任；构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

@[legal_model] structure LegalLiabilityFacts where
  violatesRegulation : FactStatus
  causesHarmToOthers : FactStatus
  constitutesPublicSecurityViolation : FactStatus
  constitutesCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art61Liability :
    LegalModel (LegalLiabilityFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art61Source
     methods := [.literal, .systematic]
     conclusion := "违反本条例规定给他人造成损害的承担民事责任；构成违反治安管理行为的给予治安管理处罚；构成犯罪的追究刑事责任。"
     scopeNote := "只核三类责任的触发要件；责任构成、赔偿范围、治安处罚与刑罚幅度依相关法律另行确定。"
     externalFacts := ["是否违反本条例规定，是否给他人造成损害，是否构成违反治安管理行为，是否构成犯罪。"] },
   fun f =>
     (f.violatesRegulation.and f.causesHarmToOthers,
       f.violatesRegulation.and f.constitutesPublicSecurityViolation,
       f.violatesRegulation.and f.constitutesCrime)⟩

theorem art61_exact (f : LegalLiabilityFacts) :
    art61Liability.expected f =
      (f.violatesRegulation.and f.causesHarmToOthers,
       f.violatesRegulation.and f.constitutesPublicSecurityViolation,
       f.violatesRegulation.and f.constitutesCrime) := rfl

theorem art61_trigger_iff (f : LegalLiabilityFacts) :
    ((art61Liability.expected f).1 = .established ↔
      f.violatesRegulation = .established ∧ f.causesHarmToOthers = .established) ∧
    ((art61Liability.expected f).2.1 = .established ↔
      f.violatesRegulation = .established ∧ f.constitutesPublicSecurityViolation = .established) ∧
    ((art61Liability.expected f).2.2 = .established ↔
      f.violatesRegulation = .established ∧ f.constitutesCrime = .established) := by
  simp [art61Liability, FactStatus.and_eq_established_iff]

theorem art61_edges :
    (art61Liability.expected ⟨.established, .established, .negated, .negated⟩).1 = .established ∧
    (art61Liability.expected ⟨.established, .negated, .established, .negated⟩).2.1 = .established ∧
    (art61Liability.expected ⟨.established, .negated, .negated, .established⟩).2.2 = .established ∧
    (art61Liability.expected ⟨.established, .undetermined, .negated, .negated⟩).1 = .undetermined := by
  decide

@[legal_model, legal_non_action] inductive LegalLiabilityNormClause where
  | art61LiabilityChain
  deriving DecidableEq, Repr

@[legal_model] def art61Clause : LegalModel (List LegalLiabilityNormClause) :=
  art61Liability.withExpected [.art61LiabilityChain]
    "第61条：违反条例致害、构成治安违法或犯罪时分别承担民事、治安或刑事责任。"
    "对照第61条原文投影；触发判断见 art61Liability。"

@[legal_model] def art61ClauseMapping : LegalModel.EnumerationMapping art61Clause :=
  art61Clause.mapSingleExplicit "违反本条例规定，给他人造成损害的，依法承担民事责任；构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。" [.art61LiabilityChain]

@[norm_projection] def art61Projection : LegalModel.EnumerationProjection art61Clause :=
  { relation := .effect
    actor := "违反本条例规定的行为人"
    decode := fun text =>
      if text == "依法承担民事责任" || text == "依法给予治安管理处罚" || text == "依法追究刑事责任" then some [.art61LiabilityChain] else none }

end CnLaw.Semantics.NetworkData.LegalLiabilityChain
