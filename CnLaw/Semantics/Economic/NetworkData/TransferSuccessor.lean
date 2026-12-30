import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《网络数据安全管理条例》第十四条：合并、分立、解散、破产等数据转移的接收方义务

《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，
已入库 `network_data_security_regulation`）第十四条。只核因合并、分立、解散、破产等原因
需要转移网络数据时，网络数据接收方继续履行网络数据安全保护义务；转移原因与接收方履约由外部事实核定。
-/

namespace CnLaw.Semantics.NetworkData.TransferSuccessor
open CnLaw CnLaw.Organization

@[legal_source] def art14Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 14, "1"⟩
  quotation := "第十四条　网络数据处理者因合并、分立、解散、破产等原因需要转移网络数据的，网络数据接收方应当继续履行网络数据安全保护义务。"

@[legal_model] structure DataTransferSuccessorFacts where
  transfersForReorganizationOrExit : FactStatus
  recipientContinuesSecurityObligations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14Compliance : LegalModel (DataTransferSuccessorFacts → FactStatus) :=
  ⟨{ source := art14Source
     methods := [.literal]
     conclusion := "网络数据处理者因合并、分立、解散、破产等原因转移网络数据的，网络数据接收方应继续履行网络数据安全保护义务。"
     scopeNote := "只核转移情形触发与接收方继续履行安全保护义务；转移原因、接收方身份与具体安全保护措施由外部事实核定。"
     externalFacts := ["是否因合并、分立、解散、破产等原因需要转移网络数据，网络数据接收方是否继续履行网络数据安全保护义务。"] },
   fun f =>
     f.transfersForReorganizationOrExit.not.or f.recipientContinuesSecurityObligations⟩

theorem art14_exact (f : DataTransferSuccessorFacts) :
    art14Compliance.expected f =
      f.transfersForReorganizationOrExit.not.or f.recipientContinuesSecurityObligations := rfl

theorem art14_established_iff (f : DataTransferSuccessorFacts) :
    art14Compliance.expected f = .established ↔
      f.transfersForReorganizationOrExit = .negated ∨
      f.recipientContinuesSecurityObligations = .established := by
  rw [art14_exact]
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art14_negated_iff (f : DataTransferSuccessorFacts) :
    art14Compliance.expected f = .negated ↔
      f.transfersForReorganizationOrExit = .established ∧
      f.recipientContinuesSecurityObligations = .negated := by
  rw [art14_exact]
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art14_edges :
    art14Compliance.expected ⟨.negated, .negated⟩ = .established ∧
    art14Compliance.expected ⟨.established, .established⟩ = .established ∧
    art14Compliance.expected ⟨.established, .negated⟩ = .negated ∧
    art14Compliance.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

@[legal_model, legal_non_action] inductive TransferSuccessorNormClause where
  | art14RecipientContinues
  deriving DecidableEq, Repr

@[legal_model] def art14Clause : LegalModel (List TransferSuccessorNormClause) :=
  art14Compliance.withExpected [.art14RecipientContinues]
    "第14条：因合并、分立、解散、破产等转移网络数据的，接收方继续履行安全保护义务。"
    "对照第14条原文投影；实体判断见 art14Compliance。"

@[legal_model] def art14ClauseMapping : LegalModel.EnumerationMapping art14Clause :=
  art14Clause.mapSingleExplicit "网络数据处理者因合并、分立、解散、破产等原因需要转移网络数据的，网络数据接收方应当继续履行网络数据安全保护义务。" [.art14RecipientContinues]

@[norm_projection] def art14Projection : LegalModel.EnumerationProjection art14Clause :=
  { relation := .duty
    actor := "网络数据接收方"
    decode := fun text =>
      if text == "应当继续履行网络数据安全保护义务" then some [.art14RecipientContinues] else none }

end CnLaw.Semantics.NetworkData.TransferSuccessor
