import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《网络数据安全管理条例》第五十三条：监督检查中知悉数据的保密义务

《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，
已入库 `network_data_security_regulation`）第五十三条。只核有关主管部门及其工作人员在履行职责中
知悉个人隐私、个人信息、商业秘密、保密商务信息时的保密与不得泄露/非法提供义务。
-/

namespace CnLaw.Semantics.NetworkData.SupervisionConfidentiality
open CnLaw CnLaw.Organization

@[legal_source] def art53Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 53, "1"⟩
  quotation := "第五十三条　有关主管部门及其工作人员对在履行职责中知悉的个人隐私、个人信息、商业秘密、保密商务信息等网络数据应当依法予以保密，不得泄露或者非法向他人提供。"

@[legal_model] structure SupervisionConfidentialityFacts where
  learnsProtectedDataInDuties : FactStatus
  maintainsConfidentiality : FactStatus
  leaksOrIllegallyProvides : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art53Compliance : LegalModel (SupervisionConfidentialityFacts → FactStatus) :=
  ⟨{ source := art53Source
     methods := [.literal]
     conclusion := "有关主管部门及其工作人员对在履行职责中知悉的个人隐私、个人信息、商业秘密、保密商务信息等网络数据，应依法保密，不得泄露或者非法向他人提供。"
     scopeNote := "只核履行职责知悉受保护数据后的保密与不得泄露/非法提供义务；数据是否属于受保护类别、保密措施是否充分及非法性由外部事实核定。"
     externalFacts := ["是否在履行职责中知悉个人隐私个人信息商业秘密保密商务信息等数据，是否依法保密，是否泄露或非法向他人提供。"] },
   fun f =>
     f.learnsProtectedDataInDuties.not.or
       (f.maintainsConfidentiality.and f.leaksOrIllegallyProvides.not)⟩

theorem art53_exact (f : SupervisionConfidentialityFacts) :
    art53Compliance.expected f =
      f.learnsProtectedDataInDuties.not.or
        (f.maintainsConfidentiality.and f.leaksOrIllegallyProvides.not) := rfl

theorem art53_established_iff (f : SupervisionConfidentialityFacts) :
    art53Compliance.expected f = .established ↔
      f.learnsProtectedDataInDuties = .negated ∨
      (f.maintainsConfidentiality = .established ∧ f.leaksOrIllegallyProvides = .negated) := by
  rw [art53_exact]
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art53_negated_iff (f : SupervisionConfidentialityFacts) :
    art53Compliance.expected f = .negated ↔
      f.learnsProtectedDataInDuties = .established ∧
      (f.maintainsConfidentiality = .negated ∨ f.leaksOrIllegallyProvides = .established) := by
  rw [art53_exact]
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art53_edges :
    art53Compliance.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art53Compliance.expected ⟨.established, .established, .negated⟩ = .established ∧
    art53Compliance.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art53Compliance.expected ⟨.established, .established, .established⟩ = .negated ∧
    art53Compliance.expected ⟨.established, .undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model, legal_non_action] inductive SupervisionConfidentialityNormClause where
  | art53SupervisionConfidentiality
  deriving DecidableEq, Repr

@[legal_model] def art53Clause : LegalModel (List SupervisionConfidentialityNormClause) :=
  art53Compliance.withExpected [.art53SupervisionConfidentiality]
    "第53条：主管部门及工作人员对履职知悉的受保护网络数据应保密且不得泄露或非法提供。"
    "对照第53条原文投影；实体判断见 art53Compliance。"

@[legal_model] def art53ClauseMapping : LegalModel.EnumerationMapping art53Clause :=
  art53Clause.mapSingleExplicit "有关主管部门及其工作人员对在履行职责中知悉的个人隐私、个人信息、商业秘密、保密商务信息等网络数据应当依法予以保密，不得泄露或者非法向他人提供。" [.art53SupervisionConfidentiality]

@[norm_projection] def art53Projection : LegalModel.EnumerationProjection art53Clause :=
  { relation := .duty
    actor := "有关主管部门及其工作人员"
    decode := fun text =>
      if text == "对在履行职责中知悉的个人隐私、个人信息、商业秘密、保密商务信息等网络数据应当依法予以保密，不得泄露或者非法向他人提供" then some [.art53SupervisionConfidentiality] else none }

end CnLaw.Semantics.NetworkData.SupervisionConfidentiality
