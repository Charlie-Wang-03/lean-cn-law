import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《网络数据安全管理条例》第五十一条：监督检查客观公正与禁止收费

《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，
已入库 `network_data_security_regulation`）第五十一条。只核有关主管部门开展网络数据安全
监督检查时应客观公正且不得向被检查单位收取费用；程序与裁量具体认定由外部事实核定。
-/

namespace CnLaw.Semantics.NetworkData.InspectionFairness
open CnLaw CnLaw.Organization

@[legal_source] def art51Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 51, "1"⟩
  quotation := "第五十一条　有关主管部门开展网络数据安全监督检查，应当客观公正，不得向被检查单位收取费用。"

@[legal_model] structure InspectionFairnessFacts where
  conductsSupervisionInspection : FactStatus
  objectiveAndFair : FactStatus
  chargesInspectionFee : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art51Compliance : LegalModel (InspectionFairnessFacts → FactStatus) :=
  ⟨{ source := art51Source
     methods := [.literal]
     conclusion := "有关主管部门开展网络数据安全监督检查，应客观公正，不得向被检查单位收取费用。"
     scopeNote := "只核开展监督检查情形下的客观公正与不得收费；检查程序、客观公正标准与费用性质由外部事实核定。"
     externalFacts := ["是否开展网络数据安全监督检查，检查是否客观公正，是否向被检查单位收取费用。"] },
   fun f =>
     f.conductsSupervisionInspection.not.or
       (f.objectiveAndFair.and f.chargesInspectionFee.not)⟩

theorem art51_exact (f : InspectionFairnessFacts) :
    art51Compliance.expected f =
      f.conductsSupervisionInspection.not.or
        (f.objectiveAndFair.and f.chargesInspectionFee.not) := rfl

theorem art51_established_iff (f : InspectionFairnessFacts) :
    art51Compliance.expected f = .established ↔
      f.conductsSupervisionInspection = .negated ∨
      (f.objectiveAndFair = .established ∧ f.chargesInspectionFee = .negated) := by
  rw [art51_exact]
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art51_negated_iff (f : InspectionFairnessFacts) :
    art51Compliance.expected f = .negated ↔
      f.conductsSupervisionInspection = .established ∧
      (f.objectiveAndFair = .negated ∨ f.chargesInspectionFee = .established) := by
  rw [art51_exact]
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art51_edges :
    art51Compliance.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art51Compliance.expected ⟨.established, .established, .negated⟩ = .established ∧
    art51Compliance.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art51Compliance.expected ⟨.established, .established, .established⟩ = .negated ∧
    art51Compliance.expected ⟨.established, .undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model, legal_non_action] inductive InspectionFairnessNormClause where
  | art51FairInspection
  deriving DecidableEq, Repr

@[legal_model] def art51Clause : LegalModel (List InspectionFairnessNormClause) :=
  art51Compliance.withExpected [.art51FairInspection]
    "第51条：监督检查应客观公正且不得向被检查单位收费。"
    "对照第51条原文投影；实体判断见 art51Compliance。"

@[legal_model] def art51ClauseMapping : LegalModel.EnumerationMapping art51Clause :=
  art51Clause.mapSingleExplicit "有关主管部门开展网络数据安全监督检查，应当客观公正，不得向被检查单位收取费用。" [.art51FairInspection]

@[norm_projection] def art51Projection : LegalModel.EnumerationProjection art51Clause :=
  { relation := .duty
    actor := "有关主管部门"
    decode := fun text =>
      if text == "应当客观公正，不得向被检查单位收取费用" then some [.art51FairInspection] else none }

end CnLaw.Semantics.NetworkData.InspectionFairness
