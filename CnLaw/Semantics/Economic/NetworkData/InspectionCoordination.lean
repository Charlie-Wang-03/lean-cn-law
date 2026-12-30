import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《网络数据安全管理条例》第五十二条：监督检查协同配合与避免重复检查

《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，
已入库 `network_data_security_regulation`）第五十二条。只核有关主管部门开展监督检查时
协同配合、信息沟通、合理确定频次方式并避免不必要检查和交叉重复检查；具体协作机制由外部事实核定。
-/

namespace CnLaw.Semantics.NetworkData.InspectionCoordination
open CnLaw CnLaw.Organization

@[legal_source] def art52Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 52, "1"⟩
  quotation := "第五十二条　有关主管部门在开展网络数据安全监督检查时，应当加强协同配合、信息沟通，合理确定检查频次和检查方式，避免不必要的检查和交叉重复检查。"

@[legal_model] structure InspectionCoordinationFacts where
  conductsSupervisionInspection : FactStatus
  strengthensCoordinationAndCommunication : FactStatus
  reasonableFrequencyAndMethods : FactStatus
  avoidsUnnecessaryAndDuplicateInspections : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art52Compliance : LegalModel (InspectionCoordinationFacts → FactStatus) :=
  ⟨{ source := art52Source
     methods := [.literal]
     conclusion := "有关主管部门开展网络数据安全监督检查时，应加强协同配合、信息沟通，合理确定检查频次和方式，避免不必要的检查和交叉重复检查。"
     scopeNote := "只核开展监督检查时三项协作要求；协同配合、合理频次方式与重复检查认定由外部事实核定。"
     externalFacts := ["是否开展监督检查，是否加强协同配合与信息沟通，是否合理确定检查频次和方式，是否避免不必要检查和交叉重复检查。"] },
   fun f =>
     f.conductsSupervisionInspection.not.or
       (f.strengthensCoordinationAndCommunication.and
         (f.reasonableFrequencyAndMethods.and
           f.avoidsUnnecessaryAndDuplicateInspections))⟩

theorem art52_exact (f : InspectionCoordinationFacts) :
    art52Compliance.expected f =
      f.conductsSupervisionInspection.not.or
        (f.strengthensCoordinationAndCommunication.and
          (f.reasonableFrequencyAndMethods.and
            f.avoidsUnnecessaryAndDuplicateInspections)) := rfl

theorem art52_established_iff (f : InspectionCoordinationFacts) :
    art52Compliance.expected f = .established ↔
      f.conductsSupervisionInspection = .negated ∨
      (f.strengthensCoordinationAndCommunication = .established ∧
       f.reasonableFrequencyAndMethods = .established ∧
       f.avoidsUnnecessaryAndDuplicateInspections = .established) := by
  rw [art52_exact]
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff, and_assoc]

theorem art52_negated_iff (f : InspectionCoordinationFacts) :
    art52Compliance.expected f = .negated ↔
      f.conductsSupervisionInspection = .established ∧
      (f.strengthensCoordinationAndCommunication = .negated ∨
       f.reasonableFrequencyAndMethods = .negated ∨
       f.avoidsUnnecessaryAndDuplicateInspections = .negated) := by
  rw [art52_exact]
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff, and_assoc, or_assoc]

theorem art52_edges :
    art52Compliance.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art52Compliance.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art52Compliance.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art52Compliance.expected ⟨.established, .undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model, legal_non_action] inductive InspectionCoordinationNormClause where
  | art52CoordinationDuty
  deriving DecidableEq, Repr

@[legal_model] def art52Clause : LegalModel (List InspectionCoordinationNormClause) :=
  art52Compliance.withExpected [.art52CoordinationDuty]
    "第52条：监督检查应协同沟通、合理确定频次方式并避免不必要交叉重复检查。"
    "对照第52条原文投影；实体判断见 art52Compliance。"

@[legal_model] def art52ClauseMapping : LegalModel.EnumerationMapping art52Clause :=
  art52Clause.mapSingleExplicit "有关主管部门在开展网络数据安全监督检查时，应当加强协同配合、信息沟通，合理确定检查频次和检查方式，避免不必要的检查和交叉重复检查。" [.art52CoordinationDuty]

@[norm_projection] def art52Projection : LegalModel.EnumerationProjection art52Clause :=
  { relation := .duty
    actor := "有关主管部门"
    decode := fun text =>
      if text == "应当加强协同配合、信息沟通，合理确定检查频次和检查方式，避免不必要的检查和交叉重复检查" then some [.art52CoordinationDuty] else none }

end CnLaw.Semantics.NetworkData.InspectionCoordination
