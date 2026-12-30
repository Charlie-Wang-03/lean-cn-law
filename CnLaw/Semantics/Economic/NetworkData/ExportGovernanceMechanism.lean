import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《网络数据安全管理条例》第三十四条：国家数据出境安全管理专项工作机制

《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，
已入库 `network_data_security_regulation`）第三十四条。只核国家网信部门统筹协调建立专项
工作机制、研究制定政策、协调处理重大事项三项机制职责；具体机制组成与政策内容由外部核查。
-/

namespace CnLaw.Semantics.NetworkData.ExportGovernanceMechanism
open CnLaw CnLaw.Organization

@[legal_source] def art34Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 34, "1"⟩
  quotation := "第三十四条　国家网信部门统筹协调有关部门建立国家数据出境安全管理专项工作机制，研究制定国家网络数据出境安全管理相关政策，协调处理网络数据出境安全重大事项。"

@[legal_model] structure ExportMechanismFacts where
  establishesSpecialMechanism : FactStatus
  formulatesExportPolicies : FactStatus
  coordinatesMajorMatters : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34Mechanism : LegalModel (ExportMechanismFacts → FactStatus) :=
  ⟨{ source := art34Source
     methods := [.literal]
     conclusion := "国家网信部门统筹协调有关部门建立国家数据出境安全管理专项工作机制，研究制定国家网络数据出境安全管理相关政策，协调处理网络数据出境安全重大事项。"
     scopeNote := "只核三项机制职责是否落实；机制组成、部门参与方式及政策内容由外部依据核定。"
     externalFacts := ["是否建立国家数据出境安全管理专项工作机制，是否研究制定相关政策，是否协调处理网络数据出境安全重大事项。"] },
   fun f =>
     f.establishesSpecialMechanism.and
       (f.formulatesExportPolicies.and f.coordinatesMajorMatters)⟩

theorem art34_exact (f : ExportMechanismFacts) :
    art34Mechanism.expected f =
      f.establishesSpecialMechanism.and
        (f.formulatesExportPolicies.and f.coordinatesMajorMatters) := rfl

theorem art34_established_iff (f : ExportMechanismFacts) :
    art34Mechanism.expected f = .established ↔
      f.establishesSpecialMechanism = .established ∧
      f.formulatesExportPolicies = .established ∧
      f.coordinatesMajorMatters = .established := by
  rw [art34_exact]
  simp only [FactStatus.and_eq_established_iff, and_assoc]

theorem art34_negated_iff (f : ExportMechanismFacts) :
    art34Mechanism.expected f = .negated ↔
      f.establishesSpecialMechanism = .negated ∨
      f.formulatesExportPolicies = .negated ∨
      f.coordinatesMajorMatters = .negated := by
  rw [art34_exact]
  simp only [FactStatus.and_eq_negated_iff, or_assoc]

theorem art34_edges :
    art34Mechanism.expected ⟨.established, .established, .established⟩ = .established ∧
    art34Mechanism.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art34Mechanism.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model, legal_non_action] inductive ExportMechanismNormClause where
  | art34ExportMechanism
  deriving DecidableEq, Repr

@[legal_model] def art34Clause : LegalModel (List ExportMechanismNormClause) :=
  art34Mechanism.withExpected [.art34ExportMechanism]
    "第34条：国家网信部门统筹建立数据出境安全专项机制、制定政策并协调重大事项。"
    "对照第34条原文投影；实体判断见 art34Mechanism。"

@[legal_model] def art34ClauseMapping : LegalModel.EnumerationMapping art34Clause :=
  art34Clause.mapSingleExplicit "国家网信部门统筹协调有关部门建立国家数据出境安全管理专项工作机制，研究制定国家网络数据出境安全管理相关政策，协调处理网络数据出境安全重大事项。" [.art34ExportMechanism]

@[norm_projection] def art34Projection : LegalModel.EnumerationProjection art34Clause :=
  { relation := .authority
    actor := "国家网信部门"
    decode := fun text =>
      if text == "建立国家数据出境安全管理专项工作机制" ||
         text == "研究制定国家网络数据出境安全管理相关政策" ||
         text == "协调处理网络数据出境安全重大事项" then some [.art34ExportMechanism] else none }

end CnLaw.Semantics.NetworkData.ExportGovernanceMechanism
