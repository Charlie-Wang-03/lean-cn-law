import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《网络数据安全管理条例》第六十条：国家机关不履行数据安全保护义务的责任

《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，
已入库 `network_data_security_regulation`）第六十条。只核国家机关不履行本条例规定网络数据
安全保护义务时责令改正与对责任人员处分两项责任；具体处分种类与程序依相关规定另行处理。
-/

namespace CnLaw.Semantics.NetworkData.StateOrganAccountability
open CnLaw CnLaw.Organization

@[legal_source] def art60Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 60, "1"⟩
  quotation := "第六十条　国家机关不履行本条例规定的网络数据安全保护义务的，由其上级机关或者有关主管部门责令改正；对直接负责的主管人员和其他直接责任人员依法给予处分。"

@[legal_model] structure StateOrganAccountabilityFacts where
  stateOrganFailsSecurityObligations : FactStatus
  ordersCorrection : FactStatus
  sanctionsResponsiblePersons : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60Accountability : LegalModel (StateOrganAccountabilityFacts → FactStatus) :=
  ⟨{ source := art60Source
     methods := [.literal]
     conclusion := "国家机关不履行本条例规定的网络数据安全保护义务的，由其上级机关或者有关主管部门责令改正，并对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核不履行义务时的责令改正与处分两项责任；处分种类、程序与责任人员认定依相关规定另行处理。"
     externalFacts := ["国家机关是否不履行本条例规定的网络数据安全保护义务，是否由上级机关或有关主管部门责令改正，是否对责任人员依法给予处分。"] },
   fun f =>
     f.stateOrganFailsSecurityObligations.not.or
       (f.ordersCorrection.and f.sanctionsResponsiblePersons)⟩

theorem art60_exact (f : StateOrganAccountabilityFacts) :
    art60Accountability.expected f =
      f.stateOrganFailsSecurityObligations.not.or
        (f.ordersCorrection.and f.sanctionsResponsiblePersons) := rfl

theorem art60_established_iff (f : StateOrganAccountabilityFacts) :
    art60Accountability.expected f = .established ↔
      f.stateOrganFailsSecurityObligations = .negated ∨
      (f.ordersCorrection = .established ∧ f.sanctionsResponsiblePersons = .established) := by
  rw [art60_exact]
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art60_negated_iff (f : StateOrganAccountabilityFacts) :
    art60Accountability.expected f = .negated ↔
      f.stateOrganFailsSecurityObligations = .established ∧
      (f.ordersCorrection = .negated ∨ f.sanctionsResponsiblePersons = .negated) := by
  rw [art60_exact]
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art60_edges :
    art60Accountability.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art60Accountability.expected ⟨.established, .established, .established⟩ = .established ∧
    art60Accountability.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art60Accountability.expected ⟨.established, .undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model, legal_non_action] inductive StateOrganAccountabilityNormClause where
  | art60StateOrganAccountability
  deriving DecidableEq, Repr

@[legal_model] def art60Clause : LegalModel (List StateOrganAccountabilityNormClause) :=
  art60Accountability.withExpected [.art60StateOrganAccountability]
    "第60条：国家机关不履行网络数据安全保护义务的，由上级机关或有关主管部门责令改正并处分责任人员。"
    "对照第60条原文投影；实体判断见 art60Accountability。"

@[legal_model] def art60ClauseMapping : LegalModel.EnumerationMapping art60Clause :=
  art60Clause.mapSingleExplicit "国家机关不履行本条例规定的网络数据安全保护义务的，由其上级机关或者有关主管部门责令改正；对直接负责的主管人员和其他直接责任人员依法给予处分。" [.art60StateOrganAccountability]

@[norm_projection] def art60Projection : LegalModel.EnumerationProjection art60Clause :=
  { relation := .effect
    actor := "上级机关或者有关主管部门"
    decode := fun text =>
      if text == "责令改正" || text == "对直接负责的主管人员和其他直接责任人员依法给予处分" then some [.art60StateOrganAccountability] else none }

end CnLaw.Semantics.NetworkData.StateOrganAccountability
