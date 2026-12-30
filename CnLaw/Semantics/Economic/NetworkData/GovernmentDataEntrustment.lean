import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《网络数据安全管理条例》第十五条：国家机关委托建设、运行、维护电子政务系统与存储、加工政务数据

《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，
已入库 `network_data_security_regulation`）第十五条。国家机关委托他人建设、运行、维护
电子政务系统，存储、加工政务数据的，应当按照国家有关规定经过严格的批准程序，明确受托方的
网络数据处理权限、保护责任等，监督受托方履行网络数据安全保护义务。各项批准程序与保护责任
的具体内容由外部依据核定。
-/

namespace CnLaw.Semantics.NetworkData.GovernmentDataEntrustment
open CnLaw CnLaw.Organization

@[legal_source] def art15Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 15, "1"⟩
  quotation := "第十五条　国家机关委托他人建设、运行、维护电子政务系统，存储、加工政务数据，应当按照国家有关规定经过严格的批准程序，明确受托方的网络数据处理权限、保护责任等，监督受托方履行网络数据安全保护义务。"

@[legal_model] structure GovernmentDataEntrustmentFacts where
  /-- 委托主体是否为国家机关。 -/
  isStateOrgan : FactStatus
  /-- 是否委托他人建设、运行、维护电子政务系统。 -/
  entrustsEgovSystem : FactStatus
  /-- 是否委托他人存储、加工政务数据。 -/
  entrustsGovDataProcessing : FactStatus
  /-- 是否按照国家有关规定经过严格的批准程序。 -/
  strictApprovalProcedure : FactStatus
  /-- 是否明确受托方的网络数据处理权限、保护责任等。 -/
  specifiesTrusteeAuthorityAndResponsibility : FactStatus
  /-- 是否监督受托方履行网络数据安全保护义务。 -/
  supervisesTrusteeSecurityObligations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15Trigger (f : GovernmentDataEntrustmentFacts) : FactStatus :=
  f.isStateOrgan.and (f.entrustsEgovSystem.or f.entrustsGovDataProcessing)

@[legal_model] def art15Compliance : LegalModel (GovernmentDataEntrustmentFacts → FactStatus) :=
  ⟨{ source := art15Source
     methods := [.literal, .systematic]
     conclusion := "国家机关委托他人建设、运行、维护电子政务系统，存储、加工政务数据的，应当按照国家有关规定经过严格的批准程序，明确受托方的网络数据处理权限、保护责任等，监督受托方履行网络数据安全保护义务。"
     scopeNote := "只核第十五条的触发条件与三项要求。国家机关委托他人建设、运行、维护电子政务系统或存储、加工政务数据时，应当按照国家有关规定经过严格的批准程序，明确受托方的网络数据处理权限、保护责任等，监督受托方履行网络数据安全保护义务。批准程序与保护责任的具体内容由外部依据核定。"
     externalFacts := ["是否属于国家机关，是否委托他人建设、运行、维护电子政务系统，是否委托他人存储、加工政务数据，是否经过严格的批准程序，是否明确受托方的网络数据处理权限、保护责任等，是否监督受托方履行网络数据安全保护义务。"] },
   fun f =>
     ((art15Trigger f).not).or
       ((f.strictApprovalProcedure.and f.specifiesTrusteeAuthorityAndResponsibility).and
         f.supervisesTrusteeSecurityObligations)⟩

theorem art15Trigger_exact (f : GovernmentDataEntrustmentFacts) :
    art15Trigger f = f.isStateOrgan.and (f.entrustsEgovSystem.or f.entrustsGovDataProcessing) := rfl

theorem art15_exact (f : GovernmentDataEntrustmentFacts) :
    art15Compliance.expected f =
      (art15Trigger f).not.or
        ((f.strictApprovalProcedure.and f.specifiesTrusteeAuthorityAndResponsibility).and
          f.supervisesTrusteeSecurityObligations) := rfl

theorem art15_established_iff (f : GovernmentDataEntrustmentFacts) :
    art15Compliance.expected f = .established ↔
      (f.isStateOrgan = .negated ∨
        (f.entrustsEgovSystem = .negated ∧ f.entrustsGovDataProcessing = .negated)) ∨
      (f.strictApprovalProcedure = .established ∧
        f.specifiesTrusteeAuthorityAndResponsibility = .established ∧
          f.supervisesTrusteeSecurityObligations = .established) := by
  rw [art15_exact, art15Trigger_exact]
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art15_negated_iff (f : GovernmentDataEntrustmentFacts) :
    art15Compliance.expected f = .negated ↔
      (f.isStateOrgan = .established ∧
        (f.entrustsEgovSystem = .established ∨ f.entrustsGovDataProcessing = .established)) ∧
        (f.strictApprovalProcedure = .negated ∨
          f.specifiesTrusteeAuthorityAndResponsibility = .negated ∨
            f.supervisesTrusteeSecurityObligations = .negated) := by
  rw [art15_exact, art15Trigger_exact]
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art15_edges :
    art15Compliance.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .established ∧
    art15Compliance.expected ⟨.established, .negated, .negated, .negated, .negated, .negated⟩ = .established ∧
    art15Compliance.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .established ∧
    art15Compliance.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .established ∧
    art15Compliance.expected ⟨.established, .established, .negated, .negated, .established, .established⟩ = .negated ∧
    art15Compliance.expected ⟨.established, .established, .negated, .established, .negated, .established⟩ = .negated ∧
    art15Compliance.expected ⟨.established, .established, .negated, .established, .established, .negated⟩ = .negated ∧
    art15Compliance.expected ⟨.established, .negated, .established, .negated, .established, .established⟩ = .negated ∧
    art15Compliance.expected ⟨.established, .established, .negated, .undetermined, .established, .established⟩ = .undetermined ∧
    art15Compliance.expected ⟨.undetermined, .established, .negated, .established, .established, .established⟩ = .established ∧
    art15Compliance.expected ⟨.undetermined, .established, .negated, .negated, .established, .established⟩ = .undetermined := by
  decide

/-- 只枚举国家机关的三项义务。权限、保护责任等事项一并由第二项核对。 -/
@[legal_model, legal_non_action] inductive GovernmentDataEntrustmentNormClause where
  | strictApproval
  | specifyAuthorityAndResponsibility
  | superviseTrustee
  deriving DecidableEq, Repr

@[legal_model] def art15Clause : LegalModel (List GovernmentDataEntrustmentNormClause) :=
  art15Compliance.withExpected [.strictApproval, .specifyAuthorityAndResponsibility, .superviseTrustee]
    "国家机关在第十五条规定的委托情形下应当按照国家有关规定经过严格的批准程序，明确受托方的网络数据处理权限、保护责任等，监督受托方履行网络数据安全保护义务。"

@[legal_model] def art15ClauseMapping : LegalModel.EnumerationMapping art15Clause :=
  art15Clause.mapAtoms
    [("应当按照国家有关规定经过严格的批准程序", .strictApproval),
     ("明确受托方的网络数据处理权限、保护责任等", .specifyAuthorityAndResponsibility),
     ("监督受托方履行网络数据安全保护义务", .superviseTrustee)]

/-- 前提保留条文原句。两类委托是否触发义务由 art15Trigger 按事实分别判定。 -/
@[norm_projection] def art15Projection : LegalModel.EnumerationProjection art15Clause :=
  art15ClauseMapping.statement .duty "国家机关"
    (prerequisites := ["委托他人建设、运行、维护电子政务系统，存储、加工政务数据"])
    (decode := fun text =>
      if text == String.intercalate "，" art15ClauseMapping.terms then
        some (art15ClauseMapping.entries.flatMap Prod.snd)
      else none)
    (wrongActors := ["受托方"])
    (variants := [(fun _ => "应当按照国家有关规定经过严格的批准程序，明确受托方的网络数据处理权限、保护责任等", none)])

/-- 按义务取原有事实，不推定适用或履行。 -/
@[legal_model] def art15DutyStatus :
    LegalModel (GovernmentDataEntrustmentFacts → GovernmentDataEntrustmentNormClause → FactStatus) :=
  art15Compliance.withExpected (fun f duty =>
    match duty with
    | .strictApproval => f.strictApprovalProcedure
    | .specifyAuthorityAndResponsibility => f.specifiesTrusteeAuthorityAndResponsibility
    | .superviseTrustee => f.supervisesTrusteeSecurityObligations)
    "按第十五条的三项义务分别读取履行事实，适用范围另由国家机关身份和两类委托事实决定。"

/-- 精确识别主体、委托前提与完整义务语句。缺少任一项的语句不解码。 -/
theorem art15_projection_exact :
    art15Projection.relation = .duty ∧
    art15Projection.actor = "国家机关" ∧
    art15Projection.prerequisites = ["委托他人建设、运行、维护电子政务系统，存储、加工政务数据"] ∧
    art15Clause.expected = [.strictApproval, .specifyAuthorityAndResponsibility, .superviseTrustee] ∧
    ∀ text, art15Projection.decode text =
      if text = "应当按照国家有关规定经过严格的批准程序，明确受托方的网络数据处理权限、保护责任等，监督受托方履行网络数据安全保护义务" then
        some art15Clause.expected
      else none := by
  refine ⟨rfl, rfl, rfl, rfl, fun text => ?_⟩
  have terms : String.intercalate "，" art15ClauseMapping.terms =
      "应当按照国家有关规定经过严格的批准程序，明确受托方的网络数据处理权限、保护责任等，监督受托方履行网络数据安全保护义务" := by decide +kernel
  change (if text == String.intercalate "，" art15ClauseMapping.terms then
    some (art15ClauseMapping.entries.flatMap Prod.snd) else none) = _
  simp only [terms, beq_iff_eq]
  rfl

/-- 逐项核对输入，防止调换事实后合取值碰巧相同。 -/
theorem art15_clause_inputs (f : GovernmentDataEntrustmentFacts) :
    art15Clause.expected.map (art15DutyStatus.expected f) =
      [f.strictApprovalProcedure, f.specifiesTrusteeAuthorityAndResponsibility,
       f.supervisesTrusteeSecurityObligations] := rfl

/-- 从原文解码得到的三项义务与主体、两类委托事实共同还原原模型的三态结论。 -/
theorem art15_projection_compliance (f : GovernmentDataEntrustmentFacts) :
    (art15Projection.decode "应当按照国家有关规定经过严格的批准程序，明确受托方的网络数据处理权限、保护责任等，监督受托方履行网络数据安全保护义务").map
      (fun duties =>
        (f.isStateOrgan.and (f.entrustsEgovSystem.or f.entrustsGovDataProcessing)).not.or
          ((duties.map (art15DutyStatus.expected f)).foldl FactStatus.and .established)) =
      some (art15Compliance.expected f) := by
  rw [art15_projection_exact.2.2.2.2, ite_eq_left rfl, art15_exact, art15Trigger_exact]
  simp only [Option.map_some, art15_clause_inputs, List.foldl_cons, List.foldl_nil, FactStatus.established_and]

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art15Compliance.reading.source.provision.article.base,
      art15Compliance.reading.source.provision.paragraph) = (15, "1") ∧
    art15Clause.reading.source = art15Source ∧
    art15DutyStatus.reading.source = art15Source := ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.NetworkData.GovernmentDataEntrustment
