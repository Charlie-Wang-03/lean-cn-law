import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
namespace CnLaw.Semantics.CivilCommercial.RuralLand.ForestResourceTransfer
open CnLaw CnLaw.Organization

@[legal_model] structure ProcedureFacts where
  coveredContract : FactStatus
  missingProcedure : FactStatus
  invalidityClaim : FactStatus
  causationAndNoRight : FactStatus
  rescissionRequest : FactStatus
  breach : FactStatus
  liabilityRequest : FactStatus

@[legal_model] def procedureRule : LegalModel (ProcedureFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-fashi-2022-16-forest-resource" "最高人民法院关于审理森林资源民事纠纷案件适用法律若干问题的解释", "2026-08-15", .ordinary 3, "1"⟩
                 quotation := "当事人以未办理批准、登记、备案、审查、审核等手续为由，主张林地承包、林地承包经营权互换或者转让、林地经营权流转、林木流转、森林资源担保等合同无效的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "不支持特定无效主张；符合条件的解除和责任请求依法支持。"
     scopeNote := "不推定合同有效、权利取得或违约。"
     supporting := [{ source := { provision := ⟨.pending "spc-fashi-2022-16-forest-resource" "最高人民法院关于审理森林资源民事纠纷案件适用法律若干问题的解释", "2026-08-15", .ordinary 3, "2"⟩
                                  quotation := "因前款原因，不能取得相关权利的当事人请求解除合同、由违约方承担违约责任的，人民法院依法予以支持。" }, role := .relatedProvision, scopeNote := "第3条第2款。" }]
     externalFacts := ["合同类型、手续、因果、请求和违约。"] },
   fun f => (f.coveredContract.and (f.missingProcedure.and f.invalidityClaim),
     f.coveredContract.and (f.missingProcedure.and (f.causationAndNoRight.and f.rescissionRequest)),
     f.coveredContract.and (f.missingProcedure.and (f.causationAndNoRight.and (f.breach.and f.liabilityRequest))))⟩

@[legal_model] structure CompetitionFacts where
  sameCollectiveLand : FactStatus
  multipleValidContracts : FactStatus
  allClaim : FactStatus
  registered : FactStatus
  allUnregistered : FactStatus
  lawfulPossessionBeforeDispute : FactStatus
  substantialInvestmentBeforeDispute : FactStatus
  noPriorCategory : FactStatus
  effectiveEarlier : FactStatus
  noRightAcquired : FactStatus
  rescissionRequest : FactStatus
  breach : FactStatus
  liabilityRequest : FactStatus

@[legal_model] def competitionRule : LegalModel (CompetitionFacts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-fashi-2022-16-forest-resource" "最高人民法院关于审理森林资源民事纠纷案件适用法律若干问题的解释", "2026-08-15", .ordinary 7, "1"⟩
                 quotation := "当事人就同一集体林地订立多个经营权流转合同，在合同有效的情况下，受让方均主张取得林地经营权的，由具有下列情形的受让方取得：\n（一）林地经营权已经依法登记的；\n（二）林地经营权均未依法登记，争议发生前已经合法占有使用林地并大量投入的；\n（三）无前两项规定情形，合同生效在先的。" }
     methods := [.literal]
     conclusion := "分别判断登记、占有投入、先生效的候选及未取得者的请求。"
     scopeNote := "同档并列，不保证唯一取得；前两项均无及生效先后须外部认定。"
     supporting := [{ source := { provision := ⟨.pending "spc-fashi-2022-16-forest-resource" "最高人民法院关于审理森林资源民事纠纷案件适用法律若干问题的解释", "2026-08-15", .ordinary 7, "2"⟩
                                  quotation := "未取得林地经营权的一方请求解除合同、由违约方承担违约责任的，人民法院依法予以支持。" }, role := .relatedProvision, scopeNote := "第7条第2款。" }]
     externalFacts := ["合同、请求、依法登记、合法占有、投入、先后、未取得及违约。"] },
   fun f =>
     let s := f.sameCollectiveLand.and (f.multipleValidContracts.and f.allClaim)
     (s.and f.registered,
      s.and (f.allUnregistered.and (f.lawfulPossessionBeforeDispute.and f.substantialInvestmentBeforeDispute)),
      s.and (f.noPriorCategory.and f.effectiveEarlier),
      s.and (f.noRightAcquired.and f.rescissionRequest),
      s.and (f.noRightAcquired.and (f.breach.and f.liabilityRequest)))⟩


/-- 固定主、辅法源的完整身份、版次、条款及原文；不代表已完成语料登记。 -/
theorem procedureRule_sources :
    procedureRule.reading.source = ⟨⟨.pending "spc-fashi-2022-16-forest-resource" "最高人民法院关于审理森林资源民事纠纷案件适用法律若干问题的解释", "2026-08-15", .ordinary 3, "1"⟩, "当事人以未办理批准、登记、备案、审查、审核等手续为由，主张林地承包、林地承包经营权互换或者转让、林地经营权流转、林木流转、森林资源担保等合同无效的，人民法院不予支持。"⟩ ∧
    procedureRule.supporting = [⟨⟨.pending "spc-fashi-2022-16-forest-resource" "最高人民法院关于审理森林资源民事纠纷案件适用法律若干问题的解释", "2026-08-15", .ordinary 3, "2"⟩, "因前款原因，不能取得相关权利的当事人请求解除合同、由违约方承担违约责任的，人民法院依法予以支持。"⟩] := by
  constructor <;> rfl

/-- 固定主、辅法源的完整身份、版次、条款及原文；不代表已完成语料登记。 -/
theorem competitionRule_sources :
    competitionRule.reading.source = ⟨⟨.pending "spc-fashi-2022-16-forest-resource" "最高人民法院关于审理森林资源民事纠纷案件适用法律若干问题的解释", "2026-08-15", .ordinary 7, "1"⟩, "当事人就同一集体林地订立多个经营权流转合同，在合同有效的情况下，受让方均主张取得林地经营权的，由具有下列情形的受让方取得：\n（一）林地经营权已经依法登记的；\n（二）林地经营权均未依法登记，争议发生前已经合法占有使用林地并大量投入的；\n（三）无前两项规定情形，合同生效在先的。"⟩ ∧
    competitionRule.supporting = [⟨⟨.pending "spc-fashi-2022-16-forest-resource" "最高人民法院关于审理森林资源民事纠纷案件适用法律若干问题的解释", "2026-08-15", .ordinary 7, "2"⟩, "未取得林地经营权的一方请求解除合同、由违约方承担违约责任的，人民法院依法予以支持。"⟩] := by
  constructor <;> rfl

/-- 对所有输入和三种事实状态约束实际三个输出。 -/
theorem procedure_all_statuses (f : ProcedureFacts) :
    (procedureRule.expected f).1 = f.coveredContract.and (f.missingProcedure.and f.invalidityClaim) ∧
    (procedureRule.expected f).2.1 = f.coveredContract.and (f.missingProcedure.and (f.causationAndNoRight.and f.rescissionRequest)) ∧
    (procedureRule.expected f).2.2 = f.coveredContract.and (f.missingProcedure.and (f.causationAndNoRight.and (f.breach.and f.liabilityRequest))) := by
  exact ⟨rfl, rfl, rfl⟩

/-- 对所有输入约束五个实际输出；汇总事实的一致性仍由调用方核验。 -/
theorem competition_all_statuses (f : CompetitionFacts) :
    (competitionRule.expected f).1 = (f.sameCollectiveLand.and (f.multipleValidContracts.and f.allClaim)).and f.registered ∧
    (competitionRule.expected f).2.1 = (f.sameCollectiveLand.and (f.multipleValidContracts.and f.allClaim)).and (f.allUnregistered.and (f.lawfulPossessionBeforeDispute.and f.substantialInvestmentBeforeDispute)) ∧
    (competitionRule.expected f).2.2.1 = (f.sameCollectiveLand.and (f.multipleValidContracts.and f.allClaim)).and (f.noPriorCategory.and f.effectiveEarlier) ∧
    (competitionRule.expected f).2.2.2.1 = (f.sameCollectiveLand.and (f.multipleValidContracts.and f.allClaim)).and (f.noRightAcquired.and f.rescissionRequest) ∧
    (competitionRule.expected f).2.2.2.2 = (f.sameCollectiveLand.and (f.multipleValidContracts.and f.allClaim)).and (f.noRightAcquired.and (f.breach.and f.liabilityRequest)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem procedure_components (f : ProcedureFacts) :
    ((procedureRule.expected f).1 = .established ↔ f.coveredContract = .established ∧ f.missingProcedure = .established ∧ f.invalidityClaim = .established) ∧
    ((procedureRule.expected f).2.1 = .established ↔ f.coveredContract = .established ∧ f.missingProcedure = .established ∧ f.causationAndNoRight = .established ∧ f.rescissionRequest = .established) ∧
    ((procedureRule.expected f).2.2 = .established ↔ f.coveredContract = .established ∧ f.missingProcedure = .established ∧ f.causationAndNoRight = .established ∧ f.breach = .established ∧ f.liabilityRequest = .established) := by
  simp only [procedureRule, FactStatus.and_eq_established_iff, iff_self, true_and]

theorem competition_components (f : CompetitionFacts) :
    ((competitionRule.expected f).1 = .established ↔ f.sameCollectiveLand = .established ∧ f.multipleValidContracts = .established ∧ f.allClaim = .established ∧ f.registered = .established) ∧
    ((competitionRule.expected f).2.1 = .established ↔ f.sameCollectiveLand = .established ∧ f.multipleValidContracts = .established ∧ f.allClaim = .established ∧ f.allUnregistered = .established ∧ f.lawfulPossessionBeforeDispute = .established ∧ f.substantialInvestmentBeforeDispute = .established) ∧
    ((competitionRule.expected f).2.2.1 = .established ↔ f.sameCollectiveLand = .established ∧ f.multipleValidContracts = .established ∧ f.allClaim = .established ∧ f.noPriorCategory = .established ∧ f.effectiveEarlier = .established) ∧
    ((competitionRule.expected f).2.2.2.1 = .established ↔ f.sameCollectiveLand = .established ∧ f.multipleValidContracts = .established ∧ f.allClaim = .established ∧ f.noRightAcquired = .established ∧ f.rescissionRequest = .established) ∧
    ((competitionRule.expected f).2.2.2.2 = .established ↔ f.sameCollectiveLand = .established ∧ f.multipleValidContracts = .established ∧ f.allClaim = .established ∧ f.noRightAcquired = .established ∧ f.breach = .established ∧ f.liabilityRequest = .established) := by
  simp only [competitionRule, FactStatus.and_eq_established_iff, and_assoc, iff_self, true_and]

example : (competitionRule.expected ⟨.established, .established, .established, .established,
    .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩).1 = .established := by decide
example : (competitionRule.expected ⟨.established, .established, .established, .undetermined,
    .undetermined, .established, .established, .undetermined, .established, .undetermined,
    .undetermined, .undetermined, .undetermined⟩).1 = .undetermined := by decide
end CnLaw.Semantics.CivilCommercial.RuralLand.ForestResourceTransfer
