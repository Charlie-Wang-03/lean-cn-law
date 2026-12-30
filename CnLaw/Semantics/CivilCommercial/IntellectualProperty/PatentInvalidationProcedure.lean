import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
namespace CnLaw.Semantics.PatentInvalidationProcedure
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] structure ClaimFacts where
  asserted : FactStatus
  invalidated : FactStatus
@[legal_model] structure RefilingFacts where
  evidence : FactStatus
  revoked : FactStatus
  finalJudgment : FactStatus
  rightHolder : FactStatus
  patentHolder : FactStatus
  refiled : FactStatus
@[legal_model] structure SuspensionFacts where
  obviousViolation : FactStatus
  causesInability : FactStatus
  article4Situation : FactStatus
  requestBecause : FactStatus
  noRequestInReasonableTime : FactStatus

@[legal_model] def dismissal : LegalModel (ClaimFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2021-01-01", .ordinary 2, "1"⟩
                 quotation := "权利人在专利侵权诉讼中主张的权利要求被国务院专利行政部门宣告无效的，审理侵犯专利权纠纷案件的人民法院可以裁定驳回权利人基于该无效权利要求的起诉。" }
     methods := [.literal], conclusion := "可以裁定驳回基于该权利要求的起诉。"
     scopeNote := "逐项判断，裁量独立。", externalFacts := ["主张及无效宣告"] },
   fun f => f.asserted.and f.invalidated⟩
@[legal_model] def refiling : LegalModel (RefilingFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2021-01-01", .ordinary 2, "2"⟩
                 quotation := "有证据证明宣告上述权利要求无效的决定被生效的行政判决撤销的，权利人可以另行起诉。" }
     methods := [.literal], conclusion := "权利人可以另行起诉。"
     scopeNote := "仅评价本款依据。", externalFacts := ["证据、撤销、生效及权利人身份"] },
   fun f => f.evidence.and (f.revoked.and (f.finalJudgment.and f.rightHolder))⟩
@[legal_model] def limitation : LegalModel (RefilingFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2021-01-01", .ordinary 2, "3"⟩
                 quotation := "专利权人另行起诉的，诉讼时效期间从本条第二款所称行政判决书送达之日起计算。" }
     methods := [.literal], conclusion := "专利权人另诉以送达日起算。"
     scopeNote := "不计算届满日或其他主体的起点。", supporting := [{source := refiling.reading.source, role := .relatedProvision, scopeNote := "本条第二款所称行政判决。"}], externalFacts := ["身份、另诉、判决及送达"] },
   fun f => f.patentHolder.and (f.refiled.and (f.revoked.and f.finalJudgment))⟩
@[legal_model] def suspension : LegalModel (SuspensionFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2021-01-01", .ordinary 3, "1"⟩
                 quotation := "因明显违反专利法第二十六条第三款、第四款导致说明书无法用于解释权利要求，且不属于本解释第四条规定的情形，专利权因此被请求宣告无效的，审理侵犯专利权纠纷案件的人民法院一般应当裁定中止诉讼；在合理期限内专利权未被请求宣告无效的，人民法院可以根据权利要求的记载确定专利权的保护范围。" }
     methods := [.literal], conclusion := "一般应中止；未请求时的范围确定并列两种读法。"
     scopeNote := "一般应当保留例外；合理期限和第四条情形由外部判断。"
     supporting := [{source := {provision := ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2021-01-01", .ordinary 4, "1"⟩, quotation := "权利要求书、说明书及附图中的语法、文字、标点、图形、符号等存有歧义，但本领域普通技术人员通过阅读权利要求书、说明书及附图可以得出唯一理解的，人民法院应当根据该唯一理解予以认定。"}, role := .relatedProvision, scopeNote := "第四条例外。"}]
     externalFacts := ["明显违反及因果、第四条情形、请求及合理期限"] },
   fun f => let scope := f.obviousViolation.and (f.causesInability.and f.article4Situation.not)
            (scope.and f.requestBecause, scope.and f.noRequestInReasonableTime, f.noRequestInReasonableTime)⟩
@[legal_model] def combined : LegalModel (ClaimFacts → RefilingFacts → SuspensionFacts → FactStatus × FactStatus × FactStatus × (FactStatus × FactStatus × FactStatus)) :=
  ⟨{ source := dismissal.reading.source, methods := [.literal], conclusion := "逐项并列各程序依据。", scopeNote := "不同输出互不推定。", supporting := [{source := refiling.reading.source, role := .relatedProvision, scopeNote := "另诉。"}, {source := limitation.reading.source, role := .relatedProvision, scopeNote := "时效。"}, {source := suspension.reading.source, role := .relatedProvision, scopeNote := "中止。"}], externalFacts := ["独立核定各项事实。"] },
    fun c r s => (dismissal.expected c, refiling.expected r, limitation.expected r, suspension.expected s)⟩

theorem combined_established (c : ClaimFacts) (r : RefilingFacts) (s : SuspensionFacts) :
    ((combined.expected c r s).1 = .established ↔ c.asserted = .established ∧ c.invalidated = .established) ∧
    ((combined.expected c r s).2.1 = .established ↔ r.evidence = .established ∧ r.revoked = .established ∧ r.finalJudgment = .established ∧ r.rightHolder = .established) ∧
    ((combined.expected c r s).2.2.1 = .established ↔ r.patentHolder = .established ∧ r.refiled = .established ∧ r.revoked = .established ∧ r.finalJudgment = .established) ∧
    ((combined.expected c r s).2.2.2.1 = .established ↔ s.obviousViolation = .established ∧ s.causesInability = .established ∧ s.article4Situation = .negated ∧ s.requestBecause = .established) ∧
    ((combined.expected c r s).2.2.2.2.1 = .established ↔ s.obviousViolation = .established ∧ s.causesInability = .established ∧ s.article4Situation = .negated ∧ s.noRequestInReasonableTime = .established) ∧
    ((combined.expected c r s).2.2.2.2.2 = .established ↔ s.noRequestInReasonableTime = .established) := by
  simp only [combined, dismissal, refiling, limitation, suspension, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, and_assoc, iff_self, true_and]

theorem combined_negated (c : ClaimFacts) (r : RefilingFacts) (s : SuspensionFacts) :
    ((combined.expected c r s).1 = .negated ↔ c.asserted = .negated ∨ c.invalidated = .negated) ∧
    ((combined.expected c r s).2.1 = .negated ↔ r.evidence = .negated ∨ r.revoked = .negated ∨ r.finalJudgment = .negated ∨ r.rightHolder = .negated) ∧
    ((combined.expected c r s).2.2.1 = .negated ↔ r.patentHolder = .negated ∨ r.refiled = .negated ∨ r.revoked = .negated ∨ r.finalJudgment = .negated) ∧
    ((combined.expected c r s).2.2.2.1 = .negated ↔ s.obviousViolation = .negated ∨ s.causesInability = .negated ∨ s.article4Situation = .established ∨ s.requestBecause = .negated) ∧
    ((combined.expected c r s).2.2.2.2.1 = .negated ↔ s.obviousViolation = .negated ∨ s.causesInability = .negated ∨ s.article4Situation = .established ∨ s.noRequestInReasonableTime = .negated) ∧
    ((combined.expected c r s).2.2.2.2.2 = .negated ↔ s.noRequestInReasonableTime = .negated) := by
  simp only [combined, dismissal, refiling, limitation, suspension, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, or_assoc, iff_self, true_and]
@[legal_auxiliary "三态事实的通用穷尽性质，不作法律判断。"]
theorem status_pending (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
@[legal_auxiliary "第2条第3款日期投影；条件由 limitation 绑定。"]
def startDate (f : RefilingFacts) (served : Option Ymd) : Option Ymd :=
  if limitation.expected f = .established then served.bind (fun d => if d.valid then some d else none) else none

theorem startDate_exact (f : RefilingFacts) (served : Option Ymd) (d : Ymd) :
    startDate f served = some d ↔ limitation.expected f = .established ∧ served = some d ∧ d.valid = true := by
  cases served with
  | none => simp [startDate]
  | some day => by_cases h : day.valid = true <;> simp [startDate, h] <;> intro _ eq <;> subst d <;> simp_all
example : dismissal.expected ⟨.established, .established⟩ = .established ∧ dismissal.expected ⟨.established, .undetermined⟩ = .undetermined := by decide
example : suspension.expected ⟨.established, .established, .established, .established, .negated⟩ = (.negated, .negated, .negated) := by decide
example : refiling.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated := by decide

theorem source_locations :
    dismissal.reading.source.provision = ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2021-01-01", .ordinary 2, "1"⟩ ∧
    refiling.reading.source.provision = ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2021-01-01", .ordinary 2, "2"⟩ ∧
    limitation.reading.source.provision = ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2021-01-01", .ordinary 2, "3"⟩ ∧
    suspension.reading.source.provision = ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2021-01-01", .ordinary 3, "1"⟩ := by decide
example : dismissal.reading.source.quotation = "权利人在专利侵权诉讼中主张的权利要求被国务院专利行政部门宣告无效的，审理侵犯专利权纠纷案件的人民法院可以裁定驳回权利人基于该无效权利要求的起诉。" := rfl
example : refiling.reading.source.quotation = "有证据证明宣告上述权利要求无效的决定被生效的行政判决撤销的，权利人可以另行起诉。" := rfl
example : limitation.reading.source.quotation = "专利权人另行起诉的，诉讼时效期间从本条第二款所称行政判决书送达之日起计算。" := rfl
example : suspension.reading.source.quotation = "因明显违反专利法第二十六条第三款、第四款导致说明书无法用于解释权利要求，且不属于本解释第四条规定的情形，专利权因此被请求宣告无效的，审理侵犯专利权纠纷案件的人民法院一般应当裁定中止诉讼；在合理期限内专利权未被请求宣告无效的，人民法院可以根据权利要求的记载确定专利权的保护范围。" := rfl
example : suspension.reading.supporting.head?.map (fun x => x.source.provision.article) = some (.ordinary 4) := by decide
example : suspension.reading.supporting.head?.map (fun x => x.source) = some { provision := ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2021-01-01", .ordinary 4, "1"⟩, quotation := "权利要求书、说明书及附图中的语法、文字、标点、图形、符号等存有歧义，但本领域普通技术人员通过阅读权利要求书、说明书及附图可以得出唯一理解的，人民法院应当根据该唯一理解予以认定。" } := rfl
end CnLaw.Semantics.PatentInvalidationProcedure
