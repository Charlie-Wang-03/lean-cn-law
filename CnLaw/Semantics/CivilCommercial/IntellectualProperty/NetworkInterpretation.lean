import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2022〕9号第21、22条，2022-03-20施行。旧法转致与2025年修订的适用须另行判断。 -/
namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.NetworkInterpretation
open CnLaw CnLaw.Organization

@[legal_model] structure NetworkFacts where
  direct : FactStatus
  operatorNoConsent : FactStatus
  userNoConsent : FactStatus
  linkOnly : FactStatus
  userTriggered : FactStatus
  methodConsidered : FactStatus
  reasonConsidered : FactStatus
  userInterestConsidered : FactStatus
  operatorInterestConsidered : FactStatus
  holisticViolation : FactStatus
  operator : FactStatus
  lackPriorNoticeAndConsent : FactStatus
  coerciveMethod : FactStatus
  modificationOrRemoval : FactStatus
  lawfulOtherService : FactStatus
  maliciousInterference : FactStatus

@[legal_model] def directRule : LegalModel (NetworkFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 21, "1"⟩, quotation := "未经其他经营者和用户同意而直接发生的目标跳转，人民法院应当认定为反不正当竞争法第十二条第二款第一项规定的“强制进行目标跳转”。" }
     methods := [.literal]
     conclusion := "直接跳转且双方均未同意时，该特定充分规则触发。"
     scopeNote := "将双方均未同意作为保守充分条件；不排除其他解释。未触发不等于合法。"
     externalFacts := ["各事实与综合评价由外部依法核实。"] },
   fun f => f.direct.and (f.operatorNoConsent.and f.userNoConsent)⟩

@[legal_model] def linkRule : LegalModel (NetworkFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 21, "2"⟩, quotation := "仅插入链接，目标跳转由用户触发的，人民法院应当综合考虑插入链接的具体方式、是否具有合理理由以及对用户利益和其他经营者利益的影响等因素，认定该行为是否违反反不正当竞争法第十二条第二款第一项的规定。" }
     methods := [.literal]
     conclusion := "仅设链且用户触发、所列因素均已考虑且综合评价为违反时，此完整认定路径触发。"
     scopeNote := "四项为因素已经考虑而非因素内容为真；完整评价和各项考虑是外部事实，不把任一因素或点击本身当作自动结论。"
     externalFacts := ["各事实与综合评价由外部依法核实。"] },
   fun f => f.linkOnly.and (f.userTriggered.and (f.methodConsidered.and (f.reasonConsidered.and (f.userInterestConsidered.and (f.operatorInterestConsidered.and f.holisticViolation)))))⟩

@[legal_model] def interferenceRule : LegalModel (NetworkFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 22, "1"⟩, quotation := "经营者事前未明确提示并经用户同意，以误导、欺骗、强迫用户修改、关闭、卸载等方式，恶意干扰或者破坏其他经营者合法提供的网络产品或者服务，人民法院应当依照反不正当竞争法第十二条第二款第二项予以认定。" }
     methods := [.literal]
     conclusion := "第22条各条件同时确立时触发该条认定。"
     scopeNote := "提示并同意的欠缺作为整体事实；该条不触发不等于其他法源下免责。"
     externalFacts := ["各事实与综合评价由外部依法核实。"] },
   fun f => f.operator.and (f.lackPriorNoticeAndConsent.and (f.coerciveMethod.and (f.modificationOrRemoval.and (f.lawfulOtherService.and f.maliciousInterference))))⟩

@[legal_model] def combined : LegalModel (NetworkFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := directRule.reading.source
     methods := [.literal]
     conclusion := "依次输出直接跳转、用户触发链接和恶意干扰的特定规则结果。"
     scopeNote := "该组合不判断最终责任及2025年修法后的适用。"
     supporting := [{ source := linkRule.reading.source, role := .relatedProvision, scopeNote := "第21条第2款" },
       { source := interferenceRule.reading.source, role := .relatedProvision, scopeNote := "第22条" }]
     externalFacts := ["直接跳转、同意、链接与综合评价、干扰行为的全部事实。"] },
   fun f => (directRule.expected f, linkRule.expected f, interferenceRule.expected f)⟩

theorem combined_established_components (f : NetworkFacts) :
    ((combined.expected f).1 = .established ↔ f.direct = .established ∧ f.operatorNoConsent = .established ∧ f.userNoConsent = .established) ∧
    ((combined.expected f).2.1 = .established ↔ f.linkOnly = .established ∧ f.userTriggered = .established ∧ f.methodConsidered = .established ∧ f.reasonConsidered = .established ∧ f.userInterestConsidered = .established ∧ f.operatorInterestConsidered = .established ∧ f.holisticViolation = .established) ∧
    ((combined.expected f).2.2 = .established ↔ f.operator = .established ∧ f.lackPriorNoticeAndConsent = .established ∧ f.coerciveMethod = .established ∧ f.modificationOrRemoval = .established ∧ f.lawfulOtherService = .established ∧ f.maliciousInterference = .established) := by
  simp only [combined, directRule, linkRule, interferenceRule, FactStatus.and_eq_established_iff, iff_self, true_and]

theorem combined_negated_components (f : NetworkFacts) :
    ((combined.expected f).1 = .negated ↔ f.direct = .negated ∨ f.operatorNoConsent = .negated ∨ f.userNoConsent = .negated) ∧
    ((combined.expected f).2.1 = .negated ↔ f.linkOnly = .negated ∨ f.userTriggered = .negated ∨ f.methodConsidered = .negated ∨ f.reasonConsidered = .negated ∨ f.userInterestConsidered = .negated ∨ f.operatorInterestConsidered = .negated ∨ f.holisticViolation = .negated) ∧
    ((combined.expected f).2.2 = .negated ↔ f.operator = .negated ∨ f.lackPriorNoticeAndConsent = .negated ∨ f.coerciveMethod = .negated ∨ f.modificationOrRemoval = .negated ∨ f.lawfulOtherService = .negated ∨ f.maliciousInterference = .negated) := by
  simp only [combined, directRule, linkRule, interferenceRule, FactStatus.and_eq_negated_iff, iff_self, true_and]

theorem combined_pending_components (f : NetworkFacts) :
    ((combined.expected f).1 = .undetermined ↔ (combined.expected f).1 ≠ .established ∧ (combined.expected f).1 ≠ .negated) ∧
    ((combined.expected f).2.1 = .undetermined ↔ (combined.expected f).2.1 ≠ .established ∧ (combined.expected f).2.1 ≠ .negated) ∧
    ((combined.expected f).2.2 = .undetermined ↔ (combined.expected f).2.2 ≠ .established ∧ (combined.expected f).2.2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _⟩

theorem exact_source_0 : combined.reading.source = { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 21, "1"⟩, quotation := "未经其他经营者和用户同意而直接发生的目标跳转，人民法院应当认定为反不正当竞争法第十二条第二款第一项规定的“强制进行目标跳转”。" } := by rfl

theorem exact_source_1 : (combined.reading.supporting.map (fun x => x.source))[0]? = some { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 21, "2"⟩, quotation := "仅插入链接，目标跳转由用户触发的，人民法院应当综合考虑插入链接的具体方式、是否具有合理理由以及对用户利益和其他经营者利益的影响等因素，认定该行为是否违反反不正当竞争法第十二条第二款第一项的规定。" } := by rfl

theorem exact_source_2 : (combined.reading.supporting.map (fun x => x.source))[1]? = some { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 22, "1"⟩, quotation := "经营者事前未明确提示并经用户同意，以误导、欺骗、强迫用户修改、关闭、卸载等方式，恶意干扰或者破坏其他经营者合法提供的网络产品或者服务，人民法院应当依照反不正当竞争法第十二条第二款第二项予以认定。" } := by rfl

theorem pending_user_consent (f : NetworkFacts)
    (h1 : f.direct = .established) (h2 : f.operatorNoConsent = .established)
    (h3 : f.userNoConsent = .undetermined) :
    (combined.expected f).1 = .undetermined := by
  simp [combined, directRule, h1, h2, h3, FactStatus.and]

theorem pending_link_assessment (f : NetworkFacts)
    (h1 : f.linkOnly = .established) (h2 : f.userTriggered = .established)
    (h3 : f.holisticViolation = .undetermined)
    (h4 : f.methodConsidered = .established) (h5 : f.reasonConsidered = .established)
    (h6 : f.userInterestConsidered = .established) (h7 : f.operatorInterestConsidered = .established) :
    (combined.expected f).2.1 = .undetermined := by
  simp [combined, linkRule, h1, h2, h3, h4, h5, h6, h7, FactStatus.and]

theorem pending_notice (f : NetworkFacts)
    (h1 : f.operator = .established) (h2 : f.lackPriorNoticeAndConsent = .undetermined)
    (h3 : f.coerciveMethod = .established) (h4 : f.modificationOrRemoval = .established)
    (h5 : f.lawfulOtherService = .established) (h6 : f.maliciousInterference = .established) :
    (combined.expected f).2.2 = .undetermined := by
  simp [combined, interferenceRule, h1, h2, h3, h4, h5, h6, FactStatus.and]

theorem nonempty_positive : combined.expected (⟨.established, .established, .established, .established, .established, .established, .established, .established, .established, .established, .established, .established, .established, .established, .established, .established⟩ : NetworkFacts) =
    (.established, .established, .established) := by decide

theorem nonempty_negative : combined.expected (⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ : NetworkFacts) =
    (.negated, .negated, .negated) := by decide

theorem sources_distinct :
    combined.reading.source ≠ linkRule.reading.source ∧
    linkRule.reading.source ≠ interferenceRule.reading.source ∧
    combined.reading.source.provision.law ≠ .registered "cn_05_016" := by decide

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.NetworkInterpretation
