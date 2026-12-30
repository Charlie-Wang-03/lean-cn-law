import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2025〕10号，2024-12-14通过，2025-07-23公布，2025-07-24施行。 -/
namespace CnLaw.Semantics.Procedural.CivilProcedure.RealEstateBuyerObjection
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  registeredEnforced : FactStatus
  outsiderBuyer : FactStatus
  objectionSuit : FactStatus
  ordinaryMoneyClaim : FactStatus
  contractBeforeSeizure : FactStatus
  fullPaymentBefore : FactStatus
  partialPaymentAsAgreedBefore : FactStatus
  remainderToCourtInPeriod : FactStatus
  possessionBefore : FactStatus
  noTransfer : FactStatus
  notOwnCauseRecognized : FactStatus
  rejected : FactStatus
  remainderDelivered : FactStatus

@[legal_model] structure CauseFacts where
  jointApplicationBefore : FactStatus
  performanceDemandBefore : FactStatus
  suitBefore : FactStatus
  arbitrationBefore : FactStatus
  otherDisputeActionBefore : FactStatus
  newBuildingNotEligibleBefore : FactStatus
  onlineRegistrationBefore : FactStatus
  noticeAndDiligenceBefore : FactStatus
  otherCauseBefore : FactStatus

@[legal_model] def supportRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-enforcement-objection-litigation" "最高人民法院关于审理执行异议之诉案件适用法律问题的解释", "2025-07-24", .ordinary 14, "1"⟩
                 quotation := "人民法院对登记在被执行人名下的不动产实施强制执行，案外人以其系该不动产买受人为由，提起执行异议之诉，请求排除一般金钱债权的强制执行，并能够证明其主张同时符合下列条件的，人民法院应予支持：（一）查封前，案外人已与被执行人签订合法有效的书面买卖合同；（二）查封前，案外人已支付全部价款，或者已按照合同约定支付部分价款且查封后至一审法庭辩论终结前已将剩余价款交付人民法院执行；（三）查封前，案外人已合法占有该不动产；（四）非因案外人自身原因未办理不动产所有权转移登记。" }
     methods := [.literal]
     conclusion := "符合第十四条第一款全部条件时应支持该排除请求。"
     scopeNote := "否定结果仅表示本条路径条件不齐，不预断其他依据。"
     externalFacts := ["事实、时间、付款和非自身原因由外部认定。"] },
   fun f => f.registeredEnforced.and (f.outsiderBuyer.and (f.objectionSuit.and
    (f.ordinaryMoneyClaim.and (f.contractBeforeSeizure.and
    ((f.fullPaymentBefore.or (f.partialPaymentAsAgreedBefore.and f.remainderToCourtInPeriod)).and
    (f.possessionBefore.and (f.noTransfer.and f.notOwnCauseRecognized)))))))⟩

@[legal_model] def refundRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-enforcement-objection-litigation" "最高人民法院关于审理执行异议之诉案件适用法律问题的解释", "2025-07-24", .ordinary 14, "2"⟩
                 quotation := "人民法院判决驳回案外人诉讼请求的，案外人交付执行的剩余价款应予及时退还。" }
     methods := [.literal]
     conclusion := "判决驳回时，交付执行的剩余价款应及时退还。"
     scopeNote := "仅指交付执行的剩余价款；是否判决驳回独立认定。"
     externalFacts := ["判决和余款交付事实。"] },
   fun f => f.rejected.and f.remainderDelivered⟩

@[legal_model] def causeRule : LegalModel (CauseFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-enforcement-objection-litigation" "最高人民法院关于审理执行异议之诉案件适用法律问题的解释", "2025-07-24", .ordinary 16, "1"⟩
                 quotation := "人民法院查封前，符合下列情形之一，可以认定为本解释第十四条、第十五条中的“非因案外人自身原因”：（一）案外人与被执行人已共同向不动产登记机构提交办理所有权转移登记申请；（二）案外人已请求被执行人履行办理所有权转移登记手续等合同义务，或者因办理所有权转移登记与被执行人发生纠纷并已起诉或者申请仲裁等；（三）新建商品房尚不符合首次登记条件；（四）已办理买卖合同网签备案；（五）被执行人等通知案外人办理不动产所有权转移登记而其未怠于办理；（六）其他非因案外人自身原因的情形。" }
     methods := [.literal]
     conclusion := "存在列举情形时可以认定非自身原因。"
     scopeNote := "结果为可认定的依据，不等于法院已经认定；其他情形及第二项的等保留开放判断。"
     externalFacts := ["各情形和查封前时间由外部认定。"] },
   fun c => c.jointApplicationBefore.or (c.performanceDemandBefore.or (c.suitBefore.or
     (c.arbitrationBefore.or (c.otherDisputeActionBefore.or (c.newBuildingNotEligibleBefore.or
     (c.onlineRegistrationBefore.or (c.noticeAndDiligenceBefore.or c.otherCauseBefore)))))))⟩

@[legal_model] def combined : LegalModel (Facts → CauseFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := supportRule.reading.source
     methods := [.literal]
     conclusion := "分别给出支持、返还和可认定事由。"
     scopeNote := "可认定不自动变成法院已认定；三个结果互不替代。"
     supporting := [{ source := refundRule.reading.source, role := .relatedProvision, scopeNote := "第十四条第二款。" },
       { source := causeRule.reading.source, role := .relatedProvision, scopeNote := "第十六条。" }]
     externalFacts := ["法院对事实及原因的认定。"] },
   fun f c => (supportRule.expected f, refundRule.expected f, causeRule.expected c)⟩

theorem combined_spec (f : Facts) (c : CauseFacts) :
    ((combined.expected f c).1 = .established ↔
      f.registeredEnforced = .established ∧ f.outsiderBuyer = .established ∧
      f.objectionSuit = .established ∧ f.ordinaryMoneyClaim = .established ∧
      f.contractBeforeSeizure = .established ∧
      (f.fullPaymentBefore = .established ∨ (f.partialPaymentAsAgreedBefore = .established ∧ f.remainderToCourtInPeriod = .established)) ∧
      f.possessionBefore = .established ∧ f.noTransfer = .established ∧ f.notOwnCauseRecognized = .established) ∧
    ((combined.expected f c).2.1 = .established ↔ f.rejected = .established ∧ f.remainderDelivered = .established) ∧
    ((combined.expected f c).2.2 = .established ↔ c.jointApplicationBefore = .established ∨ c.performanceDemandBefore = .established ∨
      c.suitBefore = .established ∨ c.arbitrationBefore = .established ∨ c.otherDisputeActionBefore = .established ∨
      c.newBuildingNotEligibleBefore = .established ∨ c.onlineRegistrationBefore = .established ∨
      c.noticeAndDiligenceBefore = .established ∨ c.otherCauseBefore = .established) := by
  simp only [combined, supportRule, refundRule, causeRule, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, iff_self, true_and]

theorem combined_negated (f : Facts) (c : CauseFacts) :
    ((combined.expected f c).1 = .negated ↔
      f.registeredEnforced = .negated ∨ f.outsiderBuyer = .negated ∨
      f.objectionSuit = .negated ∨ f.ordinaryMoneyClaim = .negated ∨
      f.contractBeforeSeizure = .negated ∨
      (f.fullPaymentBefore = .negated ∧ (f.partialPaymentAsAgreedBefore = .negated ∨ f.remainderToCourtInPeriod = .negated)) ∨
      f.possessionBefore = .negated ∨ f.noTransfer = .negated ∨ f.notOwnCauseRecognized = .negated) ∧
    ((combined.expected f c).2.1 = .negated ↔ f.rejected = .negated ∨ f.remainderDelivered = .negated) ∧
    ((combined.expected f c).2.2 = .negated ↔ c.jointApplicationBefore = .negated ∧ c.performanceDemandBefore = .negated ∧
      c.suitBefore = .negated ∧ c.arbitrationBefore = .negated ∧ c.otherDisputeActionBefore = .negated ∧
      c.newBuildingNotEligibleBefore = .negated ∧ c.onlineRegistrationBefore = .negated ∧
      c.noticeAndDiligenceBefore = .negated ∧ c.otherCauseBefore = .negated) := by
  simp only [combined, supportRule, refundRule, causeRule, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, iff_self, true_and]

@[legal_auxiliary "FactStatus 三态互斥的通用逻辑引理，不判断具体法律事实。"]
theorem undetermined_iff (x : FactStatus) : x = .undetermined ↔
    x ≠ .established ∧ x ≠ .negated := by cases x <;> decide

example : supportRule.expected ⟨.established, .established, .established, .established,
  .established, .established, .negated, .negated, .negated, .established, .established,
  .undetermined, .undetermined⟩ = .negated := by decide

example : supportRule.expected ⟨.established, .established, .established, .established,
  .established, .negated, .established, .established, .established, .established, .established,
  .undetermined, .undetermined⟩ = .established := by decide

theorem supportRule_source_exact :
    supportRule.reading.source.provision.law = .pending "spc-enforcement-objection-litigation" "最高人民法院关于审理执行异议之诉案件适用法律问题的解释" ∧
    supportRule.reading.source.provision.edition = "2025-07-24" ∧
    supportRule.reading.source.provision.article = .ordinary 14 ∧
    supportRule.reading.source.provision.paragraph = "1" ∧
    supportRule.reading.source.quotation = "人民法院对登记在被执行人名下的不动产实施强制执行，案外人以其系该不动产买受人为由，提起执行异议之诉，请求排除一般金钱债权的强制执行，并能够证明其主张同时符合下列条件的，人民法院应予支持：（一）查封前，案外人已与被执行人签订合法有效的书面买卖合同；（二）查封前，案外人已支付全部价款，或者已按照合同约定支付部分价款且查封后至一审法庭辩论终结前已将剩余价款交付人民法院执行；（三）查封前，案外人已合法占有该不动产；（四）非因案外人自身原因未办理不动产所有权转移登记。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem refundRule_source_exact :
    refundRule.reading.source.provision.law = .pending "spc-enforcement-objection-litigation" "最高人民法院关于审理执行异议之诉案件适用法律问题的解释" ∧
    refundRule.reading.source.provision.edition = "2025-07-24" ∧
    refundRule.reading.source.provision.article = .ordinary 14 ∧
    refundRule.reading.source.provision.paragraph = "2" ∧
    refundRule.reading.source.quotation = "人民法院判决驳回案外人诉讼请求的，案外人交付执行的剩余价款应予及时退还。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem causeRule_source_exact :
    causeRule.reading.source.provision.law = .pending "spc-enforcement-objection-litigation" "最高人民法院关于审理执行异议之诉案件适用法律问题的解释" ∧
    causeRule.reading.source.provision.edition = "2025-07-24" ∧
    causeRule.reading.source.provision.article = .ordinary 16 ∧
    causeRule.reading.source.provision.paragraph = "1" ∧
    causeRule.reading.source.quotation = "人民法院查封前，符合下列情形之一，可以认定为本解释第十四条、第十五条中的“非因案外人自身原因”：（一）案外人与被执行人已共同向不动产登记机构提交办理所有权转移登记申请；（二）案外人已请求被执行人履行办理所有权转移登记手续等合同义务，或者因办理所有权转移登记与被执行人发生纠纷并已起诉或者申请仲裁等；（三）新建商品房尚不符合首次登记条件；（四）已办理买卖合同网签备案；（五）被执行人等通知案外人办理不动产所有权转移登记而其未怠于办理；（六）其他非因案外人自身原因的情形。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.Procedural.CivilProcedure.RealEstateBuyerObjection
