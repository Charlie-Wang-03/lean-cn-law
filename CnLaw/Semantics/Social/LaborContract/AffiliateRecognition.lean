import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.LaborContract.AffiliatePayment

/-! 法释〔2025〕12号第3条，2025年7月31日公布、2025年9月1日施行。
事实须对应同一劳动者、关联单位组、期间及请求；解释的时间适用由外部核定。
综合认定是外部裁判判断，不以单一证据或固定权重取代。 -/
namespace CnLaw.Semantics.LaborAffiliateRecognition
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  affiliatedUse : FactStatus
  recognitionRequest : FactStatus
  writtenContract : FactStatus
  contractRequestMatches : FactStatus
  managementAndFactorsReviewed : FactStatus
  comprehensiveFinding : FactStatus
  jointRequest : FactStatus
  lawfulAgreement : FactStatus
  consent : FactStatus

/-- 第一分量是按合同确认请求的支持；第二分量是应进入综合审查；
第三分量是综合判断的结果。各分量为规则是否满足，而非判决本身。 -/
@[legal_model] def recognition : LegalModel (Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 3, "1"⟩, quotation := "劳动者被多个存在关联关系的单位交替或者同时用工，其请求确认劳动关系的，人民法院按照下列情形分别处理：（一）已订立书面劳动合同，劳动者请求按照劳动合同确认劳动关系的，人民法院依法予以支持；（二）未订立书面劳动合同的，根据用工管理行为，综合考虑工作时间、工作内容、劳动报酬支付、社会保险费缴纳等因素确认劳动关系。" }
     methods := [.literal]
     conclusion := "按书面合同请求确认予以支持；无书面合同时综合考虑相关因素。"
     scopeNote := "合同主体、请求与期间须匹配；综合判断由外部提供，不预设因素权重。"
     externalFacts := ["关联用工、请求、合同、综合审查及其结论均须查明。"] },
   fun f =>
     let scope := f.affiliatedUse.and f.recognitionRequest
     (scope.and (f.writtenContract.and f.contractRequestMatches),
      scope.and f.writtenContract.not,
      scope.and (f.writtenContract.not.and (f.managementAndFactorsReviewed.and f.comprehensiveFinding)))⟩

/-- 第四分量复用第2款模型。请求及综合判断的关联由输入者按同一事项核定。 -/
@[legal_model] def combined : LegalModel
    (Facts → (FactStatus × FactStatus × FactStatus) × LaborAffiliatePayment.Result) :=
  ⟨{ source := recognition.reading.source
     methods := [.literal]
     conclusion := "分别给出确认路径、综合结论与共同给付请求的处理。"
     scopeNote := "综合结论不由单个因素推导；共同给付例外不反证劳动关系。"
     supporting := [{ source := { provision := ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 3, "2"⟩, quotation := "劳动者请求符合前款第二项规定情形的关联单位共同承担支付劳动报酬、福利待遇等责任的，人民法院依法予以支持，但关联单位之间依法对劳动者的劳动报酬、福利待遇等作出约定且经劳动者同意的除外。" }, role := .relatedProvision, scopeNote := "第2款共同给付及例外；不推定连带责任。" }]
     externalFacts := ["同一劳动者、单位组、期间、请求及经综合审查的结论。"] },
   fun f => (recognition.expected f, LaborAffiliatePayment.assess {
     affiliatedUse := f.affiliatedUse
     writtenContract := f.writtenContract
     employmentFacts := f.managementAndFactorsReviewed.and f.comprehensiveFinding
     jointRequest := f.jointRequest
     lawfulAgreement := f.lawfulAgreement
     consent := f.consent })⟩

theorem recognition_components (f : Facts) :
    ((combined.expected f).1.1 = .established ↔ f.affiliatedUse = .established ∧
      f.recognitionRequest = .established ∧ f.writtenContract = .established ∧
      f.contractRequestMatches = .established) ∧
    ((combined.expected f).1.2.1 = .established ↔ f.affiliatedUse = .established ∧
      f.recognitionRequest = .established ∧ f.writtenContract = .negated) ∧
    ((combined.expected f).1.2.2 = .established ↔ f.affiliatedUse = .established ∧
      f.recognitionRequest = .established ∧ f.writtenContract = .negated ∧
      f.managementAndFactorsReviewed = .established ∧ f.comprehensiveFinding = .established) := by
  simp [combined, recognition, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, and_assoc]

theorem payment_component (f : Facts) :
    (combined.expected f).2 = LaborAffiliatePayment.assess {
      affiliatedUse := f.affiliatedUse, writtenContract := f.writtenContract,
      employmentFacts := f.managementAndFactorsReviewed.and f.comprehensiveFinding,
      jointRequest := f.jointRequest, lawfulAgreement := f.lawfulAgreement, consent := f.consent } := rfl

theorem source_identity :
    recognition.reading.source.provision.law = .registered "labor_dispute_interp2" ∧
    recognition.reading.source.provision.edition = "2025-07-31" ∧
    recognition.reading.source.provision.article = .ordinary 3 ∧
    recognition.reading.source.provision.paragraph = "1" := by decide


theorem payment_results (f : Facts) :
    ((combined.expected f).2 = .support ↔
      f.affiliatedUse = .established ∧ f.writtenContract = .negated ∧
      f.managementAndFactorsReviewed = .established ∧ f.comprehensiveFinding = .established ∧
      f.jointRequest = .established ∧ (f.lawfulAgreement = .negated ∨ f.consent = .negated)) ∧
    ((combined.expected f).2 = .exceptionApplies ↔
      f.affiliatedUse = .established ∧ f.writtenContract = .negated ∧
      f.managementAndFactorsReviewed = .established ∧ f.comprehensiveFinding = .established ∧
      f.jointRequest = .established ∧ f.lawfulAgreement = .established ∧ f.consent = .established) := by
  simp only [payment_component, LaborAffiliatePayment.support_iff,
    LaborAffiliatePayment.exception_iff, LaborAffiliatePayment.scope_iff,
    FactStatus.and_eq_established_iff, and_assoc, true_and]

example :
    combined.expected ⟨.established, .established, .negated, .undetermined,
      .established, .established, .established, .established, .undetermined⟩ =
      ((.negated, .established, .established), .pending) := by decide

example :
    combined.expected ⟨.established, .established, .negated, .undetermined,
      .established, .undetermined, .established, .negated, .negated⟩ =
      ((.negated, .established, .undetermined), .pending) := by decide

example :
    combined.expected ⟨.established, .established, .established, .undetermined,
      .undetermined, .undetermined, .established, .negated, .negated⟩ =
      ((.undetermined, .negated, .negated), .outside) := by decide

example :
    combined.expected ⟨.established, .established, .negated, .negated,
      .established, .established, .established, .established, .established⟩ =
      ((.negated, .established, .established), .exceptionApplies) := by decide


theorem recognition_negated (f : Facts) :
    ((combined.expected f).1.1 = .negated ↔ f.affiliatedUse = .negated ∨
      f.recognitionRequest = .negated ∨ f.writtenContract = .negated ∨
      f.contractRequestMatches = .negated) ∧
    ((combined.expected f).1.2.1 = .negated ↔ f.affiliatedUse = .negated ∨
      f.recognitionRequest = .negated ∨ f.writtenContract = .established) ∧
    ((combined.expected f).1.2.2 = .negated ↔ f.affiliatedUse = .negated ∨
      f.recognitionRequest = .negated ∨ f.writtenContract = .established ∨
      f.managementAndFactorsReviewed = .negated ∨ f.comprehensiveFinding = .negated) := by
  simp [combined, recognition, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, or_assoc]

theorem recognition_pending (f : Facts) :
    ((combined.expected f).1.1 = .undetermined ↔
      (combined.expected f).1.1 ≠ .established ∧ (combined.expected f).1.1 ≠ .negated) ∧
    ((combined.expected f).1.2.1 = .undetermined ↔
      (combined.expected f).1.2.1 ≠ .established ∧ (combined.expected f).1.2.1 ≠ .negated) ∧
    ((combined.expected f).1.2.2 = .undetermined ↔
      (combined.expected f).1.2.2 ≠ .established ∧ (combined.expected f).1.2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by
    cases x <;> decide
  exact ⟨h _, h _, h _⟩

theorem payment_outside (f : Facts) :
    (combined.expected f).2 = .outside ↔ f.affiliatedUse = .negated ∨
      f.writtenContract = .established ∨ f.managementAndFactorsReviewed = .negated ∨
      f.comprehensiveFinding = .negated ∨ f.jointRequest = .negated := by
  simp [payment_component, LaborAffiliatePayment.outside_iff,
    FactStatus.and_eq_negated_iff, or_assoc]

theorem payment_pending (f : Facts) :
    (combined.expected f).2 = .pending ↔ (combined.expected f).2 ≠ .outside ∧
      (combined.expected f).2 ≠ .support ∧ (combined.expected f).2 ≠ .exceptionApplies := by
  cases (combined.expected f).2 <;> simp

theorem source_mismatch :
    recognition.reading.source.provision.law ≠ .registered "labor_contract_law" ∧
    recognition.reading.source.provision.article ≠ .ordinary 2 ∧
    recognition.reading.source.provision.article ≠ .ordinary 4 ∧
    recognition.reading.source.provision.paragraph ≠ "2" ∧
    recognition.reading.source.provision.edition ≠ "2025-09-01" := by decide

theorem supporting_source :
    (combined.reading.supporting.map fun s => s.source.provision) =
      [⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 3, "2"⟩] ∧
    (combined.reading.supporting.map fun s => s.source.quotation) =
      ["劳动者请求符合前款第二项规定情形的关联单位共同承担支付劳动报酬、福利待遇等责任的，人民法院依法予以支持，但关联单位之间依法对劳动者的劳动报酬、福利待遇等作出约定且经劳动者同意的除外。"] := by constructor <;> rfl


theorem recognition_full_quotation : recognition.reading.source.quotation = "劳动者被多个存在关联关系的单位交替或者同时用工，其请求确认劳动关系的，人民法院按照下列情形分别处理：（一）已订立书面劳动合同，劳动者请求按照劳动合同确认劳动关系的，人民法院依法予以支持；（二）未订立书面劳动合同的，根据用工管理行为，综合考虑工作时间、工作内容、劳动报酬支付、社会保险费缴纳等因素确认劳动关系。" := rfl

theorem supporting_mismatch :
    (combined.reading.supporting.map fun s => s.source.provision) ≠
      [⟨.registered "labor_contract_law", "2025-07-31", .ordinary 3, "2"⟩] ∧
    (combined.reading.supporting.map fun s => s.source.provision) ≠
      [⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 3, "1"⟩] ∧
    (combined.reading.supporting.map fun s => s.source.provision) ≠
      [⟨.registered "labor_dispute_interp2", "2025-09-01", .ordinary 3, "2"⟩] ∧
    (combined.reading.supporting.map fun s => s.source.provision) ≠
      [⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 4, "2"⟩] := by decide

end CnLaw.Semantics.LaborAffiliateRecognition
