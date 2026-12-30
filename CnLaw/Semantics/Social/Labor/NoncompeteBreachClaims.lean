import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 解释（二）法释〔2025〕12号，2025-07-31公布，2025-09-01施行；
解释（一）法释〔2020〕26号，2020-12-29公布（网页2020-12-30发布），2021-01-01施行。具体时间适用另行判断。 -/
namespace CnLaw.Semantics.Labor.NoncompeteBreachClaims
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  interp2Applicable : FactStatus
  interp1Applicable : FactStatus
  excess : FactStatus
  workerRequestsInvalidity : FactStatus
  effectivePart : FactStatus
  breachEffectivePart : FactStatus
  employerRequestsReturnAndPenalty : FactStatus
  agreedReturnAndPenalty : FactStatus
  compensationPaid : FactStatus
  breach : FactStatus
  penaltyPaid : FactStatus
  employerRequestsContinuation : FactStatus

@[legal_model] def invalidityRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 13, "2"⟩
                 quotation := "竞业限制条款约定的竞业限制范围、地域、期限等内容与劳动者知悉、接触的商业秘密和与知识产权相关的保密事项不相适应，劳动者请求确认竞业限制条款超过合理比例部分无效的，人民法院依法予以支持。" }
     methods := [.literal]
     conclusion := "支持确认所审超过合理比例部分无效的请求。"
     scopeNote := "超比例及请求须查明；不推定其他部分有效。"
     externalFacts := ["所审部分是否超过合理比例，劳动者是否请求。"] },
   fun f => f.interp2Applicable.and (f.excess.and f.workerRequestsInvalidity)⟩

@[legal_model] def returnRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 15, "1"⟩
                 quotation := "劳动者违反有效的竞业限制约定，用人单位请求劳动者按照约定返还已经支付的经济补偿并支付违约金的，人民法院依法予以支持。" }
     methods := [.literal]
     conclusion := "依法支持按约返还已付经济补偿并支付违约金的联合请求。"
     scopeNote := "按约及行为违反有效部分均须查明；不计算数额，不断言单独请求的结果。"
     externalFacts := ["有效部分、违反有效部分、请求、按约条件及补偿已支付。"] },
   fun f => f.interp2Applicable.and (f.effectivePart.and (f.breachEffectivePart.and
     (f.employerRequestsReturnAndPenalty.and (f.agreedReturnAndPenalty.and f.compensationPaid))))⟩

@[legal_model] def continuationRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 40, "1"⟩
                 quotation := "劳动者违反竞业限制约定，向用人单位支付违约金后，用人单位要求劳动者按照约定继续履行竞业限制义务的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "第四十条所列违约、支付违约金和依约继续履行请求及其适用性的局部判断。"
     scopeNote := "仅判断所列因素，不判断请求时是否仍有可履行义务，不能据此认定完整请求应获支持；不从返还请求推定支付违约金。"
     externalFacts := ["违反约定、已付违约金、用人单位请求依约继续履行。"] },
   fun f => f.interp1Applicable.and (f.breach.and (f.penaltyPaid.and f.employerRequestsContinuation))⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := returnRule.reading.source
     methods := [.literal]
     conclusion := "依次输出部分无效请求、返还与违约金联合请求的规则结果，以及继续履行请求所列因素的局部结果。"
     scopeNote := "各结果分别按其法源及前提判断；第三项不判断请求时是否仍有可履行义务或完整请求能否获支持；事实认定、时间适用及其他救济留待核查。"
     supporting := [
       { source := invalidityRule.reading.source, role := .relatedProvision, scopeNote := "解释（二）第十三条第二款。" },
       { source := continuationRule.reading.source, role := .relatedProvision, scopeNote := "解释（一）第四十条。" }]
     externalFacts := ["分别核定所审部分的比例、有效性、违约及各请求和支付事实。"] },
   fun f => (invalidityRule.expected f, returnRule.expected f, continuationRule.expected f)⟩

theorem combined_established (f : Facts) :
    ((combined.expected f).1 = .established ↔ f.interp2Applicable = .established ∧ f.excess = .established ∧ f.workerRequestsInvalidity = .established) ∧
    ((combined.expected f).2.1 = .established ↔ f.interp2Applicable = .established ∧ f.effectivePart = .established ∧
      f.breachEffectivePart = .established ∧ f.employerRequestsReturnAndPenalty = .established ∧
      f.agreedReturnAndPenalty = .established ∧ f.compensationPaid = .established) ∧
    ((combined.expected f).2.2 = .established ↔ f.interp1Applicable = .established ∧ f.breach = .established ∧
      f.penaltyPaid = .established ∧ f.employerRequestsContinuation = .established) := by
  simp only [combined, invalidityRule, returnRule, continuationRule,
    FactStatus.and_eq_established_iff, iff_self, true_and]

theorem combined_negated (f : Facts) :
    ((combined.expected f).1 = .negated ↔ f.interp2Applicable = .negated ∨ f.excess = .negated ∨ f.workerRequestsInvalidity = .negated) ∧
    ((combined.expected f).2.1 = .negated ↔ f.interp2Applicable = .negated ∨ f.effectivePart = .negated ∨
      f.breachEffectivePart = .negated ∨ f.employerRequestsReturnAndPenalty = .negated ∨
      f.agreedReturnAndPenalty = .negated ∨ f.compensationPaid = .negated) ∧
    ((combined.expected f).2.2 = .negated ↔ f.interp1Applicable = .negated ∨ f.breach = .negated ∨
      f.penaltyPaid = .negated ∨ f.employerRequestsContinuation = .negated) := by
  simp only [combined, invalidityRule, returnRule, continuationRule,
    FactStatus.and_eq_negated_iff, iff_self, true_and]

theorem combined_pending (f : Facts) :
    ((combined.expected f).1 = .undetermined ↔ (combined.expected f).1 ≠ .established ∧ (combined.expected f).1 ≠ .negated) ∧
    ((combined.expected f).2.1 = .undetermined ↔ (combined.expected f).2.1 ≠ .established ∧ (combined.expected f).2.1 ≠ .negated) ∧
    ((combined.expected f).2.2 = .undetermined ↔ (combined.expected f).2.2 ≠ .established ∧ (combined.expected f).2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨h _, h _, h _⟩

/-- 仅展示局部因素成立的一个见证，可与任意布尔标记配对。没有证明相应案情实际存在。 -/
theorem continuation_factors_do_not_determine_remaining_obligation :
    ∃ f : Facts, continuationRule.expected f = .established ∧
      ∀ remaining : Bool, (continuationRule.expected f, remaining) = (.established, remaining) := by
  refine ⟨⟨.established, .established, .established, .established, .established,
    .established, .established, .established, .established, .established,
    .established, .established⟩, ?_, ?_⟩ <;> simp [continuationRule, FactStatus.and]

/-- 同一协议下，按请求涵盖的具体期间、业务和地域分开核对。
三项均由外部提供，不能用违约时的约定状态代填。 -/
@[legal_model] structure RequestedPart where
  /-- 所请求的这段时间在请求时尚余的有效期间内。 -/
  withinTerm : FactStatus
  /-- 所请求限制的业务、地域等在有效约定范围内，期限另查。 -/
  withinScope : FactStatus
  /-- 至请求时，该部分义务已因解除等期限届满以外的事由消灭。 -/
  discharged : FactStatus

/-- 前两项沿用各自的判断。第三项核对第四十条支付违约金后请求继续履行的具体部分。 -/
@[legal_model] def combinedAtRequest :
    LegalModel (Facts → RequestedPart → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := continuationRule.reading.source
     methods := [.literal, .systematic]
     conclusion := "分别核对部分无效、返还补偿并支付违约金，以及支付后依约继续履行所审部分的请求。"
     scopeNote := "第三项只查请求时的所审部分。期限届满或义务消灭不回推违约时的效力，不预断裁判时的状态或其他救济。"
     supporting := [
       { source := invalidityRule.reading.source, role := .relatedProvision, scopeNote := "解释（二）第十三条第二款，仅处理超比例部分。" },
       { source := returnRule.reading.source, role := .relatedProvision, scopeNote := "解释（二）第十五条，按违约时的有效约定审查联合请求。" }]
     assumptions := ["按期间和业务、地域分别核对“按照约定继续履行”的对象，跨越边界的请求分开输入。"]
     externalFacts := ["前两项仍分别查明。第四十条的违约、已向用人单位支付违约金和此后提出的请求须对应同一约定。",
       "请求时的有效剩余期间、有效限制范围和该部分义务是否已另行消灭。"] },
   fun f p =>
     let claims := combined.expected f
     (claims.1, claims.2.1,
       claims.2.2.and (p.withinTerm.and (p.withinScope.and p.discharged.not)))⟩

/-- 请求时的判断无论如何变化，都保留前两项的全部三态结果。 -/
theorem at_request_preserves_prior_claims (f : Facts) (p : RequestedPart) :
    (combinedAtRequest.expected f p).1 = invalidityRule.expected f ∧
    (combinedAtRequest.expected f p).2.1 = returnRule.expected f := by
  exact ⟨rfl, rfl⟩

/-- 从原始输入刻画第三项。已查明消灭与其他明确排除事由一样，优先于待核。 -/
theorem at_request_conditions (f : Facts) (p : RequestedPart) :
    let required := [f.interp1Applicable, f.breach, f.penaltyPaid, f.employerRequestsContinuation,
                     p.withinTerm, p.withinScope, p.discharged.not]
    let result := (combinedAtRequest.expected f p).2.2
    (result = .established ↔ ∀ x ∈ required, x = .established) ∧
    (result = .negated ↔ ∃ x ∈ required, x = .negated) ∧
    (result = .undetermined ↔ (∀ x ∈ required, x ≠ .negated) ∧ ∃ x ∈ required, x = .undetermined) := by
  intro required result
  have same (a b : FactStatus) (yes : a = .established ↔ b = .established)
      (no : a = .negated ↔ b = .negated) : a = b := by
    cases a <;> cases b <;> simp_all
  have eq : result = FactStatus.all required := by
    apply same <;> simp only [result, required, combinedAtRequest, combined, continuationRule,
      FactStatus.all, FactStatus.and_established, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, and_assoc, or_assoc]
  rw [eq]
  exact ⟨FactStatus.all_eq_established_iff _, FactStatus.all_eq_negated_iff _,
    FactStatus.all_eq_undetermined_iff _⟩

/-- 已付违约金且其余局部因素成立时，只改变请求的一项范围事实，就能区分三种结果。 -/
theorem at_request_distinguishes_remaining_part (f : Facts) (s : FactStatus)
    (applicable : f.interp1Applicable = .established) (breached : f.breach = .established)
    (paid : f.penaltyPaid = .established) (requested : f.employerRequestsContinuation = .established) :
    (combined.expected f).2.2 = .established ∧
    (combinedAtRequest.expected f ⟨s, .established, .negated⟩).2.2 = s ∧
    (combinedAtRequest.expected f ⟨.established, s, .negated⟩).2.2 = s ∧
    (combinedAtRequest.expected f ⟨.established, .established, s⟩).2.2 = s.not := by
  simp only [combinedAtRequest, combined, continuationRule, applicable, breached, paid, requested,
    FactStatus.established_and, FactStatus.and_established, FactStatus.not, and_self]

/-- 合成对照。联合请求的规则条件齐备，仍须另查实际付款。
即使付款待核，已无剩余期间或义务已解除都足以排除所审部分。 -/
theorem at_request_payment_and_expiry (paid : FactStatus) :
    let f : Facts := ⟨.established, .established, .negated, .established, .established,
      .established, .established, .established, .established, .established, paid, .established⟩
    combined.expected f = (.negated, .established, paid) ∧
    combinedAtRequest.expected f ⟨.established, .established, .negated⟩ = (.negated, .established, paid) ∧
    combinedAtRequest.expected f ⟨.negated, .undetermined, .undetermined⟩ = (.negated, .established, .negated) ∧
    combinedAtRequest.expected f ⟨.undetermined, .established, .established⟩ = (.negated, .established, .negated) := by
  cases paid <;> decide

theorem pending_effective_part :
    combined.expected ⟨.established, .established, .established, .established, .undetermined, .established, .established,
      .established, .established, .established, .undetermined, .established⟩ =
      (.established, .undetermined, .undetermined) := by decide


theorem pending_applicability :
    combined.expected ⟨.undetermined, .undetermined, .established, .established,
      .established, .established, .established, .established, .established,
      .established, .established, .established⟩ =
      (.undetermined, .undetermined, .undetermined) := by decide

theorem different_parts :
    combined.expected ⟨.established, .established, .established, .established, .established, .established, .established,
      .established, .established, .established, .negated, .established⟩ =
      (.established, .established, .negated) := by decide

theorem no_breach_of_effective_part :
    returnRule.expected ⟨.established, .established, .established, .established, .established, .negated, .established,
      .established, .established, .established, .established, .established⟩ = .negated := by decide

theorem sources_exact :
    invalidityRule.reading.source.provision = ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 13, "2"⟩ ∧
    returnRule.reading.source.provision = ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 15, "1"⟩ ∧
    continuationRule.reading.source.provision = ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 40, "1"⟩ := by decide

theorem source_mismatches :
    invalidityRule.reading.source.provision.paragraph ≠ "1" ∧
    invalidityRule.reading.source.provision.article ≠ .ordinary 14 ∧
    invalidityRule.reading.source.provision.edition ≠ "2025-09-01" ∧
    invalidityRule.reading.source.provision.law ≠ .registered "labor_dispute_interp1" ∧
    returnRule.reading.source.provision.article ≠ .ordinary 14 ∧
    returnRule.reading.source.provision.article ≠ .ordinary 16 ∧
    returnRule.reading.source.provision.paragraph ≠ "2" ∧
    returnRule.reading.source.provision.edition ≠ "2025-09-01" ∧
    returnRule.reading.source.provision.law ≠ .registered "labor_dispute_interp1" ∧
    continuationRule.reading.source.provision.article ≠ .ordinary 39 ∧
    continuationRule.reading.source.provision.article ≠ .ordinary 41 ∧
    continuationRule.reading.source.provision.paragraph ≠ "2" ∧
    continuationRule.reading.source.provision.edition ≠ "2021-01-01" ∧
    continuationRule.reading.source.provision.law ≠ .registered "labor_dispute_interp2" := by decide


theorem quotations_exact :
    invalidityRule.reading.source.quotation = "竞业限制条款约定的竞业限制范围、地域、期限等内容与劳动者知悉、接触的商业秘密和与知识产权相关的保密事项不相适应，劳动者请求确认竞业限制条款超过合理比例部分无效的，人民法院依法予以支持。" ∧
    returnRule.reading.source.quotation = "劳动者违反有效的竞业限制约定，用人单位请求劳动者按照约定返还已经支付的经济补偿并支付违约金的，人民法院依法予以支持。" ∧
    continuationRule.reading.source.quotation = "劳动者违反竞业限制约定，向用人单位支付违约金后，用人单位要求劳动者按照约定继续履行竞业限制义务的，人民法院应予支持。" := by exact ⟨rfl, rfl, rfl⟩

theorem adjacent_source_rejected :
    invalidityRule.reading.source.provision.article ≠ .ordinary 12 := by decide

end CnLaw.Semantics.Labor.NoncompeteBreachClaims
