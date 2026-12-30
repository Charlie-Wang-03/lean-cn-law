import CnLaw.Semantics.Economic.PostalServices.LossAndInquiry
import CnLaw.Kernel.LegalModel.Builders

/-!
# 邮政法中邮件损失、查询与汇款退款的否定条件

[《中华人民共和国邮政法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a75c57f63864fc88e8ccfcca0e8c352.html)（2015-04-24 起施行的版本）。
按原模型逐项核对两条损失路径、免责、禁止限责及查询结果，区分查询期与查复期，给出查询资格成立而退款条件被排除的精确范围。
-/

namespace CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence
open CnLaw.Organization
open CnLaw.Semantics.Economic.PostalServices.LossAndInquiry

theorem chapter_negated_iff (u lost damaged short : FactStatus) :
    (routes.expected u lost damaged short).chapter = .negated ↔
      u = .negated ∨ (lost = .negated ∧ damaged = .negated ∧ short = .negated) := by
  simp [routes, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem civil_route_bounds (u lost damaged short : FactStatus) :
    ((routes.expected u lost damaged short).civil = .established ↔
      u = .negated ∧
      (lost = .established ∨ damaged = .established ∨ short = .established)) ∧
    ((routes.expected u lost damaged short).civil = .negated ↔
      u = .established ∨ (lost = .negated ∧ damaged = .negated ∧ short = .negated)) := by
  simp [routes, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem no_route_with_unknown_scope_iff (lost damaged short : FactStatus) :
    ((routes.expected .undetermined lost damaged short).chapter = .negated ∧
     (routes.expected .undetermined lost damaged short).civil = .negated) ↔
      lost = .negated ∧ damaged = .negated ∧ short = .negated := by
  simp [chapter_negated_iff, (civil_route_bounds _ _ _ _).2]

theorem ordinary_exemption_negated_iff (intent gross : FactStatus) :
    ordinaryExemption.expected intent gross = .negated ↔
      intent = .established ∨ gross = .established := by
  simp [ordinaryExemption, FactStatus.not_eq_negated_iff, FactStatus.or_eq_established_iff]

theorem limit_bar_negated_iff (intent gross site slip : FactStatus) :
    barOnLimit.expected intent gross site slip = .negated ↔
      (intent = .negated ∧ gross = .negated) ∧
      site = .established ∧ slip = .established := by
  simp [barOnLimit, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem recorded_exemption_negated_iff
    (insured force nature wear sender recipient : FactStatus) :
    recordedExemption.expected insured force nature wear sender recipient = .negated ↔
      (force = .negated ∨ insured = .established) ∧
      nature = .negated ∧ wear = .negated ∧ sender = .negated ∧ recipient = .negated := by
  simp [recordedExemption, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, and_assoc]

theorem inquiry_bounds (international : Bool) (receipt year days : FactStatus) :
    (inquiry.expected international receipt year days = .established ↔
      receipt = .established ∧
      ((international = true ∧ days = .established) ∨
        (international = false ∧ year = .established))) ∧
    (inquiry.expected international receipt year days = .negated ↔
      receipt = .negated ∨ (international = true ∧ days = .negated) ∨
        (international = false ∧ year = .negated)) := by
  cases international <;> simp [inquiry, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem reply_window_and_referral (international remote : Bool) (expired found : FactStatus) :
    (reply.expected international remote expired found).days =
      (if international = true ∨ remote = true then 60 else 30) ∧
    ((reply.expected international remote expired found).referTo47 = .negated ↔
      expired = .negated ∨ found = .established) := by
  cases international <;> cases remote <;>
    simp [reply, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem lapse_negated_iff (expired queried claimed : FactStatus) :
    lapse.expected expired queried claimed = .negated ↔
      expired = .negated ∨ queried = .established ∨ claimed = .established := by
  simp [lapse, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem remittance_inquiry_bounds (r y e f : FactStatus) (principal fees : Nat) :
    ((remit.expected r y e f principal fees).inquiryAvailable = .established ↔
      r = .established ∧ y = .established) ∧
    ((remit.expected r y e f principal fees).inquiryAvailable = .negated ↔
      r = .negated ∨ y = .negated) := by
  simp [remit, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem refund_bounds (r y e f : FactStatus) (principal fees : Nat) :
    ((remit.expected r y e f principal fees).refundDue = .negated ↔
      r = .negated ∨ y = .negated ∨ e = .negated ∨ f = .established) ∧
    (remit.expected r y e f principal fees).days = 20 ∧
    (remit.expected r y e f principal fees).principalAndFees = principal + fees := by
  simp [remit, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, or_assoc]

theorem inquiry_without_refund_iff (r y e f : FactStatus) (principal fees : Nat) :
    ((remit.expected r y e f principal fees).inquiryAvailable = .established ∧
     (remit.expected r y e f principal fees).refundDue = .negated) ↔
      (r = .established ∧ y = .established) ∧ (e = .negated ∨ f = .established) := by
  rw [(remittance_inquiry_bounds r y e f principal fees).1, (refund_bounds r y e f principal fees).1]
  apply and_congr_right
  rintro ⟨hr, hy⟩
  simp [hr, hy]


open CnLaw

/- 《中华人民共和国邮政法》第49、50条（2015-04-24 第二次修正并施行）。
限第45条普遍服务业务。以下枚举只表示期间、条件、转致条号及金额项目。
邮件属性已核定。期间起止、是否持据、是否在期内提出请求均由外部查明。
查到与否取各自查复期届满时的事实，不能从未告知推出未查到。 -/
@[legal_model, legal_non_action] inductive InquiryTerm where
  | domesticReceiptYear
  | internationalReceiptDays (days : Nat)
  | internationalOrRemoteDays (days : Nat)
  | otherMailDays (days : Nat)
  | compensationArticle (number : Nat)
  | neitherInquiryNorClaim
  | remitterReceiptYear
  | remittanceDays (days : Nat)
  | principal
  | fee
  deriving DecidableEq

@[legal_model] def mailWindowClause : LegalModel (List InquiryTerm) :=
  inquiry.atSource { inquiry.reading.source with
      quotation := "用户交寄给据邮件后，对国内邮件可以自交寄之日起一年内持收据向邮政企业查询，对国际邮件可以自交寄之日起一百八十日内持收据向邮政企业查询。" }
    [.domesticReceiptYear, .internationalReceiptDays 180]
    (conclusion := "用户交寄给据邮件后持收据查询，国内自交寄起一年内，国际自交寄起一百八十日内。")
    (supporting := inquiry.reading.supporting)

@[legal_model] def mailWindowMap : LegalModel.EnumerationMapping mailWindowClause :=
  mailWindowClause.mapSingleExplicit
    "用户交寄给据邮件后，对国内邮件可以自交寄之日起一年内持收据向邮政企业查询，对国际邮件可以自交寄之日起一百八十日内持收据向邮政企业查询"
    [.domesticReceiptYear, .internationalReceiptDays 180]

@[norm_projection] def mailWindowProjection : LegalModel.EnumerationProjection mailWindowClause :=
  mailWindowMap.statement .right "用户"
    (decode := mailWindowMap.decodeExact "持收据向邮政企业查询给据邮件"
      "用户交寄给据邮件后，对国内邮件可以自交寄之日起一年内持收据向邮政企业查询，对国际邮件可以自交寄之日起一百八十日内持收据向邮政企业查询")
    (prerequisites := ["交寄给据邮件后"])
    (territorialScope := some "国内邮件和国际邮件")
    (proceduralTiming := some "国内邮件：自交寄之日起一年内；国际邮件：自交寄之日起一百八十日内")

@[legal_model] def extendedReplyClause : LegalModel (List InquiryTerm) :=
  reply.atSource { reply.reading.source with
      quotation := "查询国际邮件或者查询国务院邮政管理部门规定的边远地区的邮件的，邮政企业应当自用户查询之日起六十日内将查询结果告知用户；" }
    [.internationalOrRemoteDays 60]
    (conclusion := "国际邮件或规定边远地区邮件，自用户查询起六十日内向用户告知结果。")
    (supporting := reply.reading.supporting)

@[legal_model] def extendedReplyMap : LegalModel.EnumerationMapping extendedReplyClause :=
  extendedReplyClause.mapSingleExplicit
    "查询国际邮件或者查询国务院邮政管理部门规定的边远地区的邮件的，邮政企业应当自用户查询之日起六十日内将查询结果告知用户"
    [.internationalOrRemoteDays 60]

@[norm_projection] def extendedReplyProjection : LegalModel.EnumerationProjection extendedReplyClause :=
  extendedReplyMap.statement .duty "邮政企业"
    (decode := extendedReplyMap.decodeWrapped "查询国际邮件或者查询国务院邮政管理部门规定的边远地区的邮件的，邮政企业应当自用户查询之日起六十日内")
    (prerequisites := ["用户查询国际邮件或国务院邮政管理部门规定的边远地区的邮件"])
    (proceduralTiming := some "自用户查询之日起六十日内")

@[legal_model] def otherReplyClause : LegalModel (List InquiryTerm) :=
  reply.atSource { reply.reading.source with
      quotation := "查询其他邮件的，邮政企业应当自用户查询之日起三十日内将查询结果告知用户。" }
    [.otherMailDays 30]
    (conclusion := "其余给据邮件，自用户查询起三十日内向用户告知结果。")
    (supporting := reply.reading.supporting)

@[legal_model] def otherReplyMap : LegalModel.EnumerationMapping otherReplyClause :=
  otherReplyClause.mapSingleExplicit
    "查询其他邮件的，邮政企业应当自用户查询之日起三十日内将查询结果告知用户"
    [.otherMailDays 30]

@[norm_projection] def otherReplyProjection : LegalModel.EnumerationProjection otherReplyClause :=
  otherReplyMap.statement .duty "邮政企业"
    (decode := otherReplyMap.decodeWrapped "查询其他邮件的，邮政企业应当自用户查询之日起三十日内")
    (prerequisites := ["查询其他邮件"])
    (proceduralTiming := some "自用户查询之日起三十日内")

@[legal_model] def mailReferralClause : LegalModel (List InquiryTerm) :=
  reply.atSource { reply.reading.source with
      quotation := "查复期满未查到邮件的，邮政企业应当依照本法第四十七条的规定予以赔偿。" }
    [.compensationArticle 47]
    (conclusion := "相应查复期满未查到邮件时转第47条赔偿，金额另核。")
    (supporting := reply.reading.supporting)

@[legal_model] def mailReferralMap : LegalModel.EnumerationMapping mailReferralClause :=
  mailReferralClause.mapSingleExplicit
    "查复期满未查到邮件的，邮政企业应当依照本法第四十七条的规定予以赔偿"
    [.compensationArticle 47]

@[norm_projection] def mailReferralProjection : LegalModel.EnumerationProjection mailReferralClause :=
  mailReferralMap.statement .duty "邮政企业"
    (decode := mailReferralMap.decodeWrapped "查复期满未查到邮件的，邮政企业应当")
    (prerequisites := ["查复期满未查到邮件"])
    (proceduralTiming := some "查复期满")

@[legal_model] def mailLapseClause : LegalModel (List InquiryTerm) :=
  lapse.atSource { lapse.reading.source with
      quotation := "用户在本条第一款规定的查询期限内未向邮政企业查询又未提出赔偿要求的，邮政企业不再承担赔偿责任。" }
    [.neitherInquiryNorClaim]
    (conclusion := "第1款期间已满且期内既未查询又未索赔，邮政企业不再承担本款赔偿责任。")
    (supporting := lapse.reading.supporting)

@[legal_model] def mailLapseMap : LegalModel.EnumerationMapping mailLapseClause :=
  mailLapseClause.mapSingleExplicit
    "用户在本条第一款规定的查询期限内未向邮政企业查询又未提出赔偿要求的，邮政企业不再承担赔偿责任"
    [.neitherInquiryNorClaim]

@[norm_projection] def mailLapseProjection : LegalModel.EnumerationProjection mailLapseClause :=
  mailLapseMap.statement .exemption "邮政企业"
    (decode := mailLapseMap.decodeWrapped "用户在本条第一款规定的查询期限内未向邮政企业查询又未提出赔偿要求的，邮政企业")
    (prerequisites := ["用户在本条第一款规定的查询期限内未向邮政企业查询又未提出赔偿要求"])
    (proceduralTiming := some "查询期限届满后")

@[legal_model] def remitWindowClause : LegalModel (List InquiryTerm) :=
  remit.atSource { remit.reading.source with
      quotation := "邮政汇款的汇款人自汇款之日起一年内，可以持收据向邮政企业查询。" }
    [.remitterReceiptYear]
    (conclusion := "邮政汇款的汇款人自汇款起一年内可持收据向邮政企业查询。")
    (supporting := remit.reading.supporting)

@[legal_model] def remitWindowMap : LegalModel.EnumerationMapping remitWindowClause :=
  remitWindowClause.mapSingleExplicit
    "邮政汇款的汇款人自汇款之日起一年内，可以持收据向邮政企业查询"
    [.remitterReceiptYear]

@[norm_projection] def remitWindowProjection : LegalModel.EnumerationProjection remitWindowClause :=
  remitWindowMap.statement .right "邮政汇款的汇款人"
    (decode := remitWindowMap.decodeWrapped "邮政汇款的汇款人自汇款之日起一年内，可以")
    (prerequisites := ["自汇款之日起一年内"])
    (proceduralTiming := some "自汇款之日起一年内")

@[legal_model] def remitNoticeClause : LegalModel (List InquiryTerm) :=
  remit.atSource { remit.reading.source with
      quotation := "邮政企业应当自用户查询之日起二十日内将查询结果告知汇款人。" }
    [.remittanceDays 20]
    (conclusion := "自用户查询起二十日内将结果告知汇款人。")
    (supporting := remit.reading.supporting)

@[legal_model] def remitNoticeMap : LegalModel.EnumerationMapping remitNoticeClause :=
  remitNoticeClause.mapSingleExplicit
    "邮政企业应当自用户查询之日起二十日内将查询结果告知汇款人"
    [.remittanceDays 20]

@[norm_projection] def remitNoticeProjection : LegalModel.EnumerationProjection remitNoticeClause :=
  remitNoticeMap.statement .duty "邮政企业"
    (decode := remitNoticeMap.decodeWrapped "邮政企业应当自用户查询之日起二十日内")
    (prerequisites := ["汇款人查询"])
    (proceduralTiming := some "自用户查询之日起二十日内")

@[legal_model] def remitRefundClause : LegalModel (List InquiryTerm) :=
  remit.atSource { remit.reading.source with
      quotation := "查复期满未查到汇款的，邮政企业应当向汇款人退还汇款和汇款费用。" }
    [.principal, .fee]
    (conclusion := "查复期满未查到汇款，邮政企业须向汇款人退还汇款和汇款费用。")
    (supporting := remit.reading.supporting)

@[legal_model] def remitRefundMap : LegalModel.EnumerationMapping remitRefundClause :=
  remitRefundClause.mapSingleExplicit
    "查复期满未查到汇款的，邮政企业应当向汇款人退还汇款和汇款费用"
    [.principal, .fee]

@[norm_projection] def remitRefundProjection : LegalModel.EnumerationProjection remitRefundClause :=
  remitRefundMap.statement .duty "邮政企业"
    (decode := remitRefundMap.decodeWrapped "查复期满未查到汇款的，邮政企业应当")
    (prerequisites := ["查复期满未查到汇款"])
    (proceduralTiming := some "查复期满")

theorem mail_window_pending (i : Bool) (r y d : FactStatus) :
    mailWindowProjection.decode "持收据向邮政企业查询给据邮件" =
      some [.domesticReceiptYear, .internationalReceiptDays 180] ∧
    (inquiry.expected i r y d = .undetermined ↔
      ¬ (r = .established ∧ ((i = true ∧ d = .established) ∨
        (i = false ∧ y = .established))) ∧
      ¬ (r = .negated ∨ (i = true ∧ d = .negated) ∨ (i = false ∧ y = .negated))) :=
  ⟨by decide +kernel, FactStatus.eq_undetermined_iff_of_established_negated
    (inquiry_bounds i r y d).1 (inquiry_bounds i r y d).2⟩

theorem mail_deadline_and_pending_referral (i remote : Bool) (e f : FactStatus) :
    (if i || remote then extendedReplyProjection.decode "将查询结果告知用户"
      else otherReplyProjection.decode "将查询结果告知用户") =
      some [if i || remote then .internationalOrRemoteDays (reply.expected i remote e f).days
        else .otherMailDays (reply.expected i remote e f).days] ∧
    mailReferralProjection.decode "依照本法第四十七条的规定予以赔偿" =
      some [.compensationArticle 47] ∧
    ((reply.expected i remote e f).referTo47 = .undetermined ↔
      ¬ (e = .established ∧ f = .negated) ∧ ¬ (e = .negated ∨ f = .established)) := by
  refine ⟨?_, by decide, FactStatus.eq_undetermined_iff_of_established_negated
    (referral_iff i remote e f) (reply_window_and_referral i remote e f).2⟩
  rw [(reply_window_and_referral i remote e f).1]
  cases i <;> cases remote <;> decide +kernel

theorem mail_lapse_pending (e q c : FactStatus) :
    mailLapseProjection.decode "不再承担赔偿责任" = some [.neitherInquiryNorClaim] ∧
    (lapse.expected e q c = .undetermined ↔
      ¬ (e = .established ∧ q = .negated ∧ c = .negated) ∧
      ¬ (e = .negated ∨ q = .established ∨ c = .established)) :=
  ⟨by decide +kernel, FactStatus.eq_undetermined_iff_of_established_negated
    (lapse_iff e q c) (lapse_negated_iff e q c)⟩

/-- 第50条首句核对已提出的查询，后两句按同一次合格查询串联，其他救济另核。 -/
theorem remit_pending (r y e f : FactStatus) (p c : Nat) :
    remitWindowProjection.decode "持收据向邮政企业查询" = some [.remitterReceiptYear] ∧
    ((remit.expected r y e f p c).inquiryAvailable = .undetermined ↔
      ¬ (r = .established ∧ y = .established) ∧ ¬ (r = .negated ∨ y = .negated)) ∧
    ((remit.expected r y e f p c).refundDue = .undetermined ↔
      ¬ ((r = .established ∧ y = .established) ∧ e = .established ∧ f = .negated) ∧
      ¬ (r = .negated ∨ y = .negated ∨ e = .negated ∨ f = .established)) :=
  ⟨by decide, FactStatus.eq_undetermined_iff_of_established_negated
    (remittance_inquiry_bounds r y e f p c).1 (remittance_inquiry_bounds r y e f p c).2,
    FactStatus.eq_undetermined_iff_of_established_negated
      (refund_iff r y e f p c) (refund_bounds r y e f p c).1⟩

/-- 金额以分计。即使费用为零，原文仍有两项。金额参数只在应退时适用。 -/
theorem remit_deadline_and_components (r y e f : FactStatus) (p c : Nat) :
    remitNoticeProjection.decode "将查询结果告知汇款人" =
      some [.remittanceDays (remit.expected r y e f p c).days] ∧
    remitRefundProjection.decode "向汇款人退还汇款和汇款费用" = some [.principal, .fee] ∧
    remitRefundProjection.decode "向汇款人退还汇款" = none ∧
    (remit.expected r y e f p c).principalAndFees = p + c ∧
    (p < (remit.expected r y e f p c).principalAndFees ↔ 0 < c) := by
  obtain ⟨_, hd, ha⟩ := refund_bounds r y e f p c
  rw [hd, ha]
  exact ⟨by decide, by decide, by decide, rfl, by omega⟩

end CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence
