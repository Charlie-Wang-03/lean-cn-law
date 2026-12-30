import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 时间效力规定第十、十一条：仅判断本专题转介，不替代法律适用及裁判。 -/
namespace CnLaw.Semantics.CivilCodeTimeEffect.ContractTemporalRemedies
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  pendingFirstOrSecond : FactStatus
  preFinalRetrial : FactStatus
  beforeClaim : FactStatus
  noNotice : FactStatus
  lawsuit : FactStatus
  lawfulClaim : FactStatus
  preContract : FactStatus
  nonMonetary : FactStatus
  defectivePerformance : FactStatus
  legalOrFactualImpossibility : FactStatus
  unsuitableOrCostly : FactStatus
  noTimelyDemand : FactStatus
  purposeDefeatedByException : FactStatus
  terminationRequested : FactStatus

@[legal_model] def article10 : LegalModel (Facts → FactStatus) :=
 ⟨{ source := { provision := ⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 10, "1"⟩
                quotation := "民法典施行前，当事人一方未通知对方而直接以提起诉讼方式依法主张解除合同的，适用民法典第五百六十五条第二款的规定。" }
    methods := [.literal]
    conclusion := "适用民法典第五百六十五条第二款。"
    scopeNote := "仅法院尚未审结的一二审；施行前终审再审另受第五条约束。不等于已解除。"
    supporting := [{ source := { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 565, "2"⟩,
                                  quotation := "当事人一方未通知对方，直接以提起诉讼或者申请仲裁的方式依法主张解除合同，人民法院或者仲裁机构确认该主张的，合同自起诉状副本或者仲裁申请书副本送达对方时解除。" }, role := .relatedProvision, scopeNote := "实体规则包括仲裁；第十条仅规定诉讼。" },
      { source := { provision := ⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 5, "1"⟩,
                    quotation := "民法典施行前已经终审的案件，当事人申请再审或者按照审判监督程序决定再审的，不适用民法典的规定。" }, role := .relatedProvision, scopeNote := "施行前终审案件的再审限制。" },
      { source := { provision := ⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 28, "2"⟩,
                    quotation := "本规定施行后，人民法院尚未审结的一审、二审案件适用本规定。" }, role := .relatedProvision, scopeNote := "本规定适用于尚未审结的一审、二审案件。" }]
    externalFacts := ["时间、程序、未通知、诉讼及依法主张由外部认定。"] },
  fun f => f.pendingFirstOrSecond.and (f.preFinalRetrial.not.and (f.beforeClaim.and (f.noNotice.and (f.lawsuit.and f.lawfulClaim))))⟩

@[legal_model] def article11 : LegalModel (Facts → FactStatus) :=
 ⟨{ source := { provision := ⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 11, "1"⟩
                quotation := "民法典施行前成立的合同，当事人一方不履行非金钱债务或者履行非金钱债务不符合约定，对方可以请求履行，但是有民法典第五百八十条第一款第一项、第二项、第三项除外情形之一，致使不能实现合同目的，当事人请求终止合同权利义务关系的，适用民法典第五百八十条第二款的规定。" }
    methods := [.literal]
    conclusion := "适用民法典第五百八十条第二款。"
    scopeNote := "例外的存在不推导已经终止；裁量及违约责任另行认定。"
    supporting := [{ source := { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 580, "1"⟩,
                                  quotation := "当事人一方不履行非金钱债务或者履行非金钱债务不符合约定的，对方可以请求履行，但是有下列情形之一的除外：（一）法律上或者事实上不能履行；（二）债务的标的不适于强制履行或者履行费用过高；（三）债权人在合理期限内未请求履行。" }, role := .relatedProvision, scopeNote := "三项例外。" },
      { source := { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 580, "2"⟩,
                                  quotation := "有前款规定的除外情形之一，致使不能实现合同目的的，人民法院或者仲裁机构可以根据当事人的请求终止合同权利义务关系，但是不影响违约责任的承担。" }, role := .relatedProvision, scopeNote := "裁量和责任。" },
      { source := { provision := ⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 5, "1"⟩,
                    quotation := "民法典施行前已经终审的案件，当事人申请再审或者按照审判监督程序决定再审的，不适用民法典的规定。" }, role := .relatedProvision, scopeNote := "施行前终审案件的再审限制。" },
      { source := { provision := ⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 28, "2"⟩,
                    quotation := "本规定施行后，人民法院尚未审结的一审、二审案件适用本规定。" }, role := .relatedProvision, scopeNote := "本规定适用于尚未审结的一审、二审案件。" }]
    externalFacts := ["各例外、因果、目的、请求及程序均由外部认定。"] },
  fun f => f.pendingFirstOrSecond.and (f.preFinalRetrial.not.and (f.preContract.and
    (f.nonMonetary.and (f.defectivePerformance.and
      ((f.legalOrFactualImpossibility.or (f.unsuitableOrCostly.or f.noTimelyDemand)).and
        (f.purposeDefeatedByException.and f.terminationRequested))))))⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × FactStatus) :=
 ⟨{ source := article10.reading.source, methods := [.literal],
    conclusion := "分别判断第十条及第十一条的转介。",
    scopeNote := "两项并列，不假定先后或互斥。",
    supporting := [{ source := article11.reading.source, role := .relatedProvision,
                     scopeNote := "第十一条。" }],
    externalFacts := ["各项事实及程序须分别认定。"] },
  fun f => (article10.expected f, article11.expected f)⟩

/-- 精确记录两条转介及其辅助条款的法律身份、版本、条和款。
这只是法源定位，不证明条文适用或事实成立。 -/
theorem referral_source_positions :
 article10.provision = ⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 10, "1"⟩ ∧
 article10.supporting.map (·.provision) =
   [⟨.registered "cn_03_001", "2020-05-28", .ordinary 565, "2"⟩,
    ⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 5, "1"⟩,
    ⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 28, "2"⟩] ∧
 article11.provision = ⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 11, "1"⟩ ∧
 article11.supporting.map (·.provision) =
   [⟨.registered "cn_03_001", "2020-05-28", .ordinary 580, "1"⟩,
    ⟨.registered "cn_03_001", "2020-05-28", .ordinary 580, "2"⟩,
    ⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 5, "1"⟩,
    ⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 28, "2"⟩] ∧
 combined.provision = ⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 10, "1"⟩ ∧
 combined.supporting.map (·.provision) =
   [⟨.registered "civil_code_time_effect", "2020-12-14", .ordinary 11, "1"⟩] := by
  decide

theorem combined_established (f : Facts) :
 ((combined.expected f).1 = .established ↔
  f.pendingFirstOrSecond = .established ∧ f.preFinalRetrial = .negated ∧
  f.beforeClaim = .established ∧ f.noNotice = .established ∧
  f.lawsuit = .established ∧ f.lawfulClaim = .established) ∧
 ((combined.expected f).2 = .established ↔
  f.pendingFirstOrSecond = .established ∧ f.preFinalRetrial = .negated ∧
  f.preContract = .established ∧ f.nonMonetary = .established ∧
  f.defectivePerformance = .established ∧
  (f.legalOrFactualImpossibility = .established ∨ f.unsuitableOrCostly = .established ∨ f.noTimelyDemand = .established) ∧
  f.purposeDefeatedByException = .established ∧ f.terminationRequested = .established) := by
 simp only [combined, article10, article11, FactStatus.and_eq_established_iff,
   FactStatus.not_eq_established_iff, FactStatus.or_eq_established_iff, iff_self, true_and]

theorem combined_negated (f : Facts) :
 ((combined.expected f).1 = .negated ↔
  f.pendingFirstOrSecond = .negated ∨ f.preFinalRetrial = .established ∨
  f.beforeClaim = .negated ∨ f.noNotice = .negated ∨
  f.lawsuit = .negated ∨ f.lawfulClaim = .negated) ∧
 ((combined.expected f).2 = .negated ↔
  f.pendingFirstOrSecond = .negated ∨ f.preFinalRetrial = .established ∨
  f.preContract = .negated ∨ f.nonMonetary = .negated ∨
  f.defectivePerformance = .negated ∨
  (f.legalOrFactualImpossibility = .negated ∧ f.unsuitableOrCostly = .negated ∧ f.noTimelyDemand = .negated) ∨
  f.purposeDefeatedByException = .negated ∨ f.terminationRequested = .negated) := by
 simp only [combined, article10, article11, FactStatus.and_eq_negated_iff,
   FactStatus.not_eq_negated_iff, FactStatus.or_eq_negated_iff, iff_self, true_and]

end CnLaw.Semantics.CivilCodeTimeEffect.ContractTemporalRemedies
