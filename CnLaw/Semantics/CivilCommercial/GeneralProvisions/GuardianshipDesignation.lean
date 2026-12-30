import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
namespace CnLaw.Semantics.CivilCommercial.GeneralProvisions.GuardianshipDesignation
open CnLaw CnLaw.Organization

@[legal_model] structure AgreementFacts where
  minor : FactStatus
  qualified : FactStatus
  agreement : FactStatus
  parentCapable : FactStatus
  releaseDuty : FactStatus
  onLossOfCapacity : FactStatus
  civil30 : FactStatus
  crossOrderJoint : FactStatus
  laterOrderSole : FactStatus

@[legal_model] def agreementRule : LegalModel (AgreementFacts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 8, "1"⟩
                 quotation := "未成年人的父母与其他依法具有监护资格的人订立协议，约定免除具有监护能力的父母的监护职责的，人民法院不予支持。协议约定在未成年人的父母丧失监护能力时由该具有监护资格的人担任监护人的，人民法院依法予以支持。" }
     methods := [.literal]
     conclusion := "分别判断免责、丧失能力时担任、跨顺序共同及后顺序担任的协议。"
     scopeNote := "依法支持不代替资格和协议认定；丧失能力为约定条件，不预设已经发生。"
     supporting := [{ source := { provision := ⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 8, "2"⟩
                                  quotation := "依法具有监护资格的人之间依据民法典第三十条的规定，约定由民法典第二十七条第二款、第二十八条规定的不同顺序的人共同担任监护人，或者由顺序在后的人担任监护人的，人民法院依法予以支持。" }
                      role := .relatedProvision, scopeNote := "跨顺序协议。" }]
     externalFacts := ["资格、协议内容、监护能力与民法典第三十条适用由外部认定。"] },
   fun f => (f.minor.and (f.qualified.and (f.agreement.and (f.parentCapable.and f.releaseDuty))),
     f.minor.and (f.qualified.and (f.agreement.and f.onLossOfCapacity)),
     f.qualified.and (f.agreement.and (f.civil30.and f.crossOrderJoint)),
     f.qualified.and (f.agreement.and (f.civil30.and f.laterOrderSole)))⟩

@[legal_model] structure ChallengeFacts where
  challengeDesignation : FactStatus
  notified : FactStatus
  legalElapsedDays : Option Nat
  designationImproper : FactStatus

/-- 已依法计算的期间日数；缺少计算结果时保留待核状态。 -/
@[legal_model] def ChallengeFacts.withinStatutory30Days (f : ChallengeFacts) : FactStatus :=
  match f.legalElapsedDays with
  | none => .undetermined
  | some days => FactStatus.ofBool (days ≤ 30)

theorem within_thirty_days (n : Nat) (h : n ≤ 30) (c notice improper : FactStatus) :
    (ChallengeFacts.mk c notice (some n) improper).withinStatutory30Days = .established := by
  simp [ChallengeFacts.withinStatutory30Days, FactStatus.ofBool, h]

theorem after_thirty_days (n : Nat) (h : 30 < n) (c notice improper : FactStatus) :
    (ChallengeFacts.mk c notice (some n) improper).withinStatutory30Days = .negated := by
  simp [ChallengeFacts.withinStatutory30Days, FactStatus.ofBool, Nat.not_le_of_gt h]

theorem unknown_period (c notice improper : FactStatus) :
    (ChallengeFacts.mk c notice none improper).withinStatutory30Days = .undetermined := rfl

@[legal_model] def challengeRule : LegalModel (ChallengeFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 10, "1"⟩
                 quotation := "有关当事人不服居民委员会、村民委员会或者民政部门的指定，在接到指定通知之日起三十日内向人民法院申请指定监护人的，人民法院经审理认为指定并无不当，依法裁定驳回申请；认为指定不当，依法判决撤销指定并另行指定监护人。" }
     methods := [.literal]
     conclusion := "期间内分别裁定驳回或判决撤销并另行指定；期间后按照变更监护关系处理。"
     scopeNote := "三十日按外部依法计算的日数比较；日期起算、顺延和直接申请不在此规则范围。"
     supporting := [{ source := { provision := ⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 10, "2"⟩
                                  quotation := "有关当事人在接到指定通知之日起三十日后提出申请的，人民法院应当按照变更监护关系处理。" }
                      role := .relatedProvision, scopeNote := "逾期申请的处理。" }]
     externalFacts := ["通知、依法计算的期间日数、原指定是否不当均由外部认定。"] },
   fun f => (f.challengeDesignation.and (f.notified.and (f.withinStatutory30Days.and f.designationImproper.not)),
     f.challengeDesignation.and (f.notified.and (f.withinStatutory30Days.and f.designationImproper)),
     f.challengeDesignation.and (f.notified.and f.withinStatutory30Days.not))⟩

theorem agreement_established (f : AgreementFacts) :
    ((agreementRule.expected f).1 = .established ↔ f.minor = .established ∧ f.qualified = .established ∧ f.agreement = .established ∧ f.parentCapable = .established ∧ f.releaseDuty = .established) ∧
    ((agreementRule.expected f).2.1 = .established ↔ f.minor = .established ∧ f.qualified = .established ∧ f.agreement = .established ∧ f.onLossOfCapacity = .established) ∧
    ((agreementRule.expected f).2.2.1 = .established ↔ f.qualified = .established ∧ f.agreement = .established ∧ f.civil30 = .established ∧ f.crossOrderJoint = .established) ∧
    ((agreementRule.expected f).2.2.2 = .established ↔ f.qualified = .established ∧ f.agreement = .established ∧ f.civil30 = .established ∧ f.laterOrderSole = .established) := by
  simp only [agreementRule, FactStatus.and_eq_established_iff, iff_self, true_and]

theorem challenge_established (f : ChallengeFacts) :
    ((challengeRule.expected f).1 = .established ↔ f.challengeDesignation = .established ∧ f.notified = .established ∧ f.withinStatutory30Days = .established ∧ f.designationImproper = .negated) ∧
    ((challengeRule.expected f).2.1 = .established ↔ f.challengeDesignation = .established ∧ f.notified = .established ∧ f.withinStatutory30Days = .established ∧ f.designationImproper = .established) ∧
    ((challengeRule.expected f).2.2 = .established ↔ f.challengeDesignation = .established ∧ f.notified = .established ∧ f.withinStatutory30Days = .negated) := by
  simp only [challengeRule, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, iff_self, true_and]

example : agreementRule.expected ⟨.established, .established, .established, .established, .established, .negated, .established, .established, .negated⟩ = (.established, .negated, .established, .negated) := by decide
example : challengeRule.expected ⟨.established, .established, some 30, .undetermined⟩ = (.undetermined, .undetermined, .negated) := by decide
example : challengeRule.expected ⟨.established, .established, none, .undetermined⟩ = (.undetermined, .undetermined, .undetermined) := by decide
example : challengeRule.expected ⟨.established, .established, some 29, .negated⟩ = (.established, .negated, .negated) := by decide
example : challengeRule.expected ⟨.established, .established, some 31, .undetermined⟩ = (.negated, .negated, .established) := by decide

@[legal_model] structure WillFacts where
  guardianParentWill : FactStatus
  willEffective : FactStatus
  nomineeDeclines : FactStatus
  minorBothParents : FactStatus
  otherParentCapable : FactStatus
  dispute : FactStatus

@[legal_model] def willRule : LegalModel (WillFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 7, "1"⟩
                 quotation := "担任监护人的被监护人父母通过遗嘱指定监护人，遗嘱生效时被指定的人不同意担任监护人的，人民法院应当适用民法典第二十七条、第二十八条的规定确定监护人。" }
     methods := [.literal], conclusion := "分别转介民法典第二十七、二十八条及第二十七条第一款。"
     scopeNote := "两项规则并列；遗嘱生效及争议事实独立认定。"
     supporting := [{ source := { provision := ⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 7, "2"⟩
                                  quotation := "未成年人由父母担任监护人，父母中的一方通过遗嘱指定监护人，另一方在遗嘱生效时有监护能力，有关当事人对监护人的确定有争议的，人民法院应当适用民法典第二十七条第一款的规定确定监护人。" }, role := .relatedProvision, scopeNote := "另一方父母有能力且有争议。" }]
     externalFacts := ["遗嘱生效、拒绝、监护能力和争议由外部认定。"] },
   fun f => (f.guardianParentWill.and (f.willEffective.and f.nomineeDeclines),
     f.guardianParentWill.and (f.willEffective.and (f.minorBothParents.and (f.otherParentCapable.and f.dispute))))⟩

theorem will_established (f : WillFacts) :
  ((willRule.expected f).1 = .established ↔ f.guardianParentWill = .established ∧ f.willEffective = .established ∧ f.nomineeDeclines = .established) ∧
  ((willRule.expected f).2 = .established ↔ f.guardianParentWill = .established ∧ f.willEffective = .established ∧ f.minorBothParents = .established ∧ f.otherParentCapable = .established ∧ f.dispute = .established) := by
  simp only [willRule, FactStatus.and_eq_established_iff, iff_self, true_and]

@[legal_model] structure DesignationFacts where
  statutoryCourtDesignation : FactStatus
  severalMoreBeneficial : FactStatus
  /-- 候选方案标识；可代表单人或多人方案，具体含义由外部提供。 -/
  selected : Nat
  respectsWishes : Nat → FactStatus
  bestInterests : Nat → FactStatus

@[legal_model] def designationRule : LegalModel (DesignationFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 9, "1"⟩
                 quotation := "人民法院依据民法典第三十一条第二款、第三十六条第一款的规定指定监护人时，应当尊重被监护人的真实意愿，按照最有利于被监护人的原则指定，具体参考以下因素：\n（一）与被监护人生活、情感联系的密切程度；\n（二）依法具有监护资格的人的监护顺序；\n（三）是否有不利于履行监护职责的违法犯罪等情形；\n（四）依法具有监护资格的人的监护能力、意愿、品行等。" }
     methods := [.literal], conclusion := "适用时所选方案应尊重真实意愿并符合最有利原则；多人更有利时可以指定多人。"
     scopeNote := "第一输出只检查所选方案的外部认定，不自动排序或判定资格；第二输出仅标记多人更有利时的许可，不强制多人。"
     supporting := [{ source := { provision := ⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 9, "2"⟩
                                  quotation := "人民法院依法指定的监护人一般应当是一人，由数人共同担任监护人更有利于保护被监护人利益的，也可以是数人。" }, role := .relatedProvision, scopeNote := "人数的一般规则与例外。" }]
     externalFacts := ["适用范围、候选方案、真实意愿及综合因素后的最有利判断均由外部认定；不得仅凭监护顺序自动判断。"] },
   fun f => (f.statutoryCourtDesignation.and ((f.respectsWishes f.selected).and (f.bestInterests f.selected)), f.statutoryCourtDesignation.and f.severalMoreBeneficial)⟩

theorem designation_established (f : DesignationFacts) :
  ((designationRule.expected f).1 = .established ↔ f.statutoryCourtDesignation = .established ∧ f.respectsWishes f.selected = .established ∧ f.bestInterests f.selected = .established) ∧
  ((designationRule.expected f).2 = .established ↔ f.statutoryCourtDesignation = .established ∧ f.severalMoreBeneficial = .established) := by
  simp only [designationRule, FactStatus.and_eq_established_iff, iff_self, true_and]

/-- 在外部认定前位不利、后位最有利且尊重意愿的场景，两个选择产生不同结果。 -/
theorem later_candidate_distinguishes :
    let facts : DesignationFacts := ⟨.established, .undetermined, 0,
      fun _ => .established, fun n => if n = 0 then .negated else .established⟩
    (designationRule.expected facts).1 = .negated ∧
    (designationRule.expected { facts with selected := 1 }).1 = .established := by decide

example : (designationRule.expected ⟨.established, .undetermined, 1,
    fun _ => .established, fun _ => .undetermined⟩).1 = .undetermined := by decide
/-- 分别固定主法源和辅助法源的身份、版次、条和款。 -/
theorem guardianship_sources :
    agreementRule.provision = ⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 8, "1"⟩ ∧
    agreementRule.supporting.map (·.provision) = [⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 8, "2"⟩] ∧
    challengeRule.provision = ⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 10, "1"⟩ ∧
    challengeRule.supporting.map (·.provision) = [⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 10, "2"⟩] ∧
    willRule.provision = ⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 7, "1"⟩ ∧
    willRule.supporting.map (·.provision) = [⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 7, "2"⟩] ∧
    designationRule.provision = ⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 9, "1"⟩ ∧
    designationRule.supporting.map (·.provision) = [⟨.registered "civil_code_general_interp", "2021-12-30", .ordinary 9, "2"⟩] := by decide

/-- 各输出的否定条件由全部原始输入刻画。 -/
theorem agreement_negated (f : AgreementFacts) :
    ((agreementRule.expected f).1 = .negated ↔ f.minor = .negated ∨ f.qualified = .negated ∨ f.agreement = .negated ∨ f.parentCapable = .negated ∨ f.releaseDuty = .negated) ∧
    ((agreementRule.expected f).2.1 = .negated ↔ f.minor = .negated ∨ f.qualified = .negated ∨ f.agreement = .negated ∨ f.onLossOfCapacity = .negated) ∧
    ((agreementRule.expected f).2.2.1 = .negated ↔ f.qualified = .negated ∨ f.agreement = .negated ∨ f.civil30 = .negated ∨ f.crossOrderJoint = .negated) ∧
    ((agreementRule.expected f).2.2.2 = .negated ↔ f.qualified = .negated ∨ f.agreement = .negated ∨ f.civil30 = .negated ∨ f.laterOrderSole = .negated) := by
  simp only [agreementRule, FactStatus.and_eq_negated_iff, iff_self, true_and]

theorem will_negated (f : WillFacts) :
    ((willRule.expected f).1 = .negated ↔ f.guardianParentWill = .negated ∨ f.willEffective = .negated ∨ f.nomineeDeclines = .negated) ∧
    ((willRule.expected f).2 = .negated ↔ f.guardianParentWill = .negated ∨ f.willEffective = .negated ∨ f.minorBothParents = .negated ∨ f.otherParentCapable = .negated ∨ f.dispute = .negated) := by
  simp only [willRule, FactStatus.and_eq_negated_iff, iff_self, true_and]

theorem designation_negated (f : DesignationFacts) :
    ((designationRule.expected f).1 = .negated ↔ f.statutoryCourtDesignation = .negated ∨ f.respectsWishes f.selected = .negated ∨ f.bestInterests f.selected = .negated) ∧
    ((designationRule.expected f).2 = .negated ↔ f.statutoryCourtDesignation = .negated ∨ f.severalMoreBeneficial = .negated) := by
  simp only [designationRule, FactStatus.and_eq_negated_iff, iff_self, true_and]

theorem challenge_negated (f : ChallengeFacts) :
    ((challengeRule.expected f).1 = .negated ↔ f.challengeDesignation = .negated ∨ f.notified = .negated ∨ f.withinStatutory30Days = .negated ∨ f.designationImproper = .established) ∧
    ((challengeRule.expected f).2.1 = .negated ↔ f.challengeDesignation = .negated ∨ f.notified = .negated ∨ f.withinStatutory30Days = .negated ∨ f.designationImproper = .negated) ∧
    ((challengeRule.expected f).2.2 = .negated ↔ f.challengeDesignation = .negated ∨ f.notified = .negated ∨ f.withinStatutory30Days = .established) := by
  simp only [challengeRule, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, iff_self, true_and]

end CnLaw.Semantics.CivilCommercial.GeneralProvisions.GuardianshipDesignation
