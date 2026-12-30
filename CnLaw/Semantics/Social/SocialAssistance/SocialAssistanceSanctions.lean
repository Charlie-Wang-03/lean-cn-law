import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社会救助法》法律责任与救济

2026-04-30 第十四届全国人民代表大会常务委员会第二十二次会议通过，2026-07-01 施行。
覆盖第七十条（违法情形与处分）、第七十一条（截留、挪用、私分及二倍罚款上限）、
第七十三条（骗取救助的退回、罚款与调减停止）、第七十四条（拒不履行决定并非法占有的限期退回）、
第七十六条（行政复议与行政诉讼救济）。
第七十二条（虚假证明材料的处理建议）、第七十五条（暴力、威胁干扰的处罚）、
第七十七条（治安管理处罚与刑事责任）依赖外部机关裁量或者外部法律法规，本模块只登记不建判定规则。
-/
namespace CnLaw.Semantics.Social.SocialAssistance.SocialAssistanceSanctions
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的充要条件"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "Bool 状态判定与命题的对应"]
private theorem ofBool_decide_iff (P : Prop) [Decidable P] :
    FactStatus.ofBool (decide P) = .established ↔ P := by
  by_cases h : P
  · simp [FactStatus.ofBool, h]
  · simp [FactStatus.ofBool, h]

/-! ## 第七十条：七类违法情形、责令改正与处分 -/

@[legal_source] def art70 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 70, "1"⟩
  quotation := "违反本法规定，有下列情形之一的，责令改正；对存在故意或者重大过失的负有责任的领导人员和直接责任人员依法给予处分，造成恶劣影响或者严重后果的，依法从重给予处分："

@[legal_source] def art70i1 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 70, "1.1"⟩
  quotation := "（一）对符合申请条件的救助申请不予受理；"

@[legal_source] def art70i2 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 70, "1.2"⟩
  quotation := "（二）对符合救助条件的申请不予审核确认；"

@[legal_source] def art70i3 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 70, "1.3"⟩
  quotation := "（三）对不符合救助条件的申请予以审核确认；"

@[legal_source] def art70i4 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 70, "1.4"⟩
  quotation := "（四）隐匿、销毁、篡改或者因重大过失丢失接受、发放、登记社会救助资金、物资或者服务记录等数据；"

@[legal_source] def art70i5 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 70, "1.5"⟩
  quotation := "（五）不按照规定发放救助金、救助物资或者提供相关救助服务；"

@[legal_source] def art70i6 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 70, "1.6"⟩
  quotation := "（六）非法查询与社会救助申请无关的个人信息，泄露、出售、非法提供个人隐私或者个人信息；"

@[legal_source] def art70i7 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 70, "1.7"⟩
  quotation := "（七）其他滥用职权、玩忽职守、徇私舞弊等行为。"

@[legal_model, legal_non_action] inductive ViolationKind where
  | refusalToAccept
  | refusalToConfirm
  | wrongfulConfirmation
  | recordsTampered
  | failureToPay
  | privacyAbused
  | otherAbuse
  deriving DecidableEq

@[legal_model] def violationKinds : LegalModel (List ViolationKind) :=
  ⟨{ source := art70
     supporting := [
       ⟨art70i1, .relatedProvision, "第（一）项：对符合申请条件的救助申请不予受理。"⟩,
       ⟨art70i2, .relatedProvision, "第（二）项：对符合救助条件的申请不予审核确认。"⟩,
       ⟨art70i3, .relatedProvision, "第（三）项：对不符合救助条件的申请予以审核确认。"⟩,
       ⟨art70i4, .relatedProvision, "第（四）项：隐匿、销毁、篡改或者因重大过失丢失相关数据。"⟩,
       ⟨art70i5, .relatedProvision, "第（五）项：不按照规定发放救助金、物资或者提供相关救助服务。"⟩,
       ⟨art70i6, .relatedProvision, "第（六）项：非法查询、泄露、出售、非法提供个人隐私或者个人信息。"⟩,
       ⟨art70i7, .relatedProvision, "第（七）项：其他滥用职权、玩忽职守、徇私舞弊等行为。"⟩]
     methods := [.literal]
     conclusion := "第70条列举七类情形，作为责令改正及对故意或者重大过失责任人员处分的违法前提。"
     scopeNote := "七类情形均须经有权机关认定；第（七）项为兜底条款。" },
   [.refusalToAccept, .refusalToConfirm, .wrongfulConfirmation, .recordsTampered,
     .failureToPay, .privacyAbused, .otherAbuse]⟩

@[legal_model] def violationKindsMapping : LegalModel.EnumerationMapping violationKinds where
  entries := [("不予受理", [.refusalToAccept]), ("不予审核确认", [.refusalToConfirm]),
    ("予以审核确认", [.wrongfulConfirmation]), ("隐匿、销毁、篡改", [.recordsTampered]),
    ("不按照规定发放", [.failureToPay]), ("非法查询", [.privacyAbused]),
    ("滥用职权", [.otherAbuse])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure SanctionFacts where
  violationListed : FactStatus
  intentionalOrGrossNegligence : FactStatus
  adverseImpactOrSeriousConsequence : FactStatus

@[legal_model] structure SanctionEffects where
  orderCorrection : FactStatus
  discipline : FactStatus
  heavierDiscipline : FactStatus

@[legal_model] def officialSanctions : LegalModel (SanctionFacts → SanctionEffects) :=
  ⟨{ source := art70
     methods := [.literal]
     conclusion := "有七类违法情形之一的，责令改正；对存在故意或者重大过失的负有责任的领导人员和直接责任人员依法给予处分，造成恶劣影响或者严重后果的依法从重给予处分。"
     scopeNote := "故意或者重大过失、恶劣影响或者严重后果均作为外部认定的事实输入；不决定处分种类与幅度。" 
     externalFacts := ["违法行为属于七类情形之一、责任人员的故意或者重大过失、恶劣影响或者严重后果。"] },
   fun f =>
     let breach := f.violationListed
     let fault := breach.and f.intentionalOrGrossNegligence
     ⟨breach, fault, fault.and f.adverseImpactOrSeriousConsequence⟩⟩

theorem officialSanctions_iff (f : SanctionFacts) :
    let e := officialSanctions.expected f
    (e.orderCorrection = .established ↔ f.violationListed = .established) ∧
    (e.discipline = .established ↔
      f.violationListed = .established ∧ f.intentionalOrGrossNegligence = .established) ∧
    (e.heavierDiscipline = .established ↔
      f.violationListed = .established ∧ f.intentionalOrGrossNegligence = .established ∧
        f.adverseImpactOrSeriousConsequence = .established) := by
  simp [officialSanctions, FactStatus.and_eq_established_iff, and_assoc]

/-- 无故意也无重大过失时，责令改正成立但处分不成立。 -/
theorem sanction_fault_boundary (v : FactStatus) :
    let e := officialSanctions.expected ⟨v, .negated, .negated⟩
    (e.orderCorrection = .established ↔ v = .established) ∧
      e.discipline = .negated ∧ e.heavierDiscipline = .negated := by
  cases v <;> decide

/-! ## 第七十一条：截留、挪用、私分与二倍罚款上限 -/

@[legal_source] def art71 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 71, "1"⟩
  quotation := "违反本法规定，截留、挪用、私分社会救助资金、物资的，由有关部门责令限期改正；对负有责任的领导人员和直接责任人员依法给予处分；有违法所得的，没收违法所得；对有关组织、个人可以处违法所得二倍以下的罚款。"

@[legal_model, legal_non_action] inductive MisappropriationAct where
  | intercept
  | divert
  | privateDivide
  deriving DecidableEq

@[legal_model] def misappropriationActs : LegalModel (List MisappropriationAct) :=
  ⟨{ source := art71
     methods := [.literal]
     conclusion := "截留、挪用、私分社会救助资金、物资属于第71条禁止的违法情形。"
     scopeNote := "只列三种行为方式，具体行为性质须外部认定。" },
   [.intercept, .divert, .privateDivide]⟩

@[legal_model] def misappropriationActsMapping :
    LegalModel.EnumerationMapping misappropriationActs where
  entries := [("截留", [.intercept]), ("挪用", [.divert]), ("私分", [.privateDivide])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure MisappropriationFacts where
  violationEstablished : FactStatus
  illegalGain : Nat

@[legal_model] def misappropriationHasGain (f : MisappropriationFacts) : FactStatus :=
  FactStatus.ofBool (decide (0 < f.illegalGain))

@[legal_model] structure MisappropriationEffects where
  orderCorrectionWithinPeriod : FactStatus
  discipline : FactStatus
  confiscateIllegalGain : FactStatus
  finePermitted : FactStatus

@[legal_model] def misappropriationEffects :
    LegalModel (MisappropriationFacts → MisappropriationEffects) :=
  ⟨{ source := art71
     methods := [.literal]
     conclusion := "截留、挪用、私分救助资金、物资的，由有关部门责令限期改正并对责任人员依法给予处分；有违法所得的没收违法所得，并可对有关组织、个人处违法所得二倍以下的罚款。"
     scopeNote := "违法所得数额作为精确整数输入；“有违法所得”按数额大于零判定。",
     externalFacts := ["截留、挪用或者私分行为及责任人员、违法所得数额。"] },
   fun f =>
     let base := f.violationEstablished
     let gain := base.and (misappropriationHasGain f)
     ⟨base, base, gain, gain⟩⟩

theorem misappropriationHasGain_iff (f : MisappropriationFacts) :
    misappropriationHasGain f = .established ↔ 0 < f.illegalGain := by
  simp [misappropriationHasGain, ofBool_decide_iff]

theorem misappropriationEffects_iff (f : MisappropriationFacts) :
    let e := misappropriationEffects.expected f
    (e.orderCorrectionWithinPeriod = .established ↔
      f.violationEstablished = .established) ∧
    (e.discipline = .established ↔ f.violationEstablished = .established) ∧
    (e.confiscateIllegalGain = .established ↔
      f.violationEstablished = .established ∧ 0 < f.illegalGain) ∧
    (e.finePermitted = .established ↔
      f.violationEstablished = .established ∧ 0 < f.illegalGain) := by
  simp [misappropriationEffects, misappropriationHasGain, ofBool_decide_iff,
    FactStatus.and_eq_established_iff]

@[legal_auxiliary "罚款上限的纯算术：违法所得乘二"]
def fineCap (gain : Nat) : Nat :=
  2 * gain

/-- 第71条罚款上限：不得超过违法所得二倍。 -/
@[legal_model] def misappropriationFineLimit : LegalModel (Nat → Nat) :=
  ⟨{ source := art71
     methods := [.literal]
     conclusion := "对有关组织、个人可以处违法所得二倍以下的罚款，二倍为罚款上限。"
     scopeNote := "只计算上限，不判断个案罚款是否适当，也不判断是否并罚。" },
   fineCap⟩

theorem misappropriationFineLimit_iff (gain fine : Nat) :
    fine ≤ misappropriationFineLimit.expected gain ↔ fine ≤ 2 * gain := by
  simp [misappropriationFineLimit, fineCap]

theorem misappropriationFineLimit_boundary :
    (200 ≤ misappropriationFineLimit.expected 100) ∧
      ¬ (201 ≤ misappropriationFineLimit.expected 100) := by
  decide

/-! ## 第七十三条：骗取救助的退回、罚款与调减停止 -/

@[legal_source] def art73 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 73, "1"⟩
  quotation := "采取虚报、隐瞒、伪造等手段，骗取社会救助资金、物资或者服务的，社会救助管理部门可以责令退回非法获取的财物和利益，处非法获取的财物和利益价值二倍以下的罚款；对社会救助对象可以决定调减、停止社会救助。违反其他法律、行政法规的，由有关主管部门依法处理。"

@[legal_model, legal_non_action] inductive DeceptionMeans where
  | falseReport
  | concealment
  | forgery
  deriving DecidableEq

@[legal_model] def deceptionMeans : LegalModel (List DeceptionMeans) :=
  ⟨{ source := art73
     methods := [.literal]
     conclusion := "采取虚报、隐瞒、伪造等手段骗取救助，属于第73条规制的情形。"
     scopeNote := "只列三种手段，具体认定依有权机关。" },
   [.falseReport, .concealment, .forgery]⟩

@[legal_model] def deceptionMeansMapping : LegalModel.EnumerationMapping deceptionMeans where
  entries := [("虚报", [.falseReport]), ("隐瞒", [.concealment]), ("伪造", [.forgery])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model, legal_non_action] inductive DefraudedBenefit where
  | funds
  | materials
  | services
  deriving DecidableEq

@[legal_model] def defraudedBenefits : LegalModel (List DefraudedBenefit) :=
  ⟨{ source := art73
     methods := [.literal]
     conclusion := "骗取对象为社会救助资金、物资或者服务。"
     scopeNote := "只列三类救助利益。" },
   [.funds, .materials, .services]⟩

@[legal_model] def defraudedBenefitsMapping : LegalModel.EnumerationMapping defraudedBenefits where
  entries := [("资金", [.funds]), ("物资", [.materials]), ("服务", [.services])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure FraudFacts where
  listedMeans : FactStatus
  assistanceObtained : FactStatus
  illegalValue : Nat
  recipientIsAssistanceObject : FactStatus
  otherLawViolated : FactStatus

@[legal_model] structure FraudEffects where
  returnPermitted : FactStatus
  finePermitted : FactStatus
  adjustOrStopPermitted : FactStatus
  otherAuthorityHandling : FactStatus

@[legal_model] def fraudEffects : LegalModel (FraudFacts → FraudEffects) :=
  ⟨{ source := art73
     methods := [.literal]
     conclusion := "采取虚报、隐瞒、伪造等手段骗取救助的，可以责令退回非法获取的财物和利益，并处价值二倍以下的罚款；对社会救助对象可以决定调减、停止社会救助；违反其他法律、行政法规的由有关主管部门依法处理。"
     scopeNote := "“可以”表述保留裁量；非法获取价值作为精确整数输入，罚款上限为价值二倍。"
     externalFacts := ["虚报、隐瞒、伪造手段、骗取成立的救助资金、物资或者服务、非法获取价值、社会救助对象身份、其他法律行政法规违反情况。"] },
   fun f =>
     let base := f.listedMeans.and f.assistanceObtained
     let hasValue := FactStatus.ofBool (decide (0 < f.illegalValue))
     ⟨base, base.and hasValue, base.and f.recipientIsAssistanceObject,
       f.otherLawViolated⟩⟩

/-- 第73条罚款上限同样以非法获取价值二倍为限。 -/
@[legal_model] def fraudFineLimit : LegalModel (Nat → Nat) :=
  ⟨{ source := art73
     methods := [.literal]
     conclusion := "处非法获取的财物和利益价值二倍以下的罚款，二倍为上限。"
     scopeNote := "只计算罚款上限，不决定是否并处罚款。" },
   fineCap⟩

theorem fraudFineLimit_iff (value fine : Nat) :
    fine ≤ fraudFineLimit.expected value ↔ fine ≤ 2 * value := by
  simp [fraudFineLimit, fineCap]

theorem fraudEffects_iff (f : FraudFacts) :
    let e := fraudEffects.expected f
    (e.returnPermitted = .established ↔
      f.listedMeans = .established ∧ f.assistanceObtained = .established) ∧
    (e.finePermitted = .established ↔
      f.listedMeans = .established ∧ f.assistanceObtained = .established ∧ 0 < f.illegalValue) ∧
    (e.adjustOrStopPermitted = .established ↔
      f.listedMeans = .established ∧ f.assistanceObtained = .established ∧
        f.recipientIsAssistanceObject = .established) ∧
    (e.otherAuthorityHandling = .established ↔ f.otherLawViolated = .established) := by
  simp [fraudEffects, ofBool_decide_iff, FactStatus.and_eq_established_iff, and_assoc]

/-- 非社会救助对象不适用第73条调减、停止救助；退回和罚款仍可成立。 -/
theorem fraud_nonRecipient_boundary :
    let e := fraudEffects.expected ⟨.established, .established, 100, .negated, .negated⟩
    e.adjustOrStopPermitted = .negated ∧ e.returnPermitted = .established ∧
      e.finePermitted = .established := by
  decide

/-! ## 第七十四条：拒不履行调减、终止决定并非法占有的限期退回 -/

@[legal_source] def art74 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 74, "1"⟩
  quotation := "拒不履行社会救助管理部门或者乡镇人民政府、街道办事处作出的调减、终止社会救助决定，非法占有社会救助财物等的，社会救助管理部门应当责令其限期退回。"

@[legal_model, legal_non_action] inductive RefusalDecision where
  | reduce
  | terminate
  deriving DecidableEq

@[legal_model] def refusalDecisions : LegalModel (List RefusalDecision) :=
  ⟨{ source := art74
     methods := [.literal]
     conclusion := "第74条涉及调减、终止社会救助决定两种情形。"
     scopeNote := "只列两类决定，不判断决定本身是否合法。" },
   [.reduce, .terminate]⟩

@[legal_model] def refusalDecisionsMapping : LegalModel.EnumerationMapping refusalDecisions where
  entries := [("调减", [.reduce]), ("终止", [.terminate])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure RefusalFacts where
  decision : RefusalDecision
  refusesToPerform : FactStatus
  illegallyPossessesProperty : FactStatus

@[legal_model] def returnOrderRequired (f : RefusalFacts) : FactStatus :=
  f.refusesToPerform.and f.illegallyPossessesProperty

@[legal_model] def returnOrder : LegalModel (RefusalFacts → FactStatus) :=
  ⟨{ source := art74
     methods := [.literal]
     conclusion := "拒不履行调减、终止社会救助决定，非法占有社会救助财物等的，社会救助管理部门应当责令其限期退回。"
     scopeNote := "只判断限期退回的适用条件，不判断调减、终止决定本身的效力或者退回范围。" },
   returnOrderRequired⟩

theorem returnOrder_iff (f : RefusalFacts) :
    returnOrder.expected f = .established ↔
      f.refusesToPerform = .established ∧ f.illegallyPossessesProperty = .established := by
  simp [returnOrder, returnOrderRequired, FactStatus.and_eq_established_iff]

theorem returnOrder_decision_independent (k : RefusalDecision) (p : FactStatus) :
    returnOrder.expected ⟨k, .established, .established⟩ = .established ∧
      returnOrder.expected ⟨k, .established, p⟩ = p := by
  cases k <;> cases p <;> decide

/-! ## 第七十六条：行政复议与行政诉讼救济 -/

@[legal_source] def art76 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 76, "1"⟩
  quotation := "对社会救助管理部门或者乡镇人民政府、街道办事处作出的关于社会救助的行政行为不服的，可以依法申请行政复议或者提起行政诉讼。"

@[legal_model, legal_non_action] inductive Remedy where
  | reconsideration
  | litigation
  deriving DecidableEq

@[legal_model] def remedies : LegalModel (List Remedy) :=
  ⟨{ source := art76
     methods := [.literal]
     conclusion := "对社会救助行政行为不服的，可以依法申请行政复议或者提起行政诉讼。"
     scopeNote := "只列两种法定救济途径。" },
   [.reconsideration, .litigation]⟩

@[legal_model] def remediesMapping : LegalModel.EnumerationMapping remedies where
  entries := [("行政复议", [.reconsideration]), ("行政诉讼", [.litigation])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure RemedyFacts where
  assistanceAdministrativeAct : FactStatus
  dissatisfied : FactStatus

@[legal_model] def remedyAvailable (f : RemedyFacts) (_remedy : Remedy) : FactStatus :=
  f.assistanceAdministrativeAct.and f.dissatisfied

@[legal_model] def judicialReview : LegalModel (RemedyFacts → Remedy → FactStatus) :=
  ⟨{ source := art76
     methods := [.literal]
     conclusion := "对社会救助管理部门或者乡镇人民政府、街道办事处作出的有关社会救助行政行为不服的，可以依法申请行政复议或者提起行政诉讼。"
     scopeNote := "只判断两类救济途径的启动前提；受理机关、期限和程序依行政复议、行政诉讼相关法律规定。" },
   remedyAvailable⟩

theorem remedyAvailable_iff (f : RemedyFacts) (r : Remedy) :
    judicialReview.expected f r = .established ↔
      f.assistanceAdministrativeAct = .established ∧ f.dissatisfied = .established := by
  simp [judicialReview, remedyAvailable, FactStatus.and_eq_established_iff]

end CnLaw.Semantics.Social.SocialAssistance.SocialAssistanceSanctions
