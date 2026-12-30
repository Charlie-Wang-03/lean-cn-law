import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentLicenseDisputes

/-!
# 《中华人民共和国专利法》第 49、52、60、62、78 至 80 条：公共利益措施与责任

2020 年第四次修正，2021 年 6 月 1 日施行。
仅核验国有企业事业单位发明专利的推广应用、开放许可纠纷、强制许可决定的程序、
使用费、违反保密审查的责任、管理部门的禁止行为与国家机关工作人员的责任等条件组合；
是否对国家利益或者公共利益有重大意义、是否报经批准、是否经审查等均为外部核定的事实。

-/

namespace CnLaw.Semantics.PatentPublicMeasures

open CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Organization

@[legal_auxiliary "三值逻辑析取引理，非法律判断"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定引理，非法律判断"]
private theorem not_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取引理，非法律判断"]
private theorem and_negated_right (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑合取引理，非法律判断"]
private theorem and_negated_left (a : FactStatus) : (FactStatus.negated).and a = .negated := by
  cases a <;> rfl

@[legal_source] def statuteText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_003", "2021-06-01", 49, "1"⟩
  quotation := "国有企业事业单位的发明专利，对国家利益或者公共利益具有重大意义的，国务院有关主管部门和省、自治区、直辖市人民政府报经国务院批准，可以决定在批准的范围内推广应用，允许指定的单位实施，由实施单位按照国家规定向专利权人支付使用费。"

/-- 第 49 条：国有企业事业单位发明专利的推广应用中经批准程序的权限与使用费。 -/
@[legal_model] structure StatePromotionFacts where
  stateOwnedEnterpriseOrInstitution : FactStatus
  inventionPatent : FactStatus
  significantToNationalOrPublicInterest : FactStatus
  approvedByStateCouncil : FactStatus
  withinApprovedScope : FactStatus

@[legal_model] def statePromotionPermitted (f : StatePromotionFacts) : FactStatus :=
  f.stateOwnedEnterpriseOrInstitution.and (f.inventionPatent.and
    (f.significantToNationalOrPublicInterest.and
      (f.approvedByStateCouncil.and f.withinApprovedScope)))

theorem state_promotion_permitted_iff (f : StatePromotionFacts) :
    statePromotionPermitted f = .established ↔
      f.stateOwnedEnterpriseOrInstitution = .established ∧ f.inventionPatent = .established ∧
        f.significantToNationalOrPublicInterest = .established ∧
        f.approvedByStateCouncil = .established ∧ f.withinApprovedScope = .established := by
  unfold statePromotionPermitted
  simp [FactStatus.and_eq_established_iff]

theorem state_promotion_requires_state_council_approval (f : StatePromotionFacts)
    (h : f.approvedByStateCouncil = .negated) : statePromotionPermitted f = .negated := by
  unfold statePromotionPermitted
  rw [h]
  simp [and_negated_left, and_negated_right]

@[legal_model] structure PromotionFeeFacts where
  designatedUnitImplements : FactStatus
  paysFeePerStateRules : FactStatus

@[legal_model] def promotionFeeObligation (f : PromotionFeeFacts) : FactStatus :=
  f.designatedUnitImplements.and f.paysFeePerStateRules

theorem promotion_fee_obligation_iff (f : PromotionFeeFacts) :
    promotionFeeObligation f = .established ↔
      f.designatedUnitImplements = .established ∧ f.paysFeePerStateRules = .established := by
  unfold promotionFeeObligation
  rw [FactStatus.and_eq_established_iff]

/-- 第 52 条：开放许可实施纠纷的协商、调解与起诉。 -/
@[legal_model] structure OpenLicenseDisputeFacts where
  disputeExists : FactStatus
  consultationFailed : FactStatus
  mediationRequested : FactStatus
  lawsuitFiled : FactStatus

@[legal_model] def openLicenseRemedyAvailable (f : OpenLicenseDisputeFacts) : FactStatus :=
  f.disputeExists.and (f.consultationFailed.and (f.mediationRequested.or f.lawsuitFiled))

theorem open_license_remedy_available_iff (f : OpenLicenseDisputeFacts) :
    openLicenseRemedyAvailable f = .established ↔
      f.disputeExists = .established ∧ f.consultationFailed = .established ∧
        (f.mediationRequested = .established ∨ f.lawsuitFiled = .established) := by
  unfold openLicenseRemedyAvailable
  simp [FactStatus.and_eq_established_iff, or_established]

/-- 第 60 条：强制许可决定的通知、登记、公告，实施范围时间与理由消除后的终止。 -/
@[legal_model] structure CompulsoryDecisionNotificationFacts where
  decisionGranted : FactStatus
  notifiedPatentee : FactStatus
  registeredAndAnnounced : FactStatus

@[legal_model] def compulsoryDecisionNotificationComplete
    (f : CompulsoryDecisionNotificationFacts) : FactStatus :=
  f.decisionGranted.and (f.notifiedPatentee.and f.registeredAndAnnounced)

theorem compulsory_decision_notification_complete_iff
    (f : CompulsoryDecisionNotificationFacts) :
    compulsoryDecisionNotificationComplete f = .established ↔
      f.decisionGranted = .established ∧ f.notifiedPatentee = .established ∧
        f.registeredAndAnnounced = .established := by
  unfold compulsoryDecisionNotificationComplete
  simp [FactStatus.and_eq_established_iff]

@[legal_model] structure CompulsoryScopeFacts where
  decisionBasedOnStatedGround : FactStatus
  scopeAndTimeSpecified : FactStatus

@[legal_model] def compulsoryScopeSpecified (f : CompulsoryScopeFacts) : FactStatus :=
  f.decisionBasedOnStatedGround.and f.scopeAndTimeSpecified

theorem compulsory_scope_specified_iff (f : CompulsoryScopeFacts) :
    compulsoryScopeSpecified f = .established ↔
      f.decisionBasedOnStatedGround = .established ∧ f.scopeAndTimeSpecified = .established := by
  unfold compulsoryScopeSpecified
  rw [FactStatus.and_eq_established_iff]

@[legal_model] structure CompulsoryTerminationFacts where
  groundEliminated : FactStatus
  patenteeRequested : FactStatus
  authorityReviewed : FactStatus

@[legal_model] def compulsoryTerminationGranted (f : CompulsoryTerminationFacts) : FactStatus :=
  f.groundEliminated.and (f.patenteeRequested.and f.authorityReviewed)

theorem compulsory_termination_granted_iff (f : CompulsoryTerminationFacts) :
    compulsoryTerminationGranted f = .established ↔
      f.groundEliminated = .established ∧ f.patenteeRequested = .established ∧
        f.authorityReviewed = .established := by
  unfold compulsoryTerminationGranted
  simp [FactStatus.and_eq_established_iff]

/-- 第 62 条：强制许可使用费的支付、条约处理、协商与主管部门裁决。 -/
@[legal_model] structure CompulsoryFeeFacts where
  paidReasonableRoyalty : FactStatus
  handledUnderInternationalTreaty : FactStatus

@[legal_model] def compulsoryFeeObligationSatisfied (f : CompulsoryFeeFacts) : FactStatus :=
  f.paidReasonableRoyalty.or f.handledUnderInternationalTreaty

theorem compulsory_fee_obligation_satisfied_iff (f : CompulsoryFeeFacts) :
    compulsoryFeeObligationSatisfied f = .established ↔
      f.paidReasonableRoyalty = .established ∨
        f.handledUnderInternationalTreaty = .established := by
  unfold compulsoryFeeObligationSatisfied
  rw [or_established]

@[legal_model] structure FeeAgreementFacts where
  negotiationConducted : FactStatus
  agreementReached : FactStatus

@[legal_model] def feeDeterminedByAgreement (f : FeeAgreementFacts) : FactStatus :=
  f.negotiationConducted.and f.agreementReached

@[legal_model] def feeAdjudicationByAuthority (f : FeeAgreementFacts) : FactStatus :=
  f.negotiationConducted.and f.agreementReached.not

theorem fee_determined_by_agreement_iff (f : FeeAgreementFacts) :
    feeDeterminedByAgreement f = .established ↔
      f.negotiationConducted = .established ∧ f.agreementReached = .established := by
  unfold feeDeterminedByAgreement
  rw [FactStatus.and_eq_established_iff]

theorem fee_adjudication_by_authority_iff (f : FeeAgreementFacts) :
    feeAdjudicationByAuthority f = .established ↔
      f.negotiationConducted = .established ∧ f.agreementReached = .negated := by
  unfold feeAdjudicationByAuthority
  rw [FactStatus.and_eq_established_iff, not_established]

/-- 第 78 条：违反第 19 条向外国申请专利泄露国家秘密的行政处分与刑事责任。 -/
@[legal_model] structure StateSecretLeakFacts where
  violatedArticle19 : FactStatus
  leakedStateSecret : FactStatus

@[legal_model] def administrativeSanctionBasis (f : StateSecretLeakFacts) : FactStatus :=
  f.violatedArticle19.and f.leakedStateSecret

theorem administrative_sanction_basis_iff (f : StateSecretLeakFacts) :
    administrativeSanctionBasis f = .established ↔
      f.violatedArticle19 = .established ∧ f.leakedStateSecret = .established := by
  unfold administrativeSanctionBasis
  rw [FactStatus.and_eq_established_iff]

@[legal_model] structure CriminalOffenseFacts where
  administrativeViolationEstablished : FactStatus
  crimeConstituted : FactStatus

@[legal_model] def criminalLiabilityConstituted (f : CriminalOffenseFacts) : FactStatus :=
  f.administrativeViolationEstablished.and f.crimeConstituted

theorem criminal_liability_constituted_iff (f : CriminalOffenseFacts) :
    criminalLiabilityConstituted f = .established ↔
      f.administrativeViolationEstablished = .established ∧
        f.crimeConstituted = .established := by
  unfold criminalLiabilityConstituted
  rw [FactStatus.and_eq_established_iff]

/-- 第 79 条：管理专利工作的部门不得参与推荐专利产品等经营活动及违反的后果。 -/
@[legal_model] structure DepartmentPromotionFacts where
  participatesInRecommendationActivity : FactStatus

@[legal_model] def prohibitedDepartmentPromotion
    (f : DepartmentPromotionFacts) : FactStatus :=
  f.participatesInRecommendationActivity

theorem prohibited_department_promotion_iff (f : DepartmentPromotionFacts) :
    prohibitedDepartmentPromotion f = .established ↔
      f.participatesInRecommendationActivity = .established := Iff.rfl

@[legal_model] structure DepartmentViolationFacts where
  violatedProhibition : FactStatus
  seriousCircumstances : FactStatus

@[legal_model] def departmentalDisciplineJustified
    (f : DepartmentViolationFacts) : FactStatus :=
  f.violatedProhibition.and f.seriousCircumstances

theorem departmental_discipline_justified_iff (f : DepartmentViolationFacts) :
    departmentalDisciplineJustified f = .established ↔
      f.violatedProhibition = .established ∧ f.seriousCircumstances = .established := by
  unfold departmentalDisciplineJustified
  rw [FactStatus.and_eq_established_iff]

/-- 第 80 条：国家机关工作人员玩忽职守、滥用职权、徇私舞弊的刑事责任与处分。 -/
@[legal_model] structure OfficialMisconductFacts where
  derelictionOfDuty : FactStatus
  abuseOfPower : FactStatus
  favoritism : FactStatus
  constitutesCrime : FactStatus

@[legal_model] def misconductEstablished (f : OfficialMisconductFacts) : FactStatus :=
  f.derelictionOfDuty.or (f.abuseOfPower.or f.favoritism)

@[legal_model] def criminalLiabilityEstablished (f : OfficialMisconductFacts) : FactStatus :=
  (misconductEstablished f).and f.constitutesCrime

@[legal_model] def disciplinaryLiabilityEstablished (f : OfficialMisconductFacts) : FactStatus :=
  (misconductEstablished f).and f.constitutesCrime.not

theorem misconduct_established_iff (f : OfficialMisconductFacts) :
    misconductEstablished f = .established ↔
      f.derelictionOfDuty = .established ∨ f.abuseOfPower = .established ∨
        f.favoritism = .established := by
  unfold misconductEstablished
  simp [or_established]

theorem criminal_liability_established_iff (f : OfficialMisconductFacts) :
    criminalLiabilityEstablished f = .established ↔
      misconductEstablished f = .established ∧ f.constitutesCrime = .established := by
  unfold criminalLiabilityEstablished
  rw [FactStatus.and_eq_established_iff]

theorem disciplinary_liability_established_iff (f : OfficialMisconductFacts) :
    disciplinaryLiabilityEstablished f = .established ↔
      misconductEstablished f = .established ∧ f.constitutesCrime = .negated := by
  unfold disciplinaryLiabilityEstablished
  rw [FactStatus.and_eq_established_iff, not_established]

@[legal_model] structure ModuleJudgments where
  statePromotionPermitted : StatePromotionFacts → FactStatus
  promotionFeeObligation : PromotionFeeFacts → FactStatus
  openLicenseRemedyAvailable : OpenLicenseDisputeFacts → FactStatus
  compulsoryDecisionNotificationComplete : CompulsoryDecisionNotificationFacts → FactStatus
  compulsoryScopeSpecified : CompulsoryScopeFacts → FactStatus
  compulsoryTerminationGranted : CompulsoryTerminationFacts → FactStatus
  compulsoryFeeObligationSatisfied : CompulsoryFeeFacts → FactStatus
  feeDeterminedByAgreement : FeeAgreementFacts → FactStatus
  feeAdjudicationByAuthority : FeeAgreementFacts → FactStatus
  administrativeSanctionBasis : StateSecretLeakFacts → FactStatus
  criminalLiabilityConstituted : CriminalOffenseFacts → FactStatus
  prohibitedDepartmentPromotion : DepartmentPromotionFacts → FactStatus
  departmentalDisciplineJustified : DepartmentViolationFacts → FactStatus
  misconductEstablished : OfficialMisconductFacts → FactStatus
  criminalLiabilityEstablished : OfficialMisconductFacts → FactStatus
  disciplinaryLiabilityEstablished : OfficialMisconductFacts → FactStatus

@[legal_model] def moduleJudgments : ModuleJudgments :=
  ⟨statePromotionPermitted, promotionFeeObligation, openLicenseRemedyAvailable,
    compulsoryDecisionNotificationComplete, compulsoryScopeSpecified,
    compulsoryTerminationGranted, compulsoryFeeObligationSatisfied,
    feeDeterminedByAgreement, feeAdjudicationByAuthority, administrativeSanctionBasis,
    criminalLiabilityConstituted, prohibitedDepartmentPromotion,
    departmentalDisciplineJustified, misconductEstablished,
    criminalLiabilityEstablished, disciplinaryLiabilityEstablished⟩

@[legal_model] def statuteModel : LegalModel ModuleJudgments :=
  LegalModel.mk {
    source := statuteText
    methods := [.literal, .systematic]
    supporting := [
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 52, "1"⟩,
        "当事人就实施开放许可发生纠纷的，由当事人协商解决；不愿协商或者协商不成的，可以请求国务院专利行政部门进行调解，也可以向人民法院起诉。"⟩,
        .relatedProvision, "第 52 条规定开放许可实施纠纷的协商、调解与起诉。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 60, "1"⟩,
        "国务院专利行政部门作出的给予实施强制许可的决定，应当及时通知专利权人，并予以登记和公告。"⟩,
        .relatedProvision, "第 60 条第 1 款规定强制许可决定的通知、登记与公告。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 60, "2"⟩,
        "给予实施强制许可的决定，应当根据强制许可的理由规定实施的范围和时间。强制许可的理由消除并不再发生时，国务院专利行政部门应当根据专利权人的请求，经审查后作出终止实施强制许可的决定。"⟩,
        .relatedProvision, "第 60 条第 2 款规定强制许可的范围时间与终止。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 62, "1"⟩,
        "取得实施强制许可的单位或者个人应当付给专利权人合理的使用费，或者依照中华人民共和国参加的有关国际条约的规定处理使用费问题。付给使用费的，其数额由双方协商；双方不能达成协议的，由国务院专利行政部门裁决。"⟩,
        .relatedProvision, "第 62 条规定强制许可使用费的支付、协商与裁决。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 78, "1"⟩,
        "违反本法第十九条规定向外国申请专利，泄露国家秘密的，由所在单位或者上级主管机关给予行政处分；构成犯罪的，依法追究刑事责任。"⟩,
        .relatedProvision, "第 78 条规定违反保密审查义务泄露国家秘密的行政与刑事责任。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 79, "1"⟩,
        "管理专利工作的部门不得参与向社会推荐专利产品等经营活动。"⟩,
        .relatedProvision, "第 79 条第 1 款规定管理部门不得参与推荐专利产品等经营活动。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 79, "2"⟩,
        "管理专利工作的部门违反前款规定的，由其上级机关或者监察机关责令改正，消除影响，有违法收入的予以没收；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩,
        .relatedProvision, "第 79 条第 2 款规定违反禁止行为的后果与处分。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 80, "1"⟩,
        "从事专利管理工作的国家机关工作人员以及其他有关国家机关工作人员玩忽职守、滥用职权、徇私舞弊，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予处分。"⟩,
        .relatedProvision, "第 80 条规定国家机关工作人员渎职行为的刑事责任与处分。"⟩
    ]
    conclusion :=
      "第 49 条规定国有企业事业单位发明专利经国务院批准可以在批准范围内推广应用并由实施单位支付使用费；" ++
      "第 52 条规定开放许可纠纷的协商、调解与起诉；第 60 条规定强制许可决定的通知、登记、公告、范围时间与理由消除后的终止；" ++
      "第 62 条规定强制许可使用费的支付、条约处理、协商与国务院专利行政部门裁决；" ++
      "第 78 条规定违反保密审查义务泄露国家秘密的行政处分与刑事责任；" ++
      "第 79 条规定管理专利工作的部门不得参与推荐专利产品等经营活动及违反的后果；" ++
      "第 80 条规定专利管理相关国家机关工作人员玩忽职守、滥用职权、徇私舞弊的刑事责任与处分。"
    scopeNote :=
      "仅核验法定条件的逻辑组合；不判断是否对国家利益或者公共利益有重大意义、是否报经国务院批准、是否在批准范围内、是否及时通知、强制许可理由是否消除、使用费数额是否合理、是否泄露国家秘密以及是否构成犯罪等事实与定性问题。"
    assumptions :=
      ["各项事实均由外部核定；FactStatus 采用强 Kleene 三值逻辑，未定不视为否定；使用费仲裁、审批与刑事责任的具体判断不在本模型内。"]
    externalFacts :=
      ["是否属于国有企业事业单位的发明专利、是否对国家利益或者公共利益具有重大意义、是否报经国务院批准、是否在批准范围内、是否指定单位实施并按规定支付使用费、是否存在开放许可纠纷及是否协商不成、是否请求调解或者起诉、强制许可决定是否作出、是否通知专利权人并登记公告、是否根据理由规定范围时间、理由是否消除并不再发生、专利权人是否请求终止、是否经审查、是否支付合理使用费或者依条约处理、是否协商及是否达成协议、是否违反第 19 条并泄露国家秘密、是否构成犯罪、是否参与推荐专利产品等经营活动、情节是否严重、是否存在玩忽职守、滥用职权或者徇私舞弊及是否构成犯罪。"]
  } moduleJudgments

end CnLaw.Semantics.PatentPublicMeasures
