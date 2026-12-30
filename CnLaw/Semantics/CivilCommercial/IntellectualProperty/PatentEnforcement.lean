import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第 64 至 76 条：专利权保护范围与侵权救济

2020 年第四次修正，2021 年 6 月 1 日施行。
仅核验保护范围、侵权纠纷的处理路径、举证责任、现有技术抗辩、假冒专利处罚、
赔偿数额计算、诉前措施、诉讼时效与不视为侵权的法定情形；是否落入保护范围、
是否有证据、数额核定等均为外部核定的事实。

-/

namespace CnLaw.Semantics.PatentEnforcement

open CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Organization

@[legal_auxiliary "三值逻辑 Bool 转换引理，非法律判断"]
private theorem ofBool_established (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三值逻辑析取引理，非法律判断"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定引理，非法律判断"]
private theorem not_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_source] def statuteText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_003", "2021-06-01", 64, "1"⟩
  quotation := "发明或者实用新型专利权的保护范围以其权利要求的内容为准，说明书及附图可以用于解释权利要求的内容。"

/-- 第 64 条：保护范围以权利要求的内容或者图片、照片表示的外观设计为准。 -/
@[legal_model] structure ClaimScopeFacts where
  claimContentEstablished : FactStatus
  explanationExceedsClaims : FactStatus

@[legal_model] def claimScopeGovernedByClaims (f : ClaimScopeFacts) : FactStatus :=
  f.claimContentEstablished.and f.explanationExceedsClaims.not

theorem claim_scope_governed_by_claims_iff (f : ClaimScopeFacts) :
    claimScopeGovernedByClaims f = .established ↔
      f.claimContentEstablished = .established ∧ f.explanationExceedsClaims = .negated := by
  unfold claimScopeGovernedByClaims
  rw [FactStatus.and_eq_established_iff, not_established]

@[legal_model] structure DesignScopeFacts where
  picturedDesignEstablished : FactStatus
  explanationExceedsPictures : FactStatus

@[legal_model] def designScopeGovernedByPictures (f : DesignScopeFacts) : FactStatus :=
  f.picturedDesignEstablished.and f.explanationExceedsPictures.not

theorem design_scope_governed_by_pictures_iff (f : DesignScopeFacts) :
    designScopeGovernedByPictures f = .established ↔
      f.picturedDesignEstablished = .established ∧ f.explanationExceedsPictures = .negated := by
  unfold designScopeGovernedByPictures
  rw [FactStatus.and_eq_established_iff, not_established]

/-- 第 65 条：侵权纠纷的协商、起诉与行政处理，十五日起诉期限与强制执行。
    不愿协商或者协商不成，即打开起诉或者请求行政处理的途径；已走哪条途径另行记录。 -/
@[legal_model] structure InfringementDisputeFacts where
  unwillingToConsult : FactStatus
  consultationFailed : FactStatus
  lawsuitChosen : FactStatus
  departmentHandlingRequested : FactStatus

/-- 起诉或者请求行政处理的途径是否开放，取决于不愿协商或者协商不成。 -/
@[legal_model] def judicialOrAdministrativeRemedyAvailable
    (f : InfringementDisputeFacts) : FactStatus :=
  f.unwillingToConsult.or f.consultationFailed

/-- 已选择起诉或者请求行政处理，用于另行记录实际走过的途径。 -/
@[legal_model] def remedyPathTaken (f : InfringementDisputeFacts) : FactStatus :=
  f.lawsuitChosen.or f.departmentHandlingRequested

theorem judicial_or_administrative_remedy_available_iff
    (f : InfringementDisputeFacts) :
    judicialOrAdministrativeRemedyAvailable f = .established ↔
      f.unwillingToConsult = .established ∨ f.consultationFailed = .established := by
  unfold judicialOrAdministrativeRemedyAvailable
  rw [or_established]

theorem remedy_path_taken_iff (f : InfringementDisputeFacts) :
    remedyPathTaken f = .established ↔
      f.lawsuitChosen = .established ∨ f.departmentHandlingRequested = .established := by
  unfold remedyPathTaken
  rw [or_established]

@[legal_model] structure AdministrativeOrderFacts where
  infringementEstablished : FactStatus
  orderIssued : FactStatus
  daysSinceReceipt : Nat

@[legal_model] def administrativeLawsuitTimely (f : AdministrativeOrderFacts) : FactStatus :=
  f.infringementEstablished.and
    (f.orderIssued.and (FactStatus.ofBool (f.daysSinceReceipt ≤ 15)))

theorem administrative_lawsuit_timely_iff (f : AdministrativeOrderFacts) :
    administrativeLawsuitTimely f = .established ↔
      f.infringementEstablished = .established ∧ f.orderIssued = .established ∧
        f.daysSinceReceipt ≤ 15 := by
  simp [administrativeLawsuitTimely, FactStatus.and_eq_established_iff, ofBool_established]

@[legal_model] structure OrderEnforcementFacts where
  orderIssued : FactStatus
  daysSinceReceipt : Nat
  lawsuitFiled : FactStatus
  stoppedInfringement : FactStatus

@[legal_model] def compulsoryEnforcementAvailable (f : OrderEnforcementFacts) : FactStatus :=
  f.orderIssued.and ((FactStatus.ofBool (15 < f.daysSinceReceipt)).and
    (f.lawsuitFiled.not.and f.stoppedInfringement.not))

theorem compulsory_enforcement_available_iff (f : OrderEnforcementFacts) :
    compulsoryEnforcementAvailable f = .established ↔
      f.orderIssued = .established ∧ 15 < f.daysSinceReceipt ∧
        f.lawsuitFiled = .negated ∧ f.stoppedInfringement = .negated := by
  simp [compulsoryEnforcementAvailable, FactStatus.and_eq_established_iff,
    not_established, ofBool_established]

@[legal_model] structure DamagesMediationFacts where
  departmentHandling : FactStatus
  partyRequestsMediation : FactStatus
  mediationFailed : FactStatus

@[legal_model] def damagesMediationAvailable (f : DamagesMediationFacts) : FactStatus :=
  f.departmentHandling.and f.partyRequestsMediation

@[legal_model] def civilLawsuitAfterFailedMediation (f : DamagesMediationFacts) : FactStatus :=
  (damagesMediationAvailable f).and f.mediationFailed

theorem damages_mediation_available_iff (f : DamagesMediationFacts) :
    damagesMediationAvailable f = .established ↔
      f.departmentHandling = .established ∧ f.partyRequestsMediation = .established := by
  unfold damagesMediationAvailable
  rw [FactStatus.and_eq_established_iff]

theorem civil_lawsuit_after_failed_mediation_iff (f : DamagesMediationFacts) :
    civilLawsuitAfterFailedMediation f = .established ↔
      (f.departmentHandling = .established ∧ f.partyRequestsMediation = .established) ∧
        f.mediationFailed = .established := by
  unfold civilLawsuitAfterFailedMediation
  rw [FactStatus.and_eq_established_iff, damages_mediation_available_iff]

/-- 第 66 条：新产品制造方法专利的举证责任倒置与专利权评价报告。 -/
@[legal_model] structure BurdenShiftFacts where
  newProductManufacturingMethodPatent : FactStatus
  producesSameProduct : FactStatus
  providesDifferentMethodProof : FactStatus

@[legal_model] def methodBurdenOnManufacturer (f : BurdenShiftFacts) : FactStatus :=
  f.newProductManufacturingMethodPatent.and f.producesSameProduct

@[legal_model] def methodBurdenDischarged (f : BurdenShiftFacts) : FactStatus :=
  (methodBurdenOnManufacturer f).and f.providesDifferentMethodProof

theorem method_burden_on_manufacturer_iff (f : BurdenShiftFacts) :
    methodBurdenOnManufacturer f = .established ↔
      f.newProductManufacturingMethodPatent = .established ∧
        f.producesSameProduct = .established := by
  unfold methodBurdenOnManufacturer
  rw [FactStatus.and_eq_established_iff]

theorem method_burden_discharged_iff (f : BurdenShiftFacts) :
    methodBurdenDischarged f = .established ↔
      (f.newProductManufacturingMethodPatent = .established ∧
        f.producesSameProduct = .established) ∧
        f.providesDifferentMethodProof = .established := by
  unfold methodBurdenDischarged
  rw [FactStatus.and_eq_established_iff, method_burden_on_manufacturer_iff]

@[legal_model] structure EvaluationReportFacts where
  utilityModelOrDesignPatent : FactStatus
  reportMadeByAuthority : FactStatus
  submitted : FactStatus

@[legal_model] def evaluationReportEvidence (f : EvaluationReportFacts) : FactStatus :=
  f.utilityModelOrDesignPatent.and (f.reportMadeByAuthority.and f.submitted)

theorem evaluation_report_evidence_iff (f : EvaluationReportFacts) :
    evaluationReportEvidence f = .established ↔
      f.utilityModelOrDesignPatent = .established ∧ f.reportMadeByAuthority = .established ∧
        f.submitted = .established := by
  unfold evaluationReportEvidence
  simp [FactStatus.and_eq_established_iff]

/-- 第 67 条：被控侵权人举证的现有技术或者现有设计抗辩。 -/
@[legal_model] structure PriorArtDefenseFacts where
  evidenceSubmittedByAccused : FactStatus
  belongsToPriorArtOrDesign : FactStatus

@[legal_model] def priorArtDefenseEstablished (f : PriorArtDefenseFacts) : FactStatus :=
  f.evidenceSubmittedByAccused.and f.belongsToPriorArtOrDesign

@[legal_model] def patentInfringementNotConstituted (f : PriorArtDefenseFacts) : FactStatus :=
  priorArtDefenseEstablished f

theorem prior_art_defense_established_iff (f : PriorArtDefenseFacts) :
    priorArtDefenseEstablished f = .established ↔
      f.evidenceSubmittedByAccused = .established ∧
        f.belongsToPriorArtOrDesign = .established := by
  unfold priorArtDefenseEstablished
  rw [FactStatus.and_eq_established_iff]

theorem infringement_not_constituted_iff (f : PriorArtDefenseFacts) :
    patentInfringementNotConstituted f = .established ↔
      f.evidenceSubmittedByAccused = .established ∧
        f.belongsToPriorArtOrDesign = .established := by
  unfold patentInfringementNotConstituted
  rw [prior_art_defense_established_iff]

/-- 第 68 条：假冒专利的罚款上限（违法所得五倍，或者二十五万元）与刑事责任。 -/
@[legal_model] def counterfeitFineCap (illegalIncome : Nat) : Nat :=
  if illegalIncome ≤ 50000 then 250000 else 5 * illegalIncome

@[legal_model] def counterfeitFinePermitted (illegalIncome fine : Nat) : FactStatus :=
  FactStatus.ofBool (fine ≤ counterfeitFineCap illegalIncome)

theorem counterfeit_fine_cap_low_income (illegalIncome : Nat) (h : illegalIncome ≤ 50000) :
    counterfeitFineCap illegalIncome = 250000 := by
  unfold counterfeitFineCap
  rw [ite_eq_left h]

theorem counterfeit_fine_cap_high_income (illegalIncome : Nat) (h : 50000 < illegalIncome) :
    counterfeitFineCap illegalIncome = 5 * illegalIncome := by
  unfold counterfeitFineCap
  rw [ite_eq_right (Nat.not_le.mpr h)]

theorem counterfeit_fine_permitted_iff (illegalIncome fine : Nat) :
    counterfeitFinePermitted illegalIncome fine = .established ↔
      fine ≤ counterfeitFineCap illegalIncome := by
  unfold counterfeitFinePermitted
  rw [ofBool_established]
  simp

theorem counterfeit_fine_zero_income_max :
    counterfeitFinePermitted 0 250000 = .established := by
  unfold counterfeitFinePermitted counterfeitFineCap
  decide

theorem counterfeit_fine_one_above_cap (illegalIncome : Nat) (h : illegalIncome ≤ 50000) :
    counterfeitFinePermitted illegalIncome 250001 = .negated := by
  unfold counterfeitFinePermitted
  rw [counterfeit_fine_cap_low_income illegalIncome h]
  decide

@[legal_model] structure CounterfeitLiabilityFacts where
  counterfeiting : FactStatus
  crimeConstituted : FactStatus

@[legal_model] def counterfeitCriminalLiability (f : CounterfeitLiabilityFacts) : FactStatus :=
  f.counterfeiting.and f.crimeConstituted

theorem counterfeit_criminal_liability_iff (f : CounterfeitLiabilityFacts) :
    counterfeitCriminalLiability f = .established ↔
      f.counterfeiting = .established ∧ f.crimeConstituted = .established := by
  unfold counterfeitCriminalLiability
  rw [FactStatus.and_eq_established_iff]

/-- 第 69 条：查处假冒专利的五项措施，以及处理侵权纠纷时可采取的措施与协助义务。 -/
@[legal_model] structure InspectionMeasureFacts where
  inquireParties : FactStatus
  onSiteInspection : FactStatus
  inspectAndCopyMaterials : FactStatus
  inspectProducts : FactStatus
  sealOrSeize : FactStatus

@[legal_model] def counterfeitInspectionAuthority (f : InspectionMeasureFacts) : FactStatus :=
  f.inquireParties.or (f.onSiteInspection.or (f.inspectAndCopyMaterials.or
    (f.inspectProducts.or f.sealOrSeize)))

@[legal_model] def infringementHandlingAuthority (f : InspectionMeasureFacts) : FactStatus :=
  f.inquireParties.or (f.onSiteInspection.or f.inspectProducts)

theorem counterfeit_inspection_authority_iff (f : InspectionMeasureFacts) :
    counterfeitInspectionAuthority f = .established ↔
      f.inquireParties = .established ∨ f.onSiteInspection = .established ∨
        f.inspectAndCopyMaterials = .established ∨ f.inspectProducts = .established ∨
        f.sealOrSeize = .established := by
  unfold counterfeitInspectionAuthority
  simp [or_established]

theorem infringement_handling_authority_iff (f : InspectionMeasureFacts) :
    infringementHandlingAuthority f = .established ↔
      f.inquireParties = .established ∨ f.onSiteInspection = .established ∨
        f.inspectProducts = .established := by
  unfold infringementHandlingAuthority
  simp [or_established]

theorem infringement_handling_authority_negated_when_only_seal_or_copy
    (f : InspectionMeasureFacts) (h1 : f.inquireParties = .negated)
    (h2 : f.onSiteInspection = .negated) (h3 : f.inspectProducts = .negated) :
    infringementHandlingAuthority f = .negated := by
  unfold infringementHandlingAuthority
  rw [h1, h2, h3]
  rfl

@[legal_model] structure CooperationFacts where
  enforcementMeasure : FactStatus
  refusalOrObstruction : FactStatus

@[legal_model] def nonCooperation (f : CooperationFacts) : FactStatus :=
  f.enforcementMeasure.and f.refusalOrObstruction

theorem non_cooperation_iff (f : CooperationFacts) :
    nonCooperation f = .established ↔
      f.enforcementMeasure = .established ∧ f.refusalOrObstruction = .established := by
  unfold nonCooperation
  rw [FactStatus.and_eq_established_iff]

/-- 第 70 条：全国有重大影响侵权纠纷的处理、地方管辖、合并处理与跨区域请求上级。 -/
@[legal_model] structure NationalHandlingFacts where
  requestByRightsHolderOrInterestedParty : FactStatus
  nationwideMajorImpact : FactStatus

@[legal_model] def nationalAuthorityMayHandle (f : NationalHandlingFacts) : FactStatus :=
  f.requestByRightsHolderOrInterestedParty.and f.nationwideMajorImpact

theorem national_authority_may_handle_iff (f : NationalHandlingFacts) :
    nationalAuthorityMayHandle f = .established ↔
      f.requestByRightsHolderOrInterestedParty = .established ∧
        f.nationwideMajorImpact = .established := by
  unfold nationalAuthorityMayHandle
  rw [FactStatus.and_eq_established_iff]

@[legal_model] structure LocalHandlingFacts where
  requestByRightsHolderOrInterestedParty : FactStatus
  withinAdministrativeRegion : FactStatus
  samePatentCases : FactStatus
  crossRegion : FactStatus

@[legal_model] def localAuthorityMayHandle (f : LocalHandlingFacts) : FactStatus :=
  f.requestByRightsHolderOrInterestedParty.and f.withinAdministrativeRegion

@[legal_model] def localConsolidationPermitted (f : LocalHandlingFacts) : FactStatus :=
  f.requestByRightsHolderOrInterestedParty.and
    (f.withinAdministrativeRegion.and f.samePatentCases)

@[legal_model] def superiorHandlingRequestAvailable (f : LocalHandlingFacts) : FactStatus :=
  f.requestByRightsHolderOrInterestedParty.and
    (f.withinAdministrativeRegion.and f.crossRegion)

theorem local_authority_may_handle_iff (f : LocalHandlingFacts) :
    localAuthorityMayHandle f = .established ↔
      f.requestByRightsHolderOrInterestedParty = .established ∧
        f.withinAdministrativeRegion = .established := by
  unfold localAuthorityMayHandle
  rw [FactStatus.and_eq_established_iff]

theorem local_consolidation_permitted_iff (f : LocalHandlingFacts) :
    localConsolidationPermitted f = .established ↔
      f.requestByRightsHolderOrInterestedParty = .established ∧
        f.withinAdministrativeRegion = .established ∧ f.samePatentCases = .established := by
  unfold localConsolidationPermitted
  simp [FactStatus.and_eq_established_iff]

theorem superior_handling_request_available_iff (f : LocalHandlingFacts) :
    superiorHandlingRequestAvailable f = .established ↔
      f.requestByRightsHolderOrInterestedParty = .established ∧
        f.withinAdministrativeRegion = .established ∧ f.crossRegion = .established := by
  unfold superiorHandlingRequestAvailable
  simp [FactStatus.and_eq_established_iff]

/-- 第 71 条：赔偿数额的确定顺序、惩罚性赔偿、法定赔偿、合理开支与举证妨碍。 -/
@[legal_model] structure DamagesBasisFacts where
  actualLossDetermined : FactStatus
  infringerProfitDetermined : FactStatus
  reasonableRoyaltyDetermined : FactStatus

@[legal_model] def lossOrProfitBasisAvailable (f : DamagesBasisFacts) : FactStatus :=
  f.actualLossDetermined.or f.infringerProfitDetermined

@[legal_model] def royaltyBasisAvailable (f : DamagesBasisFacts) : FactStatus :=
  (lossOrProfitBasisAvailable f).not.and f.reasonableRoyaltyDetermined

@[legal_model] def statutoryDamagesBasisApplies (f : DamagesBasisFacts) : FactStatus :=
  (lossOrProfitBasisAvailable f).not.and f.reasonableRoyaltyDetermined.not

theorem loss_or_profit_basis_available_iff (f : DamagesBasisFacts) :
    lossOrProfitBasisAvailable f = .established ↔
      f.actualLossDetermined = .established ∨ f.infringerProfitDetermined = .established := by
  unfold lossOrProfitBasisAvailable
  rw [or_established]

theorem royalty_basis_available_iff (f : DamagesBasisFacts) :
    royaltyBasisAvailable f = .established ↔
      lossOrProfitBasisAvailable f = .negated ∧
        f.reasonableRoyaltyDetermined = .established := by
  unfold royaltyBasisAvailable
  rw [FactStatus.and_eq_established_iff, not_established]

theorem statutory_damages_basis_applies_iff (f : DamagesBasisFacts) :
    statutoryDamagesBasisApplies f = .established ↔
      lossOrProfitBasisAvailable f = .negated ∧
        f.reasonableRoyaltyDetermined = .negated := by
  unfold statutoryDamagesBasisApplies
  simp [FactStatus.and_eq_established_iff, not_established]

@[legal_model] structure PunitiveDamagesFacts where
  willfulInfringement : FactStatus
  seriousCircumstances : FactStatus
  baseAmount : Nat

@[legal_model] def punitiveDamagesPermitted (f : PunitiveDamagesFacts) (award : Nat) : FactStatus :=
  f.willfulInfringement.and (f.seriousCircumstances.and
    (FactStatus.ofBool (f.baseAmount ≤ award && award ≤ 5 * f.baseAmount)))

theorem punitive_damages_permitted_iff (f : PunitiveDamagesFacts) (award : Nat) :
    punitiveDamagesPermitted f award = .established ↔
      f.willfulInfringement = .established ∧ f.seriousCircumstances = .established ∧
        f.baseAmount ≤ award ∧ award ≤ 5 * f.baseAmount := by
  unfold punitiveDamagesPermitted
  simp [FactStatus.and_eq_established_iff, ofBool_established]

@[legal_model] def statutoryDamagesPermitted (award : Nat) : FactStatus :=
  FactStatus.ofBool (30000 ≤ award && award ≤ 5000000)

theorem statutory_damages_permitted_iff (award : Nat) :
    statutoryDamagesPermitted award = .established ↔
      30000 ≤ award ∧ award ≤ 5000000 := by
  unfold statutoryDamagesPermitted
  simp [ofBool_established]

theorem statutory_damages_min_included :
    statutoryDamagesPermitted 30000 = .established := by
  unfold statutoryDamagesPermitted
  decide

theorem statutory_damages_max_included :
    statutoryDamagesPermitted 5000000 = .established := by
  unfold statutoryDamagesPermitted
  decide

theorem statutory_damages_below_min :
    statutoryDamagesPermitted 29999 = .negated := by
  unfold statutoryDamagesPermitted
  decide

theorem statutory_damages_above_max :
    statutoryDamagesPermitted 5000001 = .negated := by
  unfold statutoryDamagesPermitted
  decide

@[legal_model] structure DamagesEvidenceFacts where
  rightsHolderEndeavoredToProve : FactStatus
  booksManipulatedByInfringer : FactStatus
  courtOrderedProduction : FactStatus
  infringerRefusedOrProvidedFalse : FactStatus

@[legal_model] def courtMayAdoptRightsHolderClaim (f : DamagesEvidenceFacts) : FactStatus :=
  f.rightsHolderEndeavoredToProve.and (f.booksManipulatedByInfringer.and
    (f.courtOrderedProduction.and f.infringerRefusedOrProvidedFalse))

theorem court_may_adopt_rights_holder_claim_iff (f : DamagesEvidenceFacts) :
    courtMayAdoptRightsHolderClaim f = .established ↔
      f.rightsHolderEndeavoredToProve = .established ∧
        f.booksManipulatedByInfringer = .established ∧
        f.courtOrderedProduction = .established ∧
        f.infringerRefusedOrProvidedFalse = .established := by
  unfold courtMayAdoptRightsHolderClaim
  simp [FactStatus.and_eq_established_iff]

/-- 第 72 条：诉前行为保全。 -/
@[legal_model] structure PreLitigationInjunctionFacts where
  evidenceOfOngoingOrImminentInfringement : FactStatus
  irreparableHarmWithoutTimelyStoppage : FactStatus

@[legal_model] def preLitigationInjunctionAvailable
    (f : PreLitigationInjunctionFacts) : FactStatus :=
  f.evidenceOfOngoingOrImminentInfringement.and f.irreparableHarmWithoutTimelyStoppage

theorem pre_litigation_injunction_available_iff (f : PreLitigationInjunctionFacts) :
    preLitigationInjunctionAvailable f = .established ↔
      f.evidenceOfOngoingOrImminentInfringement = .established ∧
        f.irreparableHarmWithoutTimelyStoppage = .established := by
  unfold preLitigationInjunctionAvailable
  rw [FactStatus.and_eq_established_iff]

/-- 第 73 条：诉前证据保全。 -/
@[legal_model] structure PreLitigationEvidencePreservationFacts where
  evidenceMayBeLostOrHardToObtain : FactStatus
  beforeLawsuit : FactStatus

@[legal_model] def preLitigationEvidencePreservationAvailable
    (f : PreLitigationEvidencePreservationFacts) : FactStatus :=
  f.evidenceMayBeLostOrHardToObtain.and f.beforeLawsuit

theorem pre_litigation_evidence_preservation_available_iff
    (f : PreLitigationEvidencePreservationFacts) :
    preLitigationEvidencePreservationAvailable f = .established ↔
      f.evidenceMayBeLostOrHardToObtain = .established ∧ f.beforeLawsuit = .established := by
  unfold preLitigationEvidencePreservationAvailable
  rw [FactStatus.and_eq_established_iff]

/-- 第 74 条：侵犯专利权的三年诉讼时效及临时保护使用费的诉讼时效起算。
    最终期限为已核定并扣除中止、中断与顺延后的届满日（公历序数日），
    模型以主张日与最终期限比较，不再以经过的整年数判定。 -/
@[legal_model] structure InfringementLimitationFacts where
  knowsInfringementAndInfringer : FactStatus
  claimDate : Nat
  finalDeadline : Nat

@[legal_model] def infringementLimitationTimely (f : InfringementLimitationFacts) : FactStatus :=
  f.knowsInfringementAndInfringer.and (FactStatus.ofBool (f.claimDate ≤ f.finalDeadline))

theorem infringement_limitation_timely_iff (f : InfringementLimitationFacts) :
    infringementLimitationTimely f = .established ↔
      f.knowsInfringementAndInfringer = .established ∧ f.claimDate ≤ f.finalDeadline := by
  simp [infringementLimitationTimely, FactStatus.and_eq_established_iff, ofBool_established]

theorem infringement_limitation_after_deadline (f : InfringementLimitationFacts)
    (h : f.finalDeadline < f.claimDate) : infringementLimitationTimely f = .negated := by
  unfold infringementLimitationTimely
  have hb : FactStatus.ofBool (f.claimDate ≤ f.finalDeadline) = .negated := by
    simp [FactStatus.ofBool, Nat.not_le.mpr h]
  rw [hb]
  cases f.knowsInfringementAndInfringer <;> rfl

/-- 第 74 条第 1 款起算下：主张日恰为核定最终届满日，时效是否显著取决于知悉事实。 -/
theorem infringement_limitation_on_deadline (f : InfringementLimitationFacts)
    (h : f.claimDate = f.finalDeadline) :
    infringementLimitationTimely f = f.knowsInfringementAndInfringer := by
  unfold infringementLimitationTimely
  simp [h]
  cases f.knowsInfringementAndInfringer <;> rfl

/-- 第 74 条第 1 款起算下：届满次日提出主张，时效不成立。 -/
theorem infringement_limitation_day_after_deadline (f : InfringementLimitationFacts)
    (h : f.claimDate = f.finalDeadline + 1) :
    infringementLimitationTimely f = .negated := by
  apply infringement_limitation_after_deadline
  rw [h]
  exact Nat.lt_succ_self _

@[legal_model] structure ProvisionalFeeLimitationFacts where
  knowsUse : FactStatus
  knewBeforeGrant : Bool
  claimDate : Nat
  deadlineFromKnowledge : Nat
  deadlineFromGrant : Nat

/-- 临时保护使用费时效的最终期限：授权前已知悉的以授权日起算，否则以知悉日起算。 -/
@[legal_model] def provisionalFeeFinalDeadline (f : ProvisionalFeeLimitationFacts) : Nat :=
  if f.knewBeforeGrant then f.deadlineFromGrant else f.deadlineFromKnowledge

@[legal_model] def provisionalFeeLimitationTimely
    (f : ProvisionalFeeLimitationFacts) : FactStatus :=
  f.knowsUse.and (FactStatus.ofBool (f.claimDate ≤ provisionalFeeFinalDeadline f))

theorem provisional_fee_limitation_timely_iff (f : ProvisionalFeeLimitationFacts) :
    provisionalFeeLimitationTimely f = .established ↔
      f.knowsUse = .established ∧ f.claimDate ≤ provisionalFeeFinalDeadline f := by
  simp [provisionalFeeLimitationTimely, FactStatus.and_eq_established_iff, ofBool_established]

theorem provisional_fee_limitation_runs_from_grant (f : ProvisionalFeeLimitationFacts)
    (h : f.knewBeforeGrant = true) :
    provisionalFeeLimitationTimely f =
      f.knowsUse.and (FactStatus.ofBool (f.claimDate ≤ f.deadlineFromGrant)) := by
  unfold provisionalFeeLimitationTimely provisionalFeeFinalDeadline
  simp [h]

theorem provisional_fee_limitation_runs_from_knowledge (f : ProvisionalFeeLimitationFacts)
    (h : f.knewBeforeGrant = false) :
    provisionalFeeLimitationTimely f =
      f.knowsUse.and (FactStatus.ofBool (f.claimDate ≤ f.deadlineFromKnowledge)) := by
  unfold provisionalFeeLimitationTimely provisionalFeeFinalDeadline
  simp [h]

/-- 授权日起算：届满日当日主张，时效取决于知悉事实。 -/
theorem provisional_fee_limitation_on_deadline_from_grant
    (f : ProvisionalFeeLimitationFacts) (h : f.knewBeforeGrant = true)
    (hd : f.claimDate = f.deadlineFromGrant) :
    provisionalFeeLimitationTimely f = f.knowsUse := by
  rw [provisional_fee_limitation_runs_from_grant f h]
  simp [hd]
  cases f.knowsUse <;> rfl

/-- 授权日起算：届满次日主张，时效不成立。 -/
theorem provisional_fee_limitation_day_after_deadline_from_grant
    (f : ProvisionalFeeLimitationFacts) (h : f.knewBeforeGrant = true)
    (hd : f.claimDate = f.deadlineFromGrant + 1) :
    provisionalFeeLimitationTimely f = .negated := by
  rw [provisional_fee_limitation_runs_from_grant f h]
  have hb : FactStatus.ofBool (f.claimDate ≤ f.deadlineFromGrant) = .negated := by
    rw [hd]
    simp [FactStatus.ofBool, Nat.not_le.mpr (Nat.lt_succ_self f.deadlineFromGrant)]
  rw [hb]
  cases f.knowsUse <;> rfl

/-- 知悉日起算：届满日当日主张，时效取决于知悉事实。 -/
theorem provisional_fee_limitation_on_deadline_from_knowledge
    (f : ProvisionalFeeLimitationFacts) (h : f.knewBeforeGrant = false)
    (hd : f.claimDate = f.deadlineFromKnowledge) :
    provisionalFeeLimitationTimely f = f.knowsUse := by
  rw [provisional_fee_limitation_runs_from_knowledge f h]
  simp [hd]
  cases f.knowsUse <;> rfl

/-- 知悉日起算：届满次日主张，时效不成立。 -/
theorem provisional_fee_limitation_day_after_deadline_from_knowledge
    (f : ProvisionalFeeLimitationFacts) (h : f.knewBeforeGrant = false)
    (hd : f.claimDate = f.deadlineFromKnowledge + 1) :
    provisionalFeeLimitationTimely f = .negated := by
  rw [provisional_fee_limitation_runs_from_knowledge f h]
  have hb : FactStatus.ofBool (f.claimDate ≤ f.deadlineFromKnowledge) = .negated := by
    rw [hd]
    simp [FactStatus.ofBool, Nat.not_le.mpr (Nat.lt_succ_self f.deadlineFromKnowledge)]
  rw [hb]
  cases f.knowsUse <;> rfl

/-- 第 75 条：不视为侵犯专利权的五项法定情形，以及先用权与行政审批例外。 -/
@[legal_model] structure EnumeratedNonInfringementFacts where
  exhaustedAfterAuthorizedSale : FactStatus
  priorUseWithinOriginalScope : FactStatus
  temporaryTransitTreatyOrReciprocity : FactStatus
  scientificResearchAndExperiment : FactStatus
  approvalRelatedUse : FactStatus

@[legal_model] def enumeratedNonInfringement
    (f : EnumeratedNonInfringementFacts) : FactStatus :=
  f.exhaustedAfterAuthorizedSale.or (f.priorUseWithinOriginalScope.or
    (f.temporaryTransitTreatyOrReciprocity.or
      (f.scientificResearchAndExperiment.or f.approvalRelatedUse)))

theorem enumerated_non_infringement_iff (f : EnumeratedNonInfringementFacts) :
    enumeratedNonInfringement f = .established ↔
      f.exhaustedAfterAuthorizedSale = .established ∨
        f.priorUseWithinOriginalScope = .established ∨
        f.temporaryTransitTreatyOrReciprocity = .established ∨
        f.scientificResearchAndExperiment = .established ∨
        f.approvalRelatedUse = .established := by
  unfold enumeratedNonInfringement
  simp [or_established]

@[legal_model] structure PriorUseFacts where
  madeOrUsedBeforeFiling : FactStatus
  preparedNecessaryMeansBeforeFiling : FactStatus
  onlyWithinOriginalScopeAfterward : FactStatus

@[legal_model] def priorUseDefense (f : PriorUseFacts) : FactStatus :=
  (f.madeOrUsedBeforeFiling.or f.preparedNecessaryMeansBeforeFiling).and
    f.onlyWithinOriginalScopeAfterward

theorem prior_use_defense_iff (f : PriorUseFacts) :
    priorUseDefense f = .established ↔
      (f.madeOrUsedBeforeFiling = .established ∨
        f.preparedNecessaryMeansBeforeFiling = .established) ∧
        f.onlyWithinOriginalScopeAfterward = .established := by
  unfold priorUseDefense
  rw [FactStatus.and_eq_established_iff, or_established]

theorem prior_use_defense_outside_original_scope (f : PriorUseFacts)
    (h : f.onlyWithinOriginalScopeAfterward = .negated) : priorUseDefense f = .negated := by
  unfold priorUseDefense
  rw [h]
  cases f.madeOrUsedBeforeFiling <;> cases f.preparedNecessaryMeansBeforeFiling <;> rfl

@[legal_model] structure ApprovalExemptionFacts where
  forAdministrativeApprovalInformation : FactStatus
  manufacturingUsingImporting : FactStatus
  exclusivelyForApprovedDrugOrDevice : FactStatus

@[legal_model] def approvalExemption (f : ApprovalExemptionFacts) : FactStatus :=
  f.forAdministrativeApprovalInformation.and
    (f.manufacturingUsingImporting.and f.exclusivelyForApprovedDrugOrDevice)

theorem approval_exemption_iff (f : ApprovalExemptionFacts) :
    approvalExemption f = .established ↔
      f.forAdministrativeApprovalInformation = .established ∧
        f.manufacturingUsingImporting = .established ∧
        f.exclusivelyForApprovedDrugOrDevice = .established := by
  unfold approvalExemption
  simp [FactStatus.and_eq_established_iff]

/-- 第 76 条：药品上市审评审批中的专利纠纷解决机制。 -/
@[legal_model] structure DrugLinkDeclaratoryFacts where
  marketingApprovalApplication : FactStatus
  patentDisputeArisingFromApplication : FactStatus
  requestedCourtJudgment : FactStatus

@[legal_model] def drugLinkDeclaratoryJudgmentAvailable
    (f : DrugLinkDeclaratoryFacts) : FactStatus :=
  f.marketingApprovalApplication.and
    (f.patentDisputeArisingFromApplication.and f.requestedCourtJudgment)

theorem drug_link_declaratory_judgment_available_iff (f : DrugLinkDeclaratoryFacts) :
    drugLinkDeclaratoryJudgmentAvailable f = .established ↔
      f.marketingApprovalApplication = .established ∧
        f.patentDisputeArisingFromApplication = .established ∧
        f.requestedCourtJudgment = .established := by
  unfold drugLinkDeclaratoryJudgmentAvailable
  simp [FactStatus.and_eq_established_iff]

@[legal_model] structure DrugApprovalSuspensionFacts where
  effectiveCourtJudgment : FactStatus
  withinPrescribedPeriod : FactStatus

@[legal_model] def drugApprovalSuspensionPermitted
    (f : DrugApprovalSuspensionFacts) : FactStatus :=
  f.effectiveCourtJudgment.and f.withinPrescribedPeriod

theorem drug_approval_suspension_permitted_iff (f : DrugApprovalSuspensionFacts) :
    drugApprovalSuspensionPermitted f = .established ↔
      f.effectiveCourtJudgment = .established ∧ f.withinPrescribedPeriod = .established := by
  unfold drugApprovalSuspensionPermitted
  rw [FactStatus.and_eq_established_iff]

@[legal_model] structure DrugAdministrativeAdjudicationFacts where
  marketingApprovalApplication : FactStatus
  patentDisputeArisingFromApplication : FactStatus
  requestedAdministrativeAdjudication : FactStatus

@[legal_model] def drugAdministrativeAdjudicationAvailable
    (f : DrugAdministrativeAdjudicationFacts) : FactStatus :=
  f.marketingApprovalApplication.and
    (f.patentDisputeArisingFromApplication.and f.requestedAdministrativeAdjudication)

theorem drug_administrative_adjudication_available_iff
    (f : DrugAdministrativeAdjudicationFacts) :
    drugAdministrativeAdjudicationAvailable f = .established ↔
      f.marketingApprovalApplication = .established ∧
        f.patentDisputeArisingFromApplication = .established ∧
        f.requestedAdministrativeAdjudication = .established := by
  unfold drugAdministrativeAdjudicationAvailable
  simp [FactStatus.and_eq_established_iff]

@[legal_model] structure ModuleJudgments where
  claimScopeGovernedByClaims : ClaimScopeFacts → FactStatus
  designScopeGovernedByPictures : DesignScopeFacts → FactStatus
  judicialOrAdministrativeRemedyAvailable : InfringementDisputeFacts → FactStatus
  remedyPathTaken : InfringementDisputeFacts → FactStatus
  administrativeLawsuitTimely : AdministrativeOrderFacts → FactStatus
  compulsoryEnforcementAvailable : OrderEnforcementFacts → FactStatus
  damagesMediationAvailable : DamagesMediationFacts → FactStatus
  civilLawsuitAfterFailedMediation : DamagesMediationFacts → FactStatus
  methodBurdenOnManufacturer : BurdenShiftFacts → FactStatus
  methodBurdenDischarged : BurdenShiftFacts → FactStatus
  evaluationReportEvidence : EvaluationReportFacts → FactStatus
  priorArtDefenseEstablished : PriorArtDefenseFacts → FactStatus
  patentInfringementNotConstituted : PriorArtDefenseFacts → FactStatus
  counterfeitInspectionAuthority : InspectionMeasureFacts → FactStatus
  infringementHandlingAuthority : InspectionMeasureFacts → FactStatus
  counterfeitFinePermitted : Nat → Nat → FactStatus
  counterfeitCriminalLiability : CounterfeitLiabilityFacts → FactStatus
  nonCooperation : CooperationFacts → FactStatus
  nationalAuthorityMayHandle : NationalHandlingFacts → FactStatus
  localAuthorityMayHandle : LocalHandlingFacts → FactStatus
  localConsolidationPermitted : LocalHandlingFacts → FactStatus
  superiorHandlingRequestAvailable : LocalHandlingFacts → FactStatus
  lossOrProfitBasisAvailable : DamagesBasisFacts → FactStatus
  royaltyBasisAvailable : DamagesBasisFacts → FactStatus
  statutoryDamagesBasisApplies : DamagesBasisFacts → FactStatus
  punitiveDamagesPermitted : PunitiveDamagesFacts → Nat → FactStatus
  statutoryDamagesPermitted : Nat → FactStatus
  courtMayAdoptRightsHolderClaim : DamagesEvidenceFacts → FactStatus
  preLitigationInjunctionAvailable : PreLitigationInjunctionFacts → FactStatus
  preLitigationEvidencePreservationAvailable :
    PreLitigationEvidencePreservationFacts → FactStatus
  infringementLimitationTimely : InfringementLimitationFacts → FactStatus
  provisionalFeeLimitationTimely : ProvisionalFeeLimitationFacts → FactStatus
  enumeratedNonInfringement : EnumeratedNonInfringementFacts → FactStatus
  priorUseDefense : PriorUseFacts → FactStatus
  approvalExemption : ApprovalExemptionFacts → FactStatus
  drugLinkDeclaratoryJudgmentAvailable : DrugLinkDeclaratoryFacts → FactStatus
  drugApprovalSuspensionPermitted : DrugApprovalSuspensionFacts → FactStatus
  drugAdministrativeAdjudicationAvailable : DrugAdministrativeAdjudicationFacts → FactStatus

@[legal_model] def moduleJudgments : ModuleJudgments :=
  ⟨claimScopeGovernedByClaims, designScopeGovernedByPictures,
    judicialOrAdministrativeRemedyAvailable, remedyPathTaken, administrativeLawsuitTimely,
    compulsoryEnforcementAvailable, damagesMediationAvailable, civilLawsuitAfterFailedMediation,
    methodBurdenOnManufacturer, methodBurdenDischarged, evaluationReportEvidence,
    priorArtDefenseEstablished, patentInfringementNotConstituted,
    counterfeitInspectionAuthority, infringementHandlingAuthority, counterfeitFinePermitted,
    counterfeitCriminalLiability, nonCooperation, nationalAuthorityMayHandle,
    localAuthorityMayHandle, localConsolidationPermitted, superiorHandlingRequestAvailable,
    lossOrProfitBasisAvailable, royaltyBasisAvailable, statutoryDamagesBasisApplies,
    punitiveDamagesPermitted, statutoryDamagesPermitted, courtMayAdoptRightsHolderClaim,
    preLitigationInjunctionAvailable, preLitigationEvidencePreservationAvailable,
    infringementLimitationTimely, provisionalFeeLimitationTimely,
    enumeratedNonInfringement, priorUseDefense, approvalExemption,
    drugLinkDeclaratoryJudgmentAvailable, drugApprovalSuspensionPermitted,
    drugAdministrativeAdjudicationAvailable⟩

@[legal_model] def statuteModel : LegalModel ModuleJudgments :=
  LegalModel.mk {
    source := statuteText
    methods := [.literal, .systematic]
    supporting := [
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 64, "2"⟩,
        "外观设计专利权的保护范围以表示在图片或者照片中的该产品的外观设计为准，简要说明可以用于解释图片或者照片所表示的该产品的外观设计。"⟩,
        .relatedProvision, "第 64 条第 2 款规定外观设计专利权的保护范围。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 65, "1"⟩,
        "未经专利权人许可，实施其专利，即侵犯其专利权，引起纠纷的，由当事人协商解决；不愿协商或者协商不成的，专利权人或者利害关系人可以向人民法院起诉，也可以请求管理专利工作的部门处理。管理专利工作的部门处理时，认定侵权行为成立的，可以责令侵权人立即停止侵权行为，当事人不服的，可以自收到处理通知之日起十五日内依照《中华人民共和国行政诉讼法》向人民法院起诉；侵权人期满不起诉又不停止侵权行为的，管理专利工作的部门可以申请人民法院强制执行。进行处理的管理专利工作的部门应当事人的请求，可以就侵犯专利权的赔偿数额进行调解；调解不成的，当事人可以依照《中华人民共和国民事诉讼法》向人民法院起诉。"⟩,
        .relatedProvision, "第 65 条规定侵权纠纷的协商、起诉、行政处理、十五日起诉期限、强制执行与赔偿调解。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 66, "1"⟩,
        "专利侵权纠纷涉及新产品制造方法的发明专利的，制造同样产品的单位或者个人应当提供其产品制造方法不同于专利方法的证明。"⟩,
        .relatedProvision, "第 66 条第 1 款规定新产品制造方法专利的举证责任倒置。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 66, "2"⟩,
        "专利侵权纠纷涉及实用新型专利或者外观设计专利的，人民法院或者管理专利工作的部门可以要求专利权人或者利害关系人出具由国务院专利行政部门对相关实用新型或者外观设计进行检索、分析和评价后作出的专利权评价报告，作为审理、处理专利侵权纠纷的证据；专利权人、利害关系人或者被控侵权人也可以主动出具专利权评价报告。"⟩,
        .relatedProvision, "第 66 条第 2 款规定专利权评价报告。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 67, "1"⟩,
        "在专利侵权纠纷中，被控侵权人有证据证明其实施的技术或者设计属于现有技术或者现有设计的，不构成侵犯专利权。"⟩,
        .relatedProvision, "第 67 条规定现有技术或者现有设计抗辩。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 68, "1"⟩,
        "假冒专利的，除依法承担民事责任外，由负责专利执法的部门责令改正并予公告，没收违法所得，可以处违法所得五倍以下的罚款；没有违法所得或者违法所得在五万元以下的，可以处二十五万元以下的罚款；构成犯罪的，依法追究刑事责任。"⟩,
        .relatedProvision, "第 68 条规定假冒专利的行政处罚与刑事责任。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 69, "1"⟩,
        "负责专利执法的部门根据已经取得的证据，对涉嫌假冒专利行为进行查处时，有权采取下列措施：\n（一）询问有关当事人，调查与涉嫌违法行为有关的情况；\n（二）对当事人涉嫌违法行为的场所实施现场检查；\n（三）查阅、复制与涉嫌违法行为有关的合同、发票、账簿以及其他有关资料；\n（四）检查与涉嫌违法行为有关的产品；\n（五）对有证据证明是假冒专利的产品，可以查封或者扣押。"⟩,
        .relatedProvision, "第 69 条第 1 款规定查处假冒专利行为的五项措施。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 69, "2"⟩,
        "管理专利工作的部门应专利权人或者利害关系人的请求处理专利侵权纠纷时，可以采取前款第（一）项、第（二）项、第（四）项所列措施。"⟩,
        .relatedProvision, "第 69 条第 2 款规定处理侵权纠纷时可采取的措施范围。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 69, "3"⟩,
        "负责专利执法的部门、管理专利工作的部门依法行使前两款规定的职权时，当事人应当予以协助、配合，不得拒绝、阻挠。"⟩,
        .relatedProvision, "第 69 条第 3 款规定当事人的协助、配合义务。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 70, "1"⟩,
        "国务院专利行政部门可以应专利权人或者利害关系人的请求处理在全国有重大影响的专利侵权纠纷。"⟩,
        .relatedProvision, "第 70 条第 1 款规定国务院专利行政部门处理全国重大影响侵权纠纷。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 70, "2"⟩,
        "地方人民政府管理专利工作的部门应专利权人或者利害关系人请求处理专利侵权纠纷，对在本行政区域内侵犯其同一专利权的案件可以合并处理；对跨区域侵犯其同一专利权的案件可以请求上级地方人民政府管理专利工作的部门处理。"⟩,
        .relatedProvision, "第 70 条第 2 款规定地方管理部门的管辖、合并处理与跨区域请求上级。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 71, "1"⟩,
        "侵犯专利权的赔偿数额按照权利人因被侵权所受到的实际损失或者侵权人因侵权所获得的利益确定；权利人的损失或者侵权人获得的利益难以确定的，参照该专利许可使用费的倍数合理确定。对故意侵犯专利权，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额。"⟩,
        .relatedProvision, "第 71 条第 1 款规定赔偿数额的确定方法与惩罚性赔偿。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 71, "2"⟩,
        "权利人的损失、侵权人获得的利益和专利许可使用费均难以确定的，人民法院可以根据专利权的类型、侵权行为的性质和情节等因素，确定给予三万元以上五百万元以下的赔偿。"⟩,
        .relatedProvision, "第 71 条第 2 款规定法定赔偿数额区间。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 71, "3"⟩,
        "赔偿数额还应当包括权利人为制止侵权行为所支付的合理开支。"⟩,
        .relatedProvision, "第 71 条第 3 款规定赔偿数额包括合理开支。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 71, "4"⟩,
        "人民法院为确定赔偿数额，在权利人已经尽力举证，而与侵权行为相关的账簿、资料主要由侵权人掌握的情况下，可以责令侵权人提供与侵权行为相关的账簿、资料；侵权人不提供或者提供虚假的账簿、资料的，人民法院可以参考权利人的主张和提供的证据判定赔偿数额。"⟩,
        .relatedProvision, "第 71 条第 4 款规定举证妨碍规则。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 72, "1"⟩,
        "专利权人或者利害关系人有证据证明他人正在实施或者即将实施侵犯专利权、妨碍其实现权利的行为，如不及时制止将会使其合法权益受到难以弥补的损害的，可以在起诉前依法向人民法院申请采取财产保全、责令作出一定行为或者禁止作出一定行为的措施。"⟩,
        .relatedProvision, "第 72 条规定诉前行为保全。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 73, "1"⟩,
        "为了制止专利侵权行为，在证据可能灭失或者以后难以取得的情况下，专利权人或者利害关系人可以在起诉前依法向人民法院申请保全证据。"⟩,
        .relatedProvision, "第 73 条规定诉前证据保全。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 74, "1"⟩,
        "侵犯专利权的诉讼时效为三年，自专利权人或者利害关系人知道或者应当知道侵权行为以及侵权人之日起计算。"⟩,
        .relatedProvision, "第 74 条第 1 款规定侵权诉讼时效为三年。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 74, "2"⟩,
        "发明专利申请公布后至专利权授予前使用该发明未支付适当使用费的，专利权人要求支付使用费的诉讼时效为三年，自专利权人知道或者应当知道他人使用其发明之日起计算，但是，专利权人于专利权授予之日前即已知道或者应当知道的，自专利权授予之日起计算。"⟩,
        .relatedProvision, "第 74 条第 2 款规定临时保护使用费诉讼时效的起算。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 75, "1"⟩,
        "有下列情形之一的，不视为侵犯专利权：\n（一）专利产品或者依照专利方法直接获得的产品，由专利权人或者经其许可的单位、个人售出后，使用、许诺销售、销售、进口该产品的；\n（二）在专利申请日前已经制造相同产品、使用相同方法或者已经作好制造、使用的必要准备，并且仅在原有范围内继续制造、使用的；\n（三）临时通过中国领陆、领水、领空的外国运输工具，依照其所属国同中国签订的协议或者共同参加的国际条约，或者依照互惠原则，为运输工具自身需要而在其装置和设备中使用有关专利的；\n（四）专为科学研究和实验而使用有关专利的；\n（五）为提供行政审批所需要的信息，制造、使用、进口专利药品或者专利医疗器械的，以及专门为其制造、进口专利药品或者专利医疗器械的。"⟩,
        .relatedProvision, "第 75 条规定不视为侵犯专利权的五项情形。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 76, "1"⟩,
        "药品上市审评审批过程中，药品上市许可申请人与有关专利权人或者利害关系人，因申请注册的药品相关的专利权产生纠纷的，相关当事人可以向人民法院起诉，请求就申请注册的药品相关技术方案是否落入他人药品专利权保护范围作出判决。国务院药品监督管理部门在规定的期限内，可以根据人民法院生效裁判作出是否暂停批准相关药品上市的决定。"⟩,
        .relatedProvision, "第 76 条第 1 款规定药品专利链接的司法判决与审批暂停决定。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 76, "2"⟩,
        "药品上市许可申请人与有关专利权人或者利害关系人也可以就申请注册的药品相关的专利权纠纷，向国务院专利行政部门请求行政裁决。"⟩,
        .relatedProvision, "第 76 条第 2 款规定的行政裁决途径。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 76, "3"⟩,
        "国务院药品监督管理部门会同国务院专利行政部门制定药品上市许可审批与药品上市许可申请阶段专利权纠纷解决的具体衔接办法，报国务院同意后实施。"⟩,
        .relatedProvision, "第 76 条第 3 款规定具体衔接办法的制定。"⟩
    ]
    conclusion :=
      "第 64 条以权利要求内容或者图片、照片表示的外观设计确定保护范围，说明书、附图、简要说明用于解释；" ++
      "第 65 条规定侵权纠纷的协商、起诉与行政处理、十五日起诉期限与强制执行、赔偿调解；" ++
      "第 66 条规定新产品制造方法专利的举证责任倒置与专利权评价报告；第 67 条规定现有技术或者现有设计抗辩；" ++
      "第 68 条规定假冒专利的罚款上限与刑事责任；第 69 条规定查处假冒专利的五项措施及侵权纠纷中的措施范围和协助义务；" ++
      "第 70 条规定全国重大影响侵权纠纷的处理、地方管辖、合并处理与跨区域请求上级；" ++
      "第 71 条规定赔偿数额的确定顺序、惩罚性赔偿、法定赔偿区间、合理开支与举证妨碍；" ++
      "第 72、73 条规定诉前行为保全与诉前证据保全；第 74 条规定侵权三年诉讼时效与临时保护使用费时效的起算；" ++
      "第 75 条规定不视为侵权的五项法定情形；第 76 条规定药品上市审评审批中的专利纠纷解决机制。"
    scopeNote :=
      "仅核验法定条件组合、期限界限与数额上限；不判断是否落入保护范围、是否属于现有技术或者现有设计、是否构成假冒专利、侵权损失或者利益的具体数额、是否需要采取保全措施以及药品专利链接的实体判断。"
    assumptions :=
      ["期限以外部核定的最终期限（公历序数日，已扣除中止、中断与顺延）与主张日比较；金额以人民币元为单位并采用精确整数；起诉、登记、通知与证据等均由外部核定；FactStatus 采用强 Kleene 三值逻辑，未定不视为否定。"]
    externalFacts :=
      ["权利要求内容或者图片、照片表示的外观设计是否成立及解释是否超出，是否不愿协商或者协商不成、是否起诉或者请求行政处理、是否认定侵权成立并作出处理通知、收到通知及经过天数、是否起诉且是否停止侵权、是否请求调解及调解是否失败、是否属于新产品制造方法专利、是否制造同样产品、是否提供不同方法证明、是否提交专利权评价报告、是否提交现有技术或者现有设计证据、是否假冒专利及违法所得数额、是否构成犯罪、是否采取各项调查措施及当事人是否配合、是否在全国有重大影响、是否属于本行政区域或者跨区域、是否同一专利权、损失、利益与许可使用费是否确定及数额、是否故意且情节严重、是否尽力举证及侵权人是否拒绝提供或者提供虚假账簿资料、是否存在侵权或者即发侵权与难以弥补损害、证据是否可能灭失或者难以取得、是否知道侵权及侵权人、主张日与核定的最终期限、知道或者应当知道的时点以及是否属于第 75 条各项情形以及是否属于审批所需信息。"]
  } moduleJudgments

end CnLaw.Semantics.PatentEnforcement
