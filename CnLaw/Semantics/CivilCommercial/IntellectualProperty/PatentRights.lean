import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第 5、11 至 13、19、20、25 条：权利内容、许可与法定限制

2020 年第四次修正，2021 年 6 月 1 日施行。
仅核验现行专利权的内容、许可合同、临时保护、保密审查、诚信原则与不授予客体的条件组合；
法定实施行为、技术或者设计是否落入保护范围、是否损害公共利益等均为外部核定的事实。

-/

namespace CnLaw.Semantics.PatentRights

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

@[legal_source] def statuteText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_003", "2021-06-01", 11, "1"⟩
  quotation := "发明和实用新型专利权被授予后，除本法另有规定的以外，任何单位或者个人未经专利权人许可，都不得实施其专利，即不得为生产经营目的制造、使用、许诺销售、销售、进口其专利产品，或者使用其专利方法以及使用、许诺销售、销售、进口依照该专利方法直接获得的产品。"

/-- 第 5 条：违反法律、社会公德或者妨害公共利益的发明创造不授予专利权。 -/
@[legal_model] structure Article5ExcludedFacts where
  violatesLaw : FactStatus
  violatesSocialMorality : FactStatus
  harmsPublicInterest : FactStatus

@[legal_model] def article5Excluded (f : Article5ExcludedFacts) : FactStatus :=
  f.violatesLaw.or (f.violatesSocialMorality.or f.harmsPublicInterest)

theorem article5_excluded_iff (f : Article5ExcludedFacts) :
    article5Excluded f = .established ↔
      f.violatesLaw = .established ∨ f.violatesSocialMorality = .established ∨
        f.harmsPublicInterest = .established := by
  unfold article5Excluded
  simp [or_established]

theorem article5_excluded_of_violation (f : Article5ExcludedFacts)
    (h : f.violatesLaw = .established) : article5Excluded f = .established := by
  unfold article5Excluded
  rw [h]
  rfl

@[legal_model] structure GeneticResourceFacts where
  illegalObtainmentOrUse : FactStatus
  inventionDependsOnResource : FactStatus

@[legal_model] def geneticResourceExcluded (f : GeneticResourceFacts) : FactStatus :=
  f.illegalObtainmentOrUse.and f.inventionDependsOnResource

theorem genetic_resource_excluded_iff (f : GeneticResourceFacts) :
    geneticResourceExcluded f = .established ↔
      f.illegalObtainmentOrUse = .established ∧ f.inventionDependsOnResource = .established := by
  unfold geneticResourceExcluded
  rw [FactStatus.and_eq_established_iff]

/-- 第 11 条：未经许可、为生产经营目的实施专利的禁止；外观设计仅限法定实施行为。 -/
@[legal_model] structure InventionExploitationFacts where
  granted : FactStatus
  withoutPermission : FactStatus
  forBusinessPurpose : FactStatus
  statutoryAct : FactStatus
  statutoryException : FactStatus

@[legal_model] def inventionExploitationProhibited (f : InventionExploitationFacts) : FactStatus :=
  f.granted.and (f.withoutPermission.and (f.forBusinessPurpose.and
    (f.statutoryAct.and f.statutoryException.not)))

theorem invention_exploitation_prohibited_iff (f : InventionExploitationFacts) :
    inventionExploitationProhibited f = .established ↔
      f.granted = .established ∧ f.withoutPermission = .established ∧
        f.forBusinessPurpose = .established ∧ f.statutoryAct = .established ∧
        f.statutoryException = .negated := by
  unfold inventionExploitationProhibited
  simp [FactStatus.and_eq_established_iff, not_established]

theorem no_prohibition_of_statutory_exception (f : InventionExploitationFacts)
    (h : f.statutoryException = .established) : inventionExploitationProhibited f = .negated := by
  unfold inventionExploitationProhibited
  have hn : f.statutoryException.not = .negated := by rw [h]; rfl
  rw [hn]
  simp [and_negated_right]

@[legal_model] structure DesignExploitationFacts where
  grantedDesign : FactStatus
  withoutPermission : FactStatus
  forBusinessPurpose : FactStatus
  designAct : FactStatus

@[legal_model] def designExploitationProhibited (f : DesignExploitationFacts) : FactStatus :=
  f.grantedDesign.and (f.withoutPermission.and (f.forBusinessPurpose.and f.designAct))

theorem design_exploitation_prohibited_iff (f : DesignExploitationFacts) :
    designExploitationProhibited f = .established ↔
      f.grantedDesign = .established ∧ f.withoutPermission = .established ∧
        f.forBusinessPurpose = .established ∧ f.designAct = .established := by
  unfold designExploitationProhibited
  simp [FactStatus.and_eq_established_iff]

/-- 第 12 条：实施他人专利应订立许可合同并支付使用费；被许可人不得超合同范围转许可。 -/
@[legal_model] structure LicenseFacts where
  implementsAnothersPatent : FactStatus
  hasLicenseContract : FactStatus
  paysRoyalty : FactStatus

@[legal_model] def licenseContractRequired (f : LicenseFacts) : FactStatus :=
  f.implementsAnothersPatent.and f.hasLicenseContract.not

@[legal_model] def royaltyPaymentRequired (f : LicenseFacts) : FactStatus :=
  f.implementsAnothersPatent.and f.paysRoyalty.not

theorem license_contract_required_iff (f : LicenseFacts) :
    licenseContractRequired f = .established ↔
      f.implementsAnothersPatent = .established ∧ f.hasLicenseContract = .negated := by
  unfold licenseContractRequired
  rw [FactStatus.and_eq_established_iff, not_established]

theorem royalty_payment_required_iff (f : LicenseFacts) :
    royaltyPaymentRequired f = .established ↔
      f.implementsAnothersPatent = .established ∧ f.paysRoyalty = .negated := by
  unfold royaltyPaymentRequired
  rw [FactStatus.and_eq_established_iff, not_established]

@[legal_model] structure SublicenseFacts where
  sublicenseToOthers : FactStatus
  withinContractScope : FactStatus

@[legal_model] def sublicensePermitted (f : SublicenseFacts) : FactStatus :=
  f.sublicenseToOthers.and f.withinContractScope

@[legal_model] def unauthorizedSublicense (f : SublicenseFacts) : FactStatus :=
  f.sublicenseToOthers.and f.withinContractScope.not

theorem sublicense_permitted_iff (f : SublicenseFacts) :
    sublicensePermitted f = .established ↔
      f.sublicenseToOthers = .established ∧ f.withinContractScope = .established := by
  unfold sublicensePermitted
  rw [FactStatus.and_eq_established_iff]

theorem unauthorized_sublicense_iff (f : SublicenseFacts) :
    unauthorizedSublicense f = .established ↔
      f.sublicenseToOthers = .established ∧ f.withinContractScope = .negated := by
  unfold unauthorizedSublicense
  rw [FactStatus.and_eq_established_iff, not_established]

/-- 第 13 条：发明专利申请公布后，申请人可以要求实施其发明的单位或者个人支付适当费用。 -/
@[legal_model] structure ProvisionalProtectionFacts where
  inventionPublished : FactStatus
  thirdPartyExploitsInvention : FactStatus
  appropriateFeePaid : FactStatus

@[legal_model] def provisionalFeeDue (f : ProvisionalProtectionFacts) : FactStatus :=
  f.inventionPublished.and f.thirdPartyExploitsInvention

@[legal_model] def provisionalFeeUnpaid (f : ProvisionalProtectionFacts) : FactStatus :=
  (provisionalFeeDue f).and f.appropriateFeePaid.not

theorem provisional_fee_due_iff (f : ProvisionalProtectionFacts) :
    provisionalFeeDue f = .established ↔
      f.inventionPublished = .established ∧ f.thirdPartyExploitsInvention = .established := by
  unfold provisionalFeeDue
  rw [FactStatus.and_eq_established_iff]

theorem provisional_fee_unpaid_iff (f : ProvisionalProtectionFacts) :
    provisionalFeeUnpaid f = .established ↔
      (f.inventionPublished = .established ∧ f.thirdPartyExploitsInvention = .established) ∧
        f.appropriateFeePaid = .negated := by
  unfold provisionalFeeUnpaid provisionalFeeDue
  simp [FactStatus.and_eq_established_iff, not_established]

/-- 第 19 条：在中国完成的发明或者实用新型向外国申请专利前应报经保密审查；
违反的不授予中国专利权。 -/
@[legal_model] structure ForeignFilingFacts where
  inventionMadeInChina : FactStatus
  inventionOrUtilityModel : FactStatus
  foreignApplication : FactStatus
  priorConfidentialityReview : FactStatus

@[legal_model] def confidentialityReviewRequired (f : ForeignFilingFacts) : FactStatus :=
  f.inventionMadeInChina.and (f.inventionOrUtilityModel.and f.foreignApplication)

@[legal_model] def confidentialityReviewViolated (f : ForeignFilingFacts) : FactStatus :=
  (confidentialityReviewRequired f).and f.priorConfidentialityReview.not

@[legal_model] def chineseGrantBarred (f : ForeignFilingFacts) : FactStatus :=
  confidentialityReviewViolated f

theorem confidentiality_review_required_iff (f : ForeignFilingFacts) :
    confidentialityReviewRequired f = .established ↔
      f.inventionMadeInChina = .established ∧ f.inventionOrUtilityModel = .established ∧
        f.foreignApplication = .established := by
  unfold confidentialityReviewRequired
  simp [FactStatus.and_eq_established_iff]

theorem confidentiality_review_violated_iff (f : ForeignFilingFacts) :
    confidentialityReviewViolated f = .established ↔
      confidentialityReviewRequired f = .established ∧
        f.priorConfidentialityReview = .negated := by
  unfold confidentialityReviewViolated
  rw [FactStatus.and_eq_established_iff, not_established]

theorem chinese_grant_barred_iff (f : ForeignFilingFacts) :
    chineseGrantBarred f = .established ↔
      confidentialityReviewRequired f = .established ∧
        f.priorConfidentialityReview = .negated := by
  unfold chineseGrantBarred
  rw [confidentiality_review_violated_iff]

/-- 第 20 条：申请专利和行使专利权遵循诚实信用原则，不得滥用专利权；
构成垄断行为的依照反垄断法处理。 -/
@[legal_model] structure GoodFaithFacts where
  appliesForPatent : FactStatus
  exercisesPatentRight : FactStatus

@[legal_model] def goodFaithDutyApplies (f : GoodFaithFacts) : FactStatus :=
  f.appliesForPatent.or f.exercisesPatentRight

theorem good_faith_duty_applies_iff (f : GoodFaithFacts) :
    goodFaithDutyApplies f = .established ↔
      f.appliesForPatent = .established ∨ f.exercisesPatentRight = .established := by
  unfold goodFaithDutyApplies
  rw [or_established]

@[legal_model] structure AbuseFacts where
  abuseOfPatentRight : FactStatus
  harmsPublicInterest : FactStatus
  harmsOthersLawfulRightsAndInterests : FactStatus

@[legal_model] def abuseProhibited (f : AbuseFacts) : FactStatus :=
  f.abuseOfPatentRight.and (f.harmsPublicInterest.or f.harmsOthersLawfulRightsAndInterests)

theorem abuse_prohibited_iff (f : AbuseFacts) :
    abuseProhibited f = .established ↔
      f.abuseOfPatentRight = .established ∧
        (f.harmsPublicInterest = .established ∨
          f.harmsOthersLawfulRightsAndInterests = .established) := by
  unfold abuseProhibited
  rw [FactStatus.and_eq_established_iff, or_established]

@[legal_model] structure MonopolyFacts where
  abuseExcludesOrRestrictsCompetition : FactStatus
  constitutesMonopoly : FactStatus

@[legal_model] def antimonopolyLawApplicable (f : MonopolyFacts) : FactStatus :=
  f.abuseExcludesOrRestrictsCompetition.and f.constitutesMonopoly

theorem antimonopoly_law_applicable_iff (f : MonopolyFacts) :
    antimonopolyLawApplicable f = .established ↔
      f.abuseExcludesOrRestrictsCompetition = .established ∧
        f.constitutesMonopoly = .established := by
  unfold antimonopolyLawApplicable
  rw [FactStatus.and_eq_established_iff]

/-- 第 25 条：不授予专利权的六项客体，以及对动植物品种生产方法的例外。 -/
@[legal_model] structure Article25ExcludedFacts where
  scientificDiscovery : FactStatus
  mentalActivityRule : FactStatus
  diseaseDiagnosisAndTreatment : FactStatus
  animalOrPlantVariety : FactStatus
  nuclearTransformation : FactStatus
  markingDesign : FactStatus

@[legal_model] def article25Excluded (f : Article25ExcludedFacts) : FactStatus :=
  f.scientificDiscovery.or (f.mentalActivityRule.or (f.diseaseDiagnosisAndTreatment.or
    (f.animalOrPlantVariety.or (f.nuclearTransformation.or f.markingDesign))))

theorem article25_excluded_iff (f : Article25ExcludedFacts) :
    article25Excluded f = .established ↔
      f.scientificDiscovery = .established ∨ f.mentalActivityRule = .established ∨
        f.diseaseDiagnosisAndTreatment = .established ∨ f.animalOrPlantVariety = .established ∨
        f.nuclearTransformation = .established ∨ f.markingDesign = .established := by
  unfold article25Excluded
  simp [or_established]

@[legal_model] structure ProductionMethodFacts where
  isAnimalOrPlantVarietyProduct : FactStatus
  isProductionMethod : FactStatus

@[legal_model] def animalPlantVarietyProductionMethodGrantable
    (f : ProductionMethodFacts) : FactStatus :=
  f.isAnimalOrPlantVarietyProduct.and f.isProductionMethod

theorem animal_plant_variety_production_method_grantable_iff
    (f : ProductionMethodFacts) :
    animalPlantVarietyProductionMethodGrantable f = .established ↔
      f.isAnimalOrPlantVarietyProduct = .established ∧ f.isProductionMethod = .established := by
  unfold animalPlantVarietyProductionMethodGrantable
  rw [FactStatus.and_eq_established_iff]

@[legal_model] structure ModuleJudgments where
  article5Excluded : Article5ExcludedFacts → FactStatus
  geneticResourceExcluded : GeneticResourceFacts → FactStatus
  inventionExploitationProhibited : InventionExploitationFacts → FactStatus
  designExploitationProhibited : DesignExploitationFacts → FactStatus
  licenseContractRequired : LicenseFacts → FactStatus
  royaltyPaymentRequired : LicenseFacts → FactStatus
  sublicensePermitted : SublicenseFacts → FactStatus
  unauthorizedSublicense : SublicenseFacts → FactStatus
  provisionalFeeDue : ProvisionalProtectionFacts → FactStatus
  provisionalFeeUnpaid : ProvisionalProtectionFacts → FactStatus
  confidentialityReviewRequired : ForeignFilingFacts → FactStatus
  confidentialityReviewViolated : ForeignFilingFacts → FactStatus
  chineseGrantBarred : ForeignFilingFacts → FactStatus
  goodFaithDutyApplies : GoodFaithFacts → FactStatus
  abuseProhibited : AbuseFacts → FactStatus
  antimonopolyLawApplicable : MonopolyFacts → FactStatus
  article25Excluded : Article25ExcludedFacts → FactStatus
  animalPlantVarietyProductionMethodGrantable : ProductionMethodFacts → FactStatus

@[legal_model] def moduleJudgments : ModuleJudgments :=
  ⟨article5Excluded, geneticResourceExcluded, inventionExploitationProhibited,
    designExploitationProhibited, licenseContractRequired, royaltyPaymentRequired,
    sublicensePermitted, unauthorizedSublicense, provisionalFeeDue, provisionalFeeUnpaid,
    confidentialityReviewRequired, confidentialityReviewViolated, chineseGrantBarred,
    goodFaithDutyApplies, abuseProhibited, antimonopolyLawApplicable, article25Excluded,
    animalPlantVarietyProductionMethodGrantable⟩

@[legal_model] def statuteModel : LegalModel ModuleJudgments :=
  LegalModel.mk {
    source := statuteText
    methods := [.literal, .systematic]
    supporting := [
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 5, "1"⟩,
        "对违反法律、社会公德或者妨害公共利益的发明创造，不授予专利权。"⟩,
        .relatedProvision, "第 5 条第 1 款规定违反法律、社会公德或者妨害公共利益的发明创造不授予专利权。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 5, "2"⟩,
        "对违反法律、行政法规的规定获取或者利用遗传资源，并依赖该遗传资源完成的发明创造，不授予专利权。"⟩,
        .relatedProvision, "第 5 条第 2 款规定违法获取或者利用遗传资源并依赖该资源的发明创造不授予专利权。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 11, "2"⟩,
        "外观设计专利权被授予后，任何单位或者个人未经专利权人许可，都不得实施其专利，即不得为生产经营目的制造、许诺销售、销售、进口其外观设计专利产品。"⟩,
        .relatedProvision, "第 11 条第 2 款规定外观设计专利权的实施行为类型。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 12, "1"⟩,
        "任何单位或者个人实施他人专利的，应当与专利权人订立实施许可合同，向专利权人支付专利使用费。被许可人无权允许合同规定以外的任何单位或者个人实施该专利。"⟩,
        .relatedProvision, "第 12 条规定实施许可合同、使用费与转许可限制。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 13, "1"⟩,
        "发明专利申请公布后，申请人可以要求实施其发明的单位或者个人支付适当的费用。"⟩,
        .relatedProvision, "第 13 条规定发明专利申请公布后的临时保护使用费。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 19, "1"⟩,
        "任何单位或者个人将在中国完成的发明或者实用新型向外国申请专利的，应当事先报经国务院专利行政部门进行保密审查。保密审查的程序、期限等按照国务院的规定执行。"⟩,
        .relatedProvision, "第 19 条第 1 款规定向外国申请专利前的保密审查义务。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 19, "4"⟩,
        "对违反本条第一款规定向外国申请专利的发明或者实用新型，在中国申请专利的，不授予专利权。"⟩,
        .relatedProvision, "第 19 条第 4 款规定违反保密审查义务的中国申请不授予专利权。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 20, "1"⟩,
        "申请专利和行使专利权应当遵循诚实信用原则。不得滥用专利权损害公共利益或者他人合法权益。"⟩,
        .relatedProvision, "第 20 条第 1 款规定诚实信用原则与禁止滥用专利权。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 20, "2"⟩,
        "滥用专利权，排除或者限制竞争，构成垄断行为的，依照《中华人民共和国反垄断法》处理。"⟩,
        .relatedProvision, "第 20 条第 2 款规定构成垄断行为的转致适用反垄断法。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 25, "1"⟩,
        "对下列各项，不授予专利权：\n（一）科学发现；\n（二）智力活动的规则和方法；\n（三）疾病的诊断和治疗方法；\n（四）动物和植物品种；\n（五）原子核变换方法以及用原子核变换方法获得的物质；\n（六）对平面印刷品的图案、色彩或者二者的结合作出的主要起标识作用的设计。"⟩,
        .relatedProvision, "第 25 条第 1 款列举六项不授予专利权的客体。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 25, "2"⟩,
        "对前款第（四）项所列产品的生产方法，可以依照本法规定授予专利权。"⟩,
        .relatedProvision, "第 25 条第 2 款规定动植物品种生产方法可以授予专利权。"⟩
    ]
    conclusion :=
      "第 5 条规定违反法律、社会公德、公共利益或者违法获取遗传资源的发明创造不授予专利权；" ++
      "第 11 条界定发明、实用新型与外观设计专利权的禁止实施范围；第 12 条规定许可合同、使用费与转许可限制；" ++
      "第 13 条规定发明专利申请公布后的临时保护使用费；第 19 条规定向外国申请专利前的保密审查及违反的授权后果；" ++
      "第 20 条规定诚实信用原则、禁止滥用与反垄断法转致；第 25 条列举六项不授予专利权的客体并对动植物品种生产方法设例外。"
    scopeNote :=
      "仅核验法定条件的逻辑组合；不判断实施行为是否属于法定实施类型、技术或者设计是否落入保护范围、是否损害公共利益、是否构成垄断、是否依赖遗传资源以及是否存在正当例外。"
    assumptions :=
      ["各项事实均针对同一发明创造或者专利核定；FactStatus 采用强 Kleene 三值逻辑，未定不视为否定；法定实施行为、现有技术等专业性判断由外部核定。"]
    externalFacts :=
      ["是否违反法律或者社会公德、是否妨害公共利益、是否违反法律行政法规获取遗传资源及是否依赖该资源、专利是否被授予、是否未经许可、是否以生产经营为目的、是否实施法定行为及是否存在法定例外、是否订立许可合同并支付使用费、转许可是否在合同范围内、发明专利申请是否公布及第三人是否实施、是否在中国完成、是否属于发明或者实用新型、是否向外国申请及是否事先保密审查、是否滥用专利权并损害公共利益或者他人权益、是否排除或者限制竞争并构成垄断、是否属于第 25 条各项客体及是否为动植物品种生产方法。"]
  } moduleJudgments

end CnLaw.Semantics.PatentRights
