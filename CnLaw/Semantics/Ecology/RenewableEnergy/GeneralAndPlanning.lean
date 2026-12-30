import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国可再生能源法》总则、资源调查与发展规划（第 1 至 9 条）

版别：`2009-12-26`（全国人大常委会修正决定，自 `2010-04-01` 施行；`cn_07_014`）。

本模块覆盖第一章总则（第 1 至 5 条）与第二章资源调查与发展规划（第 6 至 9 条）：
- 第 1 至 4 条：立法目的、可再生能源范围、水力发电的国务院批准适用闸门、低效率炉灶直接燃烧豁免、空间适用范围及市场优先与所有制平等保护；
- 第 5 条：中央与县级以上地方两级能源管理及有关部门职责分工；
- 第 6 至 9 条：全国及部门资源调查与保密例外公布、全国与省级中长期总量目标、全国与省级规划编制批准双备案、规划保密例外公布、规划修改原批准机关审批，以及规划编制原则、必含要素与征求意见科学论证程序。

模型采用 Kleene 三值逻辑（`FactStatus`）保留事实待核状态；主体资格、保密认定、审批备案及论证真实性等个案事实由外部核定。
-/

namespace CnLaw.Semantics.Ecology.RenewableEnergy.GeneralAndPlanning
open CnLaw CnLaw.Organization

/-! ## 第一章：总则（第 1 至 5 条） -/

/-- 第 2 条第 1 款与第 9 条第 1 款明列的六类可再生能源及其他非化石能源（开放兜底）。 -/
@[legal_model, legal_non_action] inductive RenewableEnergySource where
  | wind
  | solar
  | hydro
  | biomass
  | geothermal
  | ocean
  | otherNonFossil
  deriving DecidableEq, Repr

/-- 第 2 条适用范围事实记录：分别核定能源类别、水力发电专项审批与低效率炉灶直接燃烧豁免。 -/
@[legal_model] structure ApplicabilityCase where
  nonFossilEnergy : FactStatus
  isHydropower : FactStatus
  hydroRuleApprovedByStateCouncil : FactStatus
  lowEfficiencyStoveDirectBurn : FactStatus

/-- 第 2 条适用性判断结果。 -/
@[legal_model] structure ApplicabilityOutcome where
  applies : FactStatus
  excludedByStoveExemption : FactStatus
  blockedByHydroGate : FactStatus
  deriving DecidableEq, Repr

/-- 第 2 条综合适用性计算：
1. 低效率炉灶直接燃烧秸秆、薪柴、粪便等（第 2 条第 3 款）优先排除适用；
2. 非化石可再生能源（第 2 条第 1 款）为正向前提；
3. 水力发电须按国务院能源主管部门规定并报国务院批准（第 2 条第 2 款）。 -/
@[legal_model] def evaluateApplicability (c : ApplicabilityCase) : ApplicabilityOutcome :=
  let hydroAllowed := c.isHydropower.not.or c.hydroRuleApprovedByStateCouncil
  let applies := c.lowEfficiencyStoveDirectBurn.not.and (c.nonFossilEnergy.and hydroAllowed)
  let blockedByHydro := c.isHydropower.and c.hydroRuleApprovedByStateCouncil.not
  ⟨applies, c.lowEfficiencyStoveDirectBurn, blockedByHydro⟩

@[legal_model] def art2ApplicabilityRule :
    LegalModel (ApplicabilityCase → ApplicabilityOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 2) "1"
      "本法所称可再生能源，是指风能、太阳能、水能、生物质能、地热能、海洋能等非化石能源。")
    "可再生能源须属非化石能源；水力发电对本法的适用须依国务院能源主管部门规定并报国务院批准；通过低效率炉灶直接燃烧利用秸秆、薪柴、粪便等不适用本法。"
    "仅刻画第 2 条三款的适用范围与豁免逻辑，不代替国务院对具体水电项目规模或类别的专项规定。"
    evaluateApplicability
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 2) "2"
        "水力发电对本法的适用，由国务院能源主管部门规定，报国务院批准。")
        "第 2 条第 2 款限定水力发电适用本法的审批闸门。",
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 2) "3"
        "通过低效率炉灶直接燃烧方式利用秸秆、薪柴、粪便等，不适用本法。")
        "第 2 条第 3 款排除低效率炉灶直接燃烧利用方式的适用。"])
    (externalFacts := ["能源是否属非化石能源、是否属水力发电及是否经国务院批准适用、是否属低效率炉灶直接燃烧。"])

theorem art2_applies_iff (c : ApplicabilityCase) :
    (evaluateApplicability c).applies = .established ↔
    c.lowEfficiencyStoveDirectBurn = .negated ∧
    c.nonFossilEnergy = .established ∧
    (c.isHydropower = .negated ∨ c.hydroRuleApprovedByStateCouncil = .established) := by
  simp only [evaluateApplicability, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art2_stove_exemption_dominates (c : ApplicabilityCase)
    (hStove : c.lowEfficiencyStoveDirectBurn = .established) :
    (evaluateApplicability c).applies = .negated ∧
    (evaluateApplicability c).excludedByStoveExemption = .established := by
  simp [evaluateApplicability, hStove, FactStatus.not, FactStatus.negated_and]

theorem art2_hydropower_without_approval_negated (c : ApplicabilityCase)
    (hHydro : c.isHydropower = .established)
    (hNoApp : c.hydroRuleApprovedByStateCouncil = .negated) :
    (evaluateApplicability c).applies = .negated ∧
    (evaluateApplicability c).blockedByHydroGate = .established := by
  simp [evaluateApplicability, hHydro, hNoApp, FactStatus.not, FactStatus.or,
    FactStatus.and_negated, FactStatus.established_and]

/-- 第 1 条立法目的要素核验：检验政策措施是否契合本法规定的发展目标。 -/
@[legal_model] structure PurposeAlignment where
  promotesRenewableUse : FactStatus
  improvesSupplyAndStructure : FactStatus
  protectsSecurityAndEnvironment : FactStatus
  supportsSustainableDevelopment : FactStatus

@[legal_model] def art1PurposeRule : LegalModel (PurposeAlignment → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 1) "1"
      "为了促进可再生能源的开发利用，增加能源供应，改善能源结构，保障能源安全，保护环境，实现经济社会的可持续发展，制定本法。")
    "第 1 条确立促进开发利用、增加供应改善结构、保障安全保护环境并实现可持续发展的立法宗旨。"
    "用于目的解释对齐核验，本身不创设独立行政强制或处罚权限。"
    (fun p => p.promotesRenewableUse.and
      (p.improvesSupplyAndStructure.and
        (p.protectsSecurityAndEnvironment.and p.supportsSustainableDevelopment)))
    (externalFacts := ["待评估事项与本法各项立法宗旨的契合事实。"])

theorem art1_purpose_iff (p : PurposeAlignment) :
    art1PurposeRule.expected p = .established ↔
    p.promotesRenewableUse = .established ∧
    p.improvesSupplyAndStructure = .established ∧
    p.protectsSecurityAndEnvironment = .established ∧
    p.supportsSustainableDevelopment = .established := by
  simp only [art1PurposeRule, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 3 条空间适用范围：中华人民共和国领域或者管辖的其他海域，满足其一即落入空间适用范围。 -/
@[legal_model] structure SpatialContext where
  inPrcTerritory : FactStatus
  inPrcJurisdictionalSea : FactStatus

@[legal_model] def art3TerritorialRule : LegalModel (SpatialContext → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 3) "1"
      "本法适用于中华人民共和国领域和管辖的其他海域。")
    "发生于中华人民共和国领域内或中华人民共和国管辖的其他海域的可再生能源活动，均落入本法空间适用范围。"
    "仅判断空间管辖连接点，不替代第 2 条对象适用条件。"
    (fun s => s.inPrcTerritory.or s.inPrcJurisdictionalSea)
    (externalFacts := ["活动发生地是否属于中华人民共和国领域或管辖的其他海域。"])

theorem art3_territorial_iff (s : SpatialContext) :
    (art3TerritorialRule.expected s = .established ↔
      s.inPrcTerritory = .established ∨ s.inPrcJurisdictionalSea = .established) ∧
    (art3TerritorialRule.expected s = .negated ↔
      s.inPrcTerritory = .negated ∧ s.inPrcJurisdictionalSea = .negated) := by
  simp only [art3TerritorialRule, LegalModel.literal,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 第 4 条市场优先与各类所有制主体平等参与保护。 -/
@[legal_model] structure MarketProtectionCase where
  isRenewableDeveloperOrUser : FactStatus
  lawfulRightsAndInterests : FactStatus
  totalTargetAndMeasuresAdopted : FactStatus

@[legal_model] structure MarketProtectionOutcome where
  marketDevelopmentSupported : FactStatus
  equalParticipationRightsProtected : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4MarketRule :
    LegalModel (MarketProtectionCase → MarketProtectionOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 4) "2"
      "国家鼓励各种所有制经济主体参与可再生能源的开发利用，依法保护可再生能源开发利用者的合法权益。")
    "国家不限所有制形式鼓励参与，并依法保护可再生能源开发利用者的合法权益；同时通过总量目标与相应措施推动市场建立和发展。"
    "仅刻画原则性市场推动与平等权益保护要件，具体救济路径依相关法律确定。"
    (fun c =>
      ⟨c.totalTargetAndMeasuresAdopted.and c.isRenewableDeveloperOrUser,
       c.isRenewableDeveloperOrUser.and c.lawfulRightsAndInterests⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 4) "1"
        "国家将可再生能源的开发利用列为能源发展的优先领域，通过制定可再生能源开发利用总量目标和采取相应措施，推动可再生能源市场的建立和发展。")
        "第 4 条第 1 款明确优先领域与总量目标推动市场建立发展。"])
    (externalFacts := ["主体是否从事可再生能源开发利用、相关权益是否合法、总量目标与措施是否已采取。"])

theorem art4_rights_protected_iff (c : MarketProtectionCase) :
    (art4MarketRule.expected c).equalParticipationRightsProtected = .established ↔
    c.isRenewableDeveloperOrUser = .established ∧ c.lawfulRightsAndInterests = .established := by
  simp only [art4MarketRule, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 5 条行政管理职责分工：区分全国统一管理、本行政区域能源管理及同级有关部门职责范围管理。 -/
@[legal_model] structure AdministrationJurisdiction where
  isNationalScope : FactStatus
  isEnergyAuthority : FactStatus
  countyLevelOrAbove : FactStatus
  withinStatutoryDuties : FactStatus

@[legal_model] structure AdministrationCompetence where
  nationalUnifiedManagement : FactStatus
  stateCouncilDepartmentalDuty : FactStatus
  localEnergyManagement : FactStatus
  localDepartmentalDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5JurisdictionRule :
    LegalModel (AdministrationJurisdiction → AdministrationCompetence) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 5) "1"
      "国务院能源主管部门对全国可再生能源的开发利用实施统一管理。国务院有关部门在各自的职责范围内负责有关的可再生能源开发利用管理工作。")
    "全国范围由国务院能源主管部门统一管理、国务院有关部门分责管理；县级以上地方由同级能源管理部门统筹、同级有关部门分责管理。"
    "低于县级的地方政府部门不适用本条第 2 款的能源管理授权。"
    (fun j =>
      let centralEnergy := j.isNationalScope.and j.isEnergyAuthority
      let centralOther := j.isNationalScope.and (j.isEnergyAuthority.not.and j.withinStatutoryDuties)
      let localEnergy := j.isNationalScope.not.and (j.countyLevelOrAbove.and j.isEnergyAuthority)
      let localOther := j.isNationalScope.not.and
        (j.countyLevelOrAbove.and (j.isEnergyAuthority.not.and j.withinStatutoryDuties))
      ⟨centralEnergy, centralOther, localEnergy, localOther⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 5) "2"
        "县级以上地方人民政府管理能源工作的部门负责本行政区域内可再生能源开发利用的管理工作。县级以上地方人民政府有关部门在各自的职责范围内负责有关的可再生能源开发利用管理工作。")
        "第 5 条第 2 款规定县级以上地方人民政府能源管理部门与有关部门的职责。"])
    (externalFacts := ["事项层级（全国或地方）、是否县级以上、部门是否属能源主管部门以及是否在法定职责范围内。"])

theorem art5_below_county_excluded (j : AdministrationJurisdiction)
    (hBelow : j.countyLevelOrAbove = .negated) :
    (art5JurisdictionRule.expected j).localEnergyManagement = .negated ∧
    (art5JurisdictionRule.expected j).localDepartmentalDuty = .negated := by
  simp [art5JurisdictionRule, LegalModel.literal, hBelow,
    FactStatus.negated_and, FactStatus.and_negated]

theorem art5_central_local_disjoint (j : AdministrationJurisdiction) :
    ¬ ((art5JurisdictionRule.expected j).nationalUnifiedManagement = .established ∧
       (art5JurisdictionRule.expected j).localEnergyManagement = .established) := by
  simp only [art5JurisdictionRule, LegalModel.literal, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff]
  rintro ⟨⟨hNat, _⟩, ⟨hNotNat, _⟩⟩
  rw [hNat] at hNotNat
  cases hNotNat

/-! ## 第二章：资源调查与发展规划（第 6 至 9 条） -/

/-- 第 6 条资源调查汇总与公布（含国家保密例外）。 -/
@[legal_model] structure ResourceSurveyCase where
  surveyCompleted : FactStatus
  reportedToNationalEnergyAuthority : FactStatus
  classifiedAsStateSecret : FactStatus

@[legal_model] structure ResourceSurveyOutcome where
  readyForNationalAggregation : FactStatus
  mustPublishResult : FactStatus
  exemptBySecrecy : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6SurveyRule :
    LegalModel (ResourceSurveyCase → ResourceSurveyOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 6) "3"
      "可再生能源资源的调查结果应当公布；但是，国家规定需要保密的内容除外。")
    "资源调查结果经形成后原则上应当公布，但国家规定需要保密的内容除外；部门调查结果须报国务院能源主管部门汇总。"
    "保密定性依国家保密规定外部核定，保密项成立时直接排除公布义务。"
    (fun c =>
      ⟨c.surveyCompleted.and c.reportedToNationalEnergyAuthority,
       c.surveyCompleted.and c.classifiedAsStateSecret.not,
       c.surveyCompleted.and c.classifiedAsStateSecret⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 6) "1"
        "国务院能源主管部门负责组织和协调全国可再生能源资源的调查，并会同国务院有关部门组织制定资源调查的技术规范。")
        "第 6 条第 1 款确定全国资源调查的组织协调与技术规范制定主体。",
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 6) "2"
        "国务院有关部门在各自的职责范围内负责相关可再生能源资源的调查，调查结果报国务院能源主管部门汇总。")
        "第 6 条第 2 款要求部门调查结果报国务院能源主管部门汇总。"])
    (externalFacts := ["资源调查是否完成、是否已报送汇总、内容是否属国家规定需要保密范围。"])

theorem art6_publish_iff (c : ResourceSurveyCase) :
    (art6SurveyRule.expected c).mustPublishResult = .established ↔
    c.surveyCompleted = .established ∧ c.classifiedAsStateSecret = .negated := by
  simp only [art6SurveyRule, LegalModel.literal, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem art6_secret_excludes_publication (c : ResourceSurveyCase)
    (hSec : c.classifiedAsStateSecret = .established) :
    (art6SurveyRule.expected c).mustPublishResult = .negated := by
  simp [art6SurveyRule, LegalModel.literal, hSec, FactStatus.not, FactStatus.and_negated]

/-- 第 7 条全国与省级中长期总量目标的制定、批准与公布。 -/
@[legal_model] structure MediumLongTermTargetCase where
  basedOnDemandAndResources : FactStatus
  approvedByStateCouncil : FactStatus
  nationalTargetEstablished : FactStatus
  jointlyDeterminedWithProvincialGov : FactStatus

@[legal_model] structure MediumLongTermTargetOutcome where
  nationalTargetExecutableAndPublishable : FactStatus
  regionalTargetDeterminableAndPublishable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7TargetRule :
    LegalModel (MediumLongTermTargetCase → MediumLongTermTargetOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 7) "1"
      "国务院能源主管部门根据全国能源需求与可再生能源资源实际状况，制定全国可再生能源开发利用中长期总量目标，报国务院批准后执行，并予公布。")
    "全国中长期总量目标须以能源需求与资源状况为依据并报国务院批准后方可执行公布；省级区域目标须以前款总量目标和地方实际为基础，由国务院能源主管部门会同省级人民政府确定并公布。"
    "仅刻画目标形成的程序前提，不限定具体数值比例。"
    (fun c =>
      let natOk := c.basedOnDemandAndResources.and c.approvedByStateCouncil
      let regOk := c.nationalTargetEstablished.and
        (c.basedOnDemandAndResources.and c.jointlyDeterminedWithProvincialGov)
      ⟨natOk, regOk⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 7) "2"
        "国务院能源主管部门根据前款规定的总量目标和省、自治区、直辖市经济发展与可再生能源资源实际状况，会同省、自治区、直辖市人民政府确定各行政区域可再生能源开发利用中长期目标，并予公布。")
        "第 7 条第 2 款规定省级区域中长期目标的会同确定与公布程序。"])
    (externalFacts := ["需求与资源状况评估、国务院批准事实、省级政府会同确定事实。"])

theorem art7_national_requires_state_council_approval (c : MediumLongTermTargetCase) :
    (art7TargetRule.expected c).nationalTargetExecutableAndPublishable = .established ↔
    c.basedOnDemandAndResources = .established ∧ c.approvedByStateCouncil = .established := by
  simp only [art7TargetRule, LegalModel.literal, FactStatus.and_eq_established_iff]

theorem art7_regional_requires_national_and_joint_determination (c : MediumLongTermTargetCase) :
    (art7TargetRule.expected c).regionalTargetDeterminableAndPublishable = .established ↔
    c.nationalTargetEstablished = .established ∧
    c.basedOnDemandAndResources = .established ∧
    c.jointlyDeterminedWithProvincialGov = .established := by
  simp only [art7TargetRule, LegalModel.literal, FactStatus.and_eq_established_iff]

/-- 第 8 条规划批准、省级双备案、保密例外公布与修改原批准机关审批。 -/
@[legal_model] structure PlanLifecycleCase where
  alignedWithUpperPlanAndTarget : FactStatus
  approvedBySameLevelGov : FactStatus
  filedWithNationalEnergyAuthority : FactStatus
  filedWithPowerRegulator : FactStatus
  classifiedAsStateSecret : FactStatus
  modificationRequested : FactStatus
  modificationApprovedByOriginalOrgan : FactStatus

@[legal_model] structure PlanLifecycleOutcome where
  provincialPlanCompliant : FactStatus
  mustPublishApprovedPlan : FactStatus
  modificationPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8PlanLifecycleRule :
    LegalModel (PlanLifecycleCase → PlanLifecycleOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 8) "3"
      "省、自治区、直辖市人民政府管理能源工作的部门会同本级人民政府有关部门，依据全国可再生能源开发利用规划和本行政区域可再生能源开发利用中长期目标，编制本行政区域可再生能源开发利用规划，经本级人民政府批准后，报国务院能源主管部门和国家电力监管机构备案，并组织实施。")
    "省级规划须依据上位规划与目标、经本级人民政府批准并同时向国务院能源主管部门和国家电力监管机构双备案；经批准规划除保密内容外应当公布；修改经批准规划须经原批准机关批准。"
    "全国规划的国务院批准（第 1 款）及国务院有关部门相关规划（第 2 款）在原文核验段分别对齐。"
    (fun c =>
      let dualFiled := c.filedWithNationalEnergyAuthority.and c.filedWithPowerRegulator
      let provCompliant := c.alignedWithUpperPlanAndTarget.and (c.approvedBySameLevelGov.and dualFiled)
      let mustPub := c.approvedBySameLevelGov.and c.classifiedAsStateSecret.not
      let modOk := c.approvedBySameLevelGov.and
        (c.modificationRequested.and c.modificationApprovedByOriginalOrgan)
      ⟨provCompliant, mustPub, modOk⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 8) "1"
        "国务院能源主管部门会同国务院有关部门，根据全国可再生能源开发利用中长期总量目标和可再生能源技术发展状况，编制全国可再生能源开发利用规划，报国务院批准后实施。")
        "第 8 条第 1 款规定全国规划的编制与国务院批准。",
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 8) "2"
        "国务院有关部门应当制定有利于促进全国可再生能源开发利用中长期总量目标实现的相关规划。")
        "第 8 条第 2 款要求国务院有关部门制定促进总量目标实现的相关规划。",
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 8) "4"
        "经批准的规划应当公布；但是，国家规定需要保密的内容除外。")
        "第 8 条第 4 款规定经批准规划的公布义务与保密例外。",
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 8) "5"
        "经批准的规划需要修改的，须经原批准机关批准。")
        "第 8 条第 5 款规定修改规划须经原批准机关批准。"])
    (externalFacts := ["上位依据、本级政府批准、双备案回执、保密定性、修改动议及原批准机关批复。"])

theorem art8_provincial_requires_dual_filing (c : PlanLifecycleCase) :
    (art8PlanLifecycleRule.expected c).provincialPlanCompliant = .established ↔
    c.alignedWithUpperPlanAndTarget = .established ∧
    c.approvedBySameLevelGov = .established ∧
    c.filedWithNationalEnergyAuthority = .established ∧
    c.filedWithPowerRegulator = .established := by
  simp only [art8PlanLifecycleRule, LegalModel.literal, FactStatus.and_eq_established_iff]

theorem art8_modification_requires_original_approval (c : PlanLifecycleCase) :
    (art8PlanLifecycleRule.expected c).modificationPermitted = .established ↔
    c.approvedBySameLevelGov = .established ∧
    c.modificationRequested = .established ∧
    c.modificationApprovedByOriginalOrgan = .established := by
  simp only [art8PlanLifecycleRule, LegalModel.literal, FactStatus.and_eq_established_iff]

theorem art8_secret_excludes_plan_publication (c : PlanLifecycleCase)
    (hSec : c.classifiedAsStateSecret = .established) :
    (art8PlanLifecycleRule.expected c).mustPublishApprovedPlan = .negated := by
  simp [art8PlanLifecycleRule, LegalModel.literal, hSec, FactStatus.not, FactStatus.and_negated]

/-- 第 9 条规划编制原则、必含内容与三方征求意见及科学论证程序。 -/
@[legal_model] structure PlanDraftingProcedure where
  followsStatutoryPrinciples : FactStatus
  includesMandatoryContents : FactStatus
  consultedRelevantUnits : FactStatus
  consultedExperts : FactStatus
  consultedPublic : FactStatus
  scientificDemonstrationDone : FactStatus

@[legal_model] def art9PlanDraftingRule : LegalModel (PlanDraftingProcedure → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 9) "2"
      "组织编制机关应当征求有关单位、专家和公众的意见，进行科学论证。")
    "编制可再生能源开发利用规划须遵循法定原则并包含必含内容，同时由组织编制机关征求有关单位、专家和公众三方意见并进行科学论证。"
    "三类征求意见主体与科学论证缺一即不能成立完全合规。"
    (fun p => p.followsStatutoryPrinciples.and
      (p.includesMandatoryContents.and
        (p.consultedRelevantUnits.and
          (p.consultedExperts.and
            (p.consultedPublic.and p.scientificDemonstrationDone)))))
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 9) "1"
        "编制可再生能源开发利用规划，应当遵循因地制宜、统筹兼顾、合理布局、有序发展的原则，对风能、太阳能、水能、生物质能、地热能、海洋能等可再生能源的开发利用作出统筹安排。规划内容应当包括发展目标、主要任务、区域布局、重点项目、实施进度、配套电网建设、服务体系和保障措施等。")
        "第 9 条第 1 款规定规划编制的四项原则、能源统筹范围与八类必含内容。"])
    (externalFacts := ["原则遵循、规划必备内容完备性、向有关单位/专家/公众征求意见记录及科学论证结论。"])

theorem art9_drafting_complete_iff (p : PlanDraftingProcedure) :
    art9PlanDraftingRule.expected p = .established ↔
    p.followsStatutoryPrinciples = .established ∧
    p.includesMandatoryContents = .established ∧
    p.consultedRelevantUnits = .established ∧
    p.consultedExperts = .established ∧
    p.consultedPublic = .established ∧
    p.scientificDemonstrationDone = .established := by
  simp only [art9PlanDraftingRule, LegalModel.literal, FactStatus.and_eq_established_iff]

example :
    (evaluateApplicability ⟨.established, .negated, .undetermined, .negated⟩).applies = .established ∧
    (evaluateApplicability ⟨.established, .negated, .undetermined, .established⟩).applies = .negated ∧
    (evaluateApplicability ⟨.established, .established, .negated, .negated⟩).applies = .negated ∧
    art3TerritorialRule.expected ⟨.negated, .established⟩ = .established ∧
    (art6SurveyRule.expected ⟨.established, .established, .established⟩).mustPublishResult = .negated := by
  decide

/-! ## 逐条机器核验投影（第 1 至 9 条） -/

@[legal_model] def art2EnergyListModel : LegalModel (List RenewableEnergySource) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 2) "1"
    "本法所称可再生能源，是指风能、太阳能、水能、生物质能、地热能、海洋能等非化石能源。").literalModel
    "第 2 条第 1 款明列风能、太阳能、水能、生物质能、地热能、海洋能六类典型可再生能源，并以“等非化石能源”保留开放外延。"
    "仅核对第 2 条第 1 款定义明列范围，不自动涵盖化石能源或第 3 款豁免情形。"
    [.wind, .solar, .hydro, .biomass, .geothermal, .ocean, .otherNonFossil]

@[legal_model] def art2EnergyListMapping : LegalModel.EnumerationMapping art2EnergyListModel :=
  art2EnergyListModel.mapAtoms [
    ("风能", .wind),
    ("太阳能", .solar),
    ("水能", .hydro),
    ("生物质能", .biomass),
    ("地热能", .geothermal),
    ("海洋能", .ocean),
    ("等非化石能源", .otherNonFossil)]

@[legal_model, legal_non_action] inductive GeneralPlanningClause where
  | art1p1Purpose
  | art2p1Definition
  | art2p2HydroApproval
  | art2p3StoveExemption
  | art3p1Territory
  | art4p1PriorityMarket
  | art4p2EqualParticipation
  | art5p1CentralEnergy
  | art5p1CentralDepartments
  | art5p2LocalEnergy
  | art5p2LocalDepartments
  | art6p1NationalSurvey
  | art6p2DepartmentSurvey
  | art6p3SurveyDisclosure
  | art7p1NationalTarget
  | art7p2RegionalTarget
  | art8p1NationalPlan
  | art8p2DepartmentalPlans
  | art8p3ProvincialPlan
  | art8p4PlanDisclosure
  | art8p5PlanModification
  | art9p1PlanPrinciplesContents
  | art9p2ConsultationAndDemo
  deriving DecidableEq, Repr

@[legal_model] def art1p1Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 1) "1"
    "为了促进可再生能源的开发利用，增加能源供应，改善能源结构，保障能源安全，保护环境，实现经济社会的可持续发展，制定本法。").literalModel
    "第 1 条确立促进可再生能源开发利用与可持续发展的立法目的。"
    "仅核对第 1 条第 1 款规范。"
    [.art1p1Purpose]

@[legal_model] def art1p1Mapping : LegalModel.EnumerationMapping art1p1Model :=
  art1p1Model.mapSingleExplicit
    "为了促进可再生能源的开发利用，增加能源供应，改善能源结构，保障能源安全，保护环境，实现经济社会的可持续发展，制定本法。"
    [.art1p1Purpose]

@[norm_projection] def art1p1Projection : LegalModel.EnumerationProjection art1p1Model :=
  art1p1Mapping.statement .purpose "国家"
    (decode := art1p1Mapping.decodeExact
      "制定本法以促进可再生能源的开发利用，增加能源供应，改善能源结构，保障能源安全，保护环境，实现经济社会的可持续发展"
      "为了促进可再生能源的开发利用，增加能源供应，改善能源结构，保障能源安全，保护环境，实现经济社会的可持续发展，制定本法。")

@[legal_model] def art2p1Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 2) "1"
    "本法所称可再生能源，是指风能、太阳能、水能、生物质能、地热能、海洋能等非化石能源。").literalModel
    "第 2 条第 1 款界定可再生能源的法定定义范围。"
    "仅核对第 2 条第 1 款规范。"
    [.art2p1Definition]

@[legal_model] def art2p1Mapping : LegalModel.EnumerationMapping art2p1Model :=
  art2p1Model.mapSingleExplicit
    "本法所称可再生能源，是指风能、太阳能、水能、生物质能、地热能、海洋能等非化石能源。"
    [.art2p1Definition]

@[norm_projection] def art2p1Projection : LegalModel.EnumerationProjection art2p1Model :=
  art2p1Mapping.statement .composition "本法"
    (decode := art2p1Mapping.decodeExact
      "可再生能源是指风能、太阳能、水能、生物质能、地热能、海洋能等非化石能源"
      "本法所称可再生能源，是指风能、太阳能、水能、生物质能、地热能、海洋能等非化石能源。")

@[legal_model] def art2p2Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 2) "2"
    "水力发电对本法的适用，由国务院能源主管部门规定，报国务院批准。").literalModel
    "第 2 条第 2 款规定水力发电适用本法由国务院能源主管部门规定并报国务院批准。"
    "仅核对第 2 条第 2 款规范。"
    [.art2p2HydroApproval]

@[legal_model] def art2p2Mapping : LegalModel.EnumerationMapping art2p2Model :=
  art2p2Model.mapSingleExplicit
    "水力发电对本法的适用，由国务院能源主管部门规定，报国务院批准。"
    [.art2p2HydroApproval]

@[norm_projection] def art2p2Projection : LegalModel.EnumerationProjection art2p2Model :=
  art2p2Mapping.statement .authority "国务院能源主管部门"
    (decode := art2p2Mapping.decodeExact
      "规定水力发电对本法的适用，报国务院批准"
      "水力发电对本法的适用，由国务院能源主管部门规定，报国务院批准。")

@[legal_model] def art2p3Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 2) "3"
    "通过低效率炉灶直接燃烧方式利用秸秆、薪柴、粪便等，不适用本法。").literalModel
    "第 2 条第 3 款规定低效率炉灶直接燃烧利用秸秆、薪柴、粪便等不适用本法。"
    "仅核对第 2 条第 3 款规范。"
    [.art2p3StoveExemption]

@[legal_model] def art2p3Mapping : LegalModel.EnumerationMapping art2p3Model :=
  art2p3Model.mapSingleExplicit
    "通过低效率炉灶直接燃烧方式利用秸秆、薪柴、粪便等，不适用本法。"
    [.art2p3StoveExemption]

@[norm_projection] def art2p3Projection : LegalModel.EnumerationProjection art2p3Model :=
  art2p3Mapping.statement .exemption "通过低效率炉灶直接燃烧方式利用秸秆、薪柴、粪便等"
    (decode := art2p3Mapping.decodeExact
      "不适用本法"
      "通过低效率炉灶直接燃烧方式利用秸秆、薪柴、粪便等，不适用本法。")

@[legal_model] def art3p1Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 3) "1"
    "本法适用于中华人民共和国领域和管辖的其他海域。").literalModel
    "第 3 条规定本法适用于中华人民共和国领域和管辖的其他海域。"
    "仅核对第 3 条第 1 款规范。"
    [.art3p1Territory]

@[legal_model] def art3p1Mapping : LegalModel.EnumerationMapping art3p1Model :=
  art3p1Model.mapSingleExplicit
    "本法适用于中华人民共和国领域和管辖的其他海域。"
    [.art3p1Territory]

@[norm_projection] def art3p1Projection : LegalModel.EnumerationProjection art3p1Model :=
  art3p1Mapping.statement .purpose "本法"
    (decode := art3p1Mapping.decodeExact
      "适用于中华人民共和国领域和管辖的其他海域"
      "本法适用于中华人民共和国领域和管辖的其他海域。")
    (territorialScope := some "中华人民共和国领域和管辖的其他海域")

@[legal_model] def art4p1Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 4) "1"
    "国家将可再生能源的开发利用列为能源发展的优先领域，通过制定可再生能源开发利用总量目标和采取相应措施，推动可再生能源市场的建立和发展。").literalModel
    "第 4 条第 1 款确立可再生能源优先发展与总量目标推动市场建立发展的方针。"
    "仅核对第 4 条第 1 款规范。"
    [.art4p1PriorityMarket]

@[legal_model] def art4p1Mapping : LegalModel.EnumerationMapping art4p1Model :=
  art4p1Model.mapSingleExplicit
    "国家将可再生能源的开发利用列为能源发展的优先领域，通过制定可再生能源开发利用总量目标和采取相应措施，推动可再生能源市场的建立和发展。"
    [.art4p1PriorityMarket]

@[norm_projection] def art4p1Projection : LegalModel.EnumerationProjection art4p1Model :=
  art4p1Mapping.statement .purpose "国家"
    (decode := art4p1Mapping.decodeExact
      "将可再生能源的开发利用列为能源发展的优先领域，通过制定可再生能源开发利用总量目标和采取相应措施，推动可再生能源市场的建立和发展"
      "国家将可再生能源的开发利用列为能源发展的优先领域，通过制定可再生能源开发利用总量目标和采取相应措施，推动可再生能源市场的建立和发展。")

@[legal_model] def art4p2Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 4) "2"
    "国家鼓励各种所有制经济主体参与可再生能源的开发利用，依法保护可再生能源开发利用者的合法权益。").literalModel
    "第 4 条第 2 款规定国家鼓励各种所有制经济主体参与并依法保护开发利用者合法权益。"
    "仅核对第 4 条第 2 款规范。"
    [.art4p2EqualParticipation]

@[legal_model] def art4p2Mapping : LegalModel.EnumerationMapping art4p2Model :=
  art4p2Model.mapSingleExplicit
    "国家鼓励各种所有制经济主体参与可再生能源的开发利用，依法保护可再生能源开发利用者的合法权益。"
    [.art4p2EqualParticipation]

@[norm_projection] def art4p2Projection : LegalModel.EnumerationProjection art4p2Model :=
  art4p2Mapping.statement .duty "国家"
    (decode := art4p2Mapping.decodeExact
      "鼓励各种所有制经济主体参与可再生能源的开发利用，依法保护可再生能源开发利用者的合法权益"
      "国家鼓励各种所有制经济主体参与可再生能源的开发利用，依法保护可再生能源开发利用者的合法权益。")

@[legal_model] def art5p1EnergyModel : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 5) "1"
    "国务院能源主管部门对全国可再生能源的开发利用实施统一管理。").literalModel
    "第 5 条第 1 款前句规定国务院能源主管部门对全国实施统一管理。"
    "仅核对第 5 条第 1 款前句。"
    [.art5p1CentralEnergy]

@[legal_model] def art5p1EnergyMapping : LegalModel.EnumerationMapping art5p1EnergyModel :=
  art5p1EnergyModel.mapSingleExplicit
    "国务院能源主管部门对全国可再生能源的开发利用实施统一管理。"
    [.art5p1CentralEnergy]

@[norm_projection] def art5p1EnergyProjection : LegalModel.EnumerationProjection art5p1EnergyModel :=
  art5p1EnergyMapping.statement .authority "国务院能源主管部门"
    (decode := art5p1EnergyMapping.decodeExact
      "对全国可再生能源的开发利用实施统一管理"
      "国务院能源主管部门对全国可再生能源的开发利用实施统一管理。")
    (territorialScope := some "全国")

@[legal_model] def art5p1DeptModel : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 5) "1"
    "国务院有关部门在各自的职责范围内负责有关的可再生能源开发利用管理工作。").literalModel
    "第 5 条第 1 款后句规定国务院有关部门在各自职责范围内负责有关管理工作。"
    "仅核对第 5 条第 1 款后句。"
    [.art5p1CentralDepartments]

@[legal_model] def art5p1DeptMapping : LegalModel.EnumerationMapping art5p1DeptModel :=
  art5p1DeptModel.mapSingleExplicit
    "国务院有关部门在各自的职责范围内负责有关的可再生能源开发利用管理工作。"
    [.art5p1CentralDepartments]

@[norm_projection] def art5p1DeptProjection : LegalModel.EnumerationProjection art5p1DeptModel :=
  art5p1DeptMapping.statement .duty "国务院有关部门"
    (decode := art5p1DeptMapping.decodeExact
      "在各自的职责范围内负责有关的可再生能源开发利用管理工作"
      "国务院有关部门在各自的职责范围内负责有关的可再生能源开发利用管理工作。")

@[legal_model] def art5p2EnergyModel : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 5) "2"
    "县级以上地方人民政府管理能源工作的部门负责本行政区域内可再生能源开发利用的管理工作。").literalModel
    "第 5 条第 2 款前句规定县级以上地方能源管理部门负责本行政区域管理工作。"
    "仅核对第 5 条第 2 款前句。"
    [.art5p2LocalEnergy]

@[legal_model] def art5p2EnergyMapping : LegalModel.EnumerationMapping art5p2EnergyModel :=
  art5p2EnergyModel.mapSingleExplicit
    "县级以上地方人民政府管理能源工作的部门负责本行政区域内可再生能源开发利用的管理工作。"
    [.art5p2LocalEnergy]

@[norm_projection] def art5p2EnergyProjection : LegalModel.EnumerationProjection art5p2EnergyModel :=
  art5p2EnergyMapping.statement .duty "县级以上地方人民政府管理能源工作的部门"
    (decode := art5p2EnergyMapping.decodeExact
      "负责本行政区域内可再生能源开发利用的管理工作"
      "县级以上地方人民政府管理能源工作的部门负责本行政区域内可再生能源开发利用的管理工作。")
    (territorialScope := some "本行政区域")

@[legal_model] def art5p2DeptModel : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 5) "2"
    "县级以上地方人民政府有关部门在各自的职责范围内负责有关的可再生能源开发利用管理工作。").literalModel
    "第 5 条第 2 款后句规定县级以上地方有关部门在各自职责范围内负责有关管理工作。"
    "仅核对第 5 条第 2 款后句。"
    [.art5p2LocalDepartments]

@[legal_model] def art5p2DeptMapping : LegalModel.EnumerationMapping art5p2DeptModel :=
  art5p2DeptModel.mapSingleExplicit
    "县级以上地方人民政府有关部门在各自的职责范围内负责有关的可再生能源开发利用管理工作。"
    [.art5p2LocalDepartments]

@[norm_projection] def art5p2DeptProjection : LegalModel.EnumerationProjection art5p2DeptModel :=
  art5p2DeptMapping.statement .duty "县级以上地方人民政府有关部门"
    (decode := art5p2DeptMapping.decodeExact
      "在各自的职责范围内负责有关的可再生能源开发利用管理工作"
      "县级以上地方人民政府有关部门在各自的职责范围内负责有关的可再生能源开发利用管理工作。")

@[legal_model] def art6p1Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 6) "1"
    "国务院能源主管部门负责组织和协调全国可再生能源资源的调查，并会同国务院有关部门组织制定资源调查的技术规范。").literalModel
    "第 6 条第 1 款赋予国务院能源主管部门组织协调全国资源调查并会同有关部门制定技术规范的职责权限。"
    "仅核对第 6 条第 1 款规范；上游抽取将“负责组织和协调”归入权限（.power），与行政职权职责合一特征相应。"
    [.art6p1NationalSurvey]

@[legal_model] def art6p1Mapping : LegalModel.EnumerationMapping art6p1Model :=
  art6p1Model.mapSingleExplicit
    "国务院能源主管部门负责组织和协调全国可再生能源资源的调查，并会同国务院有关部门组织制定资源调查的技术规范。"
    [.art6p1NationalSurvey]

@[norm_projection] def art6p1Projection : LegalModel.EnumerationProjection art6p1Model :=
  art6p1Mapping.statement .authority "国务院能源主管部门"
    (decode := art6p1Mapping.decodeExact
      "负责组织和协调全国可再生能源资源的调查，并会同国务院有关部门组织制定资源调查的技术规范"
      "国务院能源主管部门负责组织和协调全国可再生能源资源的调查，并会同国务院有关部门组织制定资源调查的技术规范。")
    (territorialScope := some "全国")

@[legal_model] def art6p2Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 6) "2"
    "国务院有关部门在各自的职责范围内负责相关可再生能源资源的调查，调查结果报国务院能源主管部门汇总。").literalModel
    "第 6 条第 2 款规定国务院有关部门负责职责范围内资源调查并报国务院能源主管部门汇总。"
    "仅核对第 6 条第 2 款规范。"
    [.art6p2DepartmentSurvey]

@[legal_model] def art6p2Mapping : LegalModel.EnumerationMapping art6p2Model :=
  art6p2Model.mapSingleExplicit
    "国务院有关部门在各自的职责范围内负责相关可再生能源资源的调查，调查结果报国务院能源主管部门汇总。"
    [.art6p2DepartmentSurvey]

@[norm_projection] def art6p2Projection : LegalModel.EnumerationProjection art6p2Model :=
  art6p2Mapping.statement .duty "国务院有关部门"
    (decode := art6p2Mapping.decodeExact
      "在各自的职责范围内负责相关可再生能源资源的调查，调查结果报国务院能源主管部门汇总"
      "国务院有关部门在各自的职责范围内负责相关可再生能源资源的调查，调查结果报国务院能源主管部门汇总。")

@[legal_model] def art6p3Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 6) "3"
    "可再生能源资源的调查结果应当公布；但是，国家规定需要保密的内容除外。").literalModel
    "第 6 条第 3 款规定资源调查结果应当公布，但国家规定需要保密的内容除外。"
    "仅核对第 6 条第 3 款规范。"
    [.art6p3SurveyDisclosure]

@[legal_model] def art6p3Mapping : LegalModel.EnumerationMapping art6p3Model :=
  art6p3Model.mapSingleExplicit
    "可再生能源资源的调查结果应当公布；但是，国家规定需要保密的内容除外。"
    [.art6p3SurveyDisclosure]

@[norm_projection] def art6p3Projection : LegalModel.EnumerationProjection art6p3Model :=
  art6p3Mapping.statement .duty "可再生能源资源的调查结果"
    (decode := art6p3Mapping.decodeExact
      "应当公布"
      "可再生能源资源的调查结果应当公布；但是，国家规定需要保密的内容除外。")
    (exceptions := ["国家规定需要保密的内容除外"])

@[legal_model] def art7p1Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 7) "1"
    "国务院能源主管部门根据全国能源需求与可再生能源资源实际状况，制定全国可再生能源开发利用中长期总量目标，报国务院批准后执行，并予公布。").literalModel
    "第 7 条第 1 款规定全国可再生能源开发利用中长期总量目标的制定、批准、执行与公布。"
    "仅核对第 7 条第 1 款规范。"
    [.art7p1NationalTarget]

@[legal_model] def art7p1Mapping : LegalModel.EnumerationMapping art7p1Model :=
  art7p1Model.mapSingleExplicit
    "国务院能源主管部门根据全国能源需求与可再生能源资源实际状况，制定全国可再生能源开发利用中长期总量目标，报国务院批准后执行，并予公布。"
    [.art7p1NationalTarget]

@[norm_projection] def art7p1Projection : LegalModel.EnumerationProjection art7p1Model :=
  art7p1Mapping.statement .procedure "国务院能源主管部门"
    (decode := art7p1Mapping.decodeExact
      "制定全国可再生能源开发利用中长期总量目标，报国务院批准后执行，并予公布"
      "国务院能源主管部门根据全国能源需求与可再生能源资源实际状况，制定全国可再生能源开发利用中长期总量目标，报国务院批准后执行，并予公布。")
    (prerequisites := ["根据全国能源需求与可再生能源资源实际状况"])
    (territorialScope := some "全国")

@[legal_model] def art7p2Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 7) "2"
    "国务院能源主管部门根据前款规定的总量目标和省、自治区、直辖市经济发展与可再生能源资源实际状况，会同省、自治区、直辖市人民政府确定各行政区域可再生能源开发利用中长期目标，并予公布。").literalModel
    "第 7 条第 2 款规定各省级行政区域中长期目标的会同确定与公布。"
    "仅核对第 7 条第 2 款规范。"
    [.art7p2RegionalTarget]

@[legal_model] def art7p2Mapping : LegalModel.EnumerationMapping art7p2Model :=
  art7p2Model.mapSingleExplicit
    "国务院能源主管部门根据前款规定的总量目标和省、自治区、直辖市经济发展与可再生能源资源实际状况，会同省、自治区、直辖市人民政府确定各行政区域可再生能源开发利用中长期目标，并予公布。"
    [.art7p2RegionalTarget]

@[norm_projection] def art7p2Projection : LegalModel.EnumerationProjection art7p2Model :=
  art7p2Mapping.statement .procedure "国务院能源主管部门"
    (decode := art7p2Mapping.decodeExact
      "会同省、自治区、直辖市人民政府确定各行政区域可再生能源开发利用中长期目标，并予公布"
      "国务院能源主管部门根据前款规定的总量目标和省、自治区、直辖市经济发展与可再生能源资源实际状况，会同省、自治区、直辖市人民政府确定各行政区域可再生能源开发利用中长期目标，并予公布。")
    (prerequisites := ["根据前款规定的总量目标和省、自治区、直辖市经济发展与可再生能源资源实际状况"])
    (territorialScope := some "各行政区域")

@[legal_model] def art8p1Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 8) "1"
    "国务院能源主管部门会同国务院有关部门，根据全国可再生能源开发利用中长期总量目标和可再生能源技术发展状况，编制全国可再生能源开发利用规划，报国务院批准后实施。").literalModel
    "第 8 条第 1 款规定全国可再生能源开发利用规划的编制与报批实施。"
    "仅核对第 8 条第 1 款规范。"
    [.art8p1NationalPlan]

@[legal_model] def art8p1Mapping : LegalModel.EnumerationMapping art8p1Model :=
  art8p1Model.mapSingleExplicit
    "国务院能源主管部门会同国务院有关部门，根据全国可再生能源开发利用中长期总量目标和可再生能源技术发展状况，编制全国可再生能源开发利用规划，报国务院批准后实施。"
    [.art8p1NationalPlan]

@[norm_projection] def art8p1Projection : LegalModel.EnumerationProjection art8p1Model :=
  art8p1Mapping.statement .procedure "国务院能源主管部门会同国务院有关部门"
    (decode := art8p1Mapping.decodeExact
      "编制全国可再生能源开发利用规划，报国务院批准后实施"
      "国务院能源主管部门会同国务院有关部门，根据全国可再生能源开发利用中长期总量目标和可再生能源技术发展状况，编制全国可再生能源开发利用规划，报国务院批准后实施。")
    (prerequisites := ["根据全国可再生能源开发利用中长期总量目标和可再生能源技术发展状况"])
    (territorialScope := some "全国")

@[legal_model] def art8p2Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 8) "2"
    "国务院有关部门应当制定有利于促进全国可再生能源开发利用中长期总量目标实现的相关规划。").literalModel
    "第 8 条第 2 款要求国务院有关部门制定促进全国总量目标实现的相关规划。"
    "仅核对第 8 条第 2 款规范。"
    [.art8p2DepartmentalPlans]

@[legal_model] def art8p2Mapping : LegalModel.EnumerationMapping art8p2Model :=
  art8p2Model.mapSingleExplicit
    "国务院有关部门应当制定有利于促进全国可再生能源开发利用中长期总量目标实现的相关规划。"
    [.art8p2DepartmentalPlans]

@[norm_projection] def art8p2Projection : LegalModel.EnumerationProjection art8p2Model :=
  art8p2Mapping.statement .duty "国务院有关部门"
    (decode := art8p2Mapping.decodeExact
      "应当制定有利于促进全国可再生能源开发利用中长期总量目标实现的相关规划"
      "国务院有关部门应当制定有利于促进全国可再生能源开发利用中长期总量目标实现的相关规划。")

@[legal_model] def art8p3Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 8) "3"
    "省、自治区、直辖市人民政府管理能源工作的部门会同本级人民政府有关部门，依据全国可再生能源开发利用规划和本行政区域可再生能源开发利用中长期目标，编制本行政区域可再生能源开发利用规划，经本级人民政府批准后，报国务院能源主管部门和国家电力监管机构备案，并组织实施。").literalModel
    "第 8 条第 3 款规定省级行政区域可再生能源规划的编制、批准、双备案与组织实施。"
    "仅核对第 8 条第 3 款规范。"
    [.art8p3ProvincialPlan]

@[legal_model] def art8p3Mapping : LegalModel.EnumerationMapping art8p3Model :=
  art8p3Model.mapSingleExplicit
    "省、自治区、直辖市人民政府管理能源工作的部门会同本级人民政府有关部门，依据全国可再生能源开发利用规划和本行政区域可再生能源开发利用中长期目标，编制本行政区域可再生能源开发利用规划，经本级人民政府批准后，报国务院能源主管部门和国家电力监管机构备案，并组织实施。"
    [.art8p3ProvincialPlan]

@[norm_projection] def art8p3Projection : LegalModel.EnumerationProjection art8p3Model :=
  art8p3Mapping.statement .procedure "省、自治区、直辖市人民政府管理能源工作的部门会同本级人民政府有关部门"
    (decode := art8p3Mapping.decodeExact
      "编制本行政区域可再生能源开发利用规划，经本级人民政府批准后，报国务院能源主管部门和国家电力监管机构备案，并组织实施"
      "省、自治区、直辖市人民政府管理能源工作的部门会同本级人民政府有关部门，依据全国可再生能源开发利用规划和本行政区域可再生能源开发利用中长期目标，编制本行政区域可再生能源开发利用规划，经本级人民政府批准后，报国务院能源主管部门和国家电力监管机构备案，并组织实施。")
    (prerequisites := ["依据全国可再生能源开发利用规划和本行政区域可再生能源开发利用中长期目标"])
    (territorialScope := some "本行政区域")

@[legal_model] def art8p4Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 8) "4"
    "经批准的规划应当公布；但是，国家规定需要保密的内容除外。").literalModel
    "第 8 条第 4 款规定经批准规划的公布义务及国家保密例外。"
    "仅核对第 8 条第 4 款规范。"
    [.art8p4PlanDisclosure]

@[legal_model] def art8p4Mapping : LegalModel.EnumerationMapping art8p4Model :=
  art8p4Model.mapSingleExplicit
    "经批准的规划应当公布；但是，国家规定需要保密的内容除外。"
    [.art8p4PlanDisclosure]

@[norm_projection] def art8p4Projection : LegalModel.EnumerationProjection art8p4Model :=
  art8p4Mapping.statement .duty "经批准的规划"
    (decode := art8p4Mapping.decodeExact
      "应当公布"
      "经批准的规划应当公布；但是，国家规定需要保密的内容除外。")
    (exceptions := ["国家规定需要保密的内容除外"])

@[legal_model] def art8p5Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 8) "5"
    "经批准的规划需要修改的，须经原批准机关批准。").literalModel
    "第 8 条第 5 款规定经批准的规划修改须经原批准机关批准。"
    "仅核对第 8 条第 5 款规范。"
    [.art8p5PlanModification]

@[legal_model] def art8p5Mapping : LegalModel.EnumerationMapping art8p5Model :=
  art8p5Model.mapSingleExplicit
    "经批准的规划需要修改的，须经原批准机关批准。"
    [.art8p5PlanModification]

@[norm_projection] def art8p5Projection : LegalModel.EnumerationProjection art8p5Model :=
  art8p5Mapping.statement .procedure "经批准的规划"
    (decode := art8p5Mapping.decodeExact
      "需要修改的，须经原批准机关批准"
      "经批准的规划需要修改的，须经原批准机关批准。")
    (prerequisites := ["经批准的规划需要修改"])

@[legal_model] def art9p1Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 9) "1"
    "编制可再生能源开发利用规划，应当遵循因地制宜、统筹兼顾、合理布局、有序发展的原则，对风能、太阳能、水能、生物质能、地热能、海洋能等可再生能源的开发利用作出统筹安排。规划内容应当包括发展目标、主要任务、区域布局、重点项目、实施进度、配套电网建设、服务体系和保障措施等。").literalModel
    "第 9 条第 1 款规定规划编制的原则、能源统筹范围与规划必含要素。"
    "仅核对第 9 条第 1 款规范。"
    [.art9p1PlanPrinciplesContents]

@[legal_model] def art9p1Mapping : LegalModel.EnumerationMapping art9p1Model :=
  art9p1Model.mapSingleExplicit
    "编制可再生能源开发利用规划，应当遵循因地制宜、统筹兼顾、合理布局、有序发展的原则，对风能、太阳能、水能、生物质能、地热能、海洋能等可再生能源的开发利用作出统筹安排。规划内容应当包括发展目标、主要任务、区域布局、重点项目、实施进度、配套电网建设、服务体系和保障措施等。"
    [.art9p1PlanPrinciplesContents]

@[norm_projection] def art9p1Projection : LegalModel.EnumerationProjection art9p1Model :=
  art9p1Mapping.statement .procedure "编制可再生能源开发利用规划"
    (decode := art9p1Mapping.decodeExact
      "应当遵循因地制宜、统筹兼顾、合理布局、有序发展的原则，对风能、太阳能、水能、生物质能、地热能、海洋能等可再生能源的开发利用作出统筹安排。规划内容应当包括发展目标、主要任务、区域布局、重点项目、实施进度、配套电网建设、服务体系和保障措施等"
      "编制可再生能源开发利用规划，应当遵循因地制宜、统筹兼顾、合理布局、有序发展的原则，对风能、太阳能、水能、生物质能、地热能、海洋能等可再生能源的开发利用作出统筹安排。规划内容应当包括发展目标、主要任务、区域布局、重点项目、实施进度、配套电网建设、服务体系和保障措施等。")

@[legal_model] def art9p2Model : LegalModel (List GeneralPlanningClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 9) "2"
    "组织编制机关应当征求有关单位、专家和公众的意见，进行科学论证。").literalModel
    "第 9 条第 2 款要求组织编制机关征求有关单位、专家和公众意见并进行科学论证。"
    "仅核对第 9 条第 2 款规范。"
    [.art9p2ConsultationAndDemo]

@[legal_model] def art9p2Mapping : LegalModel.EnumerationMapping art9p2Model :=
  art9p2Model.mapSingleExplicit
    "组织编制机关应当征求有关单位、专家和公众的意见，进行科学论证。"
    [.art9p2ConsultationAndDemo]

@[norm_projection] def art9p2Projection : LegalModel.EnumerationProjection art9p2Model :=
  art9p2Mapping.statement .procedure "组织编制机关"
    (decode := art9p2Mapping.decodeExact
      "应当征求有关单位、专家和公众的意见，进行科学论证"
      "组织编制机关应当征求有关单位、专家和公众的意见，进行科学论证。")

end CnLaw.Semantics.Ecology.RenewableEnergy.GeneralAndPlanning
