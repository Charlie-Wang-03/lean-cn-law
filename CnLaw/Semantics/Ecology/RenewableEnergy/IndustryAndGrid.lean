import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国可再生能源法》产业指导、技术支持与推广应用（第 10 至 18 条）

版别：`2009-12-26`（全国人大常委会修正决定，自 `2010-04-01` 施行；`cn_07_014`）。

本模块覆盖第三章产业指导与技术支持（第 10 至 12 条）与第四章推广与应用（第 13 至 18 条）：
- 第 10 至 12 条：产业发展指导目录、国家并网与产品技术标准、国家标准缺省时的行业标准制定与备案、科研高技术产业优先及普通/职业教育纳入；
- 第 13 至 15 条：并网发电项目许可或备案准入、多人申请同一项目许可时的强制招标、全额保障性收购制度与电网企业并网协议及全额收购义务、发电企业配合保障电网安全义务、电网建设吸纳能力提升、未覆盖电网地区独立电力系统扶持；
- 第 16 至 18 条：生物质燃气/热力入网接收义务、生物液体燃料纳入石油销售体系义务、太阳能建筑结合技术规范与房地产开发企业必备条件义务、已建成建筑物住户安装太阳能系统的品质安全前提与“当事人另有约定”例外、农村地区可再生能源规划推广与县级以上人民政府财政支持义务。

关于第 13 条第 3 款与第 14 条第 2 款：
- 上游 `CnLawNational.N.Ecology.S014.i_28`（第 13 条第 3 款）的 `quote` 遗漏句首 22 字“建设应当取得行政许可的可再生能源并网发电项目，”，本模块对完整官方原文与上游引文分段分别建立逐字词义映射，仅对上游引文一致部分声明 `@[norm_projection]`；
- 上游 `CnLawNational.N.Ecology.S014.i_30`（第 14 条第 2 款）将后半句仅由国务院能源主管部门会同国家电力监管机构执行的“在年度中督促落实”合并归入含国务院财政部门在内的三部门主体，本模块保留第 14 条第 2 款完整逐字词义映射而不声明 `@[norm_projection]`，避免掩盖上游主体归属偏差。
-/

namespace CnLaw.Semantics.Ecology.RenewableEnergy.IndustryAndGrid
open CnLaw CnLaw.Organization

/-! ## 第三章：产业指导与技术支持（第 10 至 12 条） -/

/-- 第 10 条可再生能源产业发展指导目录的制定依据与公布。 -/
@[legal_model] structure GuidanceCatalogCase where
  basedOnNationalPlan : FactStatus
  formulatedByNationalEnergyAuthority : FactStatus

@[legal_model] def art10CatalogRule : LegalModel (GuidanceCatalogCase → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 10) "1"
      "国务院能源主管部门根据全国可再生能源开发利用规划，制定、公布可再生能源产业发展指导目录。")
    "国务院能源主管部门依据全国可再生能源开发利用规划制定并公布可再生能源产业发展指导目录。"
    "目录列入与否在第五、六章进一步作为优惠贷款与税收优惠的法定前提。"
    (fun c => c.basedOnNationalPlan.and c.formulatedByNationalEnergyAuthority)
    (externalFacts := ["是否依据全国可再生能源开发利用规划、是否由国务院能源主管部门制定公布。"])

theorem art10_catalog_iff (c : GuidanceCatalogCase) :
    (art10CatalogRule.expected c = .established ↔
      c.basedOnNationalPlan = .established ∧ c.formulatedByNationalEnergyAuthority = .established) ∧
    (art10CatalogRule.expected c = .negated ↔
      c.basedOnNationalPlan = .negated ∨ c.formulatedByNationalEnergyAuthority = .negated) := by
  simp only [art10CatalogRule, LegalModel.literal,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, iff_self, and_self]

/-- 第 11 条国家标准与行业标准层级边界：仅国家标准未作规定的技术要求，国务院有关部门方可制定行业标准并备案。 -/
@[legal_model] structure TechnicalStandardCase where
  isGridOrUnifiedNationalRequirement : FactStatus
  coveredByNationalStandard : FactStatus
  filedWithStandardizationAuthority : FactStatus

@[legal_model] structure TechnicalStandardOutcome where
  nationalStandardDuty : FactStatus
  sectorStandardPermitted : FactStatus
  sectorStandardCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11StandardRule :
    LegalModel (TechnicalStandardCase → TechnicalStandardOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 11) "2"
      "对前款规定的国家标准中未作规定的技术要求，国务院有关部门可以制定相关的行业标准，并报国务院标准化行政主管部门备案。")
    "并网技术标准与全国统一技术要求由国务院标准化行政主管部门制定国家标准；仅对国家标准未作规定的技术要求，国务院有关部门方可制定行业标准并报备案。"
    "国家标准已有规定时，直接排除本款项下补充性行业标准的许可范围。"
    (fun c =>
      let natDuty := c.isGridOrUnifiedNationalRequirement
      let sectorPerm := c.coveredByNationalStandard.not
      let sectorOk := sectorPerm.and c.filedWithStandardizationAuthority
      ⟨natDuty, sectorPerm, sectorOk⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 11) "1"
        "国务院标准化行政主管部门应当制定、公布国家可再生能源电力的并网技术标准和其他需要在全国范围内统一技术要求的有关可再生能源技术和产品的国家标准。")
        "第 11 条第 1 款确立国家并网及全国统一技术标准的制定公布义务。"])
    (externalFacts := ["技术要求是否属全国统一范围、国家标准是否已作规定、行业标准是否已报备案。"])

theorem art11_sector_standard_requires_national_gap (c : TechnicalStandardCase) :
    ((art11StandardRule.expected c).sectorStandardPermitted = .established ↔
      c.coveredByNationalStandard = .negated) ∧
    ((art11StandardRule.expected c).sectorStandardCompliant = .established ↔
      c.coveredByNationalStandard = .negated ∧ c.filedWithStandardizationAuthority = .established) := by
  simp only [art11StandardRule, LegalModel.literal,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, iff_self, and_self]

theorem art11_national_standard_blocks_sector_override (c : TechnicalStandardCase)
    (hCovered : c.coveredByNationalStandard = .established) :
    (art11StandardRule.expected c).sectorStandardPermitted = .negated ∧
    (art11StandardRule.expected c).sectorStandardCompliant = .negated := by
  cases c.filedWithStandardizationAuthority <;>
    simp [art11StandardRule, LegalModel.literal, hCovered, FactStatus.not, FactStatus.and]

/-- 第 12 条科技研发产业化优先与教育课程纳入义务。 -/
@[legal_model] structure ResearchAndEducationCase where
  includedInNationalTechPlans : FactStatus
  fiscalResearchSupportArranged : FactStatus
  includedInGeneralEducation : FactStatus
  includedInVocationalEducation : FactStatus

@[legal_model] structure ResearchAndEducationOutcome where
  researchAndIndustryPriorityFulfilled : FactStatus
  educationCurriculumDutyFulfilled : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12ResearchEducationRule :
    LegalModel (ResearchAndEducationCase → ResearchAndEducationOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 12) "2"
      "国务院教育行政部门应当将可再生能源知识和技术纳入普通教育、职业教育课程。")
    "国家将可再生能源科研与产业化纳入国家科技及高技术产业发展规划并安排资金支持；国务院教育行政部门应当将其知识和技术同时纳入普通教育和职业教育课程。"
    "普通教育与职业教育均为必备纳入范围，缺一即未完全履行第 12 条第 2 款义务。"
    (fun c =>
      ⟨c.includedInNationalTechPlans.and c.fiscalResearchSupportArranged,
       c.includedInGeneralEducation.and c.includedInVocationalEducation⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 12) "1"
        "国家将可再生能源开发利用的科学技术研究和产业化发展列为科技发展与高技术产业发展的优先领域，纳入国家科技发展规划和高技术产业发展规划，并安排资金支持可再生能源开发利用的科学技术研究、应用示范和产业化发展，促进可再生能源开发利用的技术进步，降低可再生能源产品的生产成本，提高产品质量。")
        "第 12 条第 1 款规定科技研究与产业化优先纳入规划及资金支持。"])
    (externalFacts := ["国家规划纳入情况、科研示范资金安排、普通教育及职业教育课程设置。"])

theorem art12_education_requires_both_tracks (c : ResearchAndEducationCase) :
    (art12ResearchEducationRule.expected c).educationCurriculumDutyFulfilled = .established ↔
    c.includedInGeneralEducation = .established ∧ c.includedInVocationalEducation = .established := by
  simp only [art12ResearchEducationRule, LegalModel.literal, FactStatus.and_eq_established_iff]

/-! ## 第四章：推广与应用（第 13 至 18 条） -/

/-- 第 13 条并网发电项目行政许可/备案准入及多人申请强制招标条件。 -/
@[legal_model] structure GridProjectAccessCase where
  isGridConnectedProject : FactStatus
  requiresAdminLicense : FactStatus
  hasAdminLicense : FactStatus
  hasFilingRecord : FactStatus
  multipleLicenseApplicants : FactStatus

@[legal_model] structure GridProjectAccessOutcome where
  accessProcedureSatisfied : FactStatus
  biddingRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13GridAccessRule :
    LegalModel (GridProjectAccessCase → GridProjectAccessOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 13) "3"
      "建设应当取得行政许可的可再生能源并网发电项目，有多人申请同一项目许可的，应当依法通过招标确定被许可人。")
    "建设并网发电项目须依法取得行政许可或报送备案；仅当项目属于应当取得行政许可的并网发电项目且有多人申请同一项目许可时，才触发依法招标确定被许可人义务。"
    "不区分备案项目是否自愿招标；单人申请或仅需备案的项目不触发第 13 条第 3 款法定强制招标。"
    (fun c =>
      let accessOk := c.isGridConnectedProject.and
        ((c.requiresAdminLicense.and c.hasAdminLicense).or
          (c.requiresAdminLicense.not.and c.hasFilingRecord))
      let bidding := c.isGridConnectedProject.and
        (c.requiresAdminLicense.and c.multipleLicenseApplicants)
      ⟨accessOk, bidding⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 13) "1"
        "国家鼓励和支持可再生能源并网发电。")
        "第 13 条第 1 款确立并网发电鼓励政策。",
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 13) "2"
        "建设可再生能源并网发电项目，应当依照法律和国务院的规定取得行政许可或者报送备案。")
        "第 13 条第 2 款区分许可制与备案制准入义务。"])
    (externalFacts := ["是否属并网发电项目、依法应许可还是备案、是否已取证或备案、是否存在多人申请同一项目许可。"])

theorem art13_bidding_iff (c : GridProjectAccessCase) :
    (art13GridAccessRule.expected c).biddingRequired = .established ↔
    c.isGridConnectedProject = .established ∧
    c.requiresAdminLicense = .established ∧
    c.multipleLicenseApplicants = .established := by
  simp only [art13GridAccessRule, LegalModel.literal, FactStatus.and_eq_established_iff]

theorem art13_filing_only_no_mandatory_bidding (c : GridProjectAccessCase)
    (hFilingOnly : c.requiresAdminLicense = .negated) :
    (art13GridAccessRule.expected c).biddingRequired = .negated := by
  simp [art13GridAccessRule, LegalModel.literal, hFilingOnly,
    FactStatus.negated_and, FactStatus.and_negated]

/-- 第 14 条全额保障性收购与双向义务（电网企业全额收购与并网协议 + 发电企业配合电网安全）。 -/
@[legal_model] structure FullAcquisitionCase where
  builtPerRenewablePlan : FactStatus
  licensedOrFiled : FactStatus
  withinGridCoverage : FactStatus
  meetsGridConnectionStandard : FactStatus
  isGeneratorInGrid : FactStatus

@[legal_model] structure FullAcquisitionOutcome where
  gridMustSignAndAcquireAll : FactStatus
  generatorMustCooperateOnSecurity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14FullAcquisitionRule :
    LegalModel (FullAcquisitionCase → FullAcquisitionOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 14) "3"
      "电网企业应当与按照可再生能源开发利用规划建设，依法取得行政许可或者报送备案的可再生能源发电企业签订并网协议，全额收购其电网覆盖范围内符合并网技术标准的可再生能源并网发电项目的上网电量。发电企业有义务配合电网企业保障电网安全。")
    "可再生能源发电项目同时满足按规划建设、依法许可或备案、位于电网覆盖范围内及符合并网技术标准四项条件时，电网企业负有签订并网协议与全额收购上网电量的义务；发电企业负有配合电网企业保障电网安全的义务。"
    "第 2 款全额收购比重与优先调度办法及第 4 款电网建设吸纳能力义务在原文核验段一并绑定。"
    (fun c =>
      let acquire := c.builtPerRenewablePlan.and
        (c.licensedOrFiled.and
          (c.withinGridCoverage.and c.meetsGridConnectionStandard))
      let coop := c.isGeneratorInGrid.and c.withinGridCoverage
      ⟨acquire, coop⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 14) "1"
        "国家实行可再生能源发电全额保障性收购制度。")
        "第 14 条第 1 款确立全额保障性收购制度。",
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 14) "2"
        "国务院能源主管部门会同国家电力监管机构和国务院财政部门，按照全国可再生能源开发利用规划，确定在规划期内应当达到的可再生能源发电量占全部发电量的比重，制定电网企业优先调度和全额收购可再生能源发电的具体办法，并由国务院能源主管部门会同国家电力监管机构在年度中督促落实。")
        "第 14 条第 2 款规定比重目标、优先调度和全额收购具体办法及年度督促落实。",
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 14) "4"
        "电网企业应当加强电网建设，扩大可再生能源电力配置范围，发展和应用智能电网、储能等技术，完善电网运行管理，提高吸纳可再生能源电力的能力，为可再生能源发电提供上网服务。")
        "第 14 条第 4 款规定电网企业加强电网建设与吸纳能力提升义务。"])
    (externalFacts := ["是否按规划建设、是否依法许可或备案、是否在电网覆盖范围内、是否符合并网技术标准。"])

theorem art14_acquisition_iff (c : FullAcquisitionCase) :
    (art14FullAcquisitionRule.expected c).gridMustSignAndAcquireAll = .established ↔
    c.builtPerRenewablePlan = .established ∧
    c.licensedOrFiled = .established ∧
    c.withinGridCoverage = .established ∧
    c.meetsGridConnectionStandard = .established := by
  simp only [art14FullAcquisitionRule, LegalModel.literal, FactStatus.and_eq_established_iff]

theorem art14_noncompliant_standard_negates_acquisition (c : FullAcquisitionCase)
    (hBadStd : c.meetsGridConnectionStandard = .negated) :
    (art14FullAcquisitionRule.expected c).gridMustSignAndAcquireAll = .negated := by
  simp [art14FullAcquisitionRule, LegalModel.literal, hBadStd, FactStatus.and_negated]

/-- 第 15 条电网未覆盖地区可再生能源独立电力系统扶持条件。 -/
@[legal_model] structure OffGridSupportCase where
  coveredByPowerGrid : FactStatus
  isIndependentRenewableSystem : FactStatus
  servesLocalProductionOrLife : FactStatus

@[legal_model] def art15OffGridSupportRule : LegalModel (OffGridSupportCase → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 15) "1"
      "国家扶持在电网未覆盖的地区建设可再生能源独立电力系统，为当地生产和生活提供电力服务。")
    "仅在电网未覆盖地区建设并为当地生产和生活提供电力服务的可再生能源独立电力系统，符合本条国家扶持前提。"
    "已由电网覆盖的地区不落入本条扶持范围。"
    (fun c => c.coveredByPowerGrid.not.and
      (c.isIndependentRenewableSystem.and c.servesLocalProductionOrLife))
    (externalFacts := ["当地是否已有电网覆盖、系统是否独立运行、是否面向当地生产和生活供电。"])

theorem art15_offgrid_support_iff (c : OffGridSupportCase) :
    art15OffGridSupportRule.expected c = .established ↔
    c.coveredByPowerGrid = .negated ∧
    c.isIndependentRenewableSystem = .established ∧
    c.servesLocalProductionOrLife = .established := by
  simp only [art15OffGridSupportRule, LegalModel.literal,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

/-- 第 16 条生物质燃气热力入网接收与生物液体燃料纳入销售体系义务。 -/
@[legal_model] structure BiomassAccessCase where
  producedFromBiomass : FactStatus
  meetsUrbanNetworkStandard : FactStatus
  isBioLiquidFuel : FactStatus
  meetsNationalFuelStandard : FactStatus
  mandatedByNationalOrProvincialRule : FactStatus

@[legal_model] structure BiomassAccessOutcome where
  gasOrHeatOperatorMustAccept : FactStatus
  petroleumSellerMustInclude : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16BiomassAccessRule :
    LegalModel (BiomassAccessCase → BiomassAccessOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 16) "2"
      "利用生物质资源生产的燃气和热力，符合城市燃气管网、热力管网的入网技术标准的，经营燃气管网、热力管网的企业应当接收其入网。")
    "利用生物质资源生产的燃气和热力符合城市管网入网技术标准的，管网经营企业应当接收；石油销售企业应当按国务院能源主管部门或省级政府规定，将符合国家标准的生物液体燃料纳入销售体系。"
    "不达标产品不触发本条强制入网或纳入销售体系义务；违反义务的赔偿与罚款见第 30、31 条。"
    (fun c =>
      ⟨c.producedFromBiomass.and c.meetsUrbanNetworkStandard,
       c.isBioLiquidFuel.and (c.meetsNationalFuelStandard.and c.mandatedByNationalOrProvincialRule)⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 16) "1"
        "国家鼓励清洁、高效地开发利用生物质燃料，鼓励发展能源作物。")
        "第 16 条第 1 款确立生物质燃料与能源作物鼓励政策。",
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 16) "3"
        "国家鼓励生产和利用生物液体燃料。石油销售企业应当按照国务院能源主管部门或者省级人民政府的规定，将符合国家标准的生物液体燃料纳入其燃料销售体系。")
        "第 16 条第 3 款规定石油销售企业将符合国家标准的生物液体燃料纳入销售体系的义务。"])
    (externalFacts := ["是否利用生物质资源生产、是否符合入网技术标准或国家标准、是否存在国家或省级推广规定。"])

theorem art16_biomass_duties_iff (c : BiomassAccessCase) :
    ((art16BiomassAccessRule.expected c).gasOrHeatOperatorMustAccept = .established ↔
      c.producedFromBiomass = .established ∧ c.meetsUrbanNetworkStandard = .established) ∧
    ((art16BiomassAccessRule.expected c).petroleumSellerMustInclude = .established ↔
      c.isBioLiquidFuel = .established ∧
      c.meetsNationalFuelStandard = .established ∧
      c.mandatedByNationalOrProvincialRule = .established) := by
  simp only [art16BiomassAccessRule, LegalModel.literal,
    FactStatus.and_eq_established_iff, iff_self, and_self]

/-- 第 17 条太阳能与建筑结合：开发企业必备条件义务及已建成建筑住户安装许可（含当事人另有约定例外）。 -/
@[legal_model] structure SolarBuildingCase where
  isCompletedBuilding : FactStatus
  preservesQualityAndSafety : FactStatus
  meetsTechSpecAndProductStandard : FactStatus
  contraryAgreementExists : FactStatus
  isRealEstateDeveloperProject : FactStatus
  buildingTechSpecIssued : FactStatus

@[legal_model] structure SolarBuildingOutcome where
  developerMustProvideConditions : FactStatus
  residentMayInstallSolar : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17SolarBuildingRule :
    LegalModel (SolarBuildingCase → SolarBuildingOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 17) "4"
      "对已建成的建筑物，住户可以在不影响其质量与安全的前提下安装符合技术规范和产品标准的太阳能利用系统；但是，当事人另有约定的除外。")
    "房地产开发企业应依建筑结合技术规范在设计与施工中提供太阳能利用必备条件；已建成建筑住户可在不影响质量与安全且系统合标的前提下安装，但当事人另有约定的除外。"
    "当事人另有约定成立时直接排除住户依本款享有的法定安装许可。"
    (fun c =>
      let devDuty := c.isRealEstateDeveloperProject.and c.buildingTechSpecIssued
      let resPerm := c.isCompletedBuilding.and
        (c.preservesQualityAndSafety.and
          (c.meetsTechSpecAndProductStandard.and c.contraryAgreementExists.not))
      ⟨devDuty, resPerm⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 17) "1"
        "国家鼓励单位和个人安装和使用太阳能热水系统、太阳能供热采暖和制冷系统、太阳能光伏发电系统等太阳能利用系统。")
        "第 17 条第 1 款鼓励单位和个人安装使用太阳能利用系统。",
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 17) "2"
        "国务院建设行政主管部门会同国务院有关部门制定太阳能利用系统与建筑结合的技术经济政策和技术规范。")
        "第 17 条第 2 款规定太阳能与建筑结合技术经济政策和技术规范的制定主体。",
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 17) "3"
        "房地产开发企业应当根据前款规定的技术规范，在建筑物的设计和施工中，为太阳能利用提供必备条件。")
        "第 17 条第 3 款规定房地产开发企业在设计和施工中提供必备条件的义务。"])
    (externalFacts := ["建筑物是否已建成、是否影响质量与安全、系统是否合标、当事人是否另有约定。"])

theorem art17_resident_install_iff (c : SolarBuildingCase) :
    (art17SolarBuildingRule.expected c).residentMayInstallSolar = .established ↔
    c.isCompletedBuilding = .established ∧
    c.preservesQualityAndSafety = .established ∧
    c.meetsTechSpecAndProductStandard = .established ∧
    c.contraryAgreementExists = .negated := by
  simp only [art17SolarBuildingRule, LegalModel.literal,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art17_contrary_agreement_bars_install (c : SolarBuildingCase)
    (hAgree : c.contraryAgreementExists = .established) :
    (art17SolarBuildingRule.expected c).residentMayInstallSolar = .negated := by
  simp [art17SolarBuildingRule, LegalModel.literal, hAgree, FactStatus.not, FactStatus.and_negated]

/-- 第 18 条农村地区可再生能源发展规划与县级以上人民政府财政支持义务。 -/
@[legal_model] structure RuralRenewableCase where
  isRuralRenewableProject : FactStatus
  countyLevelOrAboveGov : FactStatus
  adaptedToLocalConditions : FactStatus

@[legal_model] structure RuralRenewableOutcome where
  fiscalSupportDuty : FactStatus
  ruralPlanningScope : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18RuralRule :
    LegalModel (RuralRenewableCase → RuralRenewableOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 18) "3"
      "县级以上人民政府应当对农村地区的可再生能源利用项目提供财政支持。")
    "县级以上地方能源主管部门会同有关部门结合当地实际制定农村地区可再生能源发展规划并因地制宜推广适用技术；县级以上人民政府应当对农村地区可再生能源利用项目提供财政支持。"
    "具体财政支持额度与方式由预算与配套政策另行确定。"
    (fun c =>
      ⟨c.isRuralRenewableProject.and c.countyLevelOrAboveGov,
       c.isRuralRenewableProject.and (c.countyLevelOrAboveGov.and c.adaptedToLocalConditions)⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 18) "1"
        "国家鼓励和支持农村地区的可再生能源开发利用。")
        "第 18 条第 1 款确立农村地区可再生能源开发利用鼓励原则。",
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 18) "2"
        "县级以上地方人民政府管理能源工作的部门会同有关部门，根据当地经济社会发展、生态保护和卫生综合治理需要等实际情况，制定农村地区可再生能源发展规划，因地制宜地推广应用沼气等生物质资源转化、户用太阳能、小型风能、小型水能等技术。")
        "第 18 条第 2 款规定农村地区发展规划与因地制宜推广的技术类型。"])
    (externalFacts := ["是否属农村地区可再生能源利用项目、主体是否县级以上人民政府、是否结合当地实际。"])

theorem art18_rural_fiscal_support_iff (c : RuralRenewableCase) :
    (art18RuralRule.expected c).fiscalSupportDuty = .established ↔
    c.isRuralRenewableProject = .established ∧ c.countyLevelOrAboveGov = .established := by
  simp only [art18RuralRule, LegalModel.literal, FactStatus.and_eq_established_iff]

example :
    (art11StandardRule.expected ⟨.established, .established, .established⟩).sectorStandardPermitted = .negated ∧
    (art13GridAccessRule.expected ⟨.established, .established, .established, .negated, .established⟩).biddingRequired = .established ∧
    (art14FullAcquisitionRule.expected ⟨.established, .established, .established, .established, .established⟩).gridMustSignAndAcquireAll = .established ∧
    (art17SolarBuildingRule.expected ⟨.established, .established, .established, .established, .negated, .negated⟩).residentMayInstallSolar = .negated := by
  decide

/-! ## 逐条机器核验投影（第 10 至 18 条） -/

@[legal_model, legal_non_action] inductive IndustryGridClause where
  | art10p1Catalog
  | art11p1NationalStandard
  | art11p2SectorStandard
  | art12p1ResearchPriority
  | art12p2EducationCurriculum
  | art13p1GridEncouragement
  | art13p2LicenseOrFiling
  | art13p3LicenseConditionLead
  | art13p3MultiApplicantBidding
  | art14p1GuaranteedSystem
  | art14p2ShareAndDispatchRules
  | art14p3GridAgreementAcquire
  | art14p3GeneratorSecurityDuty
  | art14p4GridCapacityUpgrade
  | art15p1OffGridSystemSupport
  | art16p1BiomassEncouragement
  | art16p2BiomassNetworkDuty
  | art16p3BioLiquidEncouragement
  | art16p3PetroleumSalesDuty
  | art17p1SolarEncouragement
  | art17p2SolarBuildingPolicy
  | art17p3DeveloperSolarDuty
  | art17p4ResidentSolarPermission
  | art18p1RuralEncouragement
  | art18p2RuralPlanningTech
  | art18p3RuralFiscalSupport
  deriving DecidableEq, Repr

@[legal_model] def art10p1Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 10) "1"
    "国务院能源主管部门根据全国可再生能源开发利用规划，制定、公布可再生能源产业发展指导目录。").literalModel
    "第 10 条规定国务院能源主管部门依据全国规划制定公布产业发展指导目录。"
    "仅核对第 10 条第 1 款规范。"
    [.art10p1Catalog]

@[legal_model] def art10p1Mapping : LegalModel.EnumerationMapping art10p1Model :=
  art10p1Model.mapSingleExplicit
    "国务院能源主管部门根据全国可再生能源开发利用规划，制定、公布可再生能源产业发展指导目录。"
    [.art10p1Catalog]

@[norm_projection] def art10p1Projection : LegalModel.EnumerationProjection art10p1Model :=
  art10p1Mapping.statement .authority "国务院能源主管部门"
    (decode := art10p1Mapping.decodeExact
      "制定、公布可再生能源产业发展指导目录"
      "国务院能源主管部门根据全国可再生能源开发利用规划，制定、公布可再生能源产业发展指导目录。")
    (prerequisites := ["根据全国可再生能源开发利用规划"])

@[legal_model] def art11p1Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 11) "1"
    "国务院标准化行政主管部门应当制定、公布国家可再生能源电力的并网技术标准和其他需要在全国范围内统一技术要求的有关可再生能源技术和产品的国家标准。").literalModel
    "第 11 条第 1 款规定国务院标准化行政主管部门制定公布国家并网和统一技术标准。"
    "仅核对第 11 条第 1 款规范。"
    [.art11p1NationalStandard]

@[legal_model] def art11p1Mapping : LegalModel.EnumerationMapping art11p1Model :=
  art11p1Model.mapSingleExplicit
    "国务院标准化行政主管部门应当制定、公布国家可再生能源电力的并网技术标准和其他需要在全国范围内统一技术要求的有关可再生能源技术和产品的国家标准。"
    [.art11p1NationalStandard]

@[norm_projection] def art11p1Projection : LegalModel.EnumerationProjection art11p1Model :=
  art11p1Mapping.statement .duty "国务院标准化行政主管部门"
    (decode := art11p1Mapping.decodeExact
      "应当制定、公布国家可再生能源电力的并网技术标准和其他需要在全国范围内统一技术要求的有关可再生能源技术和产品的国家标准"
      "国务院标准化行政主管部门应当制定、公布国家可再生能源电力的并网技术标准和其他需要在全国范围内统一技术要求的有关可再生能源技术和产品的国家标准。")
    (territorialScope := some "全国范围内")

@[legal_model] def art11p2Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 11) "2"
    "对前款规定的国家标准中未作规定的技术要求，国务院有关部门可以制定相关的行业标准，并报国务院标准化行政主管部门备案。").literalModel
    "第 11 条第 2 款规定对国家标准未作规定的技术要求，国务院有关部门可制定行业标准并备案。"
    "仅核对第 11 条第 2 款规范。"
    [.art11p2SectorStandard]

@[legal_model] def art11p2Mapping : LegalModel.EnumerationMapping art11p2Model :=
  art11p2Model.mapSingleExplicit
    "对前款规定的国家标准中未作规定的技术要求，国务院有关部门可以制定相关的行业标准，并报国务院标准化行政主管部门备案。"
    [.art11p2SectorStandard]

@[norm_projection] def art11p2Projection : LegalModel.EnumerationProjection art11p2Model :=
  art11p2Mapping.statement .permission "国务院有关部门"
    (decode := art11p2Mapping.decodeExact
      "可以制定相关的行业标准，并报国务院标准化行政主管部门备案"
      "对前款规定的国家标准中未作规定的技术要求，国务院有关部门可以制定相关的行业标准，并报国务院标准化行政主管部门备案。")
    (prerequisites := ["对前款规定的国家标准中未作规定的技术要求"])

@[legal_model] def art12p1Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 12) "1"
    "国家将可再生能源开发利用的科学技术研究和产业化发展列为科技发展与高技术产业发展的优先领域，纳入国家科技发展规划和高技术产业发展规划，并安排资金支持可再生能源开发利用的科学技术研究、应用示范和产业化发展，促进可再生能源开发利用的技术进步，降低可再生能源产品的生产成本，提高产品质量。").literalModel
    "第 12 条第 1 款规定国家将科研和产业化列为优先领域、纳入规划并安排资金支持。"
    "仅核对第 12 条第 1 款规范。"
    [.art12p1ResearchPriority]

@[legal_model] def art12p1Mapping : LegalModel.EnumerationMapping art12p1Model :=
  art12p1Model.mapSingleExplicit
    "国家将可再生能源开发利用的科学技术研究和产业化发展列为科技发展与高技术产业发展的优先领域，纳入国家科技发展规划和高技术产业发展规划，并安排资金支持可再生能源开发利用的科学技术研究、应用示范和产业化发展，促进可再生能源开发利用的技术进步，降低可再生能源产品的生产成本，提高产品质量。"
    [.art12p1ResearchPriority]

@[norm_projection] def art12p1Projection : LegalModel.EnumerationProjection art12p1Model :=
  art12p1Mapping.statement .purpose "国家"
    (decode := art12p1Mapping.decodeExact
      "将可再生能源开发利用的科学技术研究和产业化发展列为科技发展与高技术产业发展的优先领域，纳入国家科技发展规划和高技术产业发展规划，并安排资金支持可再生能源开发利用的科学技术研究、应用示范和产业化发展，促进可再生能源开发利用的技术进步，降低可再生能源产品的生产成本，提高产品质量"
      "国家将可再生能源开发利用的科学技术研究和产业化发展列为科技发展与高技术产业发展的优先领域，纳入国家科技发展规划和高技术产业发展规划，并安排资金支持可再生能源开发利用的科学技术研究、应用示范和产业化发展，促进可再生能源开发利用的技术进步，降低可再生能源产品的生产成本，提高产品质量。")

@[legal_model] def art12p2Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 12) "2"
    "国务院教育行政部门应当将可再生能源知识和技术纳入普通教育、职业教育课程。").literalModel
    "第 12 条第 2 款要求国务院教育行政部门将可再生能源知识和技术纳入普通及职业教育课程。"
    "仅核对第 12 条第 2 款规范。"
    [.art12p2EducationCurriculum]

@[legal_model] def art12p2Mapping : LegalModel.EnumerationMapping art12p2Model :=
  art12p2Model.mapSingleExplicit
    "国务院教育行政部门应当将可再生能源知识和技术纳入普通教育、职业教育课程。"
    [.art12p2EducationCurriculum]

@[norm_projection] def art12p2Projection : LegalModel.EnumerationProjection art12p2Model :=
  art12p2Mapping.statement .duty "国务院教育行政部门"
    (decode := art12p2Mapping.decodeExact
      "应当将可再生能源知识和技术纳入普通教育、职业教育课程"
      "国务院教育行政部门应当将可再生能源知识和技术纳入普通教育、职业教育课程。")

@[legal_model] def art13p1Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 13) "1"
    "国家鼓励和支持可再生能源并网发电。").literalModel
    "第 13 条第 1 款规定国家鼓励和支持可再生能源并网发电。"
    "仅核对第 13 条第 1 款规范。"
    [.art13p1GridEncouragement]

@[legal_model] def art13p1Mapping : LegalModel.EnumerationMapping art13p1Model :=
  art13p1Model.mapSingleExplicit
    "国家鼓励和支持可再生能源并网发电。"
    [.art13p1GridEncouragement]

@[norm_projection] def art13p1Projection : LegalModel.EnumerationProjection art13p1Model :=
  art13p1Mapping.statement .purpose "国家"
    (decode := art13p1Mapping.decodeExact
      "鼓励和支持可再生能源并网发电"
      "国家鼓励和支持可再生能源并网发电。")

@[legal_model] def art13p2Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 13) "2"
    "建设可再生能源并网发电项目，应当依照法律和国务院的规定取得行政许可或者报送备案。").literalModel
    "第 13 条第 2 款规定建设并网发电项目应当依法取得行政许可或报送备案。"
    "仅核对第 13 条第 2 款规范。"
    [.art13p2LicenseOrFiling]

@[legal_model] def art13p2Mapping : LegalModel.EnumerationMapping art13p2Model :=
  art13p2Model.mapSingleExplicit
    "建设可再生能源并网发电项目，应当依照法律和国务院的规定取得行政许可或者报送备案。"
    [.art13p2LicenseOrFiling]

@[norm_projection] def art13p2Projection : LegalModel.EnumerationProjection art13p2Model :=
  art13p2Mapping.statement .duty "建设可再生能源并网发电项目的单位"
    (decode := art13p2Mapping.decodeExact
      "依照法律和国务院的规定取得行政许可或者报送备案"
      "建设可再生能源并网发电项目，应当依照法律和国务院的规定取得行政许可或者报送备案。")
    (prerequisites := ["建设可再生能源并网发电项目"])

/-- 第 13 条第 3 款句首（上游 `S014.i_28` 的 `quote` 遗漏此 22 字前置限定，仅保留完整词义映射供审阅）。 -/
@[legal_model] def art13p3LeadModel : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 13) "3"
    "建设应当取得行政许可的可再生能源并网发电项目，").literalModel
    "第 13 条第 3 款句首限定强制招标仅适用于应当取得行政许可的可再生能源并网发电项目。"
    "上游 S014.i_28 仅将该前置限定记入 cond 而未包含在 quote 中，故此处保留原文词义映射不伪造投影。"
    [.art13p3LicenseConditionLead]

@[legal_model] def art13p3LeadMapping : LegalModel.EnumerationMapping art13p3LeadModel :=
  art13p3LeadModel.mapSingleExplicit
    "建设应当取得行政许可的可再生能源并网发电项目，"
    [.art13p3LicenseConditionLead]

@[legal_model] def art13p3Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 13) "3"
    "有多人申请同一项目许可的，应当依法通过招标确定被许可人。").literalModel
    "第 13 条第 3 款后句规定有多人申请同一项目许可时应当依法通过招标确定被许可人。"
    "与上游 S014.i_28 核对后句引文及完整前提（含句首限定条件）。"
    [.art13p3MultiApplicantBidding]

@[legal_model] def art13p3Mapping : LegalModel.EnumerationMapping art13p3Model :=
  art13p3Model.mapSingleExplicit
    "有多人申请同一项目许可的，应当依法通过招标确定被许可人。"
    [.art13p3MultiApplicantBidding]

@[norm_projection] def art13p3Projection : LegalModel.EnumerationProjection art13p3Model :=
  art13p3Mapping.statement .procedure "行政许可机关"
    (decode := art13p3Mapping.decodeExact
      "依法通过招标确定被许可人"
      "有多人申请同一项目许可的，应当依法通过招标确定被许可人。")
    (prerequisites := ["建设应当取得行政许可的可再生能源并网发电项目", "有多人申请同一项目许可"])

@[legal_model] def art14p1Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 14) "1"
    "国家实行可再生能源发电全额保障性收购制度。").literalModel
    "第 14 条第 1 款确立国家实行可再生能源发电全额保障性收购制度。"
    "仅核对第 14 条第 1 款规范。"
    [.art14p1GuaranteedSystem]

@[legal_model] def art14p1Mapping : LegalModel.EnumerationMapping art14p1Model :=
  art14p1Model.mapSingleExplicit
    "国家实行可再生能源发电全额保障性收购制度。"
    [.art14p1GuaranteedSystem]

@[norm_projection] def art14p1Projection : LegalModel.EnumerationProjection art14p1Model :=
  art14p1Mapping.statement .purpose "国家"
    (decode := art14p1Mapping.decodeExact
      "实行可再生能源发电全额保障性收购制度"
      "国家实行可再生能源发电全额保障性收购制度。")

@[legal_model] def art14p2Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 14) "2"
    "国务院能源主管部门会同国家电力监管机构和国务院财政部门，按照全国可再生能源开发利用规划，确定在规划期内应当达到的可再生能源发电量占全部发电量的比重，制定电网企业优先调度和全额收购可再生能源发电的具体办法，并由国务院能源主管部门会同国家电力监管机构在年度中督促落实。").literalModel
    "第 14 条第 2 款规定三部门确定规划期发电量比重与具体办法，并由国务院能源主管部门会同国家电力监管机构两部门在年度中督促落实。"
    "上游 S014.i_30 将仅属两部门的年度督促落实职责错误并入含国务院财政部门在内的三部门权限记录，故本款保留完整逐字词义映射而不声明 @[norm_projection]。"
    [.art14p2ShareAndDispatchRules]

@[legal_model] def art14p2Mapping : LegalModel.EnumerationMapping art14p2Model :=
  art14p2Model.mapSingleExplicit
    "国务院能源主管部门会同国家电力监管机构和国务院财政部门，按照全国可再生能源开发利用规划，确定在规划期内应当达到的可再生能源发电量占全部发电量的比重，制定电网企业优先调度和全额收购可再生能源发电的具体办法，并由国务院能源主管部门会同国家电力监管机构在年度中督促落实。"
    [.art14p2ShareAndDispatchRules]

@[legal_model] def art14p3GridModel : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 14) "3"
    "电网企业应当与按照可再生能源开发利用规划建设，依法取得行政许可或者报送备案的可再生能源发电企业签订并网协议，全额收购其电网覆盖范围内符合并网技术标准的可再生能源并网发电项目的上网电量。").literalModel
    "第 14 条第 3 款前句规定电网企业签订并网协议与全额收购合规上网电量的义务。"
    "仅核对第 14 条第 3 款前句。"
    [.art14p3GridAgreementAcquire]

@[legal_model] def art14p3GridMapping : LegalModel.EnumerationMapping art14p3GridModel :=
  art14p3GridModel.mapSingleExplicit
    "电网企业应当与按照可再生能源开发利用规划建设，依法取得行政许可或者报送备案的可再生能源发电企业签订并网协议，全额收购其电网覆盖范围内符合并网技术标准的可再生能源并网发电项目的上网电量。"
    [.art14p3GridAgreementAcquire]

@[norm_projection] def art14p3GridProjection : LegalModel.EnumerationProjection art14p3GridModel :=
  art14p3GridMapping.statement .duty "电网企业"
    (decode := art14p3GridMapping.decodeExact
      "与可再生能源发电企业签订并网协议，全额收购其电网覆盖范围内符合并网技术标准的可再生能源并网发电项目的上网电量"
      "电网企业应当与按照可再生能源开发利用规划建设，依法取得行政许可或者报送备案的可再生能源发电企业签订并网协议，全额收购其电网覆盖范围内符合并网技术标准的可再生能源并网发电项目的上网电量。")
    (prerequisites := ["发电企业按照可再生能源开发利用规划建设", "依法取得行政许可或者报送备案", "符合并网技术标准"])
    (territorialScope := some "电网覆盖范围内")

@[legal_model] def art14p3GenModel : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 14) "3"
    "发电企业有义务配合电网企业保障电网安全。").literalModel
    "第 14 条第 3 款后句规定发电企业配合电网企业保障电网安全的义务。"
    "仅核对第 14 条第 3 款后句。"
    [.art14p3GeneratorSecurityDuty]

@[legal_model] def art14p3GenMapping : LegalModel.EnumerationMapping art14p3GenModel :=
  art14p3GenModel.mapSingleExplicit
    "发电企业有义务配合电网企业保障电网安全。"
    [.art14p3GeneratorSecurityDuty]

@[norm_projection] def art14p3GenProjection : LegalModel.EnumerationProjection art14p3GenModel :=
  art14p3GenMapping.statement .duty "发电企业"
    (decode := art14p3GenMapping.decodeExact
      "配合电网企业保障电网安全"
      "发电企业有义务配合电网企业保障电网安全。")

@[legal_model] def art14p4Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 14) "4"
    "电网企业应当加强电网建设，扩大可再生能源电力配置范围，发展和应用智能电网、储能等技术，完善电网运行管理，提高吸纳可再生能源电力的能力，为可再生能源发电提供上网服务。").literalModel
    "第 14 条第 4 款规定电网企业加强电网建设、应用智能电网与储能技术并提高吸纳能力提供上网服务。"
    "仅核对第 14 条第 4 款规范。"
    [.art14p4GridCapacityUpgrade]

@[legal_model] def art14p4Mapping : LegalModel.EnumerationMapping art14p4Model :=
  art14p4Model.mapSingleExplicit
    "电网企业应当加强电网建设，扩大可再生能源电力配置范围，发展和应用智能电网、储能等技术，完善电网运行管理，提高吸纳可再生能源电力的能力，为可再生能源发电提供上网服务。"
    [.art14p4GridCapacityUpgrade]

@[norm_projection] def art14p4Projection : LegalModel.EnumerationProjection art14p4Model :=
  art14p4Mapping.statement .duty "电网企业"
    (decode := art14p4Mapping.decodeExact
      "加强电网建设，扩大可再生能源电力配置范围，发展和应用智能电网、储能等技术，完善电网运行管理，提高吸纳可再生能源电力的能力，为可再生能源发电提供上网服务"
      "电网企业应当加强电网建设，扩大可再生能源电力配置范围，发展和应用智能电网、储能等技术，完善电网运行管理，提高吸纳可再生能源电力的能力，为可再生能源发电提供上网服务。")

@[legal_model] def art15p1Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 15) "1"
    "国家扶持在电网未覆盖的地区建设可再生能源独立电力系统，为当地生产和生活提供电力服务。").literalModel
    "第 15 条规定国家扶持电网未覆盖地区建设可再生能源独立电力系统。"
    "仅核对第 15 条第 1 款规范。"
    [.art15p1OffGridSystemSupport]

@[legal_model] def art15p1Mapping : LegalModel.EnumerationMapping art15p1Model :=
  art15p1Model.mapSingleExplicit
    "国家扶持在电网未覆盖的地区建设可再生能源独立电力系统，为当地生产和生活提供电力服务。"
    [.art15p1OffGridSystemSupport]

@[norm_projection] def art15p1Projection : LegalModel.EnumerationProjection art15p1Model :=
  art15p1Mapping.statement .purpose "国家"
    (decode := art15p1Mapping.decodeExact
      "扶持在电网未覆盖的地区建设可再生能源独立电力系统，为当地生产和生活提供电力服务"
      "国家扶持在电网未覆盖的地区建设可再生能源独立电力系统，为当地生产和生活提供电力服务。")
    (prerequisites := ["电网未覆盖的地区"])

@[legal_model] def art16p1Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 16) "1"
    "国家鼓励清洁、高效地开发利用生物质燃料，鼓励发展能源作物。").literalModel
    "第 16 条第 1 款规定国家鼓励开发利用生物质燃料与发展能源作物。"
    "仅核对第 16 条第 1 款规范。"
    [.art16p1BiomassEncouragement]

@[legal_model] def art16p1Mapping : LegalModel.EnumerationMapping art16p1Model :=
  art16p1Model.mapSingleExplicit
    "国家鼓励清洁、高效地开发利用生物质燃料，鼓励发展能源作物。"
    [.art16p1BiomassEncouragement]

@[norm_projection] def art16p1Projection : LegalModel.EnumerationProjection art16p1Model :=
  art16p1Mapping.statement .purpose "国家"
    (decode := art16p1Mapping.decodeExact
      "鼓励清洁、高效地开发利用生物质燃料，鼓励发展能源作物"
      "国家鼓励清洁、高效地开发利用生物质燃料，鼓励发展能源作物。")

@[legal_model] def art16p2Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 16) "2"
    "利用生物质资源生产的燃气和热力，符合城市燃气管网、热力管网的入网技术标准的，经营燃气管网、热力管网的企业应当接收其入网。").literalModel
    "第 16 条第 2 款规定管网企业应当接收符合入网技术标准的生物质燃气和热力入网。"
    "仅核对第 16 条第 2 款规范。"
    [.art16p2BiomassNetworkDuty]

@[legal_model] def art16p2Mapping : LegalModel.EnumerationMapping art16p2Model :=
  art16p2Model.mapSingleExplicit
    "利用生物质资源生产的燃气和热力，符合城市燃气管网、热力管网的入网技术标准的，经营燃气管网、热力管网的企业应当接收其入网。"
    [.art16p2BiomassNetworkDuty]

@[norm_projection] def art16p2Projection : LegalModel.EnumerationProjection art16p2Model :=
  art16p2Mapping.statement .duty "经营燃气管网、热力管网的企业"
    (decode := art16p2Mapping.decodeExact
      "接收符合入网技术标准的燃气和热力入网"
      "利用生物质资源生产的燃气和热力，符合城市燃气管网、热力管网的入网技术标准的，经营燃气管网、热力管网的企业应当接收其入网。")
    (prerequisites := ["利用生物质资源生产的燃气和热力", "符合城市燃气管网、热力管网的入网技术标准"])

@[legal_model] def art16p3EncModel : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 16) "3"
    "国家鼓励生产和利用生物液体燃料。").literalModel
    "第 16 条第 3 款前句规定国家鼓励生产和利用生物液体燃料。"
    "仅核对第 16 条第 3 款前句。"
    [.art16p3BioLiquidEncouragement]

@[legal_model] def art16p3EncMapping : LegalModel.EnumerationMapping art16p3EncModel :=
  art16p3EncModel.mapSingleExplicit
    "国家鼓励生产和利用生物液体燃料。"
    [.art16p3BioLiquidEncouragement]

@[norm_projection] def art16p3EncProjection : LegalModel.EnumerationProjection art16p3EncModel :=
  art16p3EncMapping.statement .purpose "国家"
    (decode := art16p3EncMapping.decodeExact
      "鼓励生产和利用生物液体燃料"
      "国家鼓励生产和利用生物液体燃料。")

@[legal_model] def art16p3SalesModel : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 16) "3"
    "石油销售企业应当按照国务院能源主管部门或者省级人民政府的规定，将符合国家标准的生物液体燃料纳入其燃料销售体系。").literalModel
    "第 16 条第 3 款后句规定石油销售企业将符合国家标准的生物液体燃料纳入其燃料销售体系。"
    "仅核对第 16 条第 3 款后句。"
    [.art16p3PetroleumSalesDuty]

@[legal_model] def art16p3SalesMapping : LegalModel.EnumerationMapping art16p3SalesModel :=
  art16p3SalesModel.mapSingleExplicit
    "石油销售企业应当按照国务院能源主管部门或者省级人民政府的规定，将符合国家标准的生物液体燃料纳入其燃料销售体系。"
    [.art16p3PetroleumSalesDuty]

@[norm_projection] def art16p3SalesProjection : LegalModel.EnumerationProjection art16p3SalesModel :=
  art16p3SalesMapping.statement .duty "石油销售企业"
    (decode := art16p3SalesMapping.decodeExact
      "将符合国家标准的生物液体燃料纳入其燃料销售体系"
      "石油销售企业应当按照国务院能源主管部门或者省级人民政府的规定，将符合国家标准的生物液体燃料纳入其燃料销售体系。")
    (prerequisites := ["按照国务院能源主管部门或者省级人民政府的规定", "符合国家标准"])

@[legal_model] def art17p1Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 17) "1"
    "国家鼓励单位和个人安装和使用太阳能热水系统、太阳能供热采暖和制冷系统、太阳能光伏发电系统等太阳能利用系统。").literalModel
    "第 17 条第 1 款规定国家鼓励单位和个人安装和使用各类太阳能利用系统。"
    "仅核对第 17 条第 1 款规范。"
    [.art17p1SolarEncouragement]

@[legal_model] def art17p1Mapping : LegalModel.EnumerationMapping art17p1Model :=
  art17p1Model.mapSingleExplicit
    "国家鼓励单位和个人安装和使用太阳能热水系统、太阳能供热采暖和制冷系统、太阳能光伏发电系统等太阳能利用系统。"
    [.art17p1SolarEncouragement]

@[norm_projection] def art17p1Projection : LegalModel.EnumerationProjection art17p1Model :=
  art17p1Mapping.statement .purpose "国家"
    (decode := art17p1Mapping.decodeExact
      "鼓励单位和个人安装和使用太阳能热水系统、太阳能供热采暖和制冷系统、太阳能光伏发电系统等太阳能利用系统"
      "国家鼓励单位和个人安装和使用太阳能热水系统、太阳能供热采暖和制冷系统、太阳能光伏发电系统等太阳能利用系统。")

@[legal_model] def art17p2Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 17) "2"
    "国务院建设行政主管部门会同国务院有关部门制定太阳能利用系统与建筑结合的技术经济政策和技术规范。").literalModel
    "第 17 条第 2 款规定国务院建设行政主管部门会同有关部门制定太阳能与建筑结合的政策和技术规范。"
    "仅核对第 17 条第 2 款规范。"
    [.art17p2SolarBuildingPolicy]

@[legal_model] def art17p2Mapping : LegalModel.EnumerationMapping art17p2Model :=
  art17p2Model.mapSingleExplicit
    "国务院建设行政主管部门会同国务院有关部门制定太阳能利用系统与建筑结合的技术经济政策和技术规范。"
    [.art17p2SolarBuildingPolicy]

@[norm_projection] def art17p2Projection : LegalModel.EnumerationProjection art17p2Model :=
  art17p2Mapping.statement .authority "国务院建设行政主管部门会同国务院有关部门"
    (decode := art17p2Mapping.decodeExact
      "制定太阳能利用系统与建筑结合的技术经济政策和技术规范"
      "国务院建设行政主管部门会同国务院有关部门制定太阳能利用系统与建筑结合的技术经济政策和技术规范。")

@[legal_model] def art17p3Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 17) "3"
    "房地产开发企业应当根据前款规定的技术规范，在建筑物的设计和施工中，为太阳能利用提供必备条件。").literalModel
    "第 17 条第 3 款要求房地产开发企业按技术规范在建筑设计和施工中为太阳能利用提供必备条件。"
    "仅核对第 17 条第 3 款规范。"
    [.art17p3DeveloperSolarDuty]

@[legal_model] def art17p3Mapping : LegalModel.EnumerationMapping art17p3Model :=
  art17p3Model.mapSingleExplicit
    "房地产开发企业应当根据前款规定的技术规范，在建筑物的设计和施工中，为太阳能利用提供必备条件。"
    [.art17p3DeveloperSolarDuty]

@[norm_projection] def art17p3Projection : LegalModel.EnumerationProjection art17p3Model :=
  art17p3Mapping.statement .duty "房地产开发企业"
    (decode := art17p3Mapping.decodeExact
      "在建筑物的设计和施工中，为太阳能利用提供必备条件"
      "房地产开发企业应当根据前款规定的技术规范，在建筑物的设计和施工中，为太阳能利用提供必备条件。")
    (prerequisites := ["根据前款规定的技术规范"])

@[legal_model] def art17p4Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 17) "4"
    "对已建成的建筑物，住户可以在不影响其质量与安全的前提下安装符合技术规范和产品标准的太阳能利用系统；但是，当事人另有约定的除外。").literalModel
    "第 17 条第 4 款许可已建成建筑物住户在不影响质量与安全前提下安装合标太阳能系统，但当事人另有约定除外。"
    "仅核对第 17 条第 4 款规范。"
    [.art17p4ResidentSolarPermission]

@[legal_model] def art17p4Mapping : LegalModel.EnumerationMapping art17p4Model :=
  art17p4Model.mapSingleExplicit
    "对已建成的建筑物，住户可以在不影响其质量与安全的前提下安装符合技术规范和产品标准的太阳能利用系统；但是，当事人另有约定的除外。"
    [.art17p4ResidentSolarPermission]

@[norm_projection] def art17p4Projection : LegalModel.EnumerationProjection art17p4Model :=
  art17p4Mapping.statement .permission "住户"
    (decode := art17p4Mapping.decodeExact
      "安装符合技术规范和产品标准的太阳能利用系统"
      "对已建成的建筑物，住户可以在不影响其质量与安全的前提下安装符合技术规范和产品标准的太阳能利用系统；但是，当事人另有约定的除外。")
    (prerequisites := ["已建成的建筑物", "不影响其质量与安全"])
    (exceptions := ["当事人另有约定的除外"])

@[legal_model] def art18p1Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 18) "1"
    "国家鼓励和支持农村地区的可再生能源开发利用。").literalModel
    "第 18 条第 1 款规定国家鼓励和支持农村地区可再生能源开发利用。"
    "仅核对第 18 条第 1 款规范。"
    [.art18p1RuralEncouragement]

@[legal_model] def art18p1Mapping : LegalModel.EnumerationMapping art18p1Model :=
  art18p1Model.mapSingleExplicit
    "国家鼓励和支持农村地区的可再生能源开发利用。"
    [.art18p1RuralEncouragement]

@[norm_projection] def art18p1Projection : LegalModel.EnumerationProjection art18p1Model :=
  art18p1Mapping.statement .purpose "国家"
    (decode := art18p1Mapping.decodeExact
      "鼓励和支持农村地区的可再生能源开发利用"
      "国家鼓励和支持农村地区的可再生能源开发利用。")

@[legal_model] def art18p2Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 18) "2"
    "县级以上地方人民政府管理能源工作的部门会同有关部门，根据当地经济社会发展、生态保护和卫生综合治理需要等实际情况，制定农村地区可再生能源发展规划，因地制宜地推广应用沼气等生物质资源转化、户用太阳能、小型风能、小型水能等技术。").literalModel
    "第 18 条第 2 款规定县级以上地方能源管理部门会同有关部门制定农村可再生能源发展规划并因地制宜推广适用技术。"
    "仅核对第 18 条第 2 款规范。"
    [.art18p2RuralPlanningTech]

@[legal_model] def art18p2Mapping : LegalModel.EnumerationMapping art18p2Model :=
  art18p2Model.mapSingleExplicit
    "县级以上地方人民政府管理能源工作的部门会同有关部门，根据当地经济社会发展、生态保护和卫生综合治理需要等实际情况，制定农村地区可再生能源发展规划，因地制宜地推广应用沼气等生物质资源转化、户用太阳能、小型风能、小型水能等技术。"
    [.art18p2RuralPlanningTech]

@[norm_projection] def art18p2Projection : LegalModel.EnumerationProjection art18p2Model :=
  art18p2Mapping.statement .authority "县级以上地方人民政府管理能源工作的部门会同有关部门"
    (decode := art18p2Mapping.decodeExact
      "制定农村地区可再生能源发展规划，因地制宜地推广应用沼气等生物质资源转化、户用太阳能、小型风能、小型水能等技术"
      "县级以上地方人民政府管理能源工作的部门会同有关部门，根据当地经济社会发展、生态保护和卫生综合治理需要等实际情况，制定农村地区可再生能源发展规划，因地制宜地推广应用沼气等生物质资源转化、户用太阳能、小型风能、小型水能等技术。")
    (prerequisites := ["根据当地经济社会发展、生态保护和卫生综合治理需要等实际情况"])

@[legal_model] def art18p3Model : LegalModel (List IndustryGridClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 18) "3"
    "县级以上人民政府应当对农村地区的可再生能源利用项目提供财政支持。").literalModel
    "第 18 条第 3 款要求县级以上人民政府对农村地区可再生能源利用项目提供财政支持。"
    "仅核对第 18 条第 3 款规范。"
    [.art18p3RuralFiscalSupport]

@[legal_model] def art18p3Mapping : LegalModel.EnumerationMapping art18p3Model :=
  art18p3Model.mapSingleExplicit
    "县级以上人民政府应当对农村地区的可再生能源利用项目提供财政支持。"
    [.art18p3RuralFiscalSupport]

@[norm_projection] def art18p3Projection : LegalModel.EnumerationProjection art18p3Model :=
  art18p3Mapping.statement .duty "县级以上人民政府"
    (decode := art18p3Mapping.decodeExact
      "对农村地区的可再生能源利用项目提供财政支持"
      "县级以上人民政府应当对农村地区的可再生能源利用项目提供财政支持。")

end CnLaw.Semantics.Ecology.RenewableEnergy.IndustryAndGrid
