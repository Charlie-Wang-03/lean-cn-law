import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国可再生能源法》价格管理、经济激励与监督措施（第 19、22、23、25 至 27 条）

版别：`2009-12-26`（全国人大常委会修正决定，自 `2010-04-01` 施行；`cn_07_014`）。

本模块与 `GridCosts.lean`（第 20、21、24 条）配合覆盖第五章价格管理与费用分摊及第六章经济激励与监督措施：
- 第 19 条：国务院价格主管部门上网电价确定、适时调整与公布；第 13 条第 3 款招标项目上网电价按中标价执行且不得高于同类项目标杆电价的精确整数分封顶规则；
- 第 22 条：国家投资或补贴建设的公共可再生能源独立电力系统执行同地区分类销售电价，合理运行和管理费用超出销售电价部分按第 20 条补偿（整数分差额计算）；
- 第 23 条：进入城市管网的可再生能源热力和燃气价格确定原则与权限；
- 第 25 至 26 条：列入产业发展指导目录且符合信贷条件的财政贴息优惠贷款，以及列入目录项目的税收优惠与国务院具体办法授权；
- 第 27 条：电力企业真实完整记载保存资料并接受监管检查的义务，以及电力监管机构依程序检查并保守商业秘密和其他秘密的义务。

上游 N 忠实度注记：
- 第 19 条第 1 款（`S014.i_44`）将“由国务院价格主管部门……确定……适时调整”（权限）与“上网电价应当公布”（强制公布义务）合并为单一 `.power` 记录；
- 第 25 至 27 条（`S014.i_54` 至 `i_57`）在上游 `scope` 字段填入主题标签而非地域范围，本模块在核验投影中严格对齐原记录字段并在报告中注明。
-/

namespace CnLaw.Semantics.Ecology.RenewableEnergy.PricingAndIncentives
open CnLaw CnLaw.Organization

/-! ## 第五章：价格管理（第 19、22、23 条） -/

/-- 第 19 条第 2 款招标电价合法性与执行电价（整数分/千瓦时口径）。 -/
@[legal_model] structure TenderTariffCase where
  tenderedUnderArt13p3 : FactStatus
  bidTariffFen : Nat
  benchmarkTariffFen : Nat

@[legal_model] structure TenderTariffOutcome where
  appliesTenderRule : FactStatus
  bidWithinBenchmarkCap : FactStatus
  prohibitedOverBenchmark : FactStatus
  applicableTariffFen : Nat
  deriving DecidableEq, Repr

/-- 第 19 条第 2 款计算：依法招标项目按中标价执行，但中标价严格不得高于前款确定的同类上网电价水平。 -/
@[legal_model] def evaluateTenderTariff (c : TenderTariffCase) : TenderTariffOutcome :=
  let withinCap := FactStatus.ofBool (decide (c.bidTariffFen ≤ c.benchmarkTariffFen))
  let overCap := FactStatus.ofBool (decide (c.benchmarkTariffFen < c.bidTariffFen))
  let allowed := c.tenderedUnderArt13p3.and withinCap
  let prohibited := c.tenderedUnderArt13p3.and overCap
  ⟨c.tenderedUnderArt13p3, allowed, prohibited,
    if c.tenderedUnderArt13p3 = .established ∧ c.bidTariffFen ≤ c.benchmarkTariffFen
    then c.bidTariffFen else c.benchmarkTariffFen⟩

@[legal_model] def art19TenderTariffRule :
    LegalModel (TenderTariffCase → TenderTariffOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 19) "2"
      "依照本法第十三条第三款规定实行招标的可再生能源发电项目的上网电价，按照中标确定的价格执行；但是，不得高于依照前款规定确定的同类可再生能源发电项目的上网电价水平。")
    "依第 13 条第 3 款实行招标的项目，上网电价执行中标价但以第 19 条第 1 款同类标杆上网电价为刚性上限；高于标杆价部分受本款禁止。"
    "电价以相同计量单位的非负整数分表示；第 1 款价格主管部门定价、适时调整及公布在原文投影一并核对。"
    evaluateTenderTariff
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 19) "1"
        "可再生能源发电项目的上网电价，由国务院价格主管部门根据不同类型可再生能源发电的特点和不同地区的情况，按照有利于促进可再生能源开发利用和经济合理的原则确定，并根据可再生能源开发利用技术的发展适时调整。上网电价应当公布。")
        "第 19 条第 1 款确定同类可再生能源发电项目上网电价上限基准。"])
    (assumptions := ["中标电价与同类标杆电价采用同一计量单位且以非负整数分表示。"])
    (externalFacts := ["项目是否依第 13 条第 3 款招标确定、中标电价与同类项目上网电价水平。"])

theorem art19_tender_cap_iff (c : TenderTariffCase) :
    ((evaluateTenderTariff c).bidWithinBenchmarkCap = .established ↔
      c.tenderedUnderArt13p3 = .established ∧ c.bidTariffFen ≤ c.benchmarkTariffFen) ∧
    ((evaluateTenderTariff c).prohibitedOverBenchmark = .established ↔
      c.tenderedUnderArt13p3 = .established ∧ c.benchmarkTariffFen < c.bidTariffFen) := by
  constructor <;>
  · simp only [evaluateTenderTariff, FactStatus.and_eq_established_iff]
    by_cases h : c.bidTariffFen ≤ c.benchmarkTariffFen
    · have hnot : ¬(c.benchmarkTariffFen < c.bidTariffFen) := Nat.not_lt.mpr h
      simp [h, hnot, FactStatus.ofBool]
    · have hlt : c.benchmarkTariffFen < c.bidTariffFen := Nat.lt_of_not_ge h
      simp [h, hlt, FactStatus.ofBool]

theorem art19_applicable_tariff_never_exceeds_benchmark (c : TenderTariffCase) :
    (evaluateTenderTariff c).applicableTariffFen ≤ c.benchmarkTariffFen := by
  unfold evaluateTenderTariff
  split
  · next h => exact h.2
  · exact Nat.le_refl _

/-- 第 22 条公共可再生能源独立电力系统销售电价及合理运维费用超支补偿（整数分）。 -/
@[legal_model] structure IndependentSystemCostCase where
  stateInvestedOrSubsidized : FactStatus
  isPublicIndependentRenewableSystem : FactStatus
  reasonableOpsMgmtCostFen : Nat
  regionalTariffRevenueFen : Nat

@[legal_model] structure IndependentSystemCostOutcome where
  followsRegionalClassifiedTariff : FactStatus
  hasPositiveCompensationDeficit : FactStatus
  compensationDeficitFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def evaluateIndependentSystemCost
    (c : IndependentSystemCostCase) : IndependentSystemCostOutcome :=
  let eligible := c.stateInvestedOrSubsidized.and c.isPublicIndependentRenewableSystem
  let excess := c.reasonableOpsMgmtCostFen - c.regionalTariffRevenueFen
  let hasDeficit := eligible.and (FactStatus.ofBool (decide (0 < excess)))
  ⟨eligible, hasDeficit, if eligible = .established then excess else 0⟩

@[legal_model] def art22IndependentSystemRule :
    LegalModel (IndependentSystemCostCase → IndependentSystemCostOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 22) "1"
      "国家投资或者补贴建设的公共可再生能源独立电力系统的销售电价，执行同一地区分类销售电价，其合理的运行和管理费用超出销售电价的部分，依照本法第二十条的规定补偿。")
    "国家投资或补贴建设的公共可再生能源独立电力系统执行同一地区分类销售电价；合理运行和管理费用严格高于销售电价收入时，正差额依照第 20 条电价附加机制补偿。"
    "运维费用是否“合理”由外部核算；费用未超出销售电价收入时补偿差额为零。"
    evaluateIndependentSystemCost
    (assumptions := ["合理运行和管理费用与按同一地区分类销售电价核算的收入以同口径非负整数分表示。"])
    (externalFacts := ["是否由国家投资或补贴建设、是否属公共可再生能源独立电力系统、合理运维费用与销售电价收入。"])

theorem art22_positive_deficit_iff (c : IndependentSystemCostCase) :
    ((evaluateIndependentSystemCost c).hasPositiveCompensationDeficit = .established ↔
      c.stateInvestedOrSubsidized = .established ∧
      c.isPublicIndependentRenewableSystem = .established ∧
      c.regionalTariffRevenueFen < c.reasonableOpsMgmtCostFen) ∧
    (c.reasonableOpsMgmtCostFen ≤ c.regionalTariffRevenueFen →
      (evaluateIndependentSystemCost c).compensationDeficitFen = 0) := by
  constructor
  · simp only [evaluateIndependentSystemCost, FactStatus.and_eq_established_iff]
    by_cases h : c.regionalTariffRevenueFen < c.reasonableOpsMgmtCostFen
    · have hpos : 0 < c.reasonableOpsMgmtCostFen - c.regionalTariffRevenueFen := Nat.sub_pos_of_lt h
      simp [h, hpos, FactStatus.ofBool]
    · have hzero : c.reasonableOpsMgmtCostFen - c.regionalTariffRevenueFen = 0 :=
        Nat.sub_eq_zero_iff_le.mpr (Nat.le_of_not_lt h)
      simp [h, hzero, FactStatus.ofBool]
  · intro hle
    have hzero : c.reasonableOpsMgmtCostFen - c.regionalTariffRevenueFen = 0 :=
      Nat.sub_eq_zero_iff_le.mpr hle
    simp [evaluateIndependentSystemCost, hzero]

/-- 第 23 条进入城市管网的可再生能源热力和燃气定价条件。 -/
@[legal_model] structure UrbanHeatGasPricingCase where
  entersUrbanNetwork : FactStatus
  isRenewableHeatOrGas : FactStatus
  followsPromotionAndReasonableness : FactStatus
  withinPricingJurisdiction : FactStatus

@[legal_model] def art23HeatGasPricingRule : LegalModel (UrbanHeatGasPricingCase → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 23) "1"
      "进入城市管网的可再生能源热力和燃气的价格，按照有利于促进可再生能源开发利用和经济合理的原则，根据价格管理权限确定。")
    "进入城市管网的可再生能源热力和燃气定价须同时满足入网属性、可再生属性、促进开发与经济合理原则及价格管理权限要求。"
    "未进入城市管网的分散自用热力燃气不适用本条定价规则。"
    (fun c => c.entersUrbanNetwork.and
      (c.isRenewableHeatOrGas.and
        (c.followsPromotionAndReasonableness.and c.withinPricingJurisdiction)))
    (externalFacts := ["热力或燃气是否进入城市管网且属可再生能源、定价是否遵循法定原则与管理权限。"])

theorem art23_pricing_iff (c : UrbanHeatGasPricingCase) :
    art23HeatGasPricingRule.expected c = .established ↔
    c.entersUrbanNetwork = .established ∧
    c.isRenewableHeatOrGas = .established ∧
    c.followsPromotionAndReasonableness = .established ∧
    c.withinPricingJurisdiction = .established := by
  simp only [art23HeatGasPricingRule, LegalModel.literal, FactStatus.and_eq_established_iff]

/-! ## 第六章：经济激励与监督措施（第 25 至 27 条） -/

/-- 第 25 条金融机构提供财政贴息优惠贷款的双重门槛：列入指导目录且符合信贷条件。 -/
@[legal_model] structure PreferentialLoanCase where
  listedInGuidanceCatalog : FactStatus
  meetsCreditConditions : FactStatus

@[legal_model] def art25PreferentialLoanRule : LegalModel (PreferentialLoanCase → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 25) "1"
      "对列入国家可再生能源产业发展指导目录、符合信贷条件的可再生能源开发利用项目，金融机构可以提供有财政贴息的优惠贷款。")
    "项目须同时列入国家可再生能源产业发展指导目录并符合信贷条件，金融机构方可依本条提供有财政贴息的优惠贷款。"
    "本条为许可性规范（“可以提供”），不创设金融机构强制放贷义务。"
    (fun c => c.listedInGuidanceCatalog.and c.meetsCreditConditions)
    (externalFacts := ["项目是否列入国家可再生能源产业发展指导目录、是否符合金融机构信贷条件。"])

theorem art25_loan_requires_both (c : PreferentialLoanCase) :
    (art25PreferentialLoanRule.expected c = .established ↔
      c.listedInGuidanceCatalog = .established ∧ c.meetsCreditConditions = .established) ∧
    (art25PreferentialLoanRule.expected c = .negated ↔
      c.listedInGuidanceCatalog = .negated ∨ c.meetsCreditConditions = .negated) := by
  simp only [art25PreferentialLoanRule, LegalModel.literal,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, iff_self, and_self]

/-- 第 26 条列入产业发展指导目录项目的税收优惠及国务院具体办法授权。 -/
@[legal_model] structure TaxIncentiveCase where
  listedInGuidanceCatalog : FactStatus
  stateCouncilRulesSatisfied : FactStatus

@[legal_model] structure TaxIncentiveOutcome where
  eligibleForStatutoryTaxIncentive : FactStatus
  readyForConcreteTaxRelief : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26TaxIncentiveRule :
    LegalModel (TaxIncentiveCase → TaxIncentiveOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 26) "1"
      "国家对列入可再生能源产业发展指导目录的项目给予税收优惠。具体办法由国务院规定。")
    "列入可再生能源产业发展指导目录的项目享有法定税收优惠资格；具体减免落地须同时符合国务院规定的具体办法。"
    "不替具体税法或国务院税收优惠规范细化税种与减免比例。"
    (fun c => ⟨c.listedInGuidanceCatalog, c.listedInGuidanceCatalog.and c.stateCouncilRulesSatisfied⟩)
    (externalFacts := ["项目是否列入指导目录、是否符合国务院规定的具体税收优惠办法。"])

theorem art26_tax_incentive_iff (c : TaxIncentiveCase) :
    ((art26TaxIncentiveRule.expected c).eligibleForStatutoryTaxIncentive = .established ↔
      c.listedInGuidanceCatalog = .established) ∧
    ((art26TaxIncentiveRule.expected c).readyForConcreteTaxRelief = .established ↔
      c.listedInGuidanceCatalog = .established ∧ c.stateCouncilRulesSatisfied = .established) := by
  simp only [art26TaxIncentiveRule, LegalModel.literal, FactStatus.and_eq_established_iff, iff_self, and_self]

/-- 第 27 条电力企业资料保存与接受检查义务、电力监管机构依程序检查与保密义务。 -/
@[legal_model] structure SupervisionInspectionCase where
  recordsTruthfulAndComplete : FactStatus
  recordsPreserved : FactStatus
  acceptsRegulatoryInspection : FactStatus
  regulatorFollowsProcedure : FactStatus
  regulatorKeepsSecrets : FactStatus

@[legal_model] structure SupervisionInspectionOutcome where
  powerEnterpriseCompliant : FactStatus
  regulatorInspectionCompliant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art27SupervisionRule :
    LegalModel (SupervisionInspectionCase → SupervisionInspectionOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 27) "1"
      "电力企业应当真实、完整地记载和保存可再生能源发电的有关资料，并接受电力监管机构的检查和监督。")
    "电力企业须真实完整记载保存资料并接受监管检查；电力监管机构检查时须依法定程序进行并保守商业秘密和其他秘密。"
    "两款义务分别独立核验，一方违约不免除另一方法定义务。"
    (fun c =>
      ⟨c.recordsTruthfulAndComplete.and (c.recordsPreserved.and c.acceptsRegulatoryInspection),
       c.regulatorFollowsProcedure.and c.regulatorKeepsSecrets⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 27) "2"
        "电力监管机构进行检查时，应当依照规定的程序进行，并为被检查单位保守商业秘密和其他秘密。")
        "第 27 条第 2 款规定电力监管机构依程序检查与保密义务。"])
    (externalFacts := ["资料记载真实完整性、保存情况、配合检查情况、检查程序合规性与保密履行情况。"])

theorem art27_supervision_duties_iff (c : SupervisionInspectionCase) :
    ((art27SupervisionRule.expected c).powerEnterpriseCompliant = .established ↔
      c.recordsTruthfulAndComplete = .established ∧
      c.recordsPreserved = .established ∧
      c.acceptsRegulatoryInspection = .established) ∧
    ((art27SupervisionRule.expected c).regulatorInspectionCompliant = .established ↔
      c.regulatorFollowsProcedure = .established ∧ c.regulatorKeepsSecrets = .established) := by
  simp only [art27SupervisionRule, LegalModel.literal, FactStatus.and_eq_established_iff, iff_self, and_self]

example :
    (evaluateTenderTariff ⟨.established, 45, 50⟩).bidWithinBenchmarkCap = .established ∧
    (evaluateTenderTariff ⟨.established, 51, 50⟩).prohibitedOverBenchmark = .established ∧
    (evaluateIndependentSystemCost ⟨.established, .established, 120, 100⟩).compensationDeficitFen = 20 ∧
    (evaluateIndependentSystemCost ⟨.established, .established, 90, 100⟩).compensationDeficitFen = 0 ∧
    art25PreferentialLoanRule.expected ⟨.established, .negated⟩ = .negated := by
  decide

/-! ## 逐条机器核验投影（第 19、22、23、25 至 27 条） -/

@[legal_model, legal_non_action] inductive PricingIncentiveClause where
  | art19p1FeedInTariffAuthority
  | art19p2TenderTariffFollowsBid
  | art19p2TenderTariffCapBan
  | art22p1IndependentSystemTariff
  | art23p1HeatGasPricing
  | art25p1PreferentialLoan
  | art26p1TaxIncentiveDuty
  | art26p1TaxIncentiveRulesPower
  | art27p1EnterpriseRecordDuty
  | art27p2RegulatorProcedureSecretDuty
  deriving DecidableEq, Repr

@[legal_model] def art19p1Model : LegalModel (List PricingIncentiveClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 19) "1"
    "可再生能源发电项目的上网电价，由国务院价格主管部门根据不同类型可再生能源发电的特点和不同地区的情况，按照有利于促进可再生能源开发利用和经济合理的原则确定，并根据可再生能源开发利用技术的发展适时调整。上网电价应当公布。").literalModel
    "第 19 条第 1 款规定国务院价格主管部门确定、适时调整并公布可再生能源发电项目上网电价。"
    "仅核对第 19 条第 1 款；上游 S014.i_44 将末句“上网电价应当公布”合并记入同一 .power 记录。"
    [.art19p1FeedInTariffAuthority]

@[legal_model] def art19p1Mapping : LegalModel.EnumerationMapping art19p1Model :=
  art19p1Model.mapSingleExplicit
    "可再生能源发电项目的上网电价，由国务院价格主管部门根据不同类型可再生能源发电的特点和不同地区的情况，按照有利于促进可再生能源开发利用和经济合理的原则确定，并根据可再生能源开发利用技术的发展适时调整。上网电价应当公布。"
    [.art19p1FeedInTariffAuthority]

@[norm_projection] def art19p1Projection : LegalModel.EnumerationProjection art19p1Model :=
  art19p1Mapping.statement .authority "国务院价格主管部门"
    (decode := art19p1Mapping.decodeExact
      "确定可再生能源发电项目的上网电价，并根据技术发展适时调整；上网电价应当公布"
      "可再生能源发电项目的上网电价，由国务院价格主管部门根据不同类型可再生能源发电的特点和不同地区的情况，按照有利于促进可再生能源开发利用和经济合理的原则确定，并根据可再生能源开发利用技术的发展适时调整。上网电价应当公布。")
    (prerequisites := ["根据不同类型可再生能源发电的特点和不同地区的情况", "按照有利于促进可再生能源开发利用和经济合理的原则"])
    (proceduralTiming := some "适时调整")

@[legal_model] def art19p2BidModel : LegalModel (List PricingIncentiveClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 19) "2"
    "依照本法第十三条第三款规定实行招标的可再生能源发电项目的上网电价，按照中标确定的价格执行；").literalModel
    "第 19 条第 2 款前句规定招标项目上网电价按中标确定的价格执行。"
    "仅核对第 19 条第 2 款前句。"
    [.art19p2TenderTariffFollowsBid]

@[legal_model] def art19p2BidMapping : LegalModel.EnumerationMapping art19p2BidModel :=
  art19p2BidModel.mapSingleExplicit
    "依照本法第十三条第三款规定实行招标的可再生能源发电项目的上网电价，按照中标确定的价格执行；"
    [.art19p2TenderTariffFollowsBid]

@[norm_projection] def art19p2BidProjection : LegalModel.EnumerationProjection art19p2BidModel :=
  art19p2BidMapping.statement .procedure "可再生能源发电项目"
    (decode := art19p2BidMapping.decodeExact
      "上网电价按照中标确定的价格执行"
      "依照本法第十三条第三款规定实行招标的可再生能源发电项目的上网电价，按照中标确定的价格执行；")
    (prerequisites := ["依照本法第十三条第三款规定实行招标"])

@[legal_model] def art19p2CapModel : LegalModel (List PricingIncentiveClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 19) "2"
    "但是，不得高于依照前款规定确定的同类可再生能源发电项目的上网电价水平。").literalModel
    "第 19 条第 2 款后句禁止招标上网电价高于第 1 款同类上网电价水平。"
    "仅核对第 19 条第 2 款后句。"
    [.art19p2TenderTariffCapBan]

@[legal_model] def art19p2CapMapping : LegalModel.EnumerationMapping art19p2CapModel :=
  art19p2CapModel.mapSingleExplicit
    "但是，不得高于依照前款规定确定的同类可再生能源发电项目的上网电价水平。"
    [.art19p2TenderTariffCapBan]

@[norm_projection] def art19p2CapProjection : LegalModel.EnumerationProjection art19p2CapModel :=
  art19p2CapMapping.statement .prohibition "可再生能源发电项目"
    (decode := art19p2CapMapping.decodeExact
      "上网电价不得高于依照前款规定确定的同类可再生能源发电项目的上网电价水平"
      "但是，不得高于依照前款规定确定的同类可再生能源发电项目的上网电价水平。")
    (prerequisites := ["依照本法第十三条第三款规定实行招标"])

@[legal_model] def art22p1Model : LegalModel (List PricingIncentiveClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 22) "1"
    "国家投资或者补贴建设的公共可再生能源独立电力系统的销售电价，执行同一地区分类销售电价，其合理的运行和管理费用超出销售电价的部分，依照本法第二十条的规定补偿。").literalModel
    "第 22 条规定公共可再生能源独立电力系统执行同地区分类销售电价及合理运维费用超支补偿。"
    "仅核对第 22 条第 1 款规范。"
    [.art22p1IndependentSystemTariff]

@[legal_model] def art22p1Mapping : LegalModel.EnumerationMapping art22p1Model :=
  art22p1Model.mapSingleExplicit
    "国家投资或者补贴建设的公共可再生能源独立电力系统的销售电价，执行同一地区分类销售电价，其合理的运行和管理费用超出销售电价的部分，依照本法第二十条的规定补偿。"
    [.art22p1IndependentSystemTariff]

@[norm_projection] def art22p1Projection : LegalModel.EnumerationProjection art22p1Model :=
  art22p1Mapping.statement .procedure "公共可再生能源独立电力系统"
    (decode := art22p1Mapping.decodeExact
      "销售电价执行同一地区分类销售电价；合理的运行和管理费用超出销售电价的部分，依照本法第二十条的规定补偿"
      "国家投资或者补贴建设的公共可再生能源独立电力系统的销售电价，执行同一地区分类销售电价，其合理的运行和管理费用超出销售电价的部分，依照本法第二十条的规定补偿。")
    (prerequisites := ["国家投资或者补贴建设的公共可再生能源独立电力系统"])

@[legal_model] def art23p1Model : LegalModel (List PricingIncentiveClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 23) "1"
    "进入城市管网的可再生能源热力和燃气的价格，按照有利于促进可再生能源开发利用和经济合理的原则，根据价格管理权限确定。").literalModel
    "第 23 条规定进入城市管网的可再生能源热力和燃气价格确定原则与权限。"
    "仅核对第 23 条第 1 款规范。"
    [.art23p1HeatGasPricing]

@[legal_model] def art23p1Mapping : LegalModel.EnumerationMapping art23p1Model :=
  art23p1Model.mapSingleExplicit
    "进入城市管网的可再生能源热力和燃气的价格，按照有利于促进可再生能源开发利用和经济合理的原则，根据价格管理权限确定。"
    [.art23p1HeatGasPricing]

@[norm_projection] def art23p1Projection : LegalModel.EnumerationProjection art23p1Model :=
  art23p1Mapping.statement .procedure "价格主管部门"
    (decode := art23p1Mapping.decodeExact
      "按照有利于促进可再生能源开发利用和经济合理的原则，根据价格管理权限确定进入城市管网的可再生能源热力和燃气的价格"
      "进入城市管网的可再生能源热力和燃气的价格，按照有利于促进可再生能源开发利用和经济合理的原则，根据价格管理权限确定。")
    (prerequisites := ["进入城市管网的可再生能源热力和燃气"])

@[legal_model] def art25p1Model : LegalModel (List PricingIncentiveClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 25) "1"
    "对列入国家可再生能源产业发展指导目录、符合信贷条件的可再生能源开发利用项目，金融机构可以提供有财政贴息的优惠贷款。").literalModel
    "第 25 条许可金融机构对列入指导目录且符合信贷条件的项目提供财政贴息优惠贷款。"
    "仅核对第 25 条第 1 款规范。"
    [.art25p1PreferentialLoan]

@[legal_model] def art25p1Mapping : LegalModel.EnumerationMapping art25p1Model :=
  art25p1Model.mapSingleExplicit
    "对列入国家可再生能源产业发展指导目录、符合信贷条件的可再生能源开发利用项目，金融机构可以提供有财政贴息的优惠贷款。"
    [.art25p1PreferentialLoan]

@[norm_projection] def art25p1Projection : LegalModel.EnumerationProjection art25p1Model :=
  art25p1Mapping.statement .permission "金融机构"
    (decode := art25p1Mapping.decodeExact
      "提供有财政贴息的优惠贷款"
      "对列入国家可再生能源产业发展指导目录、符合信贷条件的可再生能源开发利用项目，金融机构可以提供有财政贴息的优惠贷款。")
    (prerequisites := ["项目列入国家可再生能源产业发展指导目录", "项目符合信贷条件"])
    (territorialScope := some "可再生能源开发利用项目")

@[legal_model] def art26p1TaxModel : LegalModel (List PricingIncentiveClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 26) "1"
    "国家对列入可再生能源产业发展指导目录的项目给予税收优惠。").literalModel
    "第 26 条前句规定国家对列入产业发展指导目录的项目给予税收优惠。"
    "仅核对第 26 条第 1 款前句。"
    [.art26p1TaxIncentiveDuty]

@[legal_model] def art26p1TaxMapping : LegalModel.EnumerationMapping art26p1TaxModel :=
  art26p1TaxModel.mapSingleExplicit
    "国家对列入可再生能源产业发展指导目录的项目给予税收优惠。"
    [.art26p1TaxIncentiveDuty]

@[norm_projection] def art26p1TaxProjection : LegalModel.EnumerationProjection art26p1TaxModel :=
  art26p1TaxMapping.statement .duty "国家"
    (decode := art26p1TaxMapping.decodeExact
      "给予税收优惠"
      "国家对列入可再生能源产业发展指导目录的项目给予税收优惠。")
    (prerequisites := ["项目列入可再生能源产业发展指导目录"])
    (territorialScope := some "可再生能源产业发展指导目录项目")

@[legal_model] def art26p1RulesModel : LegalModel (List PricingIncentiveClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 26) "1"
    "具体办法由国务院规定。").literalModel
    "第 26 条后句授权国务院规定税收优惠具体办法。"
    "仅核对第 26 条第 1 款后句。"
    [.art26p1TaxIncentiveRulesPower]

@[legal_model] def art26p1RulesMapping : LegalModel.EnumerationMapping art26p1RulesModel :=
  art26p1RulesModel.mapSingleExplicit
    "具体办法由国务院规定。"
    [.art26p1TaxIncentiveRulesPower]

@[norm_projection] def art26p1RulesProjection : LegalModel.EnumerationProjection art26p1RulesModel :=
  art26p1RulesMapping.statement .authority "国务院"
    (decode := art26p1RulesMapping.decodeExact
      "规定具体办法"
      "具体办法由国务院规定。")
    (territorialScope := some "税收优惠具体办法")

@[legal_model] def art27p1Model : LegalModel (List PricingIncentiveClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 27) "1"
    "电力企业应当真实、完整地记载和保存可再生能源发电的有关资料，并接受电力监管机构的检查和监督。").literalModel
    "第 27 条第 1 款规定电力企业真实完整记载保存资料并接受检查监督。"
    "仅核对第 27 条第 1 款规范。"
    [.art27p1EnterpriseRecordDuty]

@[legal_model] def art27p1Mapping : LegalModel.EnumerationMapping art27p1Model :=
  art27p1Model.mapSingleExplicit
    "电力企业应当真实、完整地记载和保存可再生能源发电的有关资料，并接受电力监管机构的检查和监督。"
    [.art27p1EnterpriseRecordDuty]

@[norm_projection] def art27p1Projection : LegalModel.EnumerationProjection art27p1Model :=
  art27p1Mapping.statement .duty "电力企业"
    (decode := art27p1Mapping.decodeExact
      "真实、完整地记载和保存可再生能源发电的有关资料，并接受电力监管机构的检查和监督"
      "电力企业应当真实、完整地记载和保存可再生能源发电的有关资料，并接受电力监管机构的检查和监督。")
    (territorialScope := some "可再生能源发电有关资料")

@[legal_model] def art27p2Model : LegalModel (List PricingIncentiveClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 27) "2"
    "电力监管机构进行检查时，应当依照规定的程序进行，并为被检查单位保守商业秘密和其他秘密。").literalModel
    "第 27 条第 2 款规定电力监管机构依规定程序检查并保守商业秘密和其他秘密。"
    "仅核对第 27 条第 2 款规范。"
    [.art27p2RegulatorProcedureSecretDuty]

@[legal_model] def art27p2Mapping : LegalModel.EnumerationMapping art27p2Model :=
  art27p2Model.mapSingleExplicit
    "电力监管机构进行检查时，应当依照规定的程序进行，并为被检查单位保守商业秘密和其他秘密。"
    [.art27p2RegulatorProcedureSecretDuty]

@[norm_projection] def art27p2Projection : LegalModel.EnumerationProjection art27p2Model :=
  art27p2Mapping.statement .duty "电力监管机构"
    (decode := art27p2Mapping.decodeExact
      "依照规定的程序进行检查，并为被检查单位保守商业秘密和其他秘密"
      "电力监管机构进行检查时，应当依照规定的程序进行，并为被检查单位保守商业秘密和其他秘密。")
    (prerequisites := ["进行检查时"])
    (territorialScope := some "检查程序及保密")

end CnLaw.Semantics.Ecology.RenewableEnergy.PricingAndIncentives
