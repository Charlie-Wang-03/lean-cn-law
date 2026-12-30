import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国价格法》总则与经营者的价格行为（第1–11、13、15–17条）

《中华人民共和国价格法》（1997-12-29 通过，权威版别 `1997-12-29`，1998-05-01 施行，`cn_05_030`）。
官方文本核对自 `corpus/national/cn_05_030/source.json`（固定镜像 `lexifina/china-law@8cfb75cf/法律/价格法`）。

本模块覆盖第一章总则（第1–5条）与第二章经营者的价格行为其余条文（第6–11、13、15–17条），
与同目录 `Conduct.lean`（第14、18、23、30、31、39–41条）、`PriceExecution.lean`（第3(4)–(5)、12、32条）、
`PricingAuthority.lean`（第19、20、22、44、45、47条）及 `RegulationAndSupervision.lean`（其余17条）
共同实现《价格法》48/48 全条文形式化建模与逐条机器核验投影。
未核定外部事实统一使用三值 `FactStatus`，保留 `.undetermined` 状态不越域推定。
-/

namespace CnLaw.Semantics.Economic.Price.GeneralAndOperators
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值前提门控辅助函数，未确证前提时保持未定"]
private def whenConfirmed (condition result : FactStatus) : FactStatus :=
  if condition = .established then result else .undetermined

/-! ## 第一章 总则（第1–5条） -/

/-- 第1条：价格法五项立法宗旨核对。 -/
@[legal_model] structure Art1PurposeInput where
  regulatesPriceConduct : FactStatus
  allocatesResourcesRationally : FactStatus
  stabilizesGeneralPriceLevel : FactStatus
  protectsConsumerAndOperatorRights : FactStatus
  promotesSocialistMarketEconomy : FactStatus

@[legal_model] def art1PriceLawPurpose : LegalModel (Art1PurposeInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 1, "1"⟩,
       "为了规范价格行为，发挥价格合理配置资源的作用，稳定市场价格总水平，保护消费者和经营者的合法权益，促进社会主义市场经济健康发展，制定本法。"⟩
     methods := [.literal]
     conclusion := "第1条确立规范价格行为、合理配置资源、稳定市场价格总水平、保护消费者和经营者合法权益、促进社会主义市场经济健康发展五项立法宗旨。"
     scopeNote := "仅作目的与体系解释基准，不直接创设具体发证或处罚要件。"
     externalFacts := ["五项立法宗旨的外部核定状态。"] },
   fun r => FactStatus.all
     [r.regulatesPriceConduct, r.allocatesResourcesRationally, r.stabilizesGeneralPriceLevel,
      r.protectsConsumerAndOperatorRights, r.promotesSocialistMarketEconomy]⟩

theorem art1_purpose_iff (r : Art1PurposeInput) :
    (art1PriceLawPurpose.expected r = .established ↔
      r.regulatesPriceConduct = .established ∧ r.allocatesResourcesRationally = .established ∧
      r.stabilizesGeneralPriceLevel = .established ∧
      r.protectsConsumerAndOperatorRights = .established ∧
      r.promotesSocialistMarketEconomy = .established) ∧
    (art1PriceLawPurpose.expected r = .negated ↔
      r.regulatesPriceConduct = .negated ∨ r.allocatesResourcesRationally = .negated ∨
      r.stabilizesGeneralPriceLevel = .negated ∨
      r.protectsConsumerAndOperatorRights = .negated ∨
      r.promotesSocialistMarketEconomy = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art1PriceLawPurpose, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-- 第2条：价格分类（有形产品、无形资产、有偿服务）与中华人民共和国境内适用范围。 -/
@[legal_model, legal_non_action] inductive StatutoryPriceKind where
  | tangibleGoodsPrice
  | intangibleAssetPrice
  | paidServiceFee
  deriving DecidableEq, Repr

@[legal_model] def art2PriceScope : LegalModel (FactStatus → StatutoryPriceKind → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 2, "1"⟩,
       "在中华人民共和国境内发生的价格行为，适用本法。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 2, "2"⟩,
         "本法所称价格包括商品价格和服务价格。"⟩, .relatedProvision, "第2条第2款界定价格涵盖商品价格和服务价格。"⟩,
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 2, "3"⟩,
         "商品价格是指各类有形产品和无形资产的价格。"⟩, .relatedProvision, "第2条第3款界定商品价格包括有形产品和无形资产价格。"⟩,
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 2, "4"⟩,
         "服务价格是指各类有偿服务的收费。"⟩, .relatedProvision, "第2条第4款界定服务价格为各类有偿服务收费。"⟩]
     conclusion := "在中华人民共和国境内发生的有形产品价格、无形资产价格和有偿服务收费行为均属本法适用范围。"
     scopeNote := "第47条第2款明文排除的利率、汇率、保险费率、证券及期货价格另核。"
     externalFacts := ["价格行为是否发生在中华人民共和国境内、价格对象类别。"] },
   fun withinPrcTerritory _ => withinPrcTerritory⟩

@[legal_model] def art2StatutoryPriceKinds : LegalModel (List StatutoryPriceKind) :=
  ⟨art2PriceScope.reading, [.tangibleGoodsPrice, .intangibleAssetPrice, .paidServiceFee]⟩

@[legal_model] def art2StatutoryPriceKindTerms : LegalModel.EnumerationMapping art2StatutoryPriceKinds :=
  art2StatutoryPriceKinds.mapAtoms [
    ("有形产品", .tangibleGoodsPrice),
    ("无形资产", .intangibleAssetPrice),
    ("有偿服务的收费", .paidServiceFee)]

theorem art2_price_scope_iff (withinPrc : FactStatus) (k : StatutoryPriceKind) :
    (art2PriceScope.expected withinPrc k = .established ↔ withinPrc = .established) ∧
    (art2PriceScope.expected withinPrc k = .negated ↔ withinPrc = .negated) := by
  cases k <;> simp [art2PriceScope]

/-- 第3条：三种价格形成机制与经营者三类主体。 -/
@[legal_model, legal_non_action] inductive PricingMechanism where
  | marketRegulated
  | governmentGuided
  | governmentSet
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive OperatorEntityType where
  | legalPerson
  | otherOrganization
  | individual
  deriving DecidableEq, Repr

@[legal_model] def art3PricingMechanisms : LegalModel (List PricingMechanism) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 3, "1"⟩,
       "国家实行并逐步完善宏观经济调控下主要由市场形成价格的机制。价格的制定应当符合价值规律，大多数商品和服务价格实行市场调节价，极少数商品和服务价格实行政府指导价或者政府定价。"⟩
     methods := [.literal]
     conclusion := "价格分为市场调节价、政府指导价和政府定价三类，大多数实行市场调节价，极少数实行政府指导价或政府定价。"
     scopeNote := "三种机制的具体定义见第3条第2、4、5款。"
     externalFacts := ["商品或服务所适用的价格机制类别。"] },
   [.marketRegulated, .governmentGuided, .governmentSet]⟩

@[legal_model] def art3PricingMechanismTerms : LegalModel.EnumerationMapping art3PricingMechanisms :=
  art3PricingMechanisms.mapAtoms [
    ("市场调节价", .marketRegulated),
    ("政府指导价", .governmentGuided),
    ("政府定价", .governmentSet)]

@[legal_model] def art3OperatorEntities : LegalModel (List OperatorEntityType) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 3, "3"⟩,
       "本法所称经营者是指从事生产、经营商品或者提供有偿服务的法人、其他组织和个人。"⟩
     methods := [.literal]
     conclusion := "本法所称经营者涵盖从事生产、经营商品或提供有偿服务的法人、其他组织和个人三类主体。"
     scopeNote := "仅限本法语境下的经营者界定，不替代其他法律中经营者定义。"
     externalFacts := ["主体类型及是否从事生产、经营商品或提供有偿服务。"] },
   [.legalPerson, .otherOrganization, .individual]⟩

@[legal_model] def art3OperatorEntityTerms : LegalModel.EnumerationMapping art3OperatorEntities :=
  art3OperatorEntities.mapAtoms [
    ("法人", .legalPerson),
    ("其他组织", .otherOrganization),
    ("个人", .individual)]

@[legal_model] def art3IsOperator : LegalModel (OperatorEntityType → FactStatus → FactStatus → FactStatus) :=
  ⟨art3OperatorEntities.reading,
   fun _ producesOrTradesGoods providesPaidServices =>
     producesOrTradesGoods.or providesPaidServices⟩

theorem art3_is_operator_iff (e : OperatorEntityType) (goods services : FactStatus) :
    (art3IsOperator.expected e goods services = .established ↔
      goods = .established ∨ services = .established) ∧
    (art3IsOperator.expected e goods services = .negated ↔
      goods = .negated ∧ services = .negated) := by
  cases e <;> simp [art3IsOperator, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第4条：国家维护正常价格秩序与实行管理、监督及必要调控。 -/
@[legal_model] structure Art4MarketOrderInput where
  promotesFairOpenLawfulCompetition : FactStatus
  maintainsNormalPriceOrder : FactStatus
  managesSupervisesAndRegulates : FactStatus

@[legal_model] def art4PriceOrderPolicy : LegalModel (Art4MarketOrderInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 4, "1"⟩,
       "国家支持和促进公平、公开、合法的市场竞争，维护正常的价格秩序，对价格活动实行管理、监督和必要的调控。"⟩
     methods := [.literal]
     conclusion := "第4条确立支持公平公开合法竞争、维护正常价格秩序与管理监督必要调控三项国家职责。"
     scopeNote := "属总则原则性规范，具体职权与措施由分章条文细化。"
     externalFacts := ["三项原则性职责的外部核定状态。"] },
   fun r => FactStatus.all
     [r.promotesFairOpenLawfulCompetition, r.maintainsNormalPriceOrder, r.managesSupervisesAndRegulates]⟩

theorem art4_price_order_iff (r : Art4MarketOrderInput) :
    (art4PriceOrderPolicy.expected r = .established ↔
      r.promotesFairOpenLawfulCompetition = .established ∧
      r.maintainsNormalPriceOrder = .established ∧
      r.managesSupervisesAndRegulates = .established) ∧
    (art4PriceOrderPolicy.expected r = .negated ↔
      r.promotesFairOpenLawfulCompetition = .negated ∨
      r.maintainsNormalPriceOrder = .negated ∨
      r.managesSupervisesAndRegulates = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art4PriceOrderPolicy, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-- 第5条：价格工作主管机关分级与部门分工。 -/
@[legal_model, legal_non_action] inductive PriceAdminOrgan where
  | stateCouncilPriceDept
  | stateCouncilOtherDept
  | countyPlusLocalPriceDept
  | countyPlusLocalOtherDept
  | belowCountyOrgan
  deriving DecidableEq, Repr

@[legal_model] def art5ListedPriceOrgans : LegalModel (List PriceAdminOrgan) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 5, "1"⟩,
       "国务院价格主管部门统一负责全国的价格工作。国务院其他有关部门在各自的职责范围内，负责有关的价格工作。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 5, "2"⟩,
         "县级以上地方各级人民政府价格主管部门负责本行政区域内的价格工作。县级以上地方各级人民政府其他有关部门在各自的职责范围内，负责有关的价格工作。"⟩,
        .relatedProvision, "第5条第2款规定县级以上地方价格主管部门及其他有关部门职责分工。"⟩]
     conclusion := "第5条明列国务院与县级以上地方两级价格主管部门及其他有关部门；县级以下机关不在本条列举范围。"
     scopeNote := "仅判断法定主管分工层级，不替代第19、20条专门定价权。"
     externalFacts := ["机关层级与是否属价格主管部门或职责范围内有关部门。"] },
   [.stateCouncilPriceDept, .stateCouncilOtherDept, .countyPlusLocalPriceDept, .countyPlusLocalOtherDept]⟩

attribute [legal_auxiliary "用于表示第5条未列举的县级以下机关，不属原文明列主体"] PriceAdminOrgan.belowCountyOrgan

@[legal_model] def art5ListedPriceOrganTerms : LegalModel.EnumerationMapping art5ListedPriceOrgans :=
  art5ListedPriceOrgans.mapAtoms [
    ("国务院价格主管部门", .stateCouncilPriceDept),
    ("国务院其他有关部门", .stateCouncilOtherDept),
    ("县级以上地方各级人民政府价格主管部门", .countyPlusLocalPriceDept),
    ("县级以上地方各级人民政府其他有关部门", .countyPlusLocalOtherDept)]

@[legal_model] def art5PriceWorkCompetence :
    LegalModel (PriceAdminOrgan → FactStatus → FactStatus) :=
  ⟨art5ListedPriceOrgans.reading,
   fun organ withinDutyScope =>
     match organ with
     | .stateCouncilPriceDept | .countyPlusLocalPriceDept => .established
     | .stateCouncilOtherDept | .countyPlusLocalOtherDept => withinDutyScope
     | .belowCountyOrgan => .negated⟩

theorem art5_price_work_competence_iff (organ : PriceAdminOrgan) (withinScope : FactStatus) :
    (art5PriceWorkCompetence.expected organ withinScope = .established ↔
      organ = .stateCouncilPriceDept ∨ organ = .countyPlusLocalPriceDept ∨
      ((organ = .stateCouncilOtherDept ∨ organ = .countyPlusLocalOtherDept) ∧
        withinScope = .established)) ∧
    (art5PriceWorkCompetence.expected organ withinScope = .negated ↔
      organ = .belowCountyOrgan ∨
      ((organ = .stateCouncilOtherDept ∨ organ = .countyPlusLocalOtherDept) ∧
        withinScope = .negated)) := by
  cases organ <;> cases withinScope <;> decide

/-! ## 第二章 经营者的价格行为（第6–11、13、15–17条） -/

/-- 第6条：除依第18条适用政府指导价或政府定价外，实行市场调节价并由经营者自主制定。 -/
@[legal_model] def art6DefaultMarketPricing : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 6, "1"⟩,
       "商品价格和服务价格，除依照本法第十八条规定适用政府指导价或者政府定价外，实行市场调节价，由经营者依照本法自主制定。"⟩
     methods := [.literal]
     conclusion := "未落入第18条政府指导价或政府定价范围的商品和服务价格，默认实行市场调节价并由经营者自主制定。"
     scopeNote := "第18条适用状态未核定时，是否实行市场调节价亦保持未定。"
     externalFacts := ["该商品或服务是否依照第18条适用政府指导价或政府定价。"] },
   fun fallsUnderArt18 => fallsUnderArt18.not⟩

theorem art6_default_market_pricing_iff (art18 : FactStatus) :
    (art6DefaultMarketPricing.expected art18 = .established ↔ art18 = .negated) ∧
    (art6DefaultMarketPricing.expected art18 = .negated ↔ art18 = .established) := by
  cases art18 <;> decide

/-- 第7–10条：经营者定价原则、基本依据、降低成本合法利润及内部价格管理制度。 -/
@[legal_model] structure Art7To10PricingDutyInput where
  followsFairLawfulGoodFaith : FactStatus
  basedOnCostAndSupplyDemand : FactStatus
  improvesMgmtForReasonablePrice : FactStatus
  maintainsInternalPriceSystem : FactStatus
  recordsCostAccuratelyNoFraud : FactStatus

@[legal_model] structure Art7To10PricingDutyOutcome where
  art7PrinciplesMet : FactStatus
  art8BasisMet : FactStatus
  art9ManagementDutyMet : FactStatus
  art10InternalAccountingMet : FactStatus

@[legal_model] def art7To10OperatorPricingDuties :
    LegalModel (Art7To10PricingDutyInput → Art7To10PricingDutyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 10, "1"⟩,
       "经营者应当根据其经营条件建立、健全内部价格管理制度，准确记录与核定商品和服务的生产经营成本，不得弄虚作假。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 7, "1"⟩,
         "经营者定价，应当遵循公平、合法和诚实信用的原则。"⟩, .relatedProvision, "第7条确立公平、合法和诚实信用原则。"⟩,
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 8, "1"⟩,
         "经营者定价的基本依据是生产经营成本和市场供求状况。"⟩, .relatedProvision, "第8条确立成本与市场供求两项基本依据。"⟩,
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 9, "1"⟩,
         "经营者应当努力改进生产经营管理，降低生产经营成本，为消费者提供价格合理的商品和服务，并在市场竞争中获取合法利润。"⟩, .relatedProvision, "第9条规定改进管理降本增效与获取合法利润。"⟩]
     conclusion := "分别核验第7条定价原则、第8条定价基本依据、第9条降本合理定价义务与第10条内部价格管理及真实成本核算义务。"
     scopeNote := "四条义务相互独立，第10条须同时建立健全内部制度与准确记录核定成本不弄虚作假。"
     externalFacts := ["各项定价原则、依据、管理与成本核算事实。"] },
   fun r =>
     { art7PrinciplesMet := r.followsFairLawfulGoodFaith
       art8BasisMet := r.basedOnCostAndSupplyDemand
       art9ManagementDutyMet := r.improvesMgmtForReasonablePrice
       art10InternalAccountingMet := r.maintainsInternalPriceSystem.and r.recordsCostAccuratelyNoFraud }⟩

theorem art7_to_10_operator_duties_spec (r : Art7To10PricingDutyInput) :
    (art7To10OperatorPricingDuties.expected r).art7PrinciplesMet = r.followsFairLawfulGoodFaith ∧
    (art7To10OperatorPricingDuties.expected r).art8BasisMet = r.basedOnCostAndSupplyDemand ∧
    (art7To10OperatorPricingDuties.expected r).art9ManagementDutyMet = r.improvesMgmtForReasonablePrice ∧
    ((art7To10OperatorPricingDuties.expected r).art10InternalAccountingMet = .established ↔
      r.maintainsInternalPriceSystem = .established ∧ r.recordsCostAccuratelyNoFraud = .established) ∧
    ((art7To10OperatorPricingDuties.expected r).art10InternalAccountingMet = .negated ↔
      r.maintainsInternalPriceSystem = .negated ∨ r.recordsCostAccuratelyNoFraud = .negated) := by
  simp [art7To10OperatorPricingDuties, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art7_pricing_principles_iff (r : Art7To10PricingDutyInput) :
    (art7To10OperatorPricingDuties.expected r).art7PrinciplesMet = r.followsFairLawfulGoodFaith :=
  (art7_to_10_operator_duties_spec r).1

theorem art8_pricing_basis_iff (r : Art7To10PricingDutyInput) :
    (art7To10OperatorPricingDuties.expected r).art8BasisMet = r.basedOnCostAndSupplyDemand :=
  (art7_to_10_operator_duties_spec r).2.1

theorem art9_cost_and_profit_duty_iff (r : Art7To10PricingDutyInput) :
    (art7To10OperatorPricingDuties.expected r).art9ManagementDutyMet = r.improvesMgmtForReasonablePrice :=
  (art7_to_10_operator_duties_spec r).2.2.1

theorem art10_internal_price_system_iff (r : Art7To10PricingDutyInput) :
    ((art7To10OperatorPricingDuties.expected r).art10InternalAccountingMet = .established ↔
      r.maintainsInternalPriceSystem = .established ∧ r.recordsCostAccuratelyNoFraud = .established) ∧
    ((art7To10OperatorPricingDuties.expected r).art10InternalAccountingMet = .negated ↔
      r.maintainsInternalPriceSystem = .negated ∨ r.recordsCostAccuratelyNoFraud = .negated) :=
  (art7_to_10_operator_duties_spec r).2.2.2

/-- 第11条：经营者四项价格活动权利（含第3项新产品试销价格之“特定产品除外”）。 -/
@[legal_model] structure Art11NewProductTrialInput where
  isWithinGovPricedScope : FactStatus
  isNewProduct : FactStatus
  isExcludedSpecialProduct : FactStatus

@[legal_model] def art11NewProductTrialRight : LegalModel (Art11NewProductTrialInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 11, "1"⟩,
       "经营者进行价格活动，享有下列权利：\n（一）自主制定属于市场调节的价格；\n（二）在政府指导价规定的幅度内制定价格；\n（三）制定属于政府指导价、政府定价产品范围内的新产品的试销价格，特定产品除外；\n（四）检举、控告侵犯其依法自主定价权利的行为。"⟩
     methods := [.literal]
     conclusion := "属于政府指导价、政府定价产品范围内的新产品，除特定产品外，经营者有权制定试销价格。"
     scopeNote := "仅核第11条第3项新产品试销价格权及其“特定产品除外”例外；特定产品范围另核。"
     externalFacts := ["是否属政府指导价或政府定价产品范围、是否属新产品、是否属特定产品。"] },
   fun r => FactStatus.all [r.isWithinGovPricedScope, r.isNewProduct, r.isExcludedSpecialProduct.not]⟩

theorem art11_new_product_trial_iff (r : Art11NewProductTrialInput) :
    (art11NewProductTrialRight.expected r = .established ↔
      r.isWithinGovPricedScope = .established ∧ r.isNewProduct = .established ∧
      r.isExcludedSpecialProduct = .negated) ∧
    (art11NewProductTrialRight.expected r = .negated ↔
      r.isWithinGovPricedScope = .negated ∨ r.isNewProduct = .negated ∨
      r.isExcludedSpecialProduct = .established) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  have hnot_est : ∀ s : FactStatus, s.not = .established ↔ s = .negated := fun s => by cases s <;> decide
  have hnot_neg : ∀ s : FactStatus, s.not = .negated ↔ s = .established := fun s => by cases s <;> decide
  simp [art11NewProductTrialRight, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff,
    neg_eq_symm, hnot_est, hnot_neg]

/-- 第13条：明码标价义务及禁止标价外加价与收取未标明费用。 -/
@[legal_model] structure Art13PriceMarkingInput where
  markedPerAuthorityRules : FactStatus
  disclosedRequiredDetails : FactStatus
  chargedAboveMarkedPrice : FactStatus
  collectedUnstatedFees : FactStatus

@[legal_model] structure Art13PriceMarkingOutcome where
  art13p1Compliant : FactStatus
  art13p2Violated : FactStatus

@[legal_model] def art13PriceMarking : LegalModel (Art13PriceMarkingInput → Art13PriceMarkingOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 13, "1"⟩,
       "经营者销售、收购商品和提供服务，应当按照政府价格主管部门的规定明码标价，注明商品的品名、产地、规格、等级、计价单位、价格或者服务的项目、收费标准等有关情况。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 13, "2"⟩,
         "经营者不得在标价之外加价出售商品，不得收取任何未予标明的费用。"⟩,
        .relatedProvision, "第13条第2款禁止标价外加价和收取任何未予标明费用。"⟩]
     conclusion := "第1款要求按规定明码标价并注明品名价格或服务项目收费标准等情况；第2款禁止标价外加价出售或收取任何未标明费用，任一即构成违禁。"
     scopeNote := "违反明码标价规定的行政处罚见第42条。"
     externalFacts := ["是否按规定明码标价、是否注明有关情况、是否标价外加价或收取未标明费用。"] },
   fun r =>
     { art13p1Compliant := r.markedPerAuthorityRules.and r.disclosedRequiredDetails
       art13p2Violated := r.chargedAboveMarkedPrice.or r.collectedUnstatedFees }⟩

theorem art13_price_marking_spec (r : Art13PriceMarkingInput) :
    ((art13PriceMarking.expected r).art13p1Compliant = .established ↔
      r.markedPerAuthorityRules = .established ∧ r.disclosedRequiredDetails = .established) ∧
    ((art13PriceMarking.expected r).art13p1Compliant = .negated ↔
      r.markedPerAuthorityRules = .negated ∨ r.disclosedRequiredDetails = .negated) ∧
    ((art13PriceMarking.expected r).art13p2Violated = .established ↔
      r.chargedAboveMarkedPrice = .established ∨ r.collectedUnstatedFees = .established) ∧
    ((art13PriceMarking.expected r).art13p2Violated = .negated ↔
      r.chargedAboveMarkedPrice = .negated ∧ r.collectedUnstatedFees = .negated) := by
  simp [art13PriceMarking, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 第15条：中介机构有偿服务收费遵守本法，但法律另有规定的依照有关规定执行。 -/
@[legal_model] def art15IntermediaryFeeRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 15, "1"⟩,
       "各类中介机构提供有偿服务收取费用，应当遵守本法的规定。法律另有规定的，按照有关规定执行。"⟩
     methods := [.literal]
     conclusion := "中介机构提供有偿服务收费原则上须遵守本法；若法律另有规定，则按该特别法律规定执行而非直接适用本法一般规定。"
     scopeNote := "仅在确认属于中介机构有偿服务收费且无其他法律特别规定时直接要求适用本法。"
     externalFacts := ["是否属中介机构提供有偿服务收费、法律是否另有规定、是否遵守本法。"] },
   fun isIntermediaryPaidService otherLawProvides compliedWithPriceLaw =>
     whenConfirmed (isIntermediaryPaidService.and otherLawProvides.not) compliedWithPriceLaw⟩

theorem art15_intermediary_fee_iff (service otherLaw complied : FactStatus) :
    (art15IntermediaryFeeRule.expected service otherLaw complied = .established ↔
      service = .established ∧ otherLaw = .negated ∧ complied = .established) ∧
    (art15IntermediaryFeeRule.expected service otherLaw complied = .negated ↔
      service = .established ∧ otherLaw = .negated ∧ complied = .negated) := by
  cases service <;> cases otherLaw <;> cases complied <;> decide

/-- 第16条：经营者销售进口商品、收购出口商品遵守第二章有关规定。 -/
@[legal_model] def art16ImportExportCompliance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 16, "1"⟩,
       "经营者销售进口商品、收购出口商品，应当遵守本章的有关规定，维护国内市场秩序。"⟩
     methods := [.literal]
     conclusion := "经营者销售进口商品或收购出口商品任一成立时，须遵守第二章有关规定维护国内市场秩序。"
     scopeNote := "非属进口销售且非属出口收购时保持未定，由第二章其他一般条款核查。"
     externalFacts := ["是否销售进口商品、是否收购出口商品、是否遵守第二章有关规定。"] },
   fun sellsImports buysExports compliedChapter2 =>
     whenConfirmed (sellsImports.or buysExports) compliedChapter2⟩

theorem art16_import_export_iff (imports exports complied : FactStatus) :
    (art16ImportExportCompliance.expected imports exports complied = .established ↔
      (imports = .established ∨ exports = .established) ∧ complied = .established) ∧
    (art16ImportExportCompliance.expected imports exports complied = .negated ↔
      (imports = .established ∨ exports = .established) ∧ complied = .negated) := by
  cases imports <;> cases exports <;> cases complied <;> decide

/-- 第17条：行业组织遵守价格法律法规、加强价格自律并接受政府价格主管部门工作指导。 -/
@[legal_model] def art17TradeAssociationDuties :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 17, "1"⟩,
       "行业组织应当遵守价格法律、法规，加强价格自律，接受政府价格主管部门的工作指导。"⟩
     methods := [.literal]
     conclusion := "行业组织须同时做到遵守价格法律法规、加强价格自律、接受政府价格主管部门工作指导。"
     scopeNote := "价格自律不得演变为第14条第1项禁止的串通操纵市场价格。"
     externalFacts := ["是否遵守价格法律法规、是否加强价格自律、是否接受价格主管部门工作指导。"] },
   fun obeysLaws selfDisciplines acceptsGuidance =>
     FactStatus.all [obeysLaws, selfDisciplines, acceptsGuidance]⟩

theorem art17_trade_association_iff (obeys selfDisc guidance : FactStatus) :
    (art17TradeAssociationDuties.expected obeys selfDisc guidance = .established ↔
      obeys = .established ∧ selfDisc = .established ∧ guidance = .established) ∧
    (art17TradeAssociationDuties.expected obeys selfDisc guidance = .negated ↔
      obeys = .negated ∨ selfDisc = .negated ∨ guidance = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art17TradeAssociationDuties, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-! ## 逐条机器核验投影（第1–11、13、15–17条） -/

@[legal_model, legal_non_action] inductive GeneralOperatorsNormClause where
  | art1p1Purpose
  | art2p1TerritorialScope
  | art2p2PriceCategories
  | art2p3GoodsPriceDef
  | art2p4ServicePriceDef
  | art3p1MechanismPolicy
  | art3p2MarketPriceDef
  | art3p3OperatorDef
  | art3p4GovGuidedPriceDef
  | art3p5GovSetPriceDef
  | art4p1MarketOrder
  | art5p1CentralPriceDept
  | art5p1CentralOtherDepts
  | art5p2LocalPriceDept
  | art5p2LocalOtherDepts
  | art6p1DefaultMarketPrice
  | art7p1PricingPrinciples
  | art8p1PricingBasis
  | art9p1CostAndProfit
  | art10p1InternalSystem
  | art11p1Item1MarketRight
  | art11p1Item2GuidedRight
  | art11p1Item3TrialRight
  | art11p1Item4ReportRight
  | art13p1OpenMarking
  | art13p2NoExtraCharge
  | art15p1IntermediaryFees
  | art16p1ImportExport
  | art17p1TradeAssoc
  deriving DecidableEq, Repr

@[legal_model] def art1p1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 1) "1"
    "为了规范价格行为，发挥价格合理配置资源的作用，稳定市场价格总水平，保护消费者和经营者的合法权益，促进社会主义市场经济健康发展，制定本法。").literalModel
    "第1条确立价格法立法宗旨。"
    "仅核对第1条第1款。"
    [.art1p1Purpose]

@[legal_model] def art1p1Mapping : LegalModel.EnumerationMapping art1p1Model :=
  art1p1Model.mapSingleExplicit
    "为了规范价格行为，发挥价格合理配置资源的作用，稳定市场价格总水平，保护消费者和经营者的合法权益，促进社会主义市场经济健康发展，制定本法"
    [.art1p1Purpose]

@[norm_projection] def art1p1Projection : LegalModel.EnumerationProjection art1p1Model :=
  art1p1Mapping.statement .purpose "国家"
    (decode := art1p1Mapping.decodeExact
      "制定本法以规范价格行为，发挥价格合理配置资源的作用，稳定市场价格总水平，保护消费者和经营者的合法权益，促进社会主义市场经济健康发展"
      "为了规范价格行为，发挥价格合理配置资源的作用，稳定市场价格总水平，保护消费者和经营者的合法权益，促进社会主义市场经济健康发展，制定本法")

@[legal_model] def art2p1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 2) "1"
    "在中华人民共和国境内发生的价格行为，适用本法。").literalModel
    "第2条第1款确定本法地域适用范围。"
    "仅核对第2条第1款。"
    [.art2p1TerritorialScope]

@[legal_model] def art2p1Mapping : LegalModel.EnumerationMapping art2p1Model :=
  art2p1Model.mapSingleExplicit "在中华人民共和国境内发生的价格行为，适用本法" [.art2p1TerritorialScope]

@[norm_projection] def art2p1Projection : LegalModel.EnumerationProjection art2p1Model :=
  art2p1Mapping.statement .purpose "在中华人民共和国境内发生价格行为的当事人"
    (decode := art2p1Mapping.decodeExact "价格行为适用本法" "在中华人民共和国境内发生的价格行为，适用本法")
    (prerequisites := ["在中华人民共和国境内发生价格行为"])
    (territorialScope := some "中华人民共和国境内")

@[legal_model] def art2p2Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 2) "2"
    "本法所称价格包括商品价格和服务价格。").literalModel
    "第2条第2款界定价格包括商品价格和服务价格。"
    "仅核对第2条第2款。"
    [.art2p2PriceCategories]

@[legal_model] def art2p2Mapping : LegalModel.EnumerationMapping art2p2Model :=
  art2p2Model.mapSingleExplicit "本法所称价格包括商品价格和服务价格" [.art2p2PriceCategories]

@[norm_projection] def art2p2Projection : LegalModel.EnumerationProjection art2p2Model :=
  art2p2Mapping.statement .composition "本法"
    (decode := art2p2Mapping.decodeExact "价格包括商品价格和服务价格" "本法所称价格包括商品价格和服务价格")

@[legal_model] def art2p3Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 2) "3"
    "商品价格是指各类有形产品和无形资产的价格。").literalModel
    "第2条第3款界定商品价格定义。"
    "仅核对第2条第3款。"
    [.art2p3GoodsPriceDef]

@[legal_model] def art2p3Mapping : LegalModel.EnumerationMapping art2p3Model :=
  art2p3Model.mapSingleExplicit "商品价格是指各类有形产品和无形资产的价格" [.art2p3GoodsPriceDef]

@[norm_projection] def art2p3Projection : LegalModel.EnumerationProjection art2p3Model :=
  art2p3Mapping.statement .composition "本法"
    (decode := art2p3Mapping.decodeExact "商品价格是指各类有形产品和无形资产的价格" "商品价格是指各类有形产品和无形资产的价格")

@[legal_model] def art2p4Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 2) "4"
    "服务价格是指各类有偿服务的收费。").literalModel
    "第2条第4款界定服务价格定义。"
    "仅核对第2条第4款。"
    [.art2p4ServicePriceDef]

@[legal_model] def art2p4Mapping : LegalModel.EnumerationMapping art2p4Model :=
  art2p4Model.mapSingleExplicit "服务价格是指各类有偿服务的收费" [.art2p4ServicePriceDef]

@[norm_projection] def art2p4Projection : LegalModel.EnumerationProjection art2p4Model :=
  art2p4Mapping.statement .composition "本法"
    (decode := art2p4Mapping.decodeExact "服务价格是指各类有偿服务的收费" "服务价格是指各类有偿服务的收费")

@[legal_model] def art3p1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 3) "1"
    "国家实行并逐步完善宏观经济调控下主要由市场形成价格的机制。价格的制定应当符合价值规律，大多数商品和服务价格实行市场调节价，极少数商品和服务价格实行政府指导价或者政府定价。").literalModel
    "第3条第1款确立市场形成价格机制及三类价格结构。"
    "仅核对第3条第1款。"
    [.art3p1MechanismPolicy]

@[legal_model] def art3p1Mapping : LegalModel.EnumerationMapping art3p1Model :=
  art3p1Model.mapSingleExplicit
    "国家实行并逐步完善宏观经济调控下主要由市场形成价格的机制。价格的制定应当符合价值规律，大多数商品和服务价格实行市场调节价，极少数商品和服务价格实行政府指导价或者政府定价"
    [.art3p1MechanismPolicy]

@[norm_projection] def art3p1Projection : LegalModel.EnumerationProjection art3p1Model :=
  art3p1Mapping.statement .purpose "国家"
    (decode := art3p1Mapping.decodeExact
      "实行并逐步完善宏观经济调控下主要由市场形成价格的机制；价格的制定应当符合价值规律；大多数商品和服务价格实行市场调节价，极少数商品和服务价格实行政府指导价或者政府定价"
      "国家实行并逐步完善宏观经济调控下主要由市场形成价格的机制。价格的制定应当符合价值规律，大多数商品和服务价格实行市场调节价，极少数商品和服务价格实行政府指导价或者政府定价")

@[legal_model] def art3p2Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 3) "2"
    "市场调节价，是指由经营者自主制定，通过市场竞争形成的价格。").literalModel
    "第3条第2款界定市场调节价。"
    "仅核对第3条第2款。"
    [.art3p2MarketPriceDef]

@[legal_model] def art3p2Mapping : LegalModel.EnumerationMapping art3p2Model :=
  art3p2Model.mapSingleExplicit "市场调节价，是指由经营者自主制定，通过市场竞争形成的价格" [.art3p2MarketPriceDef]

@[norm_projection] def art3p2Projection : LegalModel.EnumerationProjection art3p2Model :=
  art3p2Mapping.statement .composition "本法"
    (decode := art3p2Mapping.decodeExact
      "市场调节价是指由经营者自主制定，通过市场竞争形成的价格"
      "市场调节价，是指由经营者自主制定，通过市场竞争形成的价格")

@[legal_model] def art3p3Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 3) "3"
    "本法所称经营者是指从事生产、经营商品或者提供有偿服务的法人、其他组织和个人。").literalModel
    "第3条第3款界定经营者。"
    "仅核对第3条第3款。"
    [.art3p3OperatorDef]

@[legal_model] def art3p3Mapping : LegalModel.EnumerationMapping art3p3Model :=
  art3p3Model.mapSingleExplicit "本法所称经营者是指从事生产、经营商品或者提供有偿服务的法人、其他组织和个人" [.art3p3OperatorDef]

@[norm_projection] def art3p3Projection : LegalModel.EnumerationProjection art3p3Model :=
  art3p3Mapping.statement .composition "本法"
    (decode := art3p3Mapping.decodeExact
      "经营者是指从事生产、经营商品或者提供有偿服务的法人、其他组织和个人"
      "本法所称经营者是指从事生产、经营商品或者提供有偿服务的法人、其他组织和个人")

@[legal_model] def art3p4Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 3) "4"
    "政府指导价，是指依照本法规定，由政府价格主管部门或者其他有关部门，按照定价权限和范围规定基准价及其浮动幅度，指导经营者制定的价格。").literalModel
    "第3条第4款界定政府指导价。"
    "仅核对第3条第4款。"
    [.art3p4GovGuidedPriceDef]

@[legal_model] def art3p4Mapping : LegalModel.EnumerationMapping art3p4Model :=
  art3p4Model.mapSingleExplicit
    "政府指导价，是指依照本法规定，由政府价格主管部门或者其他有关部门，按照定价权限和范围规定基准价及其浮动幅度，指导经营者制定的价格"
    [.art3p4GovGuidedPriceDef]

@[norm_projection] def art3p4Projection : LegalModel.EnumerationProjection art3p4Model :=
  art3p4Mapping.statement .composition "本法"
    (decode := art3p4Mapping.decodeExact
      "政府指导价是指依照本法规定，由政府价格主管部门或者其他有关部门，按照定价权限和范围规定基准价及其浮动幅度，指导经营者制定的价格"
      "政府指导价，是指依照本法规定，由政府价格主管部门或者其他有关部门，按照定价权限和范围规定基准价及其浮动幅度，指导经营者制定的价格")

@[legal_model] def art3p5Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 3) "5"
    "政府定价，是指依照本法规定，由政府价格主管部门或者其他有关部门，按照定价权限和范围制定的价格。").literalModel
    "第3条第5款界定政府定价。"
    "仅核对第3条第5款。"
    [.art3p5GovSetPriceDef]

@[legal_model] def art3p5Mapping : LegalModel.EnumerationMapping art3p5Model :=
  art3p5Model.mapSingleExplicit
    "政府定价，是指依照本法规定，由政府价格主管部门或者其他有关部门，按照定价权限和范围制定的价格"
    [.art3p5GovSetPriceDef]

@[norm_projection] def art3p5Projection : LegalModel.EnumerationProjection art3p5Model :=
  art3p5Mapping.statement .composition "本法"
    (decode := art3p5Mapping.decodeExact
      "政府定价是指依照本法规定，由政府价格主管部门或者其他有关部门，按照定价权限和范围制定的价格"
      "政府定价，是指依照本法规定，由政府价格主管部门或者其他有关部门，按照定价权限和范围制定的价格")

@[legal_model] def art4p1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 4) "1"
    "国家支持和促进公平、公开、合法的市场竞争，维护正常的价格秩序，对价格活动实行管理、监督和必要的调控。").literalModel
    "第4条确立竞争促进与价格秩序维护原则。"
    "仅核对第4条第1款。"
    [.art4p1MarketOrder]

@[legal_model] def art4p1Mapping : LegalModel.EnumerationMapping art4p1Model :=
  art4p1Model.mapSingleExplicit
    "国家支持和促进公平、公开、合法的市场竞争，维护正常的价格秩序，对价格活动实行管理、监督和必要的调控"
    [.art4p1MarketOrder]

@[norm_projection] def art4p1Projection : LegalModel.EnumerationProjection art4p1Model :=
  art4p1Mapping.statement .purpose "国家"
    (decode := art4p1Mapping.decodeExact
      "支持和促进公平、公开、合法的市场竞争，维护正常的价格秩序，对价格活动实行管理、监督和必要的调控"
      "国家支持和促进公平、公开、合法的市场竞争，维护正常的价格秩序，对价格活动实行管理、监督和必要的调控")

@[legal_model] def art5p1CentralPriceModel : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 5) "1"
    "国务院价格主管部门统一负责全国的价格工作。").literalModel
    "第5条第1款前句规定国务院价格主管部门统一负责全国价格工作。"
    "仅核对第5条第1款前句职权分工。"
    [.art5p1CentralPriceDept]

@[legal_model] def art5p1CentralPriceMapping : LegalModel.EnumerationMapping art5p1CentralPriceModel :=
  art5p1CentralPriceModel.mapSingleExplicit "国务院价格主管部门统一负责全国的价格工作" [.art5p1CentralPriceDept]

@[norm_projection] def art5p1CentralPriceProjection : LegalModel.EnumerationProjection art5p1CentralPriceModel :=
  art5p1CentralPriceMapping.statement .authority "国务院价格主管部门"
    (decode := art5p1CentralPriceMapping.decodeExact
      "统一负责全国的价格工作"
      "国务院价格主管部门统一负责全国的价格工作")
    (territorialScope := some "全国")

@[legal_model] def art5p1CentralOtherModel : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 5) "1"
    "国务院其他有关部门在各自的职责范围内，负责有关的价格工作。").literalModel
    "第5条第1款后句规定国务院其他有关部门在各自职责范围内负责有关价格工作。"
    "仅核对第5条第1款后句职权分工。"
    [.art5p1CentralOtherDepts]

@[legal_model] def art5p1CentralOtherMapping : LegalModel.EnumerationMapping art5p1CentralOtherModel :=
  art5p1CentralOtherModel.mapSingleExplicit
    "国务院其他有关部门在各自的职责范围内，负责有关的价格工作"
    [.art5p1CentralOtherDepts]

@[norm_projection] def art5p1CentralOtherProjection : LegalModel.EnumerationProjection art5p1CentralOtherModel :=
  art5p1CentralOtherMapping.statement .authority "国务院其他有关部门"
    (decode := art5p1CentralOtherMapping.decodeExact
      "在各自的职责范围内，负责有关的价格工作"
      "国务院其他有关部门在各自的职责范围内，负责有关的价格工作")
    (territorialScope := some "各自职责范围内")

@[legal_model] def art5p2LocalPriceModel : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 5) "2"
    "县级以上地方各级人民政府价格主管部门负责本行政区域内的价格工作。").literalModel
    "第5条第2款前句规定县级以上地方价格主管部门负责本行政区域价格工作。"
    "仅核对第5条第2款前句职权分工。"
    [.art5p2LocalPriceDept]

@[legal_model] def art5p2LocalPriceMapping : LegalModel.EnumerationMapping art5p2LocalPriceModel :=
  art5p2LocalPriceModel.mapSingleExplicit
    "县级以上地方各级人民政府价格主管部门负责本行政区域内的价格工作"
    [.art5p2LocalPriceDept]

@[norm_projection] def art5p2LocalPriceProjection : LegalModel.EnumerationProjection art5p2LocalPriceModel :=
  art5p2LocalPriceMapping.statement .authority "县级以上地方各级人民政府价格主管部门"
    (decode := art5p2LocalPriceMapping.decodeExact
      "负责本行政区域内的价格工作"
      "县级以上地方各级人民政府价格主管部门负责本行政区域内的价格工作")
    (territorialScope := some "本行政区域内")

@[legal_model] def art5p2LocalOtherModel : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 5) "2"
    "县级以上地方各级人民政府其他有关部门在各自的职责范围内，负责有关的价格工作。").literalModel
    "第5条第2款后句规定县级以上地方其他有关部门在各自职责范围内负责有关价格工作。"
    "仅核对第5条第2款后句职权分工。"
    [.art5p2LocalOtherDepts]

@[legal_model] def art5p2LocalOtherMapping : LegalModel.EnumerationMapping art5p2LocalOtherModel :=
  art5p2LocalOtherModel.mapSingleExplicit
    "县级以上地方各级人民政府其他有关部门在各自的职责范围内，负责有关的价格工作"
    [.art5p2LocalOtherDepts]

@[norm_projection] def art5p2LocalOtherProjection : LegalModel.EnumerationProjection art5p2LocalOtherModel :=
  art5p2LocalOtherMapping.statement .authority "县级以上地方各级人民政府其他有关部门"
    (decode := art5p2LocalOtherMapping.decodeExact
      "在各自的职责范围内，负责有关的价格工作"
      "县级以上地方各级人民政府其他有关部门在各自的职责范围内，负责有关的价格工作")
    (territorialScope := some "各自职责范围内")

@[legal_model] def art6p1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 6) "1"
    "商品价格和服务价格，除依照本法第十八条规定适用政府指导价或者政府定价外，实行市场调节价，由经营者依照本法自主制定。").literalModel
    "第6条确立市场调节价为默认价格形式。"
    "仅核对第6条第1款。"
    [.art6p1DefaultMarketPrice]

@[legal_model] def art6p1Mapping : LegalModel.EnumerationMapping art6p1Model :=
  art6p1Model.mapSingleExplicit
    "商品价格和服务价格，除依照本法第十八条规定适用政府指导价或者政府定价外，实行市场调节价，由经营者依照本法自主制定"
    [.art6p1DefaultMarketPrice]

@[norm_projection] def art6p1Projection : LegalModel.EnumerationProjection art6p1Model :=
  art6p1Mapping.statement .permission "经营者"
    (decode := art6p1Mapping.decodeExact
      "商品价格和服务价格实行市场调节价，由经营者依照本法自主制定"
      "商品价格和服务价格，除依照本法第十八条规定适用政府指导价或者政府定价外，实行市场调节价，由经营者依照本法自主制定")
    (prerequisites := ["除依照本法第十八条规定适用政府指导价或者政府定价外"])
    (exceptions := ["依照本法第十八条规定适用政府指导价或者政府定价的商品和服务价格"])

@[legal_model] def art7p1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 7) "1"
    "经营者定价，应当遵循公平、合法和诚实信用的原则。").literalModel
    "第7条规定经营者定价遵循公平、合法和诚实信用原则。"
    "仅核对第7条第1款。"
    [.art7p1PricingPrinciples]

@[legal_model] def art7p1Mapping : LegalModel.EnumerationMapping art7p1Model :=
  art7p1Model.mapSingleExplicit "经营者定价，应当遵循公平、合法和诚实信用的原则" [.art7p1PricingPrinciples]

@[norm_projection] def art7p1Projection : LegalModel.EnumerationProjection art7p1Model :=
  art7p1Mapping.statement .duty "经营者"
    (decode := art7p1Mapping.decodeExact
      "定价应当遵循公平、合法和诚实信用的原则"
      "经营者定价，应当遵循公平、合法和诚实信用的原则")

@[legal_model] def art8p1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 8) "1"
    "经营者定价的基本依据是生产经营成本和市场供求状况。").literalModel
    "第8条规定经营者定价的基本依据是生产经营成本和市场供求状况。"
    "仅核对第8条第1款。"
    [.art8p1PricingBasis]

@[legal_model] def art8p1Mapping : LegalModel.EnumerationMapping art8p1Model :=
  art8p1Model.mapSingleExplicit "经营者定价的基本依据是生产经营成本和市场供求状况" [.art8p1PricingBasis]

@[norm_projection] def art8p1Projection : LegalModel.EnumerationProjection art8p1Model :=
  art8p1Mapping.statement .other "经营者"
    (decode := art8p1Mapping.decodeExact
      "定价的基本依据是生产经营成本和市场供求状况"
      "经营者定价的基本依据是生产经营成本和市场供求状况")

@[legal_model] def art9p1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 9) "1"
    "经营者应当努力改进生产经营管理，降低生产经营成本，为消费者提供价格合理的商品和服务，并在市场竞争中获取合法利润。").literalModel
    "第9条规定经营者改进管理降低成本并提供价格合理商品服务的义务。"
    "仅核对第9条第1款。"
    [.art9p1CostAndProfit]

@[legal_model] def art9p1Mapping : LegalModel.EnumerationMapping art9p1Model :=
  art9p1Model.mapSingleExplicit
    "经营者应当努力改进生产经营管理，降低生产经营成本，为消费者提供价格合理的商品和服务，并在市场竞争中获取合法利润"
    [.art9p1CostAndProfit]

@[norm_projection] def art9p1Projection : LegalModel.EnumerationProjection art9p1Model :=
  art9p1Mapping.statement .duty "经营者"
    (decode := art9p1Mapping.decodeExact
      "努力改进生产经营管理，降低生产经营成本，为消费者提供价格合理的商品和服务，并在市场竞争中获取合法利润"
      "经营者应当努力改进生产经营管理，降低生产经营成本，为消费者提供价格合理的商品和服务，并在市场竞争中获取合法利润")

@[legal_model] def art10p1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 10) "1"
    "经营者应当根据其经营条件建立、健全内部价格管理制度，准确记录与核定商品和服务的生产经营成本，不得弄虚作假。").literalModel
    "第10条规定经营者建立健全内部价格管理制度与如实核算成本义务。"
    "仅核对第10条第1款。"
    [.art10p1InternalSystem]

@[legal_model] def art10p1Mapping : LegalModel.EnumerationMapping art10p1Model :=
  art10p1Model.mapSingleExplicit
    "经营者应当根据其经营条件建立、健全内部价格管理制度，准确记录与核定商品和服务的生产经营成本，不得弄虚作假"
    [.art10p1InternalSystem]

@[norm_projection] def art10p1Projection : LegalModel.EnumerationProjection art10p1Model :=
  art10p1Mapping.statement .duty "经营者"
    (decode := art10p1Mapping.decodeExact
      "根据其经营条件建立、健全内部价格管理制度，准确记录与核定商品和服务的生产经营成本，不得弄虚作假"
      "经营者应当根据其经营条件建立、健全内部价格管理制度，准确记录与核定商品和服务的生产经营成本，不得弄虚作假")

-- 第11条第1款第1项：上游 `CnLawNational.N` (`i_18[0]`) 将统领句与第（一）项无换行拼接，
-- 通过 `joinPrintedLines := true` 精确核验并在原文保持官方换行。
@[legal_model] def art11p1Item1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 11) "1"
    "经营者进行价格活动，享有下列权利：\n（一）自主制定属于市场调节的价格；").literalModel
    "第11条第1款第1项规定经营者自主制定市场调节价格的权利。"
    "通过 `joinPrintedLines := true` 核对上游合并统领句与第1项之记录。"
    [.art11p1Item1MarketRight]

@[legal_model] def art11p1Item1Mapping : LegalModel.EnumerationMapping art11p1Item1Model :=
  art11p1Item1Model.mapSingleExplicit
    "经营者进行价格活动，享有下列权利：\n（一）自主制定属于市场调节的价格；"
    [.art11p1Item1MarketRight]

@[norm_projection] def art11p1Item1Projection : LegalModel.EnumerationProjection art11p1Item1Model :=
  art11p1Item1Mapping.statement .right "经营者"
    (decode := art11p1Item1Mapping.decodeExact
      "进行价格活动，享有自主制定属于市场调节的价格的权利"
      "经营者进行价格活动，享有下列权利：\n（一）自主制定属于市场调节的价格；")
    (joinPrintedLines := true)

@[legal_model] def art11p1Item2Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 11) "1.2"
    "（二）在政府指导价规定的幅度内制定价格；").literalModel
    "第11条第1款第2项规定经营者在政府指导价规定幅度内制定价格的权利。"
    "仅核对第11条第1款第2项。"
    [.art11p1Item2GuidedRight]

@[legal_model] def art11p1Item2Mapping : LegalModel.EnumerationMapping art11p1Item2Model :=
  art11p1Item2Model.mapSingleExplicit "在政府指导价规定的幅度内制定价格" [.art11p1Item2GuidedRight]

@[norm_projection] def art11p1Item2Projection : LegalModel.EnumerationProjection art11p1Item2Model :=
  art11p1Item2Mapping.statement .right "经营者"
    (decode := art11p1Item2Mapping.decodeExact
      "在政府指导价规定的幅度内制定价格"
      "在政府指导价规定的幅度内制定价格")

@[legal_model] def art11p1Item3Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 11) "1.3"
    "（三）制定属于政府指导价、政府定价产品范围内的新产品的试销价格，特定产品除外；").literalModel
    "第11条第1款第3项规定经营者制定新产品试销价格的权利（特定产品除外）。"
    "仅核对第11条第1款第3项。"
    [.art11p1Item3TrialRight]

@[legal_model] def art11p1Item3Mapping : LegalModel.EnumerationMapping art11p1Item3Model :=
  art11p1Item3Model.mapSingleExplicit
    "制定属于政府指导价、政府定价产品范围内的新产品的试销价格，特定产品除外"
    [.art11p1Item3TrialRight]

@[norm_projection] def art11p1Item3Projection : LegalModel.EnumerationProjection art11p1Item3Model :=
  art11p1Item3Mapping.statement .right "经营者"
    (decode := art11p1Item3Mapping.decodeExact
      "制定属于政府指导价、政府定价产品范围内的新产品的试销价格"
      "制定属于政府指导价、政府定价产品范围内的新产品的试销价格，特定产品除外")
    (exceptions := ["特定产品除外"])

@[legal_model] def art11p1Item4Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 11) "1.4"
    "（四）检举、控告侵犯其依法自主定价权利的行为。").literalModel
    "第11条第1款第4项规定经营者检举、控告侵犯其自主定价权行为的权利。"
    "仅核对第11条第1款第4项。"
    [.art11p1Item4ReportRight]

@[legal_model] def art11p1Item4Mapping : LegalModel.EnumerationMapping art11p1Item4Model :=
  art11p1Item4Model.mapSingleExplicit "检举、控告侵犯其依法自主定价权利的行为" [.art11p1Item4ReportRight]

@[norm_projection] def art11p1Item4Projection : LegalModel.EnumerationProjection art11p1Item4Model :=
  art11p1Item4Mapping.statement .right "经营者"
    (decode := art11p1Item4Mapping.decodeExact
      "检举、控告侵犯其依法自主定价权利的行为"
      "检举、控告侵犯其依法自主定价权利的行为")

@[legal_model] def art11p1FullTextModel : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 11) "1"
    "经营者进行价格活动，享有下列权利：\n（一）自主制定属于市场调节的价格；\n（二）在政府指导价规定的幅度内制定价格；\n（三）制定属于政府指导价、政府定价产品范围内的新产品的试销价格，特定产品除外；\n（四）检举、控告侵犯其依法自主定价权利的行为。").literalModel
    "第11条第1款整款四项权利逐字映射。"
    "覆盖第11条第1款统领句与全部四项。"
    [.art11p1Item1MarketRight, .art11p1Item2GuidedRight, .art11p1Item3TrialRight, .art11p1Item4ReportRight]

@[legal_model] def art11p1FullTextMapping : LegalModel.EnumerationMapping art11p1FullTextModel :=
  art11p1FullTextModel.mapAtoms
    [ ("经营者进行价格活动，享有下列权利：\n（一）自主制定属于市场调节的价格；", .art11p1Item1MarketRight)
    , ("（二）在政府指导价规定的幅度内制定价格；", .art11p1Item2GuidedRight)
    , ("（三）制定属于政府指导价、政府定价产品范围内的新产品的试销价格，特定产品除外；", .art11p1Item3TrialRight)
    , ("（四）检举、控告侵犯其依法自主定价权利的行为。", .art11p1Item4ReportRight) ]

@[legal_model] def art13p1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 13) "1"
    "经营者销售、收购商品和提供服务，应当按照政府价格主管部门的规定明码标价，注明商品的品名、产地、规格、等级、计价单位、价格或者服务的项目、收费标准等有关情况。").literalModel
    "第13条第1款规定经营者明码标价及注明商品与服务信息的义务。"
    "仅核对第13条第1款。"
    [.art13p1OpenMarking]

@[legal_model] def art13p1Mapping : LegalModel.EnumerationMapping art13p1Model :=
  art13p1Model.mapSingleExplicit
    "经营者销售、收购商品和提供服务，应当按照政府价格主管部门的规定明码标价，注明商品的品名、产地、规格、等级、计价单位、价格或者服务的项目、收费标准等有关情况"
    [.art13p1OpenMarking]

@[norm_projection] def art13p1Projection : LegalModel.EnumerationProjection art13p1Model :=
  art13p1Mapping.statement .duty "经营者"
    (decode := art13p1Mapping.decodeExact
      "销售、收购商品和提供服务时按照政府价格主管部门的规定明码标价，注明商品的品名、产地、规格、等级、计价单位、价格或者服务的项目、收费标准等有关情况"
      "经营者销售、收购商品和提供服务，应当按照政府价格主管部门的规定明码标价，注明商品的品名、产地、规格、等级、计价单位、价格或者服务的项目、收费标准等有关情况")
    (prerequisites := ["销售、收购商品和提供服务"])

@[legal_model] def art13p2Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 13) "2"
    "经营者不得在标价之外加价出售商品，不得收取任何未予标明的费用。").literalModel
    "第13条第2款禁止标价外加价出售商品和收取未予标明费用。"
    "仅核对第13条第2款。"
    [.art13p2NoExtraCharge]

@[legal_model] def art13p2Mapping : LegalModel.EnumerationMapping art13p2Model :=
  art13p2Model.mapSingleExplicit
    "经营者不得在标价之外加价出售商品，不得收取任何未予标明的费用"
    [.art13p2NoExtraCharge]

@[norm_projection] def art13p2Projection : LegalModel.EnumerationProjection art13p2Model :=
  art13p2Mapping.statement .prohibition "经营者"
    (decode := art13p2Mapping.decodeExact
      "在标价之外加价出售商品，收取任何未予标明的费用"
      "经营者不得在标价之外加价出售商品，不得收取任何未予标明的费用")

@[legal_model] def art15p1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 15) "1"
    "各类中介机构提供有偿服务收取费用，应当遵守本法的规定。法律另有规定的，按照有关规定执行。").literalModel
    "第15条规定中介机构有偿服务收费遵守本法及法律另有规定除外。"
    "仅核对第15条第1款。"
    [.art15p1IntermediaryFees]

@[legal_model] def art15p1Mapping : LegalModel.EnumerationMapping art15p1Model :=
  art15p1Model.mapSingleExplicit
    "各类中介机构提供有偿服务收取费用，应当遵守本法的规定。法律另有规定的，按照有关规定执行"
    [.art15p1IntermediaryFees]

@[norm_projection] def art15p1Projection : LegalModel.EnumerationProjection art15p1Model :=
  art15p1Mapping.statement .duty "各类中介机构"
    (decode := art15p1Mapping.decodeExact
      "提供有偿服务收取费用时遵守本法的规定"
      "各类中介机构提供有偿服务收取费用，应当遵守本法的规定。法律另有规定的，按照有关规定执行")
    (prerequisites := ["提供有偿服务收取费用"])
    (exceptions := ["法律另有规定的，按照有关规定执行"])

@[legal_model] def art16p1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 16) "1"
    "经营者销售进口商品、收购出口商品，应当遵守本章的有关规定，维护国内市场秩序。").literalModel
    "第16条规定经营者销售进口商品、收购出口商品遵守第二章有关规定。"
    "仅核对第16条第1款。"
    [.art16p1ImportExport]

@[legal_model] def art16p1Mapping : LegalModel.EnumerationMapping art16p1Model :=
  art16p1Model.mapSingleExplicit
    "经营者销售进口商品、收购出口商品，应当遵守本章的有关规定，维护国内市场秩序"
    [.art16p1ImportExport]

@[norm_projection] def art16p1Projection : LegalModel.EnumerationProjection art16p1Model :=
  art16p1Mapping.statement .duty "经营者"
    (decode := art16p1Mapping.decodeExact
      "销售进口商品、收购出口商品时遵守本章的有关规定，维护国内市场秩序"
      "经营者销售进口商品、收购出口商品，应当遵守本章的有关规定，维护国内市场秩序")
    (prerequisites := ["销售进口商品、收购出口商品"])

@[legal_model] def art17p1Model : LegalModel (List GeneralOperatorsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 17) "1"
    "行业组织应当遵守价格法律、法规，加强价格自律，接受政府价格主管部门的工作指导。").literalModel
    "第17条规定行业组织遵守价格法律法规、加强自律与接受指导的义务。"
    "仅核对第17条第1款。"
    [.art17p1TradeAssoc]

@[legal_model] def art17p1Mapping : LegalModel.EnumerationMapping art17p1Model :=
  art17p1Model.mapSingleExplicit
    "行业组织应当遵守价格法律、法规，加强价格自律，接受政府价格主管部门的工作指导"
    [.art17p1TradeAssoc]

@[norm_projection] def art17p1Projection : LegalModel.EnumerationProjection art17p1Model :=
  art17p1Mapping.statement .duty "行业组织"
    (decode := art17p1Mapping.decodeExact
      "遵守价格法律、法规，加强价格自律，接受政府价格主管部门的工作指导"
      "行业组织应当遵守价格法律、法规，加强价格自律，接受政府价格主管部门的工作指导")

end CnLaw.Semantics.Economic.Price.GeneralAndOperators
