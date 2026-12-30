import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国价格法》定价依据、宏观调控、监督检查与法律责任（第21、24–29、33–38、42、43、46、48条）

《中华人民共和国价格法》（1997-12-29 通过，权威版别 `1997-12-29`，1998-05-01 施行，`cn_05_030`）。
官方文本核对自 `corpus/national/cn_05_030/source.json`（固定镜像 `lexifina/china-law@8cfb75cf/法律/价格法`）。

本模块补齐第三章至第七章其余 17 条核心规则：
1. 政府定价依据、公布与适时调整（第21、24、25条）；
2. 价格总水平宏观调控、储备与调节基金、价格监测与农产品保护价（第26–29条）；
3. 价格监督检查职权、经营者如实提供义务、工作人员保密、社会与舆论监督及举报制度（第33–38条）；
4. 明码标价 5,000 元以下罚款（精确整数分）、拒停营业或损毁登记保存财物 1–3 倍罚款、价格工作人员违纪违法责任及 1998-05-01 施行日期（第42、43、46、48条）。
-/

namespace CnLaw.Semantics.Economic.Price.RegulationAndSupervision
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值前提门控辅助函数，未确证前提时保持未定"]
private def whenConfirmed (condition result : FactStatus) : FactStatus :=
  if condition = .established then result else .undetermined

/-! ## 第三章补充：定价依据、公布与调整（第21、24、25条） -/

/-- 第21条：制定政府指导价、政府定价须依据的四项法定因素与四类合理差价。 -/
@[legal_model] structure Art21PricingCriteriaInput where
  consideredSocialAvgCostAndSupplyDemand : FactStatus
  consideredEconSocialDevAndAffordability : FactStatus
  appliedReasonablePriceDifferentials : FactStatus

@[legal_model] def art21GovPricingCriteria : LegalModel (Art21PricingCriteriaInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 21, "1"⟩,
       "制定政府指导价、政府定价，应当依据有关商品或者服务的社会平均成本和市场供求状况、国民经济与社会发展要求以及社会承受能力，实行合理的购销差价、批零差价、地区差价和季节差价。"⟩
     methods := [.literal]
     conclusion := "制定政府指导价、政府定价须综合依据社会平均成本与市场供求、国民经济与社会发展要求及社会承受能力，并实行合理的购销、批零、地区和季节差价。"
     scopeNote := "仅核法定考量因素与差价机制是否齐备，具体价格水平合理性属外部评估。"
     externalFacts := ["定价过程中对成本供求、经济社会发展与承受能力的评估及差价安排。"] },
   fun r => FactStatus.all
     [r.consideredSocialAvgCostAndSupplyDemand, r.consideredEconSocialDevAndAffordability,
      r.appliedReasonablePriceDifferentials]⟩

theorem art21_gov_pricing_criteria_iff (r : Art21PricingCriteriaInput) :
    (art21GovPricingCriteria.expected r = .established ↔
      r.consideredSocialAvgCostAndSupplyDemand = .established ∧
      r.consideredEconSocialDevAndAffordability = .established ∧
      r.appliedReasonablePriceDifferentials = .established) ∧
    (art21GovPricingCriteria.expected r = .negated ↔
      r.consideredSocialAvgCostAndSupplyDemand = .negated ∨
      r.consideredEconSocialDevAndAffordability = .negated ∨
      r.appliedReasonablePriceDifferentials = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art21GovPricingCriteria, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

/-- 第24条：政府指导价、政府定价制定后由制定部门向消费者、经营者公布。 -/
@[legal_model] def art24PricePublication :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 24, "1"⟩,
       "政府指导价、政府定价制定后，由制定价格的部门向消费者、经营者公布。"⟩
     methods := [.literal]
     conclusion := "政府指导价、政府定价一经制定，制定部门须同时向消费者和经营者公布；尚未制定时保持未定。"
     scopeNote := "仅核制定后公布义务，不判断定价本身实体合法性。"
     externalFacts := ["政府指导价或政府定价是否已制定、是否向消费者公布、是否向经营者公布。"] },
   fun priceAdopted publishedToConsumers publishedToOperators =>
     whenConfirmed priceAdopted (publishedToConsumers.and publishedToOperators)⟩

theorem art24_price_publication_iff (adopted toConsumers toOperators : FactStatus) :
    (art24PricePublication.expected adopted toConsumers toOperators = .established ↔
      adopted = .established ∧ toConsumers = .established ∧ toOperators = .established) ∧
    (art24PricePublication.expected adopted toConsumers toOperators = .negated ↔
      adopted = .established ∧ (toConsumers = .negated ∨ toOperators = .negated)) := by
  by_cases h : adopted = .established
  · simp [art24PricePublication, whenConfirmed, h, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]
  · simp [art24PricePublication, whenConfirmed, h]

/-- 第25条：政府价格适时调整与消费者、经营者的调整建议权。 -/
@[legal_model] structure Art25AdjustmentOutcome where
  timelyAdjustmentCompliant : FactStatus
  proposalRightHeld : FactStatus

@[legal_model] def art25AdjustmentAndProposal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art25AdjustmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 25, "1"⟩,
       "政府指导价、政府定价的具体适用范围、价格水平，应当根据经济运行情况，按照规定的定价权限和程序适时调整。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 25, "2"⟩,
         "消费者、经营者可以对政府指导价、政府定价提出调整建议。"⟩,
        .relatedProvision, "第25条第2款赋予消费者和经营者调整建议权。"⟩]
     conclusion := "第1款要求按定价权限和程序根据经济运行情况适时调整；第2款赋予消费者或经营者任一主体提出调整建议的权利。"
     scopeNote := "提出调整建议不自动产生强制调价后果。"
     externalFacts := ["是否遵循定价权限与程序适时调整、建议人是否为消费者或经营者。"] },
   fun followedAuthorityAndProc adjustedTimely isConsumer isOperator =>
     { timelyAdjustmentCompliant := followedAuthorityAndProc.and adjustedTimely
       proposalRightHeld := isConsumer.or isOperator }⟩

theorem art25_adjustment_and_proposal_spec (auth timely consumer operator : FactStatus) :
    ((art25AdjustmentAndProposal.expected auth timely consumer operator).timelyAdjustmentCompliant = .established ↔
      auth = .established ∧ timely = .established) ∧
    ((art25AdjustmentAndProposal.expected auth timely consumer operator).timelyAdjustmentCompliant = .negated ↔
      auth = .negated ∨ timely = .negated) ∧
    ((art25AdjustmentAndProposal.expected auth timely consumer operator).proposalRightHeld = .established ↔
      consumer = .established ∨ operator = .established) ∧
    ((art25AdjustmentAndProposal.expected auth timely consumer operator).proposalRightHeld = .negated ↔
      consumer = .negated ∧ operator = .negated) := by
  simp [art25AdjustmentAndProposal, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-! ## 第四章 价格总水平调控（第26–29条） -/

/-- 第26–29条：价格总水平调控目标、重要商品储备与价格调节基金、价格监测及农产品保护价。 -/
@[legal_model] structure MacroControlInput where
  targetInDevelopmentPlan : FactStatus
  macroPoliciesCoordinated : FactStatus
  reserveOrFundAvailable : FactStatus
  priceMonitoringActive : FactStatus
  agriPurchasePriceTooLow : FactStatus

@[legal_model] structure MacroControlOutcome where
  art26GoalImplemented : FactStatus
  art27ReserveOrFundPermitted : FactStatus
  art28MonitoringDutyMet : FactStatus
  art29ProtectivePricePermitted : FactStatus

@[legal_model] def art26To29MacroControl : LegalModel (MacroControlInput → MacroControlOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 26, "1"⟩,
       "稳定市场价格总水平是国家重要的宏观经济政策目标。国家根据国民经济发展的需要和社会承受能力，确定市场价格总水平调控目标，列入国民经济和社会发展计划，并综合运用货币、财政、投资、进出口等方面的政策和措施，予以实现。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 27, "1"⟩,
         "政府可以建立重要商品储备制度，设立价格调节基金，调控价格，稳定市场。"⟩, .relatedProvision, "第27条授权建立重要商品储备制度与价格调节基金。"⟩,
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 28, "1"⟩,
         "为适应价格调控和管理的需要，政府价格主管部门应当建立价格监测制度，对重要商品、服务价格的变动进行监测。"⟩, .relatedProvision, "第28条要求价格主管部门建立价格监测制度。"⟩,
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 29, "1"⟩,
         "政府在粮食等重要农产品的市场购买价格过低时，可以在收购中实行保护价格，并采取相应的经济措施保证其实现。"⟩, .relatedProvision, "第29条授权在粮食等重要农产品市场购买价格过低时实行保护价格。"⟩]
     conclusion := "第26条要求确定调控目标列入计划并综合运用宏观政策；第27条授权储备制度与调节基金；第28条强制建立价格监测制度；第29条在粮食等重要农产品市场购买价格过低时授权实行收购保护价格。"
     scopeNote := "第27条与第29条为授权性规范（“可以”），不创设必须启动的强制义务。"
     externalFacts := ["调控目标入计划与政策配合、储备/基金条件、监测制度运行及农产品市场购买价格是否过低。"] },
   fun r =>
     { art26GoalImplemented := r.targetInDevelopmentPlan.and r.macroPoliciesCoordinated
       art27ReserveOrFundPermitted := r.reserveOrFundAvailable
       art28MonitoringDutyMet := r.priceMonitoringActive
       art29ProtectivePricePermitted := r.agriPurchasePriceTooLow }⟩

theorem art26_to_29_macro_control_spec (r : MacroControlInput) :
    ((art26To29MacroControl.expected r).art26GoalImplemented = .established ↔
      r.targetInDevelopmentPlan = .established ∧ r.macroPoliciesCoordinated = .established) ∧
    ((art26To29MacroControl.expected r).art26GoalImplemented = .negated ↔
      r.targetInDevelopmentPlan = .negated ∨ r.macroPoliciesCoordinated = .negated) ∧
    (art26To29MacroControl.expected r).art27ReserveOrFundPermitted = r.reserveOrFundAvailable ∧
    (art26To29MacroControl.expected r).art28MonitoringDutyMet = r.priceMonitoringActive ∧
    (art26To29MacroControl.expected r).art29ProtectivePricePermitted = r.agriPurchasePriceTooLow := by
  simp [art26To29MacroControl, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem art26_macro_target_iff (r : MacroControlInput) :
    ((art26To29MacroControl.expected r).art26GoalImplemented = .established ↔
      r.targetInDevelopmentPlan = .established ∧ r.macroPoliciesCoordinated = .established) ∧
    ((art26To29MacroControl.expected r).art26GoalImplemented = .negated ↔
      r.targetInDevelopmentPlan = .negated ∨ r.macroPoliciesCoordinated = .negated) :=
  ⟨(art26_to_29_macro_control_spec r).1, (art26_to_29_macro_control_spec r).2.1⟩

theorem art27_reserve_and_fund_iff (r : MacroControlInput) :
    (art26To29MacroControl.expected r).art27ReserveOrFundPermitted = r.reserveOrFundAvailable :=
  (art26_to_29_macro_control_spec r).2.2.1

theorem art28_price_monitoring_iff (r : MacroControlInput) :
    (art26To29MacroControl.expected r).art28MonitoringDutyMet = r.priceMonitoringActive :=
  (art26_to_29_macro_control_spec r).2.2.2.1

theorem art29_protective_price_iff (r : MacroControlInput) :
    (art26To29MacroControl.expected r).art29ProtectivePricePermitted = r.agriPurchasePriceTooLow :=
  (art26_to_29_macro_control_spec r).2.2.2.2

/-! ## 第五章 价格监督检查（第33–38条） -/

/-- 第33–34条：县级以上价格主管部门监督检查职权、暂停营业必要条件及证据先行登记保存。 -/
@[legal_model] structure Art33To34InspectionInput where
  isCountyPlusPriceAuthority : FactStatus
  isPriceSupervisionInspection : FactStatus
  suspensionNecessary : FactStatus
  evidenceMayBeLostOrHardToObtain : FactStatus

@[legal_model] structure Art33To34InspectionOutcome where
  generalInspectionAuthorized : FactStatus
  mayOrderTemporarySuspension : FactStatus
  mayPreserveEvidence : FactStatus

@[legal_model] def art33To34InspectionPowers :
    LegalModel (Art33To34InspectionInput → Art33To34InspectionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 33, "1"⟩,
       "县级以上各级人民政府价格主管部门，依法对价格活动进行监督检查，并依照本法的规定对价格违法行为实施行政处罚。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 34, "1"⟩,
         "政府价格主管部门进行价格监督检查时，可以行使下列职权；\n（一）询问当事人或者有关人员，并要求其提供证明材料和与价格违法行为有关的其他资料；\n（二）查询、复制与价格违法行为有关的帐簿、单据、凭证、文件及其他资料，核对与价格违法行为有关的银行资料；\n（三）检查与价格违法行为有关的财物，必要时可以责令当事人暂停相关营业；\n（四）在证据可能灭失或者以后难以取得的情况下，可以依法先行登记保存，当事人或者有关人员不得转移、隐匿或者销毁。"⟩,
        .relatedProvision, "第34条列明四项价格监督检查具体职权及暂停营业与登记保存前置要件。"⟩]
     conclusion := "县级以上价格主管部门进行价格监督检查时可行使询问、查复制资料与核对银行资料、检查财物等职权；责令暂停相关营业另须“必要时”，先行登记保存另须“证据可能灭失或者以后难以取得”。"
     scopeNote := "拒不停止相关营业或转移隐匿销毁登记保存财物的法律责任见第43条。"
     externalFacts := ["机关层级、是否属价格监督检查、暂停营业必要性及证据灭失或难以取得风险。"] },
   fun r =>
     let base := r.isCountyPlusPriceAuthority.and r.isPriceSupervisionInspection
     { generalInspectionAuthorized := base
       mayOrderTemporarySuspension := base.and r.suspensionNecessary
       mayPreserveEvidence := base.and r.evidenceMayBeLostOrHardToObtain }⟩

theorem art33_to_34_inspection_spec (r : Art33To34InspectionInput) :
    ((art33To34InspectionPowers.expected r).generalInspectionAuthorized = .established ↔
      r.isCountyPlusPriceAuthority = .established ∧ r.isPriceSupervisionInspection = .established) ∧
    ((art33To34InspectionPowers.expected r).mayOrderTemporarySuspension = .established ↔
      r.isCountyPlusPriceAuthority = .established ∧ r.isPriceSupervisionInspection = .established ∧
      r.suspensionNecessary = .established) ∧
    ((art33To34InspectionPowers.expected r).mayPreserveEvidence = .established ↔
      r.isCountyPlusPriceAuthority = .established ∧ r.isPriceSupervisionInspection = .established ∧
      r.evidenceMayBeLostOrHardToObtain = .established) := by
  simp [art33To34InspectionPowers, FactStatus.and_eq_established_iff, and_assoc]

theorem art33_inspection_competence_iff (r : Art33To34InspectionInput) :
    (art33To34InspectionPowers.expected r).generalInspectionAuthorized = .established ↔
      r.isCountyPlusPriceAuthority = .established ∧ r.isPriceSupervisionInspection = .established :=
  (art33_to_34_inspection_spec r).1

theorem art34_inspection_powers_iff (r : Art33To34InspectionInput) :
    ((art33To34InspectionPowers.expected r).mayOrderTemporarySuspension = .established ↔
      r.isCountyPlusPriceAuthority = .established ∧ r.isPriceSupervisionInspection = .established ∧
      r.suspensionNecessary = .established) ∧
    ((art33To34InspectionPowers.expected r).mayPreserveEvidence = .established ↔
      r.isCountyPlusPriceAuthority = .established ∧ r.isPriceSupervisionInspection = .established ∧
      r.evidenceMayBeLostOrHardToObtain = .established) :=
  (art33_to_34_inspection_spec r).2

/-- 第35–36条：经营者如实提供检查资料义务与价格工作人员用途限定及商业秘密保密禁令。 -/
@[legal_model] structure Art35To36InspectionDutiesOutcome where
  operatorTruthfulDutyMet : FactStatus
  staffProhibitionViolated : FactStatus

@[legal_model] def art35To36InspectionDuties :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art35To36InspectionDutiesOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 35, "1"⟩,
       "经营者接受政府价格主管部门的监督检查时，应当如实提供价格监督检查所必需的帐簿、单据、凭证、文件以及其他资料。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 36, "1"⟩,
         "政府部门价格工作人员不得将依法取得的资料或者了解的情况用于依法进行价格管理以外的任何其他目的，不得泄露当事人的商业秘密。"⟩,
        .relatedProvision, "第36条禁止将检查资料用于价格管理以外目的或泄露商业秘密。"⟩]
     conclusion := "接受监督检查时经营者须如实提供必需资料；价格工作人员将资料用于价格管理以外目的或泄露商业秘密任一成立即触犯第36条禁令。"
     scopeNote := "拒不提供或提供虚假资料的处罚见第44条；工作人员泄密等责任见第46条。"
     externalFacts := ["是否处于监督检查、是否如实提供必需资料、工作人员是否越权使用资料或泄露商业秘密。"] },
   fun underInspection providedTruthfully misusedData leakedTradeSecret =>
     { operatorTruthfulDutyMet := whenConfirmed underInspection providedTruthfully
       staffProhibitionViolated := misusedData.or leakedTradeSecret }⟩

theorem art35_to_36_inspection_duties_spec (under truth misused leaked : FactStatus) :
    ((art35To36InspectionDuties.expected under truth misused leaked).operatorTruthfulDutyMet = .established ↔
      under = .established ∧ truth = .established) ∧
    ((art35To36InspectionDuties.expected under truth misused leaked).operatorTruthfulDutyMet = .negated ↔
      under = .established ∧ truth = .negated) ∧
    ((art35To36InspectionDuties.expected under truth misused leaked).staffProhibitionViolated = .established ↔
      misused = .established ∨ leaked = .established) ∧
    ((art35To36InspectionDuties.expected under truth misused leaked).staffProhibitionViolated = .negated ↔
      misused = .negated ∧ leaked = .negated) := by
  by_cases h : under = .established
  · simp [art35To36InspectionDuties, whenConfirmed, h,
      FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]
  · simp [art35To36InspectionDuties, whenConfirmed, h,
      FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art35_truthful_provision_iff (under truth misused leaked : FactStatus) :
    ((art35To36InspectionDuties.expected under truth misused leaked).operatorTruthfulDutyMet = .established ↔
      under = .established ∧ truth = .established) ∧
    ((art35To36InspectionDuties.expected under truth misused leaked).operatorTruthfulDutyMet = .negated ↔
      under = .established ∧ truth = .negated) :=
  ⟨(art35_to_36_inspection_duties_spec under truth misused leaked).1,
   (art35_to_36_inspection_duties_spec under truth misused leaked).2.1⟩

theorem art36_staff_confidentiality_iff (under truth misused leaked : FactStatus) :
    ((art35To36InspectionDuties.expected under truth misused leaked).staffProhibitionViolated = .established ↔
      misused = .established ∨ leaked = .established) ∧
    ((art35To36InspectionDuties.expected under truth misused leaked).staffProhibitionViolated = .negated ↔
      misused = .negated ∧ leaked = .negated) :=
  (art35_to_36_inspection_duties_spec under truth misused leaked).2.2

/-- 第37–38条：社会监督、新闻舆论监督及价格违法行为举报、鼓励与保密制度。 -/
@[legal_model] structure Art37To38PublicSupervisionOutcome where
  hasSocialOrMediaRight : FactStatus
  reportingSystemAndConfidentialityMet : FactStatus

@[legal_model] def art37To38PublicSupervision :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Art37To38PublicSupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 37, "1"⟩,
       "消费者组织、职工价格监督组织、居民委员会、村民委员会等组织以及消费者，有权对价格行为进行社会监督。政府价格主管部门应当充分发挥群众的价格监督作用。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 37, "2"⟩,
         "新闻单位有权进行价格舆论监督。"⟩, .relatedProvision, "第37条第2款确认新闻单位价格舆论监督权。"⟩,
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 38, "1"⟩,
         "政府价格主管部门应当建立对价格违法行为的举报制度。"⟩, .relatedProvision, "第38条第1款要求建立价格违法举报制度。"⟩,
       ⟨⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 38, "2"⟩,
         "任何单位和个人均有权对价格违法行为进行举报。政府价格主管部门应当对举报者给予鼓励，并负责为举报者保密。"⟩,
        .relatedProvision, "第38条第2款赋予普遍举报权并规定鼓励与保密义务。"⟩]
     conclusion := "消费者组织、职工价格监督组织、居委会、村委会等组织、消费者及新闻单位享有社会监督或舆论监督权；价格主管部门须同时建立举报制度、给予鼓励并为举报者保密。"
     scopeNote := "任何单位和个人均享有举报权，不限于本法明列的社会监督组织。"
     externalFacts := ["主体是否属社会监督主体或新闻单位、价格主管部门是否建立举报制度并履行鼓励与保密义务。"] },
   fun isSocialSupervisor isMediaOutlet hasReportSystem encouragedReporter keptReporterConfidential =>
     { hasSocialOrMediaRight := isSocialSupervisor.or isMediaOutlet
       reportingSystemAndConfidentialityMet :=
         FactStatus.all [hasReportSystem, encouragedReporter, keptReporterConfidential] }⟩

theorem art37_to_38_public_supervision_spec (soc media sys enc conf : FactStatus) :
    ((art37To38PublicSupervision.expected soc media sys enc conf).hasSocialOrMediaRight = .established ↔
      soc = .established ∨ media = .established) ∧
    ((art37To38PublicSupervision.expected soc media sys enc conf).reportingSystemAndConfidentialityMet = .established ↔
      sys = .established ∧ enc = .established ∧ conf = .established) ∧
    ((art37To38PublicSupervision.expected soc media sys enc conf).reportingSystemAndConfidentialityMet = .negated ↔
      sys = .negated ∨ enc = .negated ∨ conf = .negated) := by
  have neg_eq_symm : ∀ x : FactStatus, (FactStatus.negated = x) ↔ (x = .negated) := fun _ => eq_comm
  simp [art37To38PublicSupervision, FactStatus.or_eq_established_iff,
    FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff, neg_eq_symm]

theorem art37_public_media_supervision_iff (soc media sys enc conf : FactStatus) :
    (art37To38PublicSupervision.expected soc media sys enc conf).hasSocialOrMediaRight = .established ↔
      soc = .established ∨ media = .established :=
  (art37_to_38_public_supervision_spec soc media sys enc conf).1

theorem art38_reporting_system_iff (soc media sys enc conf : FactStatus) :
    ((art37To38PublicSupervision.expected soc media sys enc conf).reportingSystemAndConfidentialityMet = .established ↔
      sys = .established ∧ enc = .established ∧ conf = .established) ∧
    ((art37To38PublicSupervision.expected soc media sys enc conf).reportingSystemAndConfidentialityMet = .negated ↔
      sys = .negated ∨ enc = .negated ∨ conf = .negated) :=
  (art37_to_38_public_supervision_spec soc media sys enc conf).2

/-! ## 第六、七章补充：第42、43、46条法律责任与第48条施行日期 -/

/-- 第42条：违反明码标价规定的责令改正、没收违法所得及五千元（500,000分）以下罚款上限核验。 -/
@[legal_model] def art42PriceMarkingFineValid : LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 42, "1"⟩,
       "经营者违反明码标价规定的，责令改正，没收违法所得，可以并处五千元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "确认违反明码标价规定时，并处罚款数额以5,000元（500,000分）为法定上限，“五千元以下”含5,000元本数；因属“可以并处”，0分亦属合法。"
     scopeNote := "金额单位统一为人民币整数分；未确认构成违反明码标价时保持未定。"
     externalFacts := ["是否违反明码标价规定及拟处罚款数额（分）。"] },
   fun violated fineFen =>
     whenConfirmed violated (FactStatus.ofBool (decide (fineFen ≤ 500_000)))⟩

theorem art42_price_marking_fine_iff (violated : FactStatus) (fineFen : Nat) :
    (art42PriceMarkingFineValid.expected violated fineFen = .established ↔
      violated = .established ∧ fineFen ≤ 500_000) ∧
    (art42PriceMarkingFineValid.expected violated fineFen = .negated ↔
      violated = .established ∧ 500_000 < fineFen) := by
  by_cases hv : violated = .established
  · by_cases hf : fineFen ≤ 500_000
    · simp [art42PriceMarkingFineValid, whenConfirmed, hv, hf, Nat.not_lt.mpr hf, FactStatus.ofBool]
    · have hgt : 500_000 < fineFen := Nat.lt_of_not_ge hf
      simp [art42PriceMarkingFineValid, whenConfirmed, hv, hf, hgt, FactStatus.ofBool]
  · simp [art42PriceMarkingFineValid, whenConfirmed, hv]

example :
    art42PriceMarkingFineValid.expected .established 500_000 = .established ∧
    art42PriceMarkingFineValid.expected .established 500_001 = .negated ∧
    art42PriceMarkingFineValid.expected .undetermined 500_000 = .undetermined := by
  decide

/-- 第43条：拒不停止相关营业或转移、隐匿、销毁依法登记保存财物的1倍以上3倍以下罚款核验。 -/
@[legal_model] def art43DefianceFineValid :
    LegalModel (FactStatus → FactStatus → Nat → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 43, "1"⟩,
       "经营者被责令暂停相关营业而不停止的，或者转移、隐匿、销毁依法登记保存的财物的，处相关营业所得或者转移、隐匿、销毁的财物价值一倍以上三倍以下的罚款。"⟩
     methods := [.literal]
     conclusion := "拒停营业或损毁转移登记保存财物任一成立且计罚基数为正数（分）时，罚款须落入基数1倍至3倍闭区间；计罚基数为0时倍比区间无从核定而保持未定。"
     scopeNote := "金额单位统一为人民币整数分；“一倍以上三倍以下”均含本数。"
     externalFacts := ["是否拒不停止相关营业、是否转移隐匿销毁登记保存财物、计罚基数（分）与拟处罚款（分）。"] },
   fun defiedSuspension tamperedPreserved baseFen fineFen =>
     whenConfirmed (defiedSuspension.or tamperedPreserved)
       (if baseFen = 0 then .undetermined
        else FactStatus.ofBool (decide (baseFen ≤ fineFen ∧ fineFen ≤ 3 * baseFen)))⟩

theorem art43_defiance_fine_positive_iff (defied tampered : FactStatus) (baseFen fineFen : Nat)
    (hbase : 0 < baseFen) :
    (art43DefianceFineValid.expected defied tampered baseFen fineFen = .established ↔
      (defied = .established ∨ tampered = .established) ∧
      baseFen ≤ fineFen ∧ fineFen ≤ 3 * baseFen) ∧
    (art43DefianceFineValid.expected defied tampered baseFen fineFen = .negated ↔
      (defied = .established ∨ tampered = .established) ∧
      (fineFen < baseFen ∨ 3 * baseFen < fineFen)) := by
  have hne : baseFen ≠ 0 := Nat.ne_of_gt hbase
  by_cases hact : defied.or tampered = .established
  · have hact' : defied = .established ∨ tampered = .established :=
      (FactStatus.or_eq_established_iff defied tampered).mp hact
    by_cases hband : baseFen ≤ fineFen ∧ fineFen ≤ 3 * baseFen
    · have hnot_out : ¬ (fineFen < baseFen ∨ 3 * baseFen < fineFen) := by omega
      simp [art43DefianceFineValid, whenConfirmed, hact, hne, hband, hnot_out,
        FactStatus.ofBool, hact']
    · rcases (by omega : fineFen < baseFen ∨ 3 * baseFen < fineFen) with hlt | hgt
      · have hn : ¬ baseFen ≤ fineFen := Nat.not_le.mpr hlt
        simp [art43DefianceFineValid, whenConfirmed, hact, hne, hlt, hn,
          FactStatus.ofBool, hact']
      · have hn : ¬ fineFen ≤ 3 * baseFen := Nat.not_le.mpr hgt
        simp [art43DefianceFineValid, whenConfirmed, hact, hne, hgt, hn,
          FactStatus.ofBool, hact']
  · have hact' : ¬ (defied = .established ∨ tampered = .established) :=
      fun h => hact ((FactStatus.or_eq_established_iff defied tampered).mpr h)
    simp [art43DefianceFineValid, whenConfirmed, hact, hact']

theorem art43_defiance_zero_base_undetermined (defied tampered : FactStatus) (fineFen : Nat) :
    art43DefianceFineValid.expected defied tampered 0 fineFen = .undetermined := by
  by_cases h : defied.or tampered = .established <;>
    simp [art43DefianceFineValid, whenConfirmed, h]

/-- 第46条：价格工作人员泄密、滥用职权、徇私舞弊、玩忽职守、索贿受贿的刑事与处分二分。 -/
@[legal_model] structure Art46StaffLiabilityOutcome where
  criminalLiability : FactStatus
  disciplinarySanction : FactStatus

@[legal_model] def art46PriceStaffLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → Art46StaffLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 46, "1"⟩,
       "价格工作人员泄露国家秘密、商业秘密以及滥用职权、徇私舞弊、玩忽职守、索贿受贿，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予处分。"⟩
     methods := [.literal]
     conclusion := "价格工作人员实施列明泄密或职务违法行为的，构成犯罪依法追究刑事责任，尚不构成犯罪依法给予处分；构成犯罪与否未核定时两项均保留未定。"
     scopeNote := "仅判责任路径分流，具体罪名与处分种类依《刑法》及公职人员政务处分规定另核。"
     externalFacts := ["是否属价格工作人员、是否实施列明违法违纪行为、是否构成犯罪。"] },
   fun isPriceStaff committedMisconduct constitutesCrime =>
     let act := isPriceStaff.and committedMisconduct
     { criminalLiability := act.and constitutesCrime
       disciplinarySanction := act.and constitutesCrime.not }⟩

theorem art46_price_staff_liability_spec (staff misconduct crime : FactStatus) :
    ((art46PriceStaffLiability.expected staff misconduct crime).criminalLiability = .established ↔
      staff = .established ∧ misconduct = .established ∧ crime = .established) ∧
    ((art46PriceStaffLiability.expected staff misconduct crime).disciplinarySanction = .established ↔
      staff = .established ∧ misconduct = .established ∧ crime = .negated) := by
  have hnot_est : ∀ s : FactStatus, s.not = .established ↔ s = .negated := fun s => by cases s <;> decide
  simp [art46PriceStaffLiability, FactStatus.and_eq_established_iff, hnot_est, and_assoc]

/-- 第48条：《中华人民共和国价格法》自1998年5月1日起施行（使用内核精确公历 `Ymd`）。 -/
@[legal_model] def art48Commencement : LegalModel (Ymd → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_030", "1997-12-29", .ordinary 48, "1"⟩,
       "本法自1998年5月1日起施行。"⟩
     methods := [.literal]
     conclusion := "《价格法》自1998年5月1日（含当日）起施行；1998年4月30日及之前未施行；非法公历日期返回未定。"
     scopeNote := "仅刻画本法施行日边界，使用 `CnLaw.Kernel.TimePeriod.Ymd` 校验日期合法性。"
     externalFacts := ["待核查的公历日期。"] },
   fun day =>
     if !day.valid then .undetermined
     else FactStatus.ofBool (Ymd.le ⟨1998, 5, 1⟩ day)⟩

theorem art48_commencement_iff (day : Ymd) (hvalid : day.valid = true) :
    (art48Commencement.expected day = .established ↔ Ymd.le ⟨1998, 5, 1⟩ day = true) ∧
    (art48Commencement.expected day = .negated ↔ Ymd.le ⟨1998, 5, 1⟩ day = false) := by
  cases h : Ymd.le ⟨1998, 5, 1⟩ day <;> simp [art48Commencement, hvalid, h, FactStatus.ofBool]

example :
    art48Commencement.expected ⟨1998, 4, 30⟩ = .negated ∧
    art48Commencement.expected ⟨1998, 5, 1⟩ = .established ∧
    art48Commencement.expected ⟨1998, 2, 29⟩ = .undetermined := by
  decide

/-! ## 逐条机器核验投影（第21、24–29、33–38、42、43、46、48条） -/

@[legal_model, legal_non_action] inductive RegSupNormClause where
  | art21p1PricingCriteria
  | art24p1Publication
  | art25p1TimelyAdjust
  | art25p2ProposalRight
  | art26p1MacroGoal
  | art26p1MacroMeasures
  | art27p1ReserveAndFund
  | art28p1Monitoring
  | art29p1ProtectivePrice
  | art33p1InspectionAuthority
  | art34p1LeadPowers
  | art34p1Item1Inquiry
  | art34p1Item2RecordsAndBank
  | art34p1Item3PropertyAndSuspend
  | art34p1Item4PreservePower
  | art34p1Item4NoTamperBan
  | art35p1TruthfulProvide
  | art36p1StaffConfidentiality
  | art37p1SocialSupervision
  | art37p1MassRoleDuty
  | art37p2MediaSupervision
  | art38p1ReportingSystem
  | art38p2UniversalReportRight
  | art38p2EncourageConfidential
  | art42p1MarkingPenalty
  | art43p1DefiancePenalty
  | art46p1StaffPenalty
  | art48p1Commencement
  deriving DecidableEq, Repr

@[legal_model] def art21p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 21) "1"
    "制定政府指导价、政府定价，应当依据有关商品或者服务的社会平均成本和市场供求状况、国民经济与社会发展要求以及社会承受能力，实行合理的购销差价、批零差价、地区差价和季节差价。").literalModel
    "第21条规定制定政府指导价、政府定价的法定依据与合理差价要求。"
    "仅核对第21条第1款。"
    [.art21p1PricingCriteria]

@[legal_model] def art21p1Mapping : LegalModel.EnumerationMapping art21p1Model :=
  art21p1Model.mapSingleExplicit
    "制定政府指导价、政府定价，应当依据有关商品或者服务的社会平均成本和市场供求状况、国民经济与社会发展要求以及社会承受能力，实行合理的购销差价、批零差价、地区差价和季节差价"
    [.art21p1PricingCriteria]

@[norm_projection] def art21p1Projection : LegalModel.EnumerationProjection art21p1Model :=
  art21p1Mapping.statement .duty "制定政府指导价、政府定价的部门"
    (decode := art21p1Mapping.decodeExact
      "依据有关商品或者服务的社会平均成本和市场供求状况、国民经济与社会发展要求以及社会承受能力，实行合理的购销差价、批零差价、地区差价和季节差价"
      "制定政府指导价、政府定价，应当依据有关商品或者服务的社会平均成本和市场供求状况、国民经济与社会发展要求以及社会承受能力，实行合理的购销差价、批零差价、地区差价和季节差价")
    (prerequisites := ["制定政府指导价、政府定价"])

@[legal_model] def art24p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 24) "1"
    "政府指导价、政府定价制定后，由制定价格的部门向消费者、经营者公布。").literalModel
    "第24条规定政府指导价、政府定价制定后应当公布。"
    "仅核对第24条第1款。"
    [.art24p1Publication]

@[legal_model] def art24p1Mapping : LegalModel.EnumerationMapping art24p1Model :=
  art24p1Model.mapSingleExplicit
    "政府指导价、政府定价制定后，由制定价格的部门向消费者、经营者公布"
    [.art24p1Publication]

@[norm_projection] def art24p1Projection : LegalModel.EnumerationProjection art24p1Model :=
  art24p1Mapping.statement .duty "制定价格的部门"
    (decode := art24p1Mapping.decodeExact
      "向消费者、经营者公布政府指导价、政府定价"
      "政府指导价、政府定价制定后，由制定价格的部门向消费者、经营者公布")
    (prerequisites := ["政府指导价、政府定价制定后"])

@[legal_model] def art25p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 25) "1"
    "政府指导价、政府定价的具体适用范围、价格水平，应当根据经济运行情况，按照规定的定价权限和程序适时调整。").literalModel
    "第25条第1款规定政府指导价、政府定价适时调整义务。"
    "仅核对第25条第1款。"
    [.art25p1TimelyAdjust]

@[legal_model] def art25p1Mapping : LegalModel.EnumerationMapping art25p1Model :=
  art25p1Model.mapSingleExplicit
    "政府指导价、政府定价的具体适用范围、价格水平，应当根据经济运行情况，按照规定的定价权限和程序适时调整"
    [.art25p1TimelyAdjust]

@[norm_projection] def art25p1Projection : LegalModel.EnumerationProjection art25p1Model :=
  art25p1Mapping.statement .duty "政府"
    (decode := art25p1Mapping.decodeExact
      "根据经济运行情况，按照规定的定价权限和程序适时调整政府指导价、政府定价的具体适用范围、价格水平"
      "政府指导价、政府定价的具体适用范围、价格水平，应当根据经济运行情况，按照规定的定价权限和程序适时调整")
    (prerequisites := ["根据经济运行情况"])
    (proceduralTiming := some "适时")

@[legal_model] def art25p2Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 25) "2"
    "消费者、经营者可以对政府指导价、政府定价提出调整建议。").literalModel
    "第25条第2款赋予消费者、经营者提出调价建议的权利。"
    "仅核对第25条第2款。"
    [.art25p2ProposalRight]

@[legal_model] def art25p2Mapping : LegalModel.EnumerationMapping art25p2Model :=
  art25p2Model.mapSingleExplicit
    "消费者、经营者可以对政府指导价、政府定价提出调整建议"
    [.art25p2ProposalRight]

@[norm_projection] def art25p2Projection : LegalModel.EnumerationProjection art25p2Model :=
  art25p2Mapping.statement .right "消费者、经营者"
    (decode := art25p2Mapping.decodeExact
      "对政府指导价、政府定价提出调整建议"
      "消费者、经营者可以对政府指导价、政府定价提出调整建议")

@[legal_model] def art26p1GoalModel : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 26) "1"
    "稳定市场价格总水平是国家重要的宏观经济政策目标。").literalModel
    "第26条前句确立稳定市场价格总水平为国家重要宏观经济政策目标。"
    "仅核对第26条第1款前句。"
    [.art26p1MacroGoal]

@[legal_model] def art26p1GoalMapping : LegalModel.EnumerationMapping art26p1GoalModel :=
  art26p1GoalModel.mapSingleExplicit "稳定市场价格总水平是国家重要的宏观经济政策目标" [.art26p1MacroGoal]

@[norm_projection] def art26p1GoalProjection : LegalModel.EnumerationProjection art26p1GoalModel :=
  art26p1GoalMapping.statement .purpose "国家"
    (decode := art26p1GoalMapping.decodeExact
      "稳定市场价格总水平是国家重要的宏观经济政策目标"
      "稳定市场价格总水平是国家重要的宏观经济政策目标")

@[legal_model] def art26p1MeasuresModel : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 26) "1"
    "国家根据国民经济发展的需要和社会承受能力，确定市场价格总水平调控目标，列入国民经济和社会发展计划，并综合运用货币、财政、投资、进出口等方面的政策和措施，予以实现。").literalModel
    "第26条后句规定确定调控目标列入发展计划并综合运用宏观政策措施。"
    "仅核对第26条第1款后句。"
    [.art26p1MacroMeasures]

@[legal_model] def art26p1MeasuresMapping : LegalModel.EnumerationMapping art26p1MeasuresModel :=
  art26p1MeasuresModel.mapSingleExplicit
    "国家根据国民经济发展的需要和社会承受能力，确定市场价格总水平调控目标，列入国民经济和社会发展计划，并综合运用货币、财政、投资、进出口等方面的政策和措施，予以实现"
    [.art26p1MacroMeasures]

@[norm_projection] def art26p1MeasuresProjection : LegalModel.EnumerationProjection art26p1MeasuresModel :=
  art26p1MeasuresMapping.statement .duty "国家"
    (decode := art26p1MeasuresMapping.decodeExact
      "确定市场价格总水平调控目标，列入国民经济和社会发展计划，并综合运用货币、财政、投资、进出口等方面的政策和措施，予以实现"
      "国家根据国民经济发展的需要和社会承受能力，确定市场价格总水平调控目标，列入国民经济和社会发展计划，并综合运用货币、财政、投资、进出口等方面的政策和措施，予以实现")
    (prerequisites := ["根据国民经济发展的需要和社会承受能力"])

@[legal_model] def art27p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 27) "1"
    "政府可以建立重要商品储备制度，设立价格调节基金，调控价格，稳定市场。").literalModel
    "第27条授权政府建立重要商品储备制度与设立价格调节基金。"
    "仅核对第27条第1款。"
    [.art27p1ReserveAndFund]

@[legal_model] def art27p1Mapping : LegalModel.EnumerationMapping art27p1Model :=
  art27p1Model.mapSingleExplicit
    "政府可以建立重要商品储备制度，设立价格调节基金，调控价格，稳定市场"
    [.art27p1ReserveAndFund]

@[norm_projection] def art27p1Projection : LegalModel.EnumerationProjection art27p1Model :=
  art27p1Mapping.statement .authority "政府"
    (decode := art27p1Mapping.decodeExact
      "建立重要商品储备制度，设立价格调节基金，调控价格，稳定市场"
      "政府可以建立重要商品储备制度，设立价格调节基金，调控价格，稳定市场")

@[legal_model] def art28p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 28) "1"
    "为适应价格调控和管理的需要，政府价格主管部门应当建立价格监测制度，对重要商品、服务价格的变动进行监测。").literalModel
    "第28条要求政府价格主管部门建立价格监测制度。"
    "仅核对第28条第1款。"
    [.art28p1Monitoring]

@[legal_model] def art28p1Mapping : LegalModel.EnumerationMapping art28p1Model :=
  art28p1Model.mapSingleExplicit
    "为适应价格调控和管理的需要，政府价格主管部门应当建立价格监测制度，对重要商品、服务价格的变动进行监测"
    [.art28p1Monitoring]

@[norm_projection] def art28p1Projection : LegalModel.EnumerationProjection art28p1Model :=
  art28p1Mapping.statement .duty "政府价格主管部门"
    (decode := art28p1Mapping.decodeExact
      "建立价格监测制度，对重要商品、服务价格的变动进行监测"
      "为适应价格调控和管理的需要，政府价格主管部门应当建立价格监测制度，对重要商品、服务价格的变动进行监测")
    (prerequisites := ["为适应价格调控和管理的需要"])

@[legal_model] def art29p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 29) "1"
    "政府在粮食等重要农产品的市场购买价格过低时，可以在收购中实行保护价格，并采取相应的经济措施保证其实现。").literalModel
    "第29条授权政府在粮食等重要农产品市场购买价格过低时实行保护价格。"
    "仅核对第29条第1款。"
    [.art29p1ProtectivePrice]

@[legal_model] def art29p1Mapping : LegalModel.EnumerationMapping art29p1Model :=
  art29p1Model.mapSingleExplicit
    "政府在粮食等重要农产品的市场购买价格过低时，可以在收购中实行保护价格，并采取相应的经济措施保证其实现"
    [.art29p1ProtectivePrice]

@[norm_projection] def art29p1Projection : LegalModel.EnumerationProjection art29p1Model :=
  art29p1Mapping.statement .authority "政府"
    (decode := art29p1Mapping.decodeExact
      "在收购中实行保护价格，并采取相应的经济措施保证其实现"
      "政府在粮食等重要农产品的市场购买价格过低时，可以在收购中实行保护价格，并采取相应的经济措施保证其实现")
    (prerequisites := ["粮食等重要农产品的市场购买价格过低时"])

@[legal_model] def art33p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 33) "1"
    "县级以上各级人民政府价格主管部门，依法对价格活动进行监督检查，并依照本法的规定对价格违法行为实施行政处罚。").literalModel
    "第33条授权县级以上价格主管部门依法监督检查并实施行政处罚。"
    "仅核对第33条第1款。"
    [.art33p1InspectionAuthority]

@[legal_model] def art33p1Mapping : LegalModel.EnumerationMapping art33p1Model :=
  art33p1Model.mapSingleExplicit
    "县级以上各级人民政府价格主管部门，依法对价格活动进行监督检查，并依照本法的规定对价格违法行为实施行政处罚"
    [.art33p1InspectionAuthority]

@[norm_projection] def art33p1Projection : LegalModel.EnumerationProjection art33p1Model :=
  art33p1Mapping.statement .authority "县级以上各级人民政府价格主管部门"
    (decode := art33p1Mapping.decodeExact
      "依法对价格活动进行监督检查，并依照本法的规定对价格违法行为实施行政处罚"
      "县级以上各级人民政府价格主管部门，依法对价格活动进行监督检查，并依照本法的规定对价格违法行为实施行政处罚")

@[legal_model] def art34p1LeadModel : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 34) "1"
    "政府价格主管部门进行价格监督检查时，可以行使下列职权；").literalModel
    "第34条统领句授权政府价格主管部门行使四项价格监督检查职权。"
    "仅核对第34条第1款统领句。"
    [.art34p1LeadPowers]

@[legal_model] def art34p1LeadMapping : LegalModel.EnumerationMapping art34p1LeadModel :=
  art34p1LeadModel.mapSingleExplicit
    "政府价格主管部门进行价格监督检查时，可以行使下列职权"
    [.art34p1LeadPowers]

@[norm_projection] def art34p1LeadProjection : LegalModel.EnumerationProjection art34p1LeadModel :=
  art34p1LeadMapping.statement .authority "政府价格主管部门"
    (decode := art34p1LeadMapping.decodeExact
      "行使询问、查询复制资料、检查财物、先行登记保存等职权"
      "政府价格主管部门进行价格监督检查时，可以行使下列职权")
    (prerequisites := ["进行价格监督检查时"])

@[legal_model] def art34p1Item1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 34) "1.1"
    "（一）询问当事人或者有关人员，并要求其提供证明材料和与价格违法行为有关的其他资料；").literalModel
    "第34条第1项授权询问当事人或有关人员并要求提供证明材料及其他资料。"
    "仅核对第34条第1款第1项。"
    [.art34p1Item1Inquiry]

@[legal_model] def art34p1Item1Mapping : LegalModel.EnumerationMapping art34p1Item1Model :=
  art34p1Item1Model.mapSingleExplicit
    "询问当事人或者有关人员，并要求其提供证明材料和与价格违法行为有关的其他资料"
    [.art34p1Item1Inquiry]

@[norm_projection] def art34p1Item1Projection : LegalModel.EnumerationProjection art34p1Item1Model :=
  art34p1Item1Mapping.statement .authority "政府价格主管部门"
    (decode := art34p1Item1Mapping.decodeExact
      "询问当事人或者有关人员，并要求其提供证明材料和与价格违法行为有关的其他资料"
      "询问当事人或者有关人员，并要求其提供证明材料和与价格违法行为有关的其他资料")

@[legal_model] def art34p1Item2Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 34) "1.2"
    "（二）查询、复制与价格违法行为有关的帐簿、单据、凭证、文件及其他资料，核对与价格违法行为有关的银行资料；").literalModel
    "第34条第2项授权查询复制相关帐簿单据并核对银行资料。"
    "仅核对第34条第1款第2项。"
    [.art34p1Item2RecordsAndBank]

@[legal_model] def art34p1Item2Mapping : LegalModel.EnumerationMapping art34p1Item2Model :=
  art34p1Item2Model.mapSingleExplicit
    "查询、复制与价格违法行为有关的帐簿、单据、凭证、文件及其他资料，核对与价格违法行为有关的银行资料"
    [.art34p1Item2RecordsAndBank]

@[norm_projection] def art34p1Item2Projection : LegalModel.EnumerationProjection art34p1Item2Model :=
  art34p1Item2Mapping.statement .authority "政府价格主管部门"
    (decode := art34p1Item2Mapping.decodeExact
      "查询、复制与价格违法行为有关的帐簿、单据、凭证、文件及其他资料，核对与价格违法行为有关的银行资料"
      "查询、复制与价格违法行为有关的帐簿、单据、凭证、文件及其他资料，核对与价格违法行为有关的银行资料")

@[legal_model] def art34p1Item3Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 34) "1.3"
    "（三）检查与价格违法行为有关的财物，必要时可以责令当事人暂停相关营业；").literalModel
    "第34条第3项授权检查相关财物及必要时责令暂停相关营业。"
    "仅核对第34条第1款第3项。"
    [.art34p1Item3PropertyAndSuspend]

@[legal_model] def art34p1Item3Mapping : LegalModel.EnumerationMapping art34p1Item3Model :=
  art34p1Item3Model.mapSingleExplicit
    "检查与价格违法行为有关的财物，必要时可以责令当事人暂停相关营业"
    [.art34p1Item3PropertyAndSuspend]

@[norm_projection] def art34p1Item3Projection : LegalModel.EnumerationProjection art34p1Item3Model :=
  art34p1Item3Mapping.statement .authority "政府价格主管部门"
    (decode := art34p1Item3Mapping.decodeExact
      "检查与价格违法行为有关的财物，必要时可以责令当事人暂停相关营业"
      "检查与价格违法行为有关的财物，必要时可以责令当事人暂停相关营业")
    (prerequisites := ["必要时"])

-- 第34条第4项：拆分为先行登记保存职权（i_50[4]）与当事人不得转移隐匿销毁禁令（i_50[5]）两项独立投影，
-- 避免将后半句禁令隐藏在前半句职权投影之下。
@[legal_model] def art34p1Item4PowerModel : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 34) "1.4"
    "（四）在证据可能灭失或者以后难以取得的情况下，可以依法先行登记保存，当事人或者有关人员不得转移、隐匿或者销毁。").literalModel
    "第34条第4项前段授权在证据可能灭失或以后难以取得时依法先行登记保存。"
    "仅映射并核对先行登记保存职权分句；后段禁令由 `art34p1Item4BanProjection` 独立核对。"
    [.art34p1Item4PreservePower]

@[legal_model] def art34p1Item4PowerMapping : LegalModel.EnumerationMapping art34p1Item4PowerModel :=
  art34p1Item4PowerModel.mapSingleExplicit
    "在证据可能灭失或者以后难以取得的情况下，可以依法先行登记保存"
    [.art34p1Item4PreservePower]

@[norm_projection] def art34p1Item4PowerProjection : LegalModel.EnumerationProjection art34p1Item4PowerModel :=
  art34p1Item4PowerMapping.statement .authority "政府价格主管部门"
    (decode := art34p1Item4PowerMapping.decodeExact
      "依法先行登记保存"
      "在证据可能灭失或者以后难以取得的情况下，可以依法先行登记保存")
    (prerequisites := ["在证据可能灭失或者以后难以取得的情况下"])

@[legal_model] def art34p1Item4BanModel : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 34) "1"
    "当事人或者有关人员不得转移、隐匿或者销毁。").literalModel
    "第34条第4项后段禁止当事人或者有关人员转移、隐匿或者销毁先行登记保存的证据。"
    "独立核对第34条第4项后段禁令记录。"
    [.art34p1Item4NoTamperBan]

@[legal_model] def art34p1Item4BanMapping : LegalModel.EnumerationMapping art34p1Item4BanModel :=
  art34p1Item4BanModel.mapSingleExplicit
    "当事人或者有关人员不得转移、隐匿或者销毁"
    [.art34p1Item4NoTamperBan]

@[norm_projection] def art34p1Item4BanProjection : LegalModel.EnumerationProjection art34p1Item4BanModel :=
  art34p1Item4BanMapping.statement .prohibition "当事人或者有关人员"
    (decode := art34p1Item4BanMapping.decodeExact
      "不得转移、隐匿或者销毁"
      "当事人或者有关人员不得转移、隐匿或者销毁")
    (prerequisites := ["在证据可能灭失或者以后难以取得的情况下，政府价格主管部门依法先行登记保存"])

@[legal_model] def art35p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 35) "1"
    "经营者接受政府价格主管部门的监督检查时，应当如实提供价格监督检查所必需的帐簿、单据、凭证、文件以及其他资料。").literalModel
    "第35条规定经营者接受监督检查时如实提供必需资料的义务。"
    "仅核对第35条第1款。"
    [.art35p1TruthfulProvide]

@[legal_model] def art35p1Mapping : LegalModel.EnumerationMapping art35p1Model :=
  art35p1Model.mapSingleExplicit
    "经营者接受政府价格主管部门的监督检查时，应当如实提供价格监督检查所必需的帐簿、单据、凭证、文件以及其他资料"
    [.art35p1TruthfulProvide]

@[norm_projection] def art35p1Projection : LegalModel.EnumerationProjection art35p1Model :=
  art35p1Mapping.statement .duty "经营者"
    (decode := art35p1Mapping.decodeExact
      "如实提供价格监督检查所必需的帐簿、单据、凭证、文件以及其他资料"
      "经营者接受政府价格主管部门的监督检查时，应当如实提供价格监督检查所必需的帐簿、单据、凭证、文件以及其他资料")
    (prerequisites := ["接受政府价格主管部门的监督检查时"])

@[legal_model] def art36p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 36) "1"
    "政府部门价格工作人员不得将依法取得的资料或者了解的情况用于依法进行价格管理以外的任何其他目的，不得泄露当事人的商业秘密。").literalModel
    "第36条禁止价格工作人员将依法取得资料用于价格管理外目的或泄露商业秘密。"
    "仅核对第36条第1款。"
    [.art36p1StaffConfidentiality]

@[legal_model] def art36p1Mapping : LegalModel.EnumerationMapping art36p1Model :=
  art36p1Model.mapSingleExplicit
    "政府部门价格工作人员不得将依法取得的资料或者了解的情况用于依法进行价格管理以外的任何其他目的，不得泄露当事人的商业秘密"
    [.art36p1StaffConfidentiality]

@[norm_projection] def art36p1Projection : LegalModel.EnumerationProjection art36p1Model :=
  art36p1Mapping.statement .prohibition "政府部门价格工作人员"
    (decode := art36p1Mapping.decodeExact
      "不得将依法取得的资料或者了解的情况用于依法进行价格管理以外的任何其他目的，不得泄露当事人的商业秘密"
      "政府部门价格工作人员不得将依法取得的资料或者了解的情况用于依法进行价格管理以外的任何其他目的，不得泄露当事人的商业秘密")

@[legal_model] def art37p1SocialModel : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 37) "1"
    "消费者组织、职工价格监督组织、居民委员会、村民委员会等组织以及消费者，有权对价格行为进行社会监督。").literalModel
    "第37条第1款前句赋予相关社会组织和消费者价格社会监督权。"
    "仅核对第37条第1款前句。"
    [.art37p1SocialSupervision]

@[legal_model] def art37p1SocialMapping : LegalModel.EnumerationMapping art37p1SocialModel :=
  art37p1SocialModel.mapSingleExplicit
    "消费者组织、职工价格监督组织、居民委员会、村民委员会等组织以及消费者，有权对价格行为进行社会监督"
    [.art37p1SocialSupervision]

@[norm_projection] def art37p1SocialProjection : LegalModel.EnumerationProjection art37p1SocialModel :=
  art37p1SocialMapping.statement .right "消费者组织、职工价格监督组织、居民委员会、村民委员会等组织以及消费者"
    (decode := art37p1SocialMapping.decodeExact
      "有权对价格行为进行社会监督"
      "消费者组织、职工价格监督组织、居民委员会、村民委员会等组织以及消费者，有权对价格行为进行社会监督")

@[legal_model] def art37p1DutyModel : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 37) "1"
    "政府价格主管部门应当充分发挥群众的价格监督作用。").literalModel
    "第37条第1款后句要求政府价格主管部门充分发挥群众价格监督作用。"
    "仅核对第37条第1款后句。"
    [.art37p1MassRoleDuty]

@[legal_model] def art37p1DutyMapping : LegalModel.EnumerationMapping art37p1DutyModel :=
  art37p1DutyModel.mapSingleExplicit "政府价格主管部门应当充分发挥群众的价格监督作用" [.art37p1MassRoleDuty]

@[norm_projection] def art37p1DutyProjection : LegalModel.EnumerationProjection art37p1DutyModel :=
  art37p1DutyMapping.statement .duty "政府价格主管部门"
    (decode := art37p1DutyMapping.decodeExact
      "应当充分发挥群众的价格监督作用"
      "政府价格主管部门应当充分发挥群众的价格监督作用")

@[legal_model] def art37p2Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 37) "2"
    "新闻单位有权进行价格舆论监督。").literalModel
    "第37条第2款赋予新闻单位价格舆论监督权。"
    "仅核对第37条第2款。"
    [.art37p2MediaSupervision]

@[legal_model] def art37p2Mapping : LegalModel.EnumerationMapping art37p2Model :=
  art37p2Model.mapSingleExplicit "新闻单位有权进行价格舆论监督" [.art37p2MediaSupervision]

@[norm_projection] def art37p2Projection : LegalModel.EnumerationProjection art37p2Model :=
  art37p2Mapping.statement .right "新闻单位"
    (decode := art37p2Mapping.decodeExact "有权进行价格舆论监督" "新闻单位有权进行价格舆论监督")

@[legal_model] def art38p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 38) "1"
    "政府价格主管部门应当建立对价格违法行为的举报制度。").literalModel
    "第38条第1款要求政府价格主管部门建立价格违法举报制度。"
    "仅核对第38条第1款。"
    [.art38p1ReportingSystem]

@[legal_model] def art38p1Mapping : LegalModel.EnumerationMapping art38p1Model :=
  art38p1Model.mapSingleExplicit "政府价格主管部门应当建立对价格违法行为的举报制度" [.art38p1ReportingSystem]

@[norm_projection] def art38p1Projection : LegalModel.EnumerationProjection art38p1Model :=
  art38p1Mapping.statement .duty "政府价格主管部门"
    (decode := art38p1Mapping.decodeExact
      "应当建立对价格违法行为的举报制度"
      "政府价格主管部门应当建立对价格违法行为的举报制度")

@[legal_model] def art38p2RightModel : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 38) "2"
    "任何单位和个人均有权对价格违法行为进行举报。").literalModel
    "第38条第2款前句赋予任何单位和个人价格违法举报权。"
    "仅核对第38条第2款前句。"
    [.art38p2UniversalReportRight]

@[legal_model] def art38p2RightMapping : LegalModel.EnumerationMapping art38p2RightModel :=
  art38p2RightModel.mapSingleExplicit "任何单位和个人均有权对价格违法行为进行举报" [.art38p2UniversalReportRight]

@[norm_projection] def art38p2RightProjection : LegalModel.EnumerationProjection art38p2RightModel :=
  art38p2RightMapping.statement .right "任何单位和个人"
    (decode := art38p2RightMapping.decodeExact
      "均有权对价格违法行为进行举报"
      "任何单位和个人均有权对价格违法行为进行举报")

@[legal_model] def art38p2DutyModel : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 38) "2"
    "政府价格主管部门应当对举报者给予鼓励，并负责为举报者保密。").literalModel
    "第38条第2款后句要求政府价格主管部门对举报者给予鼓励并保密。"
    "仅核对第38条第2款后句。"
    [.art38p2EncourageConfidential]

@[legal_model] def art38p2DutyMapping : LegalModel.EnumerationMapping art38p2DutyModel :=
  art38p2DutyModel.mapSingleExplicit
    "政府价格主管部门应当对举报者给予鼓励，并负责为举报者保密"
    [.art38p2EncourageConfidential]

@[norm_projection] def art38p2DutyProjection : LegalModel.EnumerationProjection art38p2DutyModel :=
  art38p2DutyMapping.statement .duty "政府价格主管部门"
    (decode := art38p2DutyMapping.decodeExact
      "应当对举报者给予鼓励，并负责为举报者保密"
      "政府价格主管部门应当对举报者给予鼓励，并负责为举报者保密")

@[legal_model] def art42p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 42) "1"
    "经营者违反明码标价规定的，责令改正，没收违法所得，可以并处五千元以下的罚款。").literalModel
    "第42条规定违反明码标价规定的行政处罚。"
    "仅核对第42条第1款。"
    [.art42p1MarkingPenalty]

@[legal_model] def art42p1Mapping : LegalModel.EnumerationMapping art42p1Model :=
  art42p1Model.mapSingleExplicit
    "经营者违反明码标价规定的，责令改正，没收违法所得，可以并处五千元以下的罚款"
    [.art42p1MarkingPenalty]

@[norm_projection] def art42p1Projection : LegalModel.EnumerationProjection art42p1Model :=
  art42p1Mapping.statement .penalty "经营者"
    (decode := art42p1Mapping.decodeExact
      "责令改正，没收违法所得，可以并处五千元以下的罚款"
      "经营者违反明码标价规定的，责令改正，没收违法所得，可以并处五千元以下的罚款")
    (prerequisites := ["违反明码标价规定"])
    (quantityConstraint := some "五千元以下的罚款")

@[legal_model] def art43p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 43) "1"
    "经营者被责令暂停相关营业而不停止的，或者转移、隐匿、销毁依法登记保存的财物的，处相关营业所得或者转移、隐匿、销毁的财物价值一倍以上三倍以下的罚款。").literalModel
    "第43条规定拒停营业或损毁转移登记保存财物处1倍至3倍罚款。"
    "仅核对第43条第1款。"
    [.art43p1DefiancePenalty]

@[legal_model] def art43p1Mapping : LegalModel.EnumerationMapping art43p1Model :=
  art43p1Model.mapSingleExplicit
    "经营者被责令暂停相关营业而不停止的，或者转移、隐匿、销毁依法登记保存的财物的，处相关营业所得或者转移、隐匿、销毁的财物价值一倍以上三倍以下的罚款"
    [.art43p1DefiancePenalty]

@[norm_projection] def art43p1Projection : LegalModel.EnumerationProjection art43p1Model :=
  art43p1Mapping.statement .penalty "经营者"
    (decode := art43p1Mapping.decodeExact
      "处相关营业所得或者转移、隐匿、销毁的财物价值一倍以上三倍以下的罚款"
      "经营者被责令暂停相关营业而不停止的，或者转移、隐匿、销毁依法登记保存的财物的，处相关营业所得或者转移、隐匿、销毁的财物价值一倍以上三倍以下的罚款")
    (prerequisites := ["被责令暂停相关营业而不停止，或者转移、隐匿、销毁依法登记保存的财物"])
    (quantityConstraint := some "相关营业所得或者转移、隐匿、销毁的财物价值一倍以上三倍以下的罚款")

@[legal_model] def art46p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 46) "1"
    "价格工作人员泄露国家秘密、商业秘密以及滥用职权、徇私舞弊、玩忽职守、索贿受贿，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予处分。").literalModel
    "第46条规定价格工作人员泄密与职务违法的刑事及处分责任。"
    "仅核对第46条第1款。"
    [.art46p1StaffPenalty]

@[legal_model] def art46p1Mapping : LegalModel.EnumerationMapping art46p1Model :=
  art46p1Model.mapSingleExplicit
    "价格工作人员泄露国家秘密、商业秘密以及滥用职权、徇私舞弊、玩忽职守、索贿受贿，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予处分"
    [.art46p1StaffPenalty]

@[norm_projection] def art46p1Projection : LegalModel.EnumerationProjection art46p1Model :=
  art46p1Mapping.statement .penalty "价格工作人员"
    (decode := art46p1Mapping.decodeExact
      "构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予处分"
      "价格工作人员泄露国家秘密、商业秘密以及滥用职权、徇私舞弊、玩忽职守、索贿受贿，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予处分")
    (prerequisites := ["泄露国家秘密、商业秘密以及滥用职权、徇私舞弊、玩忽职守、索贿受贿"])

@[legal_model] def art48p1Model : LegalModel (List RegSupNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_030", "1997-12-29"⟩ (.ordinary 48) "1"
    "本法自1998年5月1日起施行。").literalModel
    "第48条规定本法自1998年5月1日起施行。"
    "仅核对第48条第1款施行日期效果。"
    [.art48p1Commencement]

@[legal_model] def art48p1Mapping : LegalModel.EnumerationMapping art48p1Model :=
  art48p1Model.mapSingleExplicit "本法自1998年5月1日起施行" [.art48p1Commencement]

@[norm_projection] def art48p1Projection : LegalModel.EnumerationProjection art48p1Model :=
  art48p1Mapping.statement .effect "本法"
    (decode := art48p1Mapping.decodeExact "施行" "本法自1998年5月1日起施行")
    (proceduralTiming := some "1998年5月1日")

end CnLaw.Semantics.Economic.Price.RegulationAndSupervision
