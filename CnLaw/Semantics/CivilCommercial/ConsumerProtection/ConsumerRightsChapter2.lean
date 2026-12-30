import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.CivilCommercial.ConsumerProtection.Editions

/-!
# 《中华人民共和国消费者权益保护法》第二章消费者的权利（第7至15条）

2013年10月25日第二次修正、2014年3月15日起施行的《中华人民共和国消费者权益保护法》
（`cn_03_006`，版次键 `2013-10-25`，施行日期 `2014-03-15`）第二章「消费者的权利」整章
第7至15条（共9条、16款）：
人身财产安全保障、知悉真实情况与具体信息请求、自主选择、公平交易与拒绝强制交易、
依法获得赔偿、依法结社、获得消费知识权利与自我保护义务、人格尊严与个人信息保护、监督与检举控告批评建议。

建模边界：
- 区分权利适用/触发状态与具体事实是否已满足；权利存在本身不因经营者违约而消灭。
- 第8条第2款「等有关情况」、第10条第2款「等公平交易条件」的开放尾项在明列类型中保留残余构造子，
  不把例示性列举强行收窄为封闭穷尽清单；具体未列明事项是否属于同类范围由外部事实或审理者核定。
- 第13条第2款是消费者的自我保护义务，与第1款消费者获得知识的权利分模型、分字段表达。
- 各条中商品服务质量、安全性、价格合理性、损害因果关系、信息是否真实、行为是否合法等个案事实
  均作为外部输入输入模型；本模块只对法定条件结构给出可核验的逻辑判定，不作立法缺陷定性。

全部 `LawSource.SourceText` 引文逐字核对自仓内固定官方语料 `corpus/consumer_protection_law.md`
（`cn_03_006`，`2013-10-25` 版，`sha256` 前缀 `695d56db50e4`）。
-/

namespace CnLaw.Semantics.CivilCommercial.ConsumerProtection.ConsumerRightsChapter2

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.ConsumerProtection.Editions (family)


/-! ## 法源引文锚点（第7至15条逐款） -/

@[legal_source] def art7p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 7) "1"
  quotation := "消费者在购买、使用商品和接受服务时享有人身、财产安全不受损害的权利。"

@[legal_source] def art7p2 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 7) "2"
  quotation := "消费者有权要求经营者提供的商品和服务，符合保障人身、财产安全的要求。"

@[legal_source] def art8p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 8) "1"
  quotation := "消费者享有知悉其购买、使用的商品或者接受的服务的真实情况的权利。"

@[legal_source] def art8p2 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 8) "2"
  quotation := "消费者有权根据商品或者服务的不同情况，要求经营者提供商品的价格、产地、生产者、用途、性能、规格、等级、主要成份、生产日期、有效期限、检验合格证明、使用方法说明书、售后服务，或者服务的内容、规格、费用等有关情况。"

@[legal_source] def art9p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 9) "1"
  quotation := "消费者享有自主选择商品或者服务的权利。"

@[legal_source] def art9p2 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 9) "2"
  quotation := "消费者有权自主选择提供商品或者服务的经营者，自主选择商品品种或者服务方式，自主决定购买或者不购买任何一种商品、接受或者不接受任何一项服务。"

@[legal_source] def art9p3 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 9) "3"
  quotation := "消费者在自主选择商品或者服务时，有权进行比较、鉴别和挑选。"

@[legal_source] def art10p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 10) "1"
  quotation := "消费者享有公平交易的权利。"

@[legal_source] def art10p2 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 10) "2"
  quotation := "消费者在购买商品或者接受服务时，有权获得质量保障、价格合理、计量正确等公平交易条件，有权拒绝经营者的强制交易行为。"

@[legal_source] def art11p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 11) "1"
  quotation := "消费者因购买、使用商品或者接受服务受到人身、财产损害的，享有依法获得赔偿的权利。"

@[legal_source] def art12p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 12) "1"
  quotation := "消费者享有依法成立维护自身合法权益的社会组织的权利。"

@[legal_source] def art13p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 13) "1"
  quotation := "消费者享有获得有关消费和消费者权益保护方面的知识的权利。"

@[legal_source] def art13p2 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 13) "2"
  quotation := "消费者应当努力掌握所需商品或者服务的知识和使用技能，正确使用商品，提高自我保护意识。"

@[legal_source] def art14p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 14) "1"
  quotation := "消费者在购买、使用商品和接受服务时，享有人格尊严、民族风俗习惯得到尊重的权利，享有个人信息依法得到保护的权利。"

@[legal_source] def art15p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 15) "1"
  quotation := "消费者享有对商品和服务以及保护消费者权益工作进行监督的权利。"

@[legal_source] def art15p2 : LawSource.SourceText where
  provision := .fromFamily family .v2013 (.ordinary 15) "2"
  quotation := "消费者有权检举、控告侵害消费者权益的行为和国家机关及其工作人员在保护消费者权益工作中的违法失职行为，有权对保护消费者权益工作提出批评、建议。"

/-! ## 第7条：明列项类型与逐款对照 -/

@[legal_model, legal_non_action] inductive Art7SafetyRightItem where
  | srPersonalSafety
  | srPropertySafety
  | srConformSafetyRequirement
  deriving DecidableEq, Repr

@[legal_model] def art7p1Text : LegalModel (List Art7SafetyRightItem) :=
  LegalModel.literal art7p1
    "第1款人身、财产安全不受损害权利的人身与财产两个构成面。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.srPersonalSafety, .srPropertySafety]

@[legal_model] def art7p1Mapping : EnumerationMapping art7p1Text :=
  art7p1Text.mapSingle art7p1.quotation (by simp [art7p1])

@[norm_projection] def art7p1Projection : EnumerationProjection art7p1Text :=
  art7p1Mapping.statement .right "消费者"
    (decode := art7p1Mapping.decodeExact "在购买、使用商品和接受服务时享有人身、财产安全不受损害的权利" art7p1.quotation)
    (prerequisites := ["购买、使用商品和接受服务时"])
    (wrongActors := ["经营者"])

@[legal_model] def art7p2Text : LegalModel (List Art7SafetyRightItem) :=
  LegalModel.literal art7p2
    "第2款要求经营者提供符合人身财产安全要求商品或服务的权利指向。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.srConformSafetyRequirement]

@[legal_model] def art7p2Mapping : EnumerationMapping art7p2Text :=
  art7p2Text.mapSingle art7p2.quotation (by simp [art7p2])

@[norm_projection] def art7p2Projection : EnumerationProjection art7p2Text :=
  art7p2Mapping.statement .right "消费者"
    (decode := art7p2Mapping.decodeExact "有权要求经营者提供的商品和服务，符合保障人身、财产安全的要求" art7p2.quotation)
    (prerequisites := [])
    (wrongActors := ["经营者"])


/-! ## 第8条：明列项类型与逐款对照 -/

@[legal_model, legal_non_action] inductive Art8P1RightItem where
  | ciTrueSituation
  deriving DecidableEq, Repr

@[legal_model] def art8p1Text : LegalModel (List Art8P1RightItem) :=
  LegalModel.literal art8p1
    "第1款知悉商品或服务真实情况的权利指向。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.ciTrueSituation]

@[legal_model] def art8p1Mapping : EnumerationMapping art8p1Text :=
  art8p1Text.mapSingle art8p1.quotation (by simp [art8p1])

@[norm_projection] def art8p1Projection : EnumerationProjection art8p1Text :=
  art8p1Mapping.statement .right "消费者"
    (decode := art8p1Mapping.decodeExact "享有知悉其购买、使用的商品或者接受的服务的真实情况的权利" art8p1.quotation)
    (prerequisites := [])
    (wrongActors := ["经营者"])

/-- 第8条第2款明列的13项商品信息、3项服务信息及开放尾项，类型上排除第1款概括项。 -/
@[legal_model, legal_non_action] inductive Art8ConsumerInfoItem where
  | ciPrice
  | ciOrigin
  | ciProducer
  | ciPurpose
  | ciPerformance
  | ciSpec
  | ciGrade
  | ciMainIngredient
  | ciProductionDate
  | ciShelfLife
  | ciInspectionCert
  | ciManual
  | ciAfterSales
  | ciServiceContent
  | ciServiceSpec
  | ciServiceFee
  | ciOtherRelevant
  deriving DecidableEq, Repr

@[legal_model] def art8p2Text : LegalModel (List Art8ConsumerInfoItem) :=
  LegalModel.literal art8p2
    "第2款明列的信息请求项目，末尾 ciOtherRelevant 对应原文「等有关情况」开放尾项，不作为封闭穷尽项。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.ciPrice, .ciOrigin, .ciProducer, .ciPurpose, .ciPerformance, .ciSpec, .ciGrade, .ciMainIngredient, .ciProductionDate, .ciShelfLife, .ciInspectionCert, .ciManual, .ciAfterSales, .ciServiceContent, .ciServiceSpec, .ciServiceFee, .ciOtherRelevant]

@[legal_model] def art8p2Mapping : EnumerationMapping art8p2Text :=
  art8p2Text.mapSingle art8p2.quotation (by simp [art8p2])

@[norm_projection] def art8p2Projection : EnumerationProjection art8p2Text :=
  art8p2Mapping.statement .right "消费者"
    (decode := art8p2Mapping.decodeExact "有权根据商品或者服务的不同情况，要求经营者提供商品的价格、产地、生产者、用途、性能、规格、等级、主要成份、生产日期、有效期限、检验合格证明、使用方法说明书、售后服务，或者服务的内容、规格、费用等有关情况" art8p2.quotation)
    (prerequisites := ["根据商品或者服务的不同情况"])
    (wrongActors := ["经营者"])


/-! ## 第9条：明列项类型与逐款对照 -/

@[legal_model, legal_non_action] inductive Art9ChoiceItem where
  | chGeneral
  | chOperator
  | chVarietyOrMode
  | chBuyOrNotGood
  | chAcceptOrNotService
  | chCompareIdentifySelect
  deriving DecidableEq, Repr

@[legal_model] def art9p1Text : LegalModel (List Art9ChoiceItem) :=
  LegalModel.literal art9p1
    "第1款自主选择商品或服务的概括权利。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.chGeneral]

@[legal_model] def art9p1Mapping : EnumerationMapping art9p1Text :=
  art9p1Text.mapSingle art9p1.quotation (by simp [art9p1])

@[norm_projection] def art9p1Projection : EnumerationProjection art9p1Text :=
  art9p1Mapping.statement .right "消费者"
    (decode := art9p1Mapping.decodeExact "享有自主选择商品或者服务的权利" art9p1.quotation)
    (prerequisites := [])
    (wrongActors := ["经营者"])

@[legal_model] def art9p2Text : LegalModel (List Art9ChoiceItem) :=
  LegalModel.literal art9p2
    "第2款自主选择经营者、品种或方式、购买或不购买、接受或不接受四个具体面向。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.chOperator, .chVarietyOrMode, .chBuyOrNotGood, .chAcceptOrNotService]

@[legal_model] def art9p2Mapping : EnumerationMapping art9p2Text :=
  art9p2Text.mapSingle art9p2.quotation (by simp [art9p2])

@[norm_projection] def art9p2Projection : EnumerationProjection art9p2Text :=
  art9p2Mapping.statement .right "消费者"
    (decode := art9p2Mapping.decodeExact "有权自主选择提供商品或者服务的经营者，自主选择商品品种或者服务方式，自主决定购买或者不购买任何一种商品、接受或者不接受任何一项服务" art9p2.quotation)
    (prerequisites := [])
    (wrongActors := ["经营者"])

@[legal_model] def art9p3Text : LegalModel (List Art9ChoiceItem) :=
  LegalModel.literal art9p3
    "第3款在自主选择时比较、鉴别和挑选的权利。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.chCompareIdentifySelect]

@[legal_model] def art9p3Mapping : EnumerationMapping art9p3Text :=
  art9p3Text.mapSingle art9p3.quotation (by simp [art9p3])

@[norm_projection] def art9p3Projection : EnumerationProjection art9p3Text :=
  art9p3Mapping.statement .right "消费者"
    (decode := art9p3Mapping.decodeExact "在自主选择商品或者服务时，有权进行比较、鉴别和挑选" art9p3.quotation)
    (prerequisites := ["在自主选择商品或者服务时"])
    (wrongActors := ["经营者"])


/-! ## 第10条：明列项类型与逐款对照 -/

@[legal_model, legal_non_action] inductive Art10FairTradeItem where
  | ftGeneral
  | ftQualityAssurance
  | ftReasonablePrice
  | ftAccurateMeasurement
  | ftOtherFairCondition
  | ftRefuseForcedTrade
  deriving DecidableEq, Repr

@[legal_model] def art10p1Text : LegalModel (List Art10FairTradeItem) :=
  LegalModel.literal art10p1
    "第1款公平交易权利概括指向。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.ftGeneral]

@[legal_model] def art10p1Mapping : EnumerationMapping art10p1Text :=
  art10p1Text.mapSingle art10p1.quotation (by simp [art10p1])

@[norm_projection] def art10p1Projection : EnumerationProjection art10p1Text :=
  art10p1Mapping.statement .right "消费者"
    (decode := art10p1Mapping.decodeExact "享有公平交易的权利" art10p1.quotation)
    (prerequisites := [])
    (wrongActors := ["经营者"])

@[legal_model] def art10p2Text : LegalModel (List Art10FairTradeItem) :=
  LegalModel.literal art10p2
    "第2款公平交易条件（质量保障、价格合理、计量正确及 ftOtherFairCondition 开放尾项「等公平交易条件」）与拒绝强制交易的权利。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.ftQualityAssurance, .ftReasonablePrice, .ftAccurateMeasurement, .ftOtherFairCondition, .ftRefuseForcedTrade]

@[legal_model] def art10p2Mapping : EnumerationMapping art10p2Text :=
  art10p2Text.mapSingle art10p2.quotation (by simp [art10p2])

@[norm_projection] def art10p2Projection : EnumerationProjection art10p2Text :=
  art10p2Mapping.statement .right "消费者"
    (decode := art10p2Mapping.decodeExact "在购买商品或者接受服务时，有权获得质量保障、价格合理、计量正确等公平交易条件，有权拒绝经营者的强制交易行为" art10p2.quotation)
    (prerequisites := ["在购买商品或者接受服务时"])
    (wrongActors := ["经营者"])


/-! ## 第11条：明列项类型与逐款对照 -/

@[legal_model, legal_non_action] inductive Art11CompensationItem where
  | cpPersonalDamage
  | cpPropertyDamage
  | cpLawfulCompensation
  deriving DecidableEq, Repr

@[legal_model] def art11p1Text : LegalModel (List Art11CompensationItem) :=
  LegalModel.literal art11p1
    "第11条获得赔偿权覆盖的人身损害、财产损害两类损害面及依法获赔指向。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.cpPersonalDamage, .cpPropertyDamage, .cpLawfulCompensation]

@[legal_model] def art11p1Mapping : EnumerationMapping art11p1Text :=
  art11p1Text.mapSingle art11p1.quotation (by simp [art11p1])

@[norm_projection] def art11p1Projection : EnumerationProjection art11p1Text :=
  art11p1Mapping.statement .right "消费者"
    (decode := art11p1Mapping.decodeExact "因购买、使用商品或者接受服务受到人身、财产损害的，享有依法获得赔偿的权利" art11p1.quotation)
    (prerequisites := ["因购买、使用商品或者接受服务受到人身、财产损害"])
    (wrongActors := ["经营者"])


/-! ## 第12条：明列项类型与逐款对照 -/

@[legal_model, legal_non_action] inductive Art12AssociationItem where
  | asLawfulFormation
  | asProtectLegitimateRights
  deriving DecidableEq, Repr

@[legal_model] def art12p1Text : LegalModel (List Art12AssociationItem) :=
  LegalModel.literal art12p1
    "第12条依法成立社会组织的合法性要件与维护自身合法权益的宗旨要件。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.asLawfulFormation, .asProtectLegitimateRights]

@[legal_model] def art12p1Mapping : EnumerationMapping art12p1Text :=
  art12p1Text.mapSingle art12p1.quotation (by simp [art12p1])

@[norm_projection] def art12p1Projection : EnumerationProjection art12p1Text :=
  art12p1Mapping.statement .right "消费者"
    (decode := art12p1Mapping.decodeExact "享有依法成立维护自身合法权益的社会组织的权利" art12p1.quotation)
    (prerequisites := [])
    (wrongActors := ["经营者"])


/-! ## 第13条：明列项类型与逐款对照 -/

@[legal_model, legal_non_action] inductive Art13KnowledgeItem where
  | knConsumerKnowledge
  | knRightsProtectionKnowledge
  | knMasterKnowledgeSkill
  | knUseGoodsProperly
  | knSelfProtectionAwareness
  deriving DecidableEq, Repr

@[legal_model] def art13p1Text : LegalModel (List Art13KnowledgeItem) :=
  LegalModel.literal art13p1
    "第1款获得消费和消费者权益保护方面知识的权利面向。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.knConsumerKnowledge, .knRightsProtectionKnowledge]

@[legal_model] def art13p1Mapping : EnumerationMapping art13p1Text :=
  art13p1Text.mapSingle art13p1.quotation (by simp [art13p1])

@[norm_projection] def art13p1Projection : EnumerationProjection art13p1Text :=
  art13p1Mapping.statement .right "消费者"
    (decode := art13p1Mapping.decodeExact "享有获得有关消费和消费者权益保护方面的知识的权利" art13p1.quotation)
    (prerequisites := [])
    (wrongActors := ["经营者"])

@[legal_model] def art13p2Text : LegalModel (List Art13KnowledgeItem) :=
  LegalModel.literal art13p2
    "第2款消费者自我保护义务的三项内容：掌握知识与技能、正确使用商品、提高自我保护意识。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.knMasterKnowledgeSkill, .knUseGoodsProperly, .knSelfProtectionAwareness]

@[legal_model] def art13p2Mapping : EnumerationMapping art13p2Text :=
  art13p2Text.mapSingle art13p2.quotation (by simp [art13p2])

@[norm_projection] def art13p2Projection : EnumerationProjection art13p2Text :=
  art13p2Mapping.statement .duty "消费者"
    (decode := art13p2Mapping.decodeExact "应当努力掌握所需商品或者服务的知识和使用技能，正确使用商品，提高自我保护意识" art13p2.quotation)
    (prerequisites := [])
    (wrongActors := ["经营者"])


/-! ## 第14条：明列项类型与逐款对照 -/

@[legal_model, legal_non_action] inductive Art14DignityInfoItem where
  | diPersonalDignity
  | diEthnicCustom
  | diPersonalInfo
  deriving DecidableEq, Repr

@[legal_model] def art14p1Text : LegalModel (List Art14DignityInfoItem) :=
  LegalModel.literal art14p1
    "第14条人格尊严、民族风俗习惯尊重与个人信息依法保护三项保护面向。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.diPersonalDignity, .diEthnicCustom, .diPersonalInfo]

@[legal_model] def art14p1Mapping : EnumerationMapping art14p1Text :=
  art14p1Text.mapSingle art14p1.quotation (by simp [art14p1])

@[norm_projection] def art14p1Projection : EnumerationProjection art14p1Text :=
  art14p1Mapping.statement .right "消费者"
    (decode := art14p1Mapping.decodeExact "享有人格尊严、民族风俗习惯得到尊重的权利，享有个人信息依法得到保护的权利" art14p1.quotation)
    (prerequisites := ["在购买、使用商品和接受服务时"])
    (wrongActors := ["经营者"])


/-! ## 第15条：明列项类型与逐款对照 -/

@[legal_model, legal_non_action] inductive Art15SupervisionItem where
  | svSupervisionGeneral
  | svReportRightsInfringement
  | svReportOfficialMisconduct
  | svCriticismSuggestion
  deriving DecidableEq, Repr

@[legal_model] def art15p1Text : LegalModel (List Art15SupervisionItem) :=
  LegalModel.literal art15p1
    "第1款对商品服务及消费者权益保护工作的监督权。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.svSupervisionGeneral]

@[legal_model] def art15p1Mapping : EnumerationMapping art15p1Text :=
  art15p1Text.mapSingle art15p1.quotation (by simp [art15p1])

@[norm_projection] def art15p1Projection : EnumerationProjection art15p1Text :=
  art15p1Mapping.statement .right "消费者"
    (decode := art15p1Mapping.decodeExact "享有对商品和服务以及保护消费者权益工作进行监督的权利" art15p1.quotation)
    (prerequisites := [])
    (wrongActors := ["经营者"])

@[legal_model] def art15p2Text : LegalModel (List Art15SupervisionItem) :=
  LegalModel.literal art15p2
    "第2款对侵害消费者权益行为（不限行为人主体）的检举控告、对国家机关及其工作人员违法失职行为的检举控告及批评建议。"
    "仅作明列权利/义务项的类型化核对载体，具体场景与个案事实适用由本模块规则模型及外部事实核定。"
    [.svReportRightsInfringement, .svReportOfficialMisconduct, .svCriticismSuggestion]

@[legal_model] def art15p2Mapping : EnumerationMapping art15p2Text :=
  art15p2Text.mapSingle art15p2.quotation (by simp [art15p2])

@[norm_projection] def art15p2Projection : EnumerationProjection art15p2Text :=
  art15p2Mapping.statement .right "消费者"
    (decode := art15p2Mapping.decodeExact "有权检举、控告侵害消费者权益的行为和国家机关及其工作人员在保护消费者权益工作中的违法失职行为，有权对保护消费者权益工作提出批评、建议" art15p2.quotation)
    (prerequisites := [])
    (wrongActors := ["经营者"])


/-! ## 第7条规则模型：人身财产安全未受损状态与消费场景安全合规判定 -/

@[legal_model] structure Art7SafetyFacts where
  /-- 购买、使用商品或接受服务场景是否成立。 -/
  consumptionScene : FactStatus
  /-- 人身安全是否未受损害。 -/
  personalUnharmed : FactStatus
  /-- 财产安全是否未受损害。 -/
  propertyUnharmed : FactStatus
  /-- 商品或服务是否符合保障人身财产安全的要求。 -/
  meetsSafetyReq : FactStatus
  deriving DecidableEq, Repr

/-- 分量一以条件蕴含核第1款在消费场景下的未受损权利实现状态（前提明确不成立时不判权利受侵害）；分量二为第2款商品服务安全要求符合状态（原文无场景状语）。 -/
@[legal_model] def art7SafetyRule : LegalModel (Art7SafetyFacts → FactStatus × FactStatus) :=
  LegalModel.literal art7p1
    "第1款在购买、使用商品和接受服务时享有人身财产安全不受损害权利，第2款有权要求商品服务符合安全要求；分量一以条件蕴含核第1款消费场景未受损实现状态，分量二独立核第2款安全要求符合状态。"
    "分量一在消费场景前提明确不成立时按条件蕴含取值，不将场景不适用混同为受损或违规；商品安全标准与是否受损由外部事实核定，受损不消灭法定权利。"
    (fun f => (f.consumptionScene.not.or (f.personalUnharmed.and f.propertyUnharmed), f.meetsSafetyReq))
    (externalFacts := ["购买、使用商品和接受服务的消费场景是否成立、人身是否未受损、财产是否未受损、商品服务是否符合安全标准。"])
    (supporting := [⟨art7p2, .relatedProvision, "第2款规定有权要求商品和服务符合保障人身、财产安全的要求。"⟩])

theorem art7_safety_rule_exact (f : Art7SafetyFacts) :
    art7SafetyRule.expected f =
      (f.consumptionScene.not.or (f.personalUnharmed.and f.propertyUnharmed), f.meetsSafetyReq) := rfl

theorem art7_p1_intact_established_iff (f : Art7SafetyFacts) :
    (art7SafetyRule.expected f).1 = .established ↔
      f.consumptionScene = .negated ∨
        (f.personalUnharmed = .established ∧ f.propertyUnharmed = .established) := by
  cases f with | mk s p q m => cases s <;> cases p <;> cases q <;> cases m <;> decide +kernel

theorem art7_p1_intact_negated_iff (f : Art7SafetyFacts) :
    (art7SafetyRule.expected f).1 = .negated ↔
      f.consumptionScene = .established ∧
        (f.personalUnharmed = .negated ∨ f.propertyUnharmed = .negated) := by
  cases f with | mk s p q m => cases s <;> cases p <;> cases q <;> cases m <;> decide +kernel

theorem art7_safety_req_established_iff (f : Art7SafetyFacts) :
    (art7SafetyRule.expected f).2 = .established ↔ f.meetsSafetyReq = .established := by
  cases f with | mk s p q m => cases s <;> cases p <;> cases q <;> cases m <;> decide +kernel

theorem art7_safety_req_negated_iff (f : Art7SafetyFacts) :
    (art7SafetyRule.expected f).2 = .negated ↔ f.meetsSafetyReq = .negated := by
  cases f with | mk s p q m => cases s <;> cases p <;> cases q <;> cases m <;> decide +kernel

theorem art7_boundary_cases :
    art7SafetyRule.expected ⟨.established, .established, .established, .undetermined⟩ =
      (.established, .undetermined) ∧
    art7SafetyRule.expected ⟨.established, .negated, .established, .established⟩ =
      (.negated, .established) ∧
    art7SafetyRule.expected ⟨.negated, .established, .established, .established⟩ =
      (.established, .established) ∧
    art7SafetyRule.expected ⟨.negated, .established, .established, .negated⟩ =
      (.established, .negated) ∧
    art7SafetyRule.expected ⟨.established, .negated, .undetermined, .established⟩ =
      (.negated, .established) := by
  decide


/-! ## 第8条规则模型：真实知情状态与明列信息范围成员判定 -/

@[legal_model] structure Art8TruthFacts where
  /-- 购买、使用商品或接受服务的消费关系是否成立。 -/
  consumerContext : FactStatus
  /-- 经营者告知的情况是否真实。 -/
  disclosureTruthful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8TrueInfoRule : LegalModel (Art8TruthFacts → FactStatus) :=
  LegalModel.literal art8p1
    "消费者享有知悉其购买、使用的商品或者接受的服务的真实情况的权利；本模型核在消费关系成立且经营者告知真实时真实知情状态是否达成。"
    "只判断真实知情事实状态；经营者是否负有具体告知义务及处罚另依其他条款核定。"
    (fun f => f.consumerContext.and f.disclosureTruthful)
    (externalFacts := ["消费关系是否成立、经营者告知内容是否真实。"])

@[legal_model] structure Art8InfoRequestFacts where
  /-- 是否属于商品场景（true 为商品，false 为服务，对应第2款「商品或者服务的不同情况」）。 -/
  isGoods : Bool
  /-- 消费者请求提供的信息项目（类型上不含第1款概括项）。 -/
  item : Art8ConsumerInfoItem
  /-- 对开放尾项「等有关情况」是否具备同类依据的外部核定。 -/
  otherRelevantSimilar : FactStatus
  deriving DecidableEq, Repr

/-- 按第8条第2款编码商品13项、服务3项与开放尾项的分类归属；开放尾项取外部同类核定三态。 -/
@[legal_model] def infoScopeMemberRule : LegalModel (Art8InfoRequestFacts → FactStatus) :=
  LegalModel.literal art8p2
    "第2款按商品或服务不同情况明列13项商品信息与3项服务信息并保留「等有关情况」尾项；本规则判定所请求项目是否属于当前商品或服务类别的法定明列请求范围（开放尾项取外部同类核定结果）。"
    "跨类明列项不属本类明列范围故判否定，是否另依开放尾项支持须由外部按同类性核定；开放尾项在外部未核定时保持待核。"
    (fun r =>
      match r.item with
      | .ciOtherRelevant => r.otherRelevantSimilar
      | .ciServiceContent | .ciServiceSpec | .ciServiceFee =>
          (match r.isGoods with
           | true => FactStatus.negated
           | false => FactStatus.established)
      | .ciPrice | .ciOrigin | .ciProducer | .ciPurpose | .ciPerformance | .ciSpec | .ciGrade
      | .ciMainIngredient | .ciProductionDate | .ciShelfLife | .ciInspectionCert | .ciManual
      | .ciAfterSales =>
          (match r.isGoods with
           | true => FactStatus.established
           | false => FactStatus.negated))
    (externalFacts := ["交易属于商品还是服务场景、开放尾项请求事项是否具有与明列项同类的依据。"])

theorem art8_true_info_rule_exact (f : Art8TruthFacts) :
    art8TrueInfoRule.expected f = f.consumerContext.and f.disclosureTruthful := rfl

theorem art8_true_info_iff (f : Art8TruthFacts) :
    art8TrueInfoRule.expected f = .established ↔
      f.consumerContext = .established ∧ f.disclosureTruthful = .established := by
  cases f with | mk c t => cases c <;> cases t <;> decide +kernel

theorem art8_true_info_negated_iff (f : Art8TruthFacts) :
    art8TrueInfoRule.expected f = .negated ↔
      f.consumerContext = .negated ∨ f.disclosureTruthful = .negated := by
  cases f with | mk c t => cases c <;> cases t <;> decide +kernel

theorem info_scope_goods_items_established (item : Art8ConsumerInfoItem) (o : FactStatus) :
    item ∈ ([.ciPrice, .ciOrigin, .ciProducer, .ciPurpose, .ciPerformance, .ciSpec, .ciGrade,
      .ciMainIngredient, .ciProductionDate, .ciShelfLife, .ciInspectionCert, .ciManual,
      .ciAfterSales] : List Art8ConsumerInfoItem) →
      infoScopeMemberRule.expected ⟨true, item, o⟩ = .established := by
  cases item <;> cases o <;> decide +kernel

theorem info_scope_service_items_established (item : Art8ConsumerInfoItem) (o : FactStatus) :
    item ∈ ([.ciServiceContent, .ciServiceSpec, .ciServiceFee] : List Art8ConsumerInfoItem) →
      infoScopeMemberRule.expected ⟨false, item, o⟩ = .established := by
  cases item <;> cases o <;> decide +kernel

theorem info_scope_cross_class_negated (item : Art8ConsumerInfoItem) (o : FactStatus) :
    (item ∈ ([.ciPrice, .ciOrigin, .ciProducer, .ciPurpose, .ciPerformance, .ciSpec, .ciGrade,
      .ciMainIngredient, .ciProductionDate, .ciShelfLife, .ciInspectionCert, .ciManual,
      .ciAfterSales] : List Art8ConsumerInfoItem) →
      infoScopeMemberRule.expected ⟨false, item, o⟩ = .negated) ∧
    (item ∈ ([.ciServiceContent, .ciServiceSpec, .ciServiceFee] : List Art8ConsumerInfoItem) →
      infoScopeMemberRule.expected ⟨true, item, o⟩ = .negated) := by
  cases item <;> cases o <;> decide +kernel

theorem info_scope_other_relevant_eq (o : FactStatus) :
    infoScopeMemberRule.expected ⟨true, .ciOtherRelevant, o⟩ = o ∧
      infoScopeMemberRule.expected ⟨false, .ciOtherRelevant, o⟩ = o := by
  cases o <;> decide +kernel

theorem info_scope_boundary_cases :
    infoScopeMemberRule.expected ⟨true, .ciPrice, .undetermined⟩ = .established ∧
    infoScopeMemberRule.expected ⟨false, .ciPrice, .established⟩ = .negated ∧
    infoScopeMemberRule.expected ⟨false, .ciServiceFee, .undetermined⟩ = .established ∧
    infoScopeMemberRule.expected ⟨true, .ciOtherRelevant, .undetermined⟩ = .undetermined := by
  decide

theorem art8_truth_boundary_cases :
    art8TrueInfoRule.expected ⟨.undetermined, .negated⟩ = .negated ∧
    art8TrueInfoRule.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide


/-! ## 第9条规则模型：有效自主选择的合取条件 -/

@[legal_model] structure Art9ChoiceFacts where
  /-- 是否由消费者自主作出决定。 -/
  freelyDecided : FactStatus
  /-- 经营者是否实施强迫或变相强迫指定。 -/
  operatorCoerced : FactStatus
  /-- 是否作出积极选定（选定经营者、商品品种或服务方式）。 -/
  affirmativeChoice : FactStatus
  /-- 是否作出消极决定（决定不购买任何一种商品、不接受任何一项服务）。 -/
  negativeChoice : FactStatus
  deriving DecidableEq, Repr

/-- 第2款自主选择由消费者自主作出且未受强迫时，积极选定或消极不购买/不接受任一自主决定均受保护，不以「限于经营者提供范围」为条件。 -/
@[legal_model] def art9AutonomousChoiceRule : LegalModel (Art9ChoiceFacts → FactStatus) :=
  LegalModel.literal art9p2
    "第2款自主决定购买或者不购买、接受或者不接受均为法定自主选择权能；模型核在消费者自主作出决定且未受经营者强迫时，积极选定或消极决定任一成立即构成自主选择实现。"
    "移除原文不存在的「限于经营者可选范围」限制；第1款概括自主权与第3款在自主选择时比较、鉴别和挑选的权利作为关联法源列入支撑，比较鉴别挑选行为是否发生由外部另行核定。"
    (fun f => f.freelyDecided.and (f.operatorCoerced.not.and (f.affirmativeChoice.or f.negativeChoice)))
    (supporting := [
      ⟨art9p1, .relatedProvision, "第1款概括规定消费者享有自主选择商品或者服务的权利。"⟩,
      ⟨art9p3, .relatedProvision, "第3款规定消费者在自主选择商品或者服务时有权进行比较、鉴别和挑选；本函数核第2款选择决定自由，不将比较鉴别行为本身设为选择决定的前提。"⟩])
    (externalFacts := ["是否由消费者自主决定、是否存在经营者强迫、是否作出积极选定、是否作出不购买或不接受的消极决定。"])

theorem art9_choice_exact (f : Art9ChoiceFacts) :
    art9AutonomousChoiceRule.expected f =
      f.freelyDecided.and (f.operatorCoerced.not.and (f.affirmativeChoice.or f.negativeChoice)) := rfl

theorem art9_choice_established_iff (f : Art9ChoiceFacts) :
    art9AutonomousChoiceRule.expected f = .established ↔
      f.freelyDecided = .established ∧ f.operatorCoerced = .negated ∧
        (f.affirmativeChoice = .established ∨ f.negativeChoice = .established) := by
  cases f with | mk fr co aff negc => cases fr <;> cases co <;> cases aff <;> cases negc <;> decide +kernel

theorem art9_choice_negated_iff (f : Art9ChoiceFacts) :
    art9AutonomousChoiceRule.expected f = .negated ↔
      f.freelyDecided = .negated ∨ f.operatorCoerced = .established ∨
        (f.affirmativeChoice = .negated ∧ f.negativeChoice = .negated) := by
  cases f with | mk fr co aff negc => cases fr <;> cases co <;> cases aff <;> cases negc <;> decide +kernel

theorem art9_choice_undetermined_iff (f : Art9ChoiceFacts) :
    art9AutonomousChoiceRule.expected f = .undetermined ↔
      f.freelyDecided ≠ .negated ∧ f.operatorCoerced ≠ .established ∧
        ¬(f.affirmativeChoice = .negated ∧ f.negativeChoice = .negated) ∧
        ¬(f.freelyDecided = .established ∧ f.operatorCoerced = .negated ∧
          (f.affirmativeChoice = .established ∨ f.negativeChoice = .established)) := by
  cases f with | mk fr co aff negc => cases fr <;> cases co <;> cases aff <;> cases negc <;> decide +kernel

theorem art9_choice_boundary_cases :
    art9AutonomousChoiceRule.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art9AutonomousChoiceRule.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art9AutonomousChoiceRule.expected ⟨.undetermined, .established, .established, .established⟩ = .negated ∧
    art9AutonomousChoiceRule.expected ⟨.undetermined, .negated, .established, .negated⟩ = .undetermined := by
  decide


/-! ## 第10条规则模型：明列公平交易条件满足度与未受强制状态 -/

@[legal_model] structure Art10FairFacts where
  /-- 商品或服务是否满足质量保障要求。 -/
  qualityOk : FactStatus
  /-- 价格是否合理。 -/
  priceReasonable : FactStatus
  /-- 计量是否正确。 -/
  measurementAccurate : FactStatus
  /-- 经营者是否实施强制交易行为。 -/
  forcedTransaction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10FairTradeRule : LegalModel (Art10FairFacts → FactStatus × FactStatus) :=
  LegalModel.literal art10p2
    "第2款明列质量保障、价格合理、计量正确等公平交易条件并赋予拒绝经营者强制交易行为的权利；分量一核三项点名条件满足状态，分量二核交易未受强制的状态。"
    "第2款句首「在购买商品或者接受服务时」的消费交易前提由外部核定；原文含「等公平交易条件」开放表述，分量一仅覆盖三项点名条件，其他未列明公平条件由外部另行核定；强制交易发生时消费者另依本条享有拒绝权。"
    (fun f => ((f.qualityOk.and f.priceReasonable).and f.measurementAccurate, f.forcedTransaction.not))
    (supporting := [⟨art10p1, .relatedProvision, "第1款概括规定消费者享有公平交易的权利。"⟩])
    (externalFacts := ["是否在购买商品或接受服务场景内、质量保障与价格合理及计量正确是否满足、是否存在强制交易及其他未列明公平条件。"])

theorem art10_fair_trade_exact (f : Art10FairFacts) :
    art10FairTradeRule.expected f =
      ((f.qualityOk.and f.priceReasonable).and f.measurementAccurate, f.forcedTransaction.not) := rfl

theorem art10_named_conditions_iff (f : Art10FairFacts) :
    (art10FairTradeRule.expected f).1 = .established ↔
      f.qualityOk = .established ∧ f.priceReasonable = .established ∧
        f.measurementAccurate = .established := by
  cases f with | mk q p m fc => cases q <;> cases p <;> cases m <;> cases fc <;> decide +kernel

theorem art10_named_conditions_negated_iff (f : Art10FairFacts) :
    (art10FairTradeRule.expected f).1 = .negated ↔
      f.qualityOk = .negated ∨ f.priceReasonable = .negated ∨
        f.measurementAccurate = .negated := by
  cases f with | mk q p m fc => cases q <;> cases p <;> cases m <;> cases fc <;> decide +kernel

theorem art10_unforced_state_iff (f : Art10FairFacts) :
    (art10FairTradeRule.expected f).2 = .established ↔
      f.forcedTransaction = .negated := by
  cases f with | mk q p m fc => cases q <;> cases p <;> cases m <;> cases fc <;> decide +kernel

theorem art10_unforced_state_negated_iff (f : Art10FairFacts) :
    (art10FairTradeRule.expected f).2 = .negated ↔
      f.forcedTransaction = .established := by
  cases f with | mk q p m fc => cases q <;> cases p <;> cases m <;> cases fc <;> decide +kernel

theorem art10_boundary_cases :
    art10FairTradeRule.expected ⟨.established, .negated, .undetermined, .negated⟩ =
      (.negated, .established) ∧
    art10FairTradeRule.expected ⟨.established, .established, .established, .established⟩ =
      (.established, .negated) ∧
    art10FairTradeRule.expected ⟨.undetermined, .established, .established, .negated⟩ =
      (.undetermined, .established) := by
  decide


/-! ## 第11条规则模型：人身或财产损害触发获得赔偿请求 -/

@[legal_model] structure Art11DamageFacts where
  /-- 是否因购买、使用商品或接受服务场景而致。 -/
  inConsumptionScope : FactStatus
  /-- 是否受到人身损害。 -/
  personalDamaged : FactStatus
  /-- 是否受到财产损害。 -/
  propertyDamaged : FactStatus
  deriving DecidableEq, Repr

/-- 原文「人身、财产损害」按择一理解：任一损害类型明确成立即满足损害要件（强克莱尼析取），再与消费致害范围合取。 -/
@[legal_model] def art11CompensationRule : LegalModel (Art11DamageFacts → FactStatus) :=
  LegalModel.literal art11p1
    "消费者因购买、使用商品或者接受服务受到人身或财产损害的，享有依法获得赔偿的权利；本模型判断赔偿请求要件是否触发。"
    "仅判断请求权要件的成立/否定/待定触发状态，不判断具体赔偿金额、责任竞合及最终胜诉结果。"
    (fun f => f.inConsumptionScope.and (f.personalDamaged.or f.propertyDamaged))
    (externalFacts := ["是否发生在购买使用商品或接受服务中、是否存在人身损害、是否存在财产损害及因果关系。"])

theorem art11_compensation_exact (f : Art11DamageFacts) :
    art11CompensationRule.expected f =
      f.inConsumptionScope.and (f.personalDamaged.or f.propertyDamaged) := rfl

theorem art11_compensation_established_iff (f : Art11DamageFacts) :
    art11CompensationRule.expected f = .established ↔
      f.inConsumptionScope = .established ∧
        (f.personalDamaged = .established ∨ f.propertyDamaged = .established) := by
  cases f with | mk s p q => cases s <;> cases p <;> cases q <;> decide +kernel

theorem art11_compensation_negated_iff (f : Art11DamageFacts) :
    art11CompensationRule.expected f = .negated ↔
      f.inConsumptionScope = .negated ∨
        (f.personalDamaged = .negated ∧ f.propertyDamaged = .negated) := by
  cases f with | mk s p q => cases s <;> cases p <;> cases q <;> decide +kernel

theorem art11_compensation_boundary_cases :
    art11CompensationRule.expected ⟨.established, .established, .undetermined⟩ = .established ∧
    art11CompensationRule.expected ⟨.established, .negated, .undetermined⟩ = .undetermined ∧
    art11CompensationRule.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art11CompensationRule.expected ⟨.negated, .established, .established⟩ = .negated := by
  decide


/-! ## 第12条规则模型：依法成立与消费者合法权益宗旨合取 -/

@[legal_model] structure Art12AssocFacts where
  /-- 是否满足依法成立社会组织的法定条件。 -/
  lawfulConditionsMet : FactStatus
  /-- 是否以维护消费者自身合法权益为宗旨。 -/
  forLegitimateConsumerRights : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12AssociationRule : LegalModel (Art12AssocFacts → FactStatus) :=
  LegalModel.literal art12p1
    "消费者享有依法成立维护自身合法权益的社会组织的权利；依法成立要件与维护自身合法权益宗旨须同时满足。"
    "只核第12条明列的两项条件结构，社会组织具体登记程序与法人资格另依社会团体登记法规核定。"
    (fun f => f.lawfulConditionsMet.and f.forLegitimateConsumerRights)
    (externalFacts := ["法定成立条件是否具备、设立宗旨是否在于维护消费者自身合法权益。"])

theorem art12_association_exact (f : Art12AssocFacts) :
    art12AssociationRule.expected f =
      f.lawfulConditionsMet.and f.forLegitimateConsumerRights := rfl

theorem art12_association_established_iff (f : Art12AssocFacts) :
    art12AssociationRule.expected f = .established ↔
      f.lawfulConditionsMet = .established ∧ f.forLegitimateConsumerRights = .established := by
  cases f with | mk l p => cases l <;> cases p <;> decide +kernel

theorem art12_association_negated_iff (f : Art12AssocFacts) :
    art12AssociationRule.expected f = .negated ↔
      f.lawfulConditionsMet = .negated ∨ f.forLegitimateConsumerRights = .negated := by
  cases f with | mk l p => cases l <;> cases p <;> decide +kernel

theorem art12_association_boundary_cases :
    art12AssociationRule.expected ⟨.negated, .undetermined⟩ = .negated ∧
    art12AssociationRule.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide


/-! ## 第13条规则模型：自我保护义务的知识技能面与使用意识面 -/

@[legal_model] structure Art13DutyFacts where
  /-- 是否努力掌握所需商品或服务的知识（模型核掌握状态）。 -/
  graspsKnowledge : FactStatus
  /-- 是否努力掌握所需商品或服务的使用技能（模型核掌握状态）。 -/
  hasUsageSkill : FactStatus
  /-- 涉及商品使用时是否正确使用商品。 -/
  usesProperly : FactStatus
  /-- 是否提高自我保护意识。 -/
  selfProtectionAware : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13SelfProtectionDutyRule : LegalModel (Art13DutyFacts → FactStatus × FactStatus) :=
  LegalModel.literal art13p2
    "第2款消费者自我保护义务包含努力掌握所需商品或服务的知识和使用技能、正确使用商品、提高自我保护意识；分量一核知识与技能掌握状态，分量二核正确使用商品与自我保护意识状态。"
    "本款为消费者自身义务，不与第1款获得知识的权利混同；正确使用商品对应原文「正确使用商品」，纯接受服务不涉及商品使用时该分量的适用边界由外部核定；两分量分别独立计算，整体合规须两分量均成立。"
    (fun f => (f.graspsKnowledge.and f.hasUsageSkill, f.usesProperly.and f.selfProtectionAware))
    (externalFacts := ["是否掌握商品知识、是否掌握使用技能、是否正确使用商品、是否具备自我保护意识。"])

theorem art13_duty_exact (f : Art13DutyFacts) :
    art13SelfProtectionDutyRule.expected f =
      (f.graspsKnowledge.and f.hasUsageSkill, f.usesProperly.and f.selfProtectionAware) := rfl

theorem art13_knowledge_skill_iff (f : Art13DutyFacts) :
    (art13SelfProtectionDutyRule.expected f).1 = .established ↔
      f.graspsKnowledge = .established ∧ f.hasUsageSkill = .established := by
  cases f with | mk k s u a => cases k <;> cases s <;> cases u <;> cases a <;> decide +kernel

theorem art13_knowledge_skill_negated_iff (f : Art13DutyFacts) :
    (art13SelfProtectionDutyRule.expected f).1 = .negated ↔
      f.graspsKnowledge = .negated ∨ f.hasUsageSkill = .negated := by
  cases f with | mk k s u a => cases k <;> cases s <;> cases u <;> cases a <;> decide +kernel

theorem art13_use_awareness_iff (f : Art13DutyFacts) :
    (art13SelfProtectionDutyRule.expected f).2 = .established ↔
      f.usesProperly = .established ∧ f.selfProtectionAware = .established := by
  cases f with | mk k s u a => cases k <;> cases s <;> cases u <;> cases a <;> decide +kernel

theorem art13_use_awareness_negated_iff (f : Art13DutyFacts) :
    (art13SelfProtectionDutyRule.expected f).2 = .negated ↔
      f.usesProperly = .negated ∨ f.selfProtectionAware = .negated := by
  cases f with | mk k s u a => cases k <;> cases s <;> cases u <;> cases a <;> decide +kernel

theorem art13_duty_boundary_cases :
    art13SelfProtectionDutyRule.expected ⟨.established, .undetermined, .negated, .established⟩ =
      (.undetermined, .negated) ∧
    art13SelfProtectionDutyRule.expected ⟨.established, .established, .established, .established⟩ =
      (.established, .established) := by
  decide


/-! ## 第14条规则模型：人格风俗尊重状态与消费场景信息保护状态 -/

@[legal_model] structure Art14DignityInfoFacts where
  /-- 购买、使用商品或接受服务的场景是否成立。 -/
  consumptionScene : FactStatus
  /-- 人格尊严是否得到尊重。 -/
  dignityRespected : FactStatus
  /-- 民族风俗习惯是否得到尊重。 -/
  customRespected : FactStatus
  /-- 个人信息是否依法得到保护。 -/
  personalInfoProtected : FactStatus
  deriving DecidableEq, Repr

/-- 第14条句首「在购买、使用商品和接受服务时」共同修饰两项并列权利，两分量以条件蕴含对称核该前提下的事实实现状态。 -/
@[legal_model] def art14DignityInfoRule : LegalModel (Art14DignityInfoFacts → FactStatus × FactStatus) :=
  LegalModel.literal art14p1
    "第14条并列人格尊严、民族风俗习惯得到尊重与个人信息依法受到保护两项权利，共同以「在购买、使用商品和接受服务时」为句首前提；两分量均以条件蕴含对称核该前提下两项权利的事实实现状态。"
    "消费场景前提明确不成立时两分量均按条件蕴含取值，不将场景不适用混同为权利未受尊重或未受保护；人格侵权或个人信息违法的具体责任认定另依相关条款与法律核定。"
    (fun f => (f.consumptionScene.not.or (f.dignityRespected.and f.customRespected), f.consumptionScene.not.or f.personalInfoProtected))
    (externalFacts := ["人格尊严是否受尊重、民族风俗习惯是否受尊重、购买使用商品或接受服务场景是否成立、个人信息是否依法受保护。"])

theorem art14_dignity_info_exact (f : Art14DignityInfoFacts) :
    art14DignityInfoRule.expected f =
      (f.consumptionScene.not.or (f.dignityRespected.and f.customRespected),
        f.consumptionScene.not.or f.personalInfoProtected) := rfl

theorem art14_dignity_custom_established_iff (f : Art14DignityInfoFacts) :
    (art14DignityInfoRule.expected f).1 = .established ↔
      f.consumptionScene = .negated ∨
        (f.dignityRespected = .established ∧ f.customRespected = .established) := by
  cases f with | mk s d c p => cases s <;> cases d <;> cases c <;> cases p <;> decide +kernel

theorem art14_dignity_custom_negated_iff (f : Art14DignityInfoFacts) :
    (art14DignityInfoRule.expected f).1 = .negated ↔
      f.consumptionScene = .established ∧
        (f.dignityRespected = .negated ∨ f.customRespected = .negated) := by
  cases f with | mk s d c p => cases s <;> cases d <;> cases c <;> cases p <;> decide +kernel

theorem art14_info_protected_established_iff (f : Art14DignityInfoFacts) :
    (art14DignityInfoRule.expected f).2 = .established ↔
      f.consumptionScene = .negated ∨ f.personalInfoProtected = .established := by
  cases f with | mk s d c p => cases s <;> cases d <;> cases c <;> cases p <;> decide +kernel

theorem art14_info_protected_negated_iff (f : Art14DignityInfoFacts) :
    (art14DignityInfoRule.expected f).2 = .negated ↔
      f.consumptionScene = .established ∧ f.personalInfoProtected = .negated := by
  cases f with | mk s d c p => cases s <;> cases d <;> cases c <;> cases p <;> decide +kernel

theorem art14_boundary_cases :
    art14DignityInfoRule.expected ⟨.established, .negated, .established, .established⟩ =
      (.negated, .established) ∧
    art14DignityInfoRule.expected ⟨.established, .established, .established, .negated⟩ =
      (.established, .negated) ∧
    art14DignityInfoRule.expected ⟨.negated, .established, .established, .established⟩ =
      (.established, .established) ∧
    art14DignityInfoRule.expected ⟨.established, .negated, .undetermined, .undetermined⟩ =
      (.negated, .undetermined) := by
  decide


/-! ## 第15条规则模型：任一法定检举控告对象触发与两类对象并存区分 -/

@[legal_model] structure Art15SupervisionFacts where
  /-- 是否存在侵害消费者权益的行为（不限行为人是否为经营者）。 -/
  rightsInfringement : FactStatus
  /-- 国家机关及其工作人员在保护消费者权益工作中是否存在违法失职行为。 -/
  officialMisconduct : FactStatus
  deriving DecidableEq, Repr

/-- 第1分量为对任一法定对象均可检举控告（强克莱尼析取），第2分量为两类对象是否并存（合取），二者在输入不同真值组合下严格区分。 -/
@[legal_model] def art15SupervisionRule : LegalModel (Art15SupervisionFacts → FactStatus × FactStatus) :=
  LegalModel.literal art15p2
    "第2款赋予消费者对侵害消费者权益的行为（不限行为人主体）以及国家机关及其工作人员在保护消费者权益工作中的违法失职行为进行检举控告的权利，并可对保护消费者权益工作提出批评建议；任一法定对象存在即可检举控告。"
    "分量一只判断两类法定检举控告对象是否存在可检举情形（第一类不限经营者），分量二记录两类对象是否同时并存；第2款后半句「对保护消费者权益工作提出批评、建议」是独立权能，不以存在侵权或违法失职为前提，具体管辖机关与处理结果另依程序规定核定。"
    (fun f => (f.rightsInfringement.or f.officialMisconduct, f.rightsInfringement.and f.officialMisconduct))
    (externalFacts := ["是否存在侵害消费者权益的行为（不限经营者或其他主体）、是否存在国家机关及其工作人员违法失职行为。"])

theorem art15_supervision_exact (f : Art15SupervisionFacts) :
    art15SupervisionRule.expected f =
      (f.rightsInfringement.or f.officialMisconduct, f.rightsInfringement.and f.officialMisconduct) := rfl

theorem art15_any_target_established_iff (f : Art15SupervisionFacts) :
    (art15SupervisionRule.expected f).1 = .established ↔
      f.rightsInfringement = .established ∨ f.officialMisconduct = .established := by
  cases f with | mk b o => cases b <;> cases o <;> decide +kernel

theorem art15_any_target_negated_iff (f : Art15SupervisionFacts) :
    (art15SupervisionRule.expected f).1 = .negated ↔
      f.rightsInfringement = .negated ∧ f.officialMisconduct = .negated := by
  cases f with | mk b o => cases b <;> cases o <;> decide +kernel

theorem art15_both_targets_established_iff (f : Art15SupervisionFacts) :
    (art15SupervisionRule.expected f).2 = .established ↔
      f.rightsInfringement = .established ∧ f.officialMisconduct = .established := by
  cases f with | mk b o => cases b <;> cases o <;> decide +kernel

theorem art15_both_targets_negated_iff (f : Art15SupervisionFacts) :
    (art15SupervisionRule.expected f).2 = .negated ↔
      f.rightsInfringement = .negated ∨ f.officialMisconduct = .negated := by
  cases f with | mk b o => cases b <;> cases o <;> decide +kernel

theorem art15_or_vs_and_boundary_cases :
    art15SupervisionRule.expected ⟨.established, .undetermined⟩ = (.established, .undetermined) ∧
    art15SupervisionRule.expected ⟨.negated, .negated⟩ = (.negated, .negated) ∧
    art15SupervisionRule.expected ⟨.established, .negated⟩ = (.established, .negated) := by
  decide


end CnLaw.Semantics.CivilCommercial.ConsumerProtection.ConsumerRightsChapter2


