import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第八章贪污贿赂罪之行贿、对有影响力的人行贿与介绍贿赂（第389、390、390条之一、392条）

版本：2023-12-29 第十四届全国人大常委会第七次会议《中华人民共和国刑法修正案（十二）》修正、
2024-03-01 施行现行有效文本（`cn_08_001`，版别 `"2024-03-01"`，与仓库固定语料镜像逐字一致），
并联合以下三件两高刑事司法解释逐字锚定定罪量刑门槛、程序时点与罪名转化规则：
- 《最高人民法院、最高人民检察院关于办理行贿刑事案件具体应用法律若干问题的解释》
  （`fashi_2012_22`，`"2013-01-01"` 施行，第7、12、13条）；
- 《最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释》
  （`fashi_2016_9`，`"2016-04-18"` 施行，第7、8、9、10、14条）；
- 《最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）》
  （`fashi_2026_graft_ii`，`"2026-05-01"` 施行，第3、17、20条）。

阅读与核验导航：
1. **共用自由刑阶梯、整月边界与附加财产刑**：统一刻画第390条、第390条之一及第392条涉及的五档自由刑幅度
   （`0..36`、`36..84`、`84..120`、`36..120`、`120..∞`/无期徒刑）及并处罚金、并处罚金或者没收财产两类附加刑；
2. **第389条行贿罪构成要件、`法释〔2012〕22号` 第12条“谋取不正当利益”与第3款被勒索未获不正当利益出罪**：
   涵盖第1款谋取不正当利益行贿（含违背公平公正原则谋取竞争优势）、第2款经济往来违规给付较大数额财物或回扣手续费，
   以及第3款“因被勒索给予国家工作人员以财物，没有获得不正当利益的，不是行贿”同第385、386条国家工作人员索贿从重的单方受贿非对称性；
3. **第390条《刑法修正案（十二）》三档量刑、`法释〔2016〕9号` 第7至9条数额阶梯、第2款七类法定从重情节、
   第3款刑事立案前主动交待二阶门禁及 `贪污贿赂解释（二）` 第20条用公共财物行贿并罚**：
   以整数“分”（`1` 元 = `100` 分）核验 `3万/1万+情节` 入罪、`100万/50万+第1至5项情节/100万损失` 升二档、
   `500万/250万+第1至5项情节/500万损失` 升三档（严格区分第7条第2款第1至5项与第6项经济损失在跨档折半上的不对称），
   完整映射第390条第2款七项从重处罚情形、第3款“被追诉前”（`刑事立案前`）主动交待从轻减轻与免除处罚二阶门槛，
   以及国家工作人员不以个人占有为目的用公共财物行贿同时构成渎职犯罪的数罪并罚；
4. **第390条之一对有影响力的人行贿罪与 `法释〔2016〕9号` 第10条第2、3款**：
   核验五类有影响力人员对象、自然人三档十年封顶（`≤36`、`36..84`、`84..120` 个月，无无期徒刑与没收财产）
   与单位20万元入罪单档三年封顶（`≤36` 个月）的法定刑上限差；
5. **第392条介绍贿赂罪与 `贪污贿赂解释（二）` 第3条双轨数额门槛、第17条五向定性分流**：
   核验介绍个人行贿 `10万/5万+4项情节` 与介绍单位行贿 `50万/25万+4项情节` 的五倍入罪门槛差、第392条第2款立案前交待直接解锁免罚与第390条第3款二阶门禁的对比，
   以及第17条单纯介绍贿赂、共同实施贿赂从一重处、国家工作人员不知情全额截留定第388条之一利用影响力受贿罪、部分截留构成两罪数罪并罚、虚构密切关系骗财定诈骗罪的完整分流。

模型边界：每次仅针对同一行为人与同一组行贿或撮合事实进行三值逻辑要件核验（`.established` / `.negated` / `.undetermined`）
及法定刑档位路由；罚金具体裁量数额、共同犯罪主从犯区分及第69条数罪并罚具体合并刑期由刑法总则与外部证据另核。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.BribeOfferingAndMediation
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取确证充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑合取为否定的充要引理"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定确证充要引理"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑否定为否定的充要引理"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "布尔转三值确证充要引理"]
private theorem ofBool_established_iff (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .established ↔ p := by
  by_cases hp : p <;> simp [hp, FactStatus.ofBool]

@[legal_auxiliary "布尔转三值否定充要引理"]
private theorem ofBool_negated_iff (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .negated ↔ ¬p := by
  by_cases hp : p <;> simp [hp, FactStatus.ofBool]

@[legal_auxiliary "三值列表存在确证判定：任一确证即确证，全否定即否定，否则未决"]
private def anyStatus : List FactStatus → FactStatus
  | [] => .negated
  | x :: xs => x.or (anyStatus xs)

@[legal_auxiliary "三值列表存在确证充要引理"]
private theorem anyStatus_eq_established_iff : ∀ (xs : List FactStatus),
    anyStatus xs = .established ↔ ∃ x ∈ xs, x = .established
  | [] => by simp [anyStatus]
  | x :: xs => by
    simp only [anyStatus, or_established_iff, List.mem_cons, exists_eq_or_imp]
    rw [anyStatus_eq_established_iff xs]

@[legal_auxiliary "三值列表全否定充要引理"]
private theorem anyStatus_eq_negated_iff : ∀ (xs : List FactStatus),
    anyStatus xs = .negated ↔ ∀ x ∈ xs, x = .negated
  | [] => by simp [anyStatus]
  | x :: xs => by
    simp only [anyStatus, FactStatus.or_eq_negated_iff, List.mem_cons, forall_eq_or_imp]
    rw [anyStatus_eq_negated_iff xs]

/-! ## 一、共用自由刑档位、整月上下限与财产刑配置（第390条、第390条之一、第392条） -/

/-- 第390条、第390条之一及第392条涉及的五档自由刑法定幅度。 -/
@[legal_model, legal_non_action] inductive BriberyCustodialTier where
  | upToThreeYearsOrDetention
  | threeToSevenYears
  | sevenToTenYears
  | threeToTenYears
  | tenYearsOrMoreOrLife
  deriving DecidableEq, Repr

@[legal_model] def briberyCustodialTiers : LegalModel (List BriberyCustodialTier) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 390 "1"
        "对犯行贿罪的，处三年以下有期徒刑或者拘役，并处罚金；因行贿谋取不正当利益，情节严重的，或者使国家利益遭受重大损失的，处三年以上十年以下有期徒刑，并处罚金；情节特别严重的，或者使国家利益遭受特别重大损失的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 390 1) "1"
        "为谋取不正当利益，向国家工作人员的近亲属或者其他与该国家工作人员关系密切的人，或者向离职的国家工作人员或者其近亲属以及其他与其关系密切的人行贿的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，或者使国家利益遭受重大损失的，处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，或者使国家利益遭受特别重大损失的，处七年以上十年以下有期徒刑，并处罚金。",
        .relatedProvision, "第390条之一第1款设三年以下、三至七年、七至十年三档自由刑。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 392 "1"
        "向国家工作人员介绍贿赂，情节严重的，处三年以下有期徒刑或者拘役，并处罚金。",
        .relatedProvision, "第392条第1款介绍贿赂罪单一自由刑档位为三年以下有期徒刑或者拘役。"⟩]
     methods := [.literal, .systematic]
     conclusion := "行贿、对有影响力的人行贿及介绍贿赂共涉及三年以下（或拘役）、三至七年、七至十年、三至十年、十年以上或无期徒刑五档主刑。"
     scopeNote := "仅表达分则条文主刑区间；单罪有期徒刑上限十五年及拘役起刑期另受刑法总则第42、45条约束。" },
   [.upToThreeYearsOrDetention,
    .threeToSevenYears,
    .sevenToTenYears,
    .threeToTenYears,
    .tenYearsOrMoreOrLife]⟩

@[legal_model] def briberyCustodialTierTerms :
    LegalModel.EnumerationMapping briberyCustodialTiers :=
  { entries := [
      ("处三年以下有期徒刑或者拘役", [.upToThreeYearsOrDetention]),
      ("处三年以上七年以下有期徒刑", [.threeToSevenYears]),
      ("处七年以上十年以下有期徒刑", [.sevenToTenYears]),
      ("处三年以上十年以下有期徒刑", [.threeToTenYears]),
      ("处十年以上有期徒刑或者无期徒刑", [.tenYearsOrMoreOrLife])] }

/-- 第390条、第390条之一及第392条规定的两类附加财产刑配置。 -/
@[legal_model, legal_non_action] inductive BriberyPropertyPenalty where
  | mandatoryConcurrentFine
  | concurrentFineOrConfiscation
  deriving DecidableEq, Repr

@[legal_model] def briberyPropertyPenalties : LegalModel (List BriberyPropertyPenalty) :=
  ⟨{ source := briberyCustodialTiers.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 390 1) "1"
        "为谋取不正当利益，向国家工作人员的近亲属或者其他与该国家工作人员关系密切的人，或者向离职的国家工作人员或者其近亲属以及其他与其关系密切的人行贿的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，或者使国家利益遭受重大损失的，处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，或者使国家利益遭受特别重大损失的，处七年以上十年以下有期徒刑，并处罚金。",
        .relatedProvision, "第390条之一各档均并处罚金，不设没收财产。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 392 "1"
        "向国家工作人员介绍贿赂，情节严重的，处三年以下有期徒刑或者拘役，并处罚金。",
        .relatedProvision, "第392条第1款并处罚金。"⟩]
     methods := [.literal]
     conclusion := "行贿及关联撮合犯罪的附加财产刑分为必并处罚金与并处罚金或者没收财产两类，无单处罚金配置。"
     scopeNote := "罚金具体裁量幅度另依《法释〔2016〕9号》第19条第2款（十万元以上犯罪数额二倍以下）核定。" },
   [.mandatoryConcurrentFine, .concurrentFineOrConfiscation]⟩

@[legal_model] def briberyPropertyPenaltyTerms :
    LegalModel.EnumerationMapping briberyPropertyPenalties :=
  { entries := [
      ("并处罚金", [.mandatoryConcurrentFine]),
      ("并处罚金或者没收财产", [.concurrentFineOrConfiscation])] }

/-- 各自由刑档位对应的整月数下限与可选分则整月数上限（`none` 表示分则无具体月数上限，且该档允许无期徒刑）。 -/
@[legal_model] def briberyTermMonthBounds :
    LegalModel (BriberyCustodialTier → Nat × Option Nat) :=
  ⟨{ source := briberyCustodialTiers.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 390 1) "1"
        "为谋取不正当利益，向国家工作人员的近亲属或者其他与该国家工作人员关系密切的人，或者向离职的国家工作人员或者其近亲属以及其他与其关系密切的人行贿的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，或者使国家利益遭受重大损失的，处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，或者使国家利益遭受特别重大损失的，处七年以上十年以下有期徒刑，并处罚金。",
        .relatedProvision, "第390条之一第1款三至七年（36..84月）与七至十年（84..120月）边界。"⟩]
     methods := [.literal]
     conclusion := "三年、七年、十年分别折算为36、84、120个整月；依刑法第99条，以上、以下均含本数。"
     scopeNote := "仅校验分则条文定期自由刑整月边界；无期徒刑许可性由 `briberyTierAllowsLife` 独立给出。"
     assumptions := ["1年折算为12个整月；三年以下或拘役档以0至36个月兼容短期拘役及免除主刑外的短期自由刑下界。"] },
   fun
   | .upToThreeYearsOrDetention => (0, some 36)
   | .threeToSevenYears => (36, some 84)
   | .sevenToTenYears => (84, some 120)
   | .threeToTenYears => (36, some 120)
   | .tenYearsOrMoreOrLife => (120, none)⟩

/-- 核对给定定期自由刑整月数是否落在对应主刑档位幅度内。 -/
@[legal_model] def briberyMonthsWithinTier :
    LegalModel (BriberyCustodialTier → Nat → Bool) :=
  ⟨{ source := briberyCustodialTiers.reading.source
     methods := [.literal]
     conclusion := "定期刑整月数须不低于该档下限，且在该档设有分则上限时不超过该上限。"
     scopeNote := "无期徒刑适用另由 `briberyTierAllowsLife` 判定。" },
   fun tier months =>
     let bounds := briberyTermMonthBounds.expected tier
     match bounds.2 with
     | some hi => decide (bounds.1 ≤ months ∧ months ≤ hi)
     | none => decide (bounds.1 ≤ months)⟩

/-- 各自由刑档位是否允许判处无期徒刑（本模块所涉罪名均无死刑配置）。 -/
@[legal_model] def briberyTierAllowsLife :
    LegalModel (BriberyCustodialTier → Bool) :=
  ⟨{ source := briberyCustodialTiers.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 390 1) "1"
        "为谋取不正当利益，向国家工作人员的近亲属或者其他与该国家工作人员关系密切的人，或者向离职的国家工作人员或者其近亲属以及其他与其关系密切的人行贿的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，或者使国家利益遭受重大损失的，处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，或者使国家利益遭受特别重大损失的，处七年以上十年以下有期徒刑，并处罚金。",
        .relatedProvision, "第390条之一最高档封顶十年有期徒刑，不含无期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "唯有第390条第1款第三档允许判处无期徒刑；第390条之一与第392条全部档位均排除无期徒刑。"
     scopeNote := "行贿及介绍贿赂犯罪法定最高刑均为无期徒刑以下，不含死刑。" },
   fun
   | .upToThreeYearsOrDetention => false
   | .threeToSevenYears => false
   | .sevenToTenYears => false
   | .threeToTenYears => false
   | .tenYearsOrMoreOrLife => true⟩

/-- 法定刑幅度组合：责任人自由刑档位、附加财产刑方式及是否同时对单位判处罚金。 -/
@[legal_model] structure BriberySentenceBand where
  custodial : BriberyCustodialTier
  propertyPenalty : BriberyPropertyPenalty
  unitFineRequired : Bool
  deriving DecidableEq, Repr

theorem briberyCustodialBounds_and_life_edges :
    briberyTermMonthBounds.expected .upToThreeYearsOrDetention = (0, some 36) ∧
    briberyTermMonthBounds.expected .threeToSevenYears = (36, some 84) ∧
    briberyTermMonthBounds.expected .sevenToTenYears = (84, some 120) ∧
    briberyTermMonthBounds.expected .threeToTenYears = (36, some 120) ∧
    briberyTermMonthBounds.expected .tenYearsOrMoreOrLife = (120, none) ∧
    briberyMonthsWithinTier.expected .upToThreeYearsOrDetention 0 = true ∧
    briberyMonthsWithinTier.expected .upToThreeYearsOrDetention 36 = true ∧
    briberyMonthsWithinTier.expected .upToThreeYearsOrDetention 37 = false ∧
    briberyMonthsWithinTier.expected .threeToSevenYears 35 = false ∧
    briberyMonthsWithinTier.expected .threeToSevenYears 36 = true ∧
    briberyMonthsWithinTier.expected .threeToSevenYears 84 = true ∧
    briberyMonthsWithinTier.expected .threeToSevenYears 85 = false ∧
    briberyMonthsWithinTier.expected .sevenToTenYears 83 = false ∧
    briberyMonthsWithinTier.expected .sevenToTenYears 84 = true ∧
    briberyMonthsWithinTier.expected .sevenToTenYears 120 = true ∧
    briberyMonthsWithinTier.expected .sevenToTenYears 121 = false ∧
    briberyMonthsWithinTier.expected .threeToTenYears 35 = false ∧
    briberyMonthsWithinTier.expected .threeToTenYears 36 = true ∧
    briberyMonthsWithinTier.expected .threeToTenYears 120 = true ∧
    briberyMonthsWithinTier.expected .threeToTenYears 121 = false ∧
    briberyMonthsWithinTier.expected .tenYearsOrMoreOrLife 119 = false ∧
    briberyMonthsWithinTier.expected .tenYearsOrMoreOrLife 120 = true ∧
    briberyTierAllowsLife.expected .upToThreeYearsOrDetention = false ∧
    briberyTierAllowsLife.expected .threeToSevenYears = false ∧
    briberyTierAllowsLife.expected .sevenToTenYears = false ∧
    briberyTierAllowsLife.expected .threeToTenYears = false ∧
    briberyTierAllowsLife.expected .tenYearsOrMoreOrLife = true := by
  decide

theorem briberyMonthsWithinTier_iff (tier : BriberyCustodialTier) (months : Nat) :
    briberyMonthsWithinTier.expected tier months = true ↔
      (briberyTermMonthBounds.expected tier).1 ≤ months ∧
      match (briberyTermMonthBounds.expected tier).2 with
      | some hi => months ≤ hi
      | none => True := by
  cases tier <;>
    dsimp only [briberyMonthsWithinTier, briberyTermMonthBounds] <;>
    simp

/-! ## 二、第389条行贿罪构成要件、`法释〔2012〕22号` 第12条“谋取不正当利益”与第3款被勒索出罪 -/

/-- `法释〔2012〕22号` 第12条第1、2款界定的三类“谋取不正当利益”认定依据。 -/
@[legal_model, legal_non_action] inductive IllegitimateBenefitGround where
  | benefitViolatesLawOrPolicy
  | requestsOfficialViolationForHelp
  | unfairCompetitiveAdvantage
  deriving DecidableEq, Repr

@[legal_model] def illegitimateBenefitGrounds :
    LegalModel (List IllegitimateBenefitGround) :=
  ⟨{ source := ⟨⟨.pending "fashi_2012_22" "最高人民法院、最高人民检察院关于办理行贿刑事案件具体应用法律若干问题的解释",
        "2013-01-01", 12, "1"⟩,
        "行贿犯罪中的“谋取不正当利益”，是指行贿人谋取的利益违反法律、法规、规章、政策规定，或者要求国家工作人员违反法律、法规、规章、政策、行业规范的规定，为自己提供帮助或者方便条件。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2012_22" "最高人民法院、最高人民检察院关于办理行贿刑事案件具体应用法律若干问题的解释",
          "2013-01-01", 12, "2"⟩,
        "违背公平、公正原则，在经济、组织人事管理等活动中，谋取竞争优势的，应当认定为“谋取不正当利益”。"⟩,
        .authoritativeInterpretation, "第2款将违背公平公正原则在经济、组织人事管理等活动中谋取竞争优势纳入谋取不正当利益。"⟩]
     methods := [.literal, .systematic]
     conclusion := "谋取不正当利益涵盖实体利益违法违规违策、要求国家工作人员违反规范提供帮助便利、以及违背公平公正原则谋取竞争优势三类路径。"
     scopeNote := "任一路径成立即满足行贿犯罪中的主观谋取不正当利益要件。" },
   [.benefitViolatesLawOrPolicy,
    .requestsOfficialViolationForHelp,
    .unfairCompetitiveAdvantage]⟩

@[legal_model] def illegitimateBenefitGroundTerms :
    LegalModel.EnumerationMapping illegitimateBenefitGrounds :=
  { entries := [
      ("谋取的利益违反法律、法规、规章、政策规定", [.benefitViolatesLawOrPolicy]),
      ("为自己提供帮助或者方便条件", [.requestsOfficialViolationForHelp]),
      ("违背公平、公正原则，在经济、组织人事管理等活动中，谋取竞争优势",
       [.unfairCompetitiveAdvantage])] }

/-- “谋取不正当利益”三类路径的事实记录。 -/
@[legal_model] structure IllegitimateBenefitFacts where
  ground : IllegitimateBenefitGround → FactStatus

/-- `法释〔2012〕22号` 第12条“谋取不正当利益”综合判定规则。 -/
@[legal_model] def qualifiesSeekingIllegitimateBenefit :
    LegalModel (IllegitimateBenefitFacts → FactStatus) :=
  ⟨{ source := illegitimateBenefitGrounds.reading.source
     supporting := illegitimateBenefitGrounds.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "三类法定不正当利益形态任一确证即成立谋取不正当利益；三者均否定方否定。"
     scopeNote := "商业招投标、政府采购或人事招录中即便标的本身合法，违背公平公正原则谋取竞争优势仍认定为谋取不正当利益。"
     externalFacts := ["所谋利益是否违反法规政策、是否要求公职人员违规提供便利、是否在经济或组织人事活动中违背公平公正谋取竞争优势。"] },
   fun b =>
     anyStatus [
       b.ground .benefitViolatesLawOrPolicy,
       b.ground .requestsOfficialViolationForHelp,
       b.ground .unfairCompetitiveAdvantage]⟩

/-- 第389条第1、2款规定的三类行贿与以行贿论处客观行为形态。 -/
@[legal_model, legal_non_action] inductive Art389BribeModality where
  | para1_givePropertyForIllegitimateBenefit
  | para2_economicDealingsLargeAmountViolatingStateRules
  | para2_kickbackOrCommissionViolatingStateRules
  deriving DecidableEq, Repr

@[legal_model] def art389BribeModalities : LegalModel (List Art389BribeModality) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 389 "1"
        "为谋取不正当利益，给予国家工作人员以财物的，是行贿罪。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 389 "2"
        "在经济往来中，违反国家规定，给予国家工作人员以财物，数额较大的，或者违反国家规定，给予国家工作人员以各种名义的回扣、手续费的，以行贿论处。",
        .relatedProvision, "第389条第2款经济往来违规给付较大数额财物及给付回扣、手续费以行贿论处。"⟩]
     methods := [.literal]
     conclusion := "第389条涵盖为谋取不正当利益给付财物、经济往来违反国家规定给付财物数额较大、违反国家规定给付各种名义回扣手续费三类行贿形态。"
     scopeNote := "是否排除行贿定性仍须联读第389条第3款被勒索且未获不正当利益出罪条款。" },
   [.para1_givePropertyForIllegitimateBenefit,
    .para2_economicDealingsLargeAmountViolatingStateRules,
    .para2_kickbackOrCommissionViolatingStateRules]⟩

@[legal_model] def art389BribeModalityTerms :
    LegalModel.EnumerationMapping art389BribeModalities :=
  { entries := [
      ("为谋取不正当利益，给予国家工作人员以财物", [.para1_givePropertyForIllegitimateBenefit]),
      ("在经济往来中，违反国家规定，给予国家工作人员以财物，数额较大",
       [.para2_economicDealingsLargeAmountViolatingStateRules]),
      ("违反国家规定，给予国家工作人员以各种名义的回扣、手续费",
       [.para2_kickbackOrCommissionViolatingStateRules])] }

/-- 第389条第1至3款行贿行为定性核验事实（金额单位：整数“分”，`1` 元 = `100` 分）。 -/
@[legal_model] structure Art389ActiveBriberyFacts where
  givesPropertyToStateFunctionary : FactStatus
  benefitFacts : IllegitimateBenefitFacts
  inEconomicDealingsViolatingStateRegs : FactStatus
  isKickbackOrCommission : FactStatus
  amountFen : Nat
  wasExtortedByOfficial : FactStatus
  obtainedIllegitimateBenefit : FactStatus

/-- 第389条第3款被勒索行贿人安全港（出罪）规则：“因被勒索给予国家工作人员以财物，没有获得不正当利益的，不是行贿。” -/
@[legal_model] def art389ExtortedSafeHarbor :
    LegalModel (Art389ActiveBriberyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 389 "3"
        "因被勒索给予国家工作人员以财物，没有获得不正当利益的，不是行贿。"
     supporting := [
       ⟨art389BribeModalities.reading.source, .relatedProvision, "满足本款条件时直接阻却第389条第1、2款行贿定性。"⟩]
     methods := [.literal, .purposive]
     conclusion := "给予国家工作人员财物系因被勒索，且实际没有获得不正当利益的，法定排除行贿定性；若实际获得了不正当利益，则不能适用本款出罪。"
     scopeNote := "本款仅免除被勒索给付人一侧的行贿罪责，不免除勒索财物国家工作人员一侧的索贿罪责。"
     externalFacts := ["是否给予国家工作人员财物、是否因被国家工作人员勒索而给付、给付人是否实际获得不正当利益。"] },
   fun f =>
     FactStatus.all [
       f.givesPropertyToStateFunctionary,
       f.wasExtortedByOfficial,
       f.obtainedIllegitimateBenefit.not]⟩

/-- 第389条第1至3款行贿行为本体成立判定（第2款“数额较大”对齐《法释〔2016〕9号》第7条第1款三万元即 `3_000_000` 分基准）。 -/
@[legal_model] def art389ActiveBriberyConduct :
    LegalModel (Art389ActiveBriberyFacts → FactStatus) :=
  ⟨{ source := art389BribeModalities.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 389 "2"
        "在经济往来中，违反国家规定，给予国家工作人员以财物，数额较大的，或者违反国家规定，给予国家工作人员以各种名义的回扣、手续费的，以行贿论处。",
        .relatedProvision, "经济往来违规给付较大数额财物或回扣、手续费以行贿论处。"⟩,
       ⟨art389ExtortedSafeHarbor.reading.source, .relatedProvision, "排除因被勒索给付且未获得不正当利益的情形。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 7, "1"⟩,
        "为谋取不正当利益，向国家工作人员行贿，数额在三万元以上的，应当依照刑法第三百九十条的规定以行贿罪追究刑事责任。"⟩,
        .authoritativeInterpretation, "行贿一般追诉数额基准为三万元（3,000,000分）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "向国家工作人员给予财物、满足第1款谋取不正当利益或第2款经济往来较大数额（3万元以上）/回扣手续费之一，且不属于被勒索未获不正当利益的，成立第389条行贿行为。"
     scopeNote := "此处核验第389条行贿行为定性；是否达到第390条具体刑事追诉数额及量刑档位由 `evaluateArt390Ladder` 进一步核定。"
     assumptions := ["第389条第2款前段经济往来违规给付财物的“数额较大”对齐三万元（3_000_000分）。"]
     externalFacts := ["给予国家工作人员财物事实、不正当利益诉求、经济往来违规及回扣手续费性质、被勒索与实际获利事实。"] },
   fun f =>
     let para1 := qualifiesSeekingIllegitimateBenefit.expected f.benefitFacts
     let para2Large :=
       f.inEconomicDealingsViolatingStateRegs.and
         (FactStatus.ofBool (decide (3_000_000 ≤ f.amountFen)))
     let para2Kickback :=
       f.inEconomicDealingsViolatingStateRegs.and f.isKickbackOrCommission
     let notExcludedByExtortion :=
       (f.wasExtortedByOfficial.and f.obtainedIllegitimateBenefit.not).not
     FactStatus.all [
       f.givesPropertyToStateFunctionary,
       anyStatus [para1, para2Large, para2Kickback],
       notExcludedByExtortion]⟩

/-- 勒索方（国家工作人员）一侧的第385条第1款、第386条索贿受贿从重核验事实，用于刻画单方受贿非对称关系。 -/
@[legal_model] structure OfficialSolicitationFacts where
  isStateFunctionary : FactStatus
  usedOfficeConvenience : FactStatus
  extortedOrSolicitedProperty : FactStatus
  soughtBenefitForGiver : FactStatus
  meetsBriberyEntryThreshold : FactStatus

/-- 第385条第1款与第386条：国家工作人员利用职务便利索取他人财物的，不以“为他人谋取利益”为要件即构成受贿罪且从重处罚。 -/
@[legal_model] def officialSolicitationAggravatedLiability :
    LegalModel (OfficialSolicitationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 385 "1"
        "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 386 "1"
        "对犯受贿罪的，根据受贿所得数额及情节，依照本法第三百八十三条的规定处罚。索贿的从重处罚。",
        .relatedProvision, "索贿成立受贿罪的，依法从重处罚。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国家工作人员利用职务上的便利索取他人财物并达受贿追诉标准的，不问是否为给付人谋取利益，均成立索贿型受贿罪并从重处罚。"
     scopeNote := "专供与第389条第3款被勒索给付人出罪规则对照，验证对向行为中的单方受贿（索贿）非对称结构。"
     externalFacts := ["国家工作人员身份、利用职务便利索取财物事实及受贿追诉标准满足情况。"] },
   fun o =>
     FactStatus.all [
       o.isStateFunctionary,
       o.usedOfficeConvenience,
       o.extortedOrSolicitedProperty,
       o.meetsBriberyEntryThreshold]⟩

theorem seekingIllegitimateBenefit_iff_and_competitiveAdvantage (b : IllegitimateBenefitFacts) :
    (qualifiesSeekingIllegitimateBenefit.expected b = .established ↔
      b.ground .benefitViolatesLawOrPolicy = .established ∨
      b.ground .requestsOfficialViolationForHelp = .established ∨
      b.ground .unfairCompetitiveAdvantage = .established) ∧
    qualifiesSeekingIllegitimateBenefit.expected
      ⟨fun
        | .unfairCompetitiveAdvantage => .established
        | _ => .negated⟩ = .established ∧
    qualifiesSeekingIllegitimateBenefit.expected ⟨fun _ => .negated⟩ = .negated ∧
    qualifiesSeekingIllegitimateBenefit.expected
      ⟨fun
        | .unfairCompetitiveAdvantage => .undetermined
        | _ => .negated⟩ = .undetermined := by
  refine ⟨?_, by decide, by decide, by decide⟩
  simp [qualifiesSeekingIllegitimateBenefit, anyStatus, or_established_iff]

theorem art389ExtortedSafeHarbor_iff (f : Art389ActiveBriberyFacts) :
    art389ExtortedSafeHarbor.expected f = .established ↔
      f.givesPropertyToStateFunctionary = .established ∧
      f.wasExtortedByOfficial = .established ∧
      f.obtainedIllegitimateBenefit = .negated := by
  simp [art389ExtortedSafeHarbor, FactStatus.all, FactStatus.and_eq_established_iff,
    not_established_iff]

theorem art389ActiveBribery_iff (f : Art389ActiveBriberyFacts) :
    art389ActiveBriberyConduct.expected f = .established ↔
      f.givesPropertyToStateFunctionary = .established ∧
      (qualifiesSeekingIllegitimateBenefit.expected f.benefitFacts = .established ∨
       (f.inEconomicDealingsViolatingStateRegs = .established ∧ 3_000_000 ≤ f.amountFen) ∨
       (f.inEconomicDealingsViolatingStateRegs = .established ∧ f.isKickbackOrCommission = .established)) ∧
      (f.wasExtortedByOfficial = .negated ∨ f.obtainedIllegitimateBenefit = .established) := by
  unfold art389ActiveBriberyConduct
  dsimp only
  have hdeMorgan :
      (f.wasExtortedByOfficial.and f.obtainedIllegitimateBenefit.not).not = .established ↔
        (f.wasExtortedByOfficial = .negated ∨ f.obtainedIllegitimateBenefit = .established) := by
    cases f.wasExtortedByOfficial <;> cases f.obtainedIllegitimateBenefit <;> decide
  simp [FactStatus.all, FactStatus.and_eq_established_iff, anyStatus, or_established_iff,
    ofBool_established_iff, hdeMorgan]

theorem art389UnilateralExtortion_asymmetry_and_fen_boundaries :
    let compAdv : IllegitimateBenefitFacts :=
      ⟨fun | .unfairCompetitiveAdvantage => .established | _ => .negated⟩
    let noBenefit : IllegitimateBenefitFacts := ⟨fun _ => .negated⟩
    -- 1. 单方受贿非对称：公职人员索贿5万元（不替对方谋利），给付人被勒索且未获不正当利益 → 官员索贿从重成立，给付人安全港成立、行贿否定
    let officialSide : OfficialSolicitationFacts :=
      ⟨.established, .established, .established, .negated, .established⟩
    let extortedNoGain : Art389ActiveBriberyFacts :=
      ⟨.established, compAdv, .negated, .negated, 5_000_000, .established, .negated⟩
    -- 2. 被勒索但实际获得了不正当利益 → 第389条第3款安全港失效，给付人仍成立行贿
    let extortedWithGain : Art389ActiveBriberyFacts :=
      { extortedNoGain with obtainedIllegitimateBenefit := .established }
    -- 3. 第389条第2款经济往来违规给付一般财物±1分边界（29,999.99元 vs 30,000.00元）与违规回扣手续费形态
    let econProperty (fen : Nat) : Art389ActiveBriberyFacts :=
      ⟨.established, noBenefit, .established, .negated, fen, .negated, .negated⟩
    let econKickback : Art389ActiveBriberyFacts :=
      ⟨.established, noBenefit, .established, .established, 1_000_000, .negated, .negated⟩
    officialSolicitationAggravatedLiability.expected officialSide = .established ∧
    art389ExtortedSafeHarbor.expected extortedNoGain = .established ∧
    art389ActiveBriberyConduct.expected extortedNoGain = .negated ∧
    art389ExtortedSafeHarbor.expected extortedWithGain = .negated ∧
    art389ActiveBriberyConduct.expected extortedWithGain = .established ∧
    art389ActiveBriberyConduct.expected (econProperty 2_999_999) = .negated ∧
    art389ActiveBriberyConduct.expected (econProperty 3_000_000) = .established ∧
    art389ActiveBriberyConduct.expected econKickback = .established := by
  decide

/-! ## 三、第390条《刑法修正案（十二）》量刑阶梯、七项法定从重、立案前交待二阶门禁与 `解释（二）` 第20条公物行贿并罚 -/

/-- `法释〔2016〕9号` 第7条第2款第（一）至（六）项：将行贿罪入罪起点由3万元降至1万元的六类特殊情形。 -/
@[legal_model, legal_non_action] inductive Art7BriberyPlot where
  | item1_bribeThreeOrMore
  | item2_useIllegalGains
  | item3_seekPromotionOrAdjustment
  | item4_foodDrugSafetyEnvIllegalActivity
  | item5_judicialOfficialAffectJustice
  | item6_economicLoss500kTo1m
  deriving DecidableEq, Repr

@[legal_model] def art7BriberyEntryPlots : LegalModel (List Art7BriberyPlot) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
        "2016-04-18", 7, "2"⟩,
        "行贿数额在一万元以上不满三万元，具有下列情形之一的，应当依照刑法第三百九十条的规定以行贿罪追究刑事责任："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 7, "2.1"⟩,
        "（一）向三人以上行贿的；"⟩, .authoritativeInterpretation, "第1项向三人以上行贿。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 7, "2.2"⟩,
        "（二）将违法所得用于行贿的；"⟩, .authoritativeInterpretation, "第2项将违法所得用于行贿。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 7, "2.3"⟩,
        "（三）通过行贿谋取职务提拔、调整的；"⟩, .authoritativeInterpretation, "第3项通过行贿谋取职务提拔、调整。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 7, "2.4"⟩,
        "（四）向负有食品、药品、安全生产、环境保护等监督管理职责的国家工作人员行贿，实施非法活动的；"⟩,
        .authoritativeInterpretation, "第4项向民生安全监管国家工作人员行贿实施非法活动。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 7, "2.5"⟩,
        "（五）向司法工作人员行贿，影响司法公正的；"⟩, .authoritativeInterpretation, "第5项向司法工作人员行贿影响司法公正。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 7, "2.6"⟩,
        "（六）造成经济损失数额在五十万元以上不满一百万元的。"⟩,
        .authoritativeInterpretation, "第6项造成50万元以上不满100万元经济损失（仅降低入罪门槛，不参与第8、9条第1款第2项50%折半升档）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "六项情形均将行贿入罪门槛降至1万元；但唯有第1至5项可在50万元、250万元时触发跨档升入情节严重与情节特别严重。"
     scopeNote := "第6项经济损失若达100万元、500万元以上，另直接依第8条第2款、第9条第2款认定使国家利益遭受重大或特别重大损失。" },
   [.item1_bribeThreeOrMore,
    .item2_useIllegalGains,
    .item3_seekPromotionOrAdjustment,
    .item4_foodDrugSafetyEnvIllegalActivity,
    .item5_judicialOfficialAffectJustice,
    .item6_economicLoss500kTo1m]⟩

@[legal_model] def art7BriberyEntryPlotTerms :
    LegalModel.EnumerationMapping art7BriberyEntryPlots :=
  { entries := [
      ("向三人以上行贿", [.item1_bribeThreeOrMore]),
      ("将违法所得用于行贿", [.item2_useIllegalGains]),
      ("通过行贿谋取职务提拔、调整", [.item3_seekPromotionOrAdjustment]),
      ("食品、药品、安全生产、环境保护等监督管理职责",
       [.item4_foodDrugSafetyEnvIllegalActivity]),
      ("向司法工作人员行贿，影响司法公正", [.item5_judicialOfficialAffectJustice]),
      ("造成经济损失数额在五十万元以上不满一百万元", [.item6_economicLoss500kTo1m])] }

/-- 第390条第1款三档罪重情节阶梯。 -/
@[legal_model, legal_non_action] inductive Art390SeverityTier where
  | basic
  | seriousOrMajorLoss
  | especiallySeriousOrEspeciallyMajorLoss
  deriving DecidableEq, Repr

@[legal_model] def art390SeverityTiers : LegalModel (List Art390SeverityTier) :=
  ⟨{ source := briberyCustodialTiers.reading.source
     methods := [.literal]
     conclusion := "第390条第1款分设基本犯（三年以下）、情节严重或使国家利益遭受重大损失（三至十年）、情节特别严重或使国家利益遭受特别重大损失（十年以上或无期）三档。"
     scopeNote := "经《刑法修正案（十二）》修正后，第一档已由旧法五年以下调整为三年以下有期徒刑或者拘役，并处罚金。" },
   [.basic, .seriousOrMajorLoss, .especiallySeriousOrEspeciallyMajorLoss]⟩

@[legal_model] def art390SeverityTierTerms :
    LegalModel.EnumerationMapping art390SeverityTiers :=
  { entries := [
      ("对犯行贿罪的，处三年以下有期徒刑或者拘役", [.basic]),
      ("情节严重的，或者使国家利益遭受重大损失", [.seriousOrMajorLoss]),
      ("情节特别严重的，或者使国家利益遭受特别重大损失", [.especiallySeriousOrEspeciallyMajorLoss])] }

/-- `法释〔2016〕9号` 第7至9条共用行贿数额与情节输入（同时供第390条及第10条第2款准用的第390条之一第1款调用）。 -/
@[legal_model] structure BribeQuantumInputs where
  bribeFen : Nat
  recipientCount : Nat
  economicLossFen : Nat
  plot : Art7BriberyPlot → FactStatus
  otherSerious : FactStatus
  otherEspeciallySerious : FactStatus

/-- `法释〔2016〕9号` 第7、8、9条三档数额、损失与情节共用核算器（非 `LegalModel` 包装的共用规则）：
严格区分第7条第2款第1至5项（参与50万、250万元折半升档）与第6项（仅在1万元以上触发入罪）。 -/
@[legal_model] def evaluateBribeQuantum (q : BribeQuantumInputs) :
    FactStatus × Option Art390SeverityTier :=
  let hasItem1To5 :=
    anyStatus [
      (q.plot .item1_bribeThreeOrMore).or (FactStatus.ofBool (decide (3 ≤ q.recipientCount))),
      q.plot .item2_useIllegalGains,
      q.plot .item3_seekPromotionOrAdjustment,
      q.plot .item4_foodDrugSafetyEnvIllegalActivity,
      q.plot .item5_judicialOfficialAffectJustice]
  let hasItem6OrLoss500k :=
    (q.plot .item6_economicLoss500kTo1m).or
      (FactStatus.ofBool (decide (50_000_000 ≤ q.economicLossFen)))
  let meetsEntry :=
    (FactStatus.ofBool (decide (3_000_000 ≤ q.bribeFen))).or
      ((FactStatus.ofBool (decide (1_000_000 ≤ q.bribeFen))).and
        (hasItem1To5.or hasItem6OrLoss500k))
  let meetsSerious :=
    anyStatus [
      FactStatus.ofBool (decide (100_000_000 ≤ q.bribeFen)),
      (FactStatus.ofBool (decide (50_000_000 ≤ q.bribeFen))).and hasItem1To5,
      FactStatus.ofBool (decide (100_000_000 ≤ q.economicLossFen)),
      q.otherSerious]
  let meetsEsp :=
    anyStatus [
      FactStatus.ofBool (decide (500_000_000 ≤ q.bribeFen)),
      (FactStatus.ofBool (decide (250_000_000 ≤ q.bribeFen))).and hasItem1To5,
      FactStatus.ofBool (decide (500_000_000 ≤ q.economicLossFen)),
      q.otherEspeciallySerious]
  if meetsEntry = .established then
    if meetsEsp = .established then
      (.established, some .especiallySeriousOrEspeciallyMajorLoss)
    else if meetsSerious = .established then
      (.established, some .seriousOrMajorLoss)
    else
      (.established, some .basic)
  else
    (meetsEntry, none)

/-- 第390条行贿罪定罪量刑综合事实记录。 -/
@[legal_model] structure Art390BriberyFacts where
  bribeConduct : Art389ActiveBriberyFacts
  recipientCount : Nat
  economicLossFen : Nat
  plot : Art7BriberyPlot → FactStatus
  otherSerious : FactStatus
  otherEspeciallySerious : FactStatus

/-- 第390条第1款结合第389条及 `法释〔2016〕9号` 第7、8、9条的行贿罪定罪与三档量刑判定。 -/
@[legal_model] def evaluateArt390Ladder :
    LegalModel (Art390BriberyFacts → FactStatus × Option Art390SeverityTier) :=
  ⟨{ source := briberyCustodialTiers.reading.source
     supporting := [
       ⟨art389BribeModalities.reading.source, .relatedProvision, "须先满足第389条行贿行为本体要件（且未被第3款排除）。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 7, "1"⟩,
        "为谋取不正当利益，向国家工作人员行贿，数额在三万元以上的，应当依照刑法第三百九十条的规定以行贿罪追究刑事责任。"⟩,
        .authoritativeInterpretation, "一般入罪数额起点为3万元（3,000,000分）。"⟩,
       ⟨art7BriberyEntryPlots.reading.source, .authoritativeInterpretation, "具备六类情形之一时入罪数额起点降至1万元（1,000,000分）。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 8, "1"⟩,
        "犯行贿罪，具有下列情形之一的，应当认定为刑法第三百九十条第一款规定的“情节严重”：\n\n（一）行贿数额在一百万元以上不满五百万元的；\n\n（二）行贿数额在五十万元以上不满一百万元，并具有本解释第七条第二款第一项至第五项规定的情形之一的；\n\n（三）其他严重的情节。"⟩,
        .authoritativeInterpretation, "情节严重标准为100万元，或50万元加第7条第2款第1至5项之一。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 8, "2"⟩,
        "为谋取不正当利益，向国家工作人员行贿，造成经济损失数额在一百万元以上不满五百万元的，应当认定为刑法第三百九十条第一款规定的“使国家利益遭受重大损失”。"⟩,
        .authoritativeInterpretation, "造成直接经济损失100万元以上认定为使国家利益遭受重大损失。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 9, "1"⟩,
        "犯行贿罪，具有下列情形之一的，应当认定为刑法第三百九十条第一款规定的“情节特别严重”：\n\n（一）行贿数额在五百万元以上的；\n\n（二）行贿数额在二百五十万元以上不满五百万元，并具有本解释第七条第二款第一项至第五项规定的情形之一的；\n\n（三）其他特别严重的情节。"⟩,
        .authoritativeInterpretation, "情节特别严重标准为500万元，或250万元加第7条第2款第1至5项之一。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 9, "2"⟩,
        "为谋取不正当利益，向国家工作人员行贿，造成经济损失数额在五百万元以上的，应当认定为刑法第三百九十条第一款规定的“使国家利益遭受特别重大损失”。"⟩,
        .authoritativeInterpretation, "造成经济损失500万元以上认定为使国家利益遭受特别重大损失。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第389条行贿行为成立且达第7条追诉标准的，按第8、9条数额、经济损失及情节分入基本档、严重/重大损失档、特别严重/特别重大损失档。"
     scopeNote := "多次行贿未经处理的依《法释〔2012〕22号》第5条按累计数额传入 `amountFen`。"
     assumptions := ["1万元=1_000_000分，3万元=3_000_000分，50万元=50_000_000分，100万元=100_000_000分，250万元=250_000_000分，500万元=500_000_000分。"]
     externalFacts := ["行贿行为要件、累计数额、行贿对象人数、造成的经济损失数额及特殊加重情节。"] },
   fun f =>
     let conductOk := art389ActiveBriberyConduct.expected f.bribeConduct
     let quantum := evaluateBribeQuantum
       ⟨f.bribeConduct.amountFen, f.recipientCount, f.economicLossFen,
        f.plot, f.otherSerious, f.otherEspeciallySerious⟩
     let convicted := conductOk.and quantum.1
     if convicted = .established then
       (.established, quantum.2)
     else
       (convicted, none)⟩

/-- 第390条第1款三档对应的主刑与附加财产刑法定组合。 -/
@[legal_model] def art390SentenceBand :
    LegalModel (Art390SeverityTier → BriberySentenceBand) :=
  ⟨{ source := briberyCustodialTiers.reading.source
     methods := [.literal]
     conclusion := "第一档处三年以下有期徒刑或拘役并处罚金；第二档处三至十年有期徒刑并处罚金；第三档处十年以上有期徒刑或无期徒刑，并处罚金或者没收财产。"
     scopeNote := "自然人行贿无单位双罚金项，故 `unitFineRequired = false`。" },
   fun
   | .basic => ⟨.upToThreeYearsOrDetention, .mandatoryConcurrentFine, false⟩
   | .seriousOrMajorLoss => ⟨.threeToTenYears, .mandatoryConcurrentFine, false⟩
   | .especiallySeriousOrEspeciallyMajorLoss =>
       ⟨.tenYearsOrMoreOrLife, .concurrentFineOrConfiscation, false⟩⟩

/-- 第390条第2款（《刑法修正案（十二）》新增）七类法定从重处罚情形。 -/
@[legal_model, legal_non_action] inductive Art390HeavyPunishmentFactor where
  | item1_repeatedOrMultipleRecipients
  | item2_stateFunctionaryBriber
  | item3_keyNationalProject
  | item4_promotionOrRankAdjustment
  | item5_supervisionEnforcementJudicialTarget
  | item6_keyLivelihoodSectorIllegalActivity
  | item7_usingIllegalGains
  deriving DecidableEq, Repr

@[legal_model] def art390HeavyPunishmentFactors :
    LegalModel (List Art390HeavyPunishmentFactor) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 390 "2" "有下列情形之一的，从重处罚："
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 390 "2.1" "（一）多次行贿或者向多人行贿的；",
        .relatedProvision, "第390条第2款第1项多次行贿或者向多人行贿。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 390 "2.2" "（二）国家工作人员行贿的；",
        .relatedProvision, "第390条第2款第2项国家工作人员行贿。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 390 "2.3" "（三）在国家重点工程、重大项目中行贿的；",
        .relatedProvision, "第390条第2款第3项在国家重点工程、重大项目中行贿。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 390 "2.4" "（四）为谋取职务、职级晋升、调整行贿的；",
        .relatedProvision, "第390条第2款第4项为谋取职务、职级晋升、调整行贿。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 390 "2.5" "（五）对监察、行政执法、司法工作人员行贿的；",
        .relatedProvision, "第390条第2款第5项对监察、行政执法、司法工作人员行贿。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 390 "2.6"
        "（六）在生态环境、财政金融、安全生产、食品药品、防灾救灾、社会保障、教育、医疗等领域行贿，实施违法犯罪活动的；",
        .relatedProvision, "第390条第2款第6项在生态、金融、安全、食药、救灾、社保、教育、医疗等领域行贿实施违法犯罪活动。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 390 "2.7" "（七）将违法所得用于行贿的。",
        .relatedProvision, "第390条第2款第7项将违法所得用于行贿。"⟩]
     methods := [.literal]
     conclusion := "《刑法修正案（十二）》于第390条第2款明列七类重点惩治行贿情形，具备其一即依法从重处罚。"
     scopeNote := "从重处罚系在第390条第1款对应法定刑幅度内从重裁量，以构成行贿罪为前提。" },
   [.item1_repeatedOrMultipleRecipients,
    .item2_stateFunctionaryBriber,
    .item3_keyNationalProject,
    .item4_promotionOrRankAdjustment,
    .item5_supervisionEnforcementJudicialTarget,
    .item6_keyLivelihoodSectorIllegalActivity,
    .item7_usingIllegalGains]⟩

@[legal_model] def art390HeavyPunishmentFactorTerms :
    LegalModel.EnumerationMapping art390HeavyPunishmentFactors :=
  { entries := [
      ("多次行贿或者向多人行贿", [.item1_repeatedOrMultipleRecipients]),
      ("国家工作人员行贿", [.item2_stateFunctionaryBriber]),
      ("在国家重点工程、重大项目中行贿", [.item3_keyNationalProject]),
      ("为谋取职务、职级晋升、调整行贿", [.item4_promotionOrRankAdjustment]),
      ("对监察、行政执法、司法工作人员行贿", [.item5_supervisionEnforcementJudicialTarget]),
      ("防灾救灾、社会保障、教育、医疗等领域行贿，实施违法犯罪活动",
       [.item6_keyLivelihoodSectorIllegalActivity]),
      ("将违法所得用于行贿", [.item7_usingIllegalGains])] }

/-- 第390条第2款法定从重处罚触发判定：以行贿罪成立为前提，且七项法定情形至少一项确证。 -/
@[legal_model] def art390HeavyPunishmentApplies :
    LegalModel (Art390BriberyFacts → (Art390HeavyPunishmentFactor → FactStatus) → FactStatus) :=
  ⟨{ source := art390HeavyPunishmentFactors.reading.source
     supporting := art390HeavyPunishmentFactors.reading.supporting ++
       [⟨briberyCustodialTiers.reading.source, .relatedProvision, "从重处罚依附于第1款行贿罪成立及对应量刑档位。"⟩]
     methods := [.literal, .systematic]
     conclusion := "行贿罪定罪成立且具备第390条第2款七项情形之一的，应当在对应法定刑幅度内从重处罚。"
     scopeNote := "未构成行贿罪时不触发刑罚从重。"
     externalFacts := ["行贿罪构成事实及第390条第2款七项从重情形核定状态。"] },
   fun f heavy =>
     (evaluateArt390Ladder.expected f).1.and
       (anyStatus [
         heavy .item1_repeatedOrMultipleRecipients,
         heavy .item2_stateFunctionaryBriber,
         heavy .item3_keyNationalProject,
         heavy .item4_promotionOrRankAdjustment,
         heavy .item5_supervisionEnforcementJudicialTarget,
         heavy .item6_keyLivelihoodSectorIllegalActivity,
         heavy .item7_usingIllegalGains])⟩

/-- 第390条第3款后段解锁“可以减轻或者免除处罚”的三类二阶法定事由。 -/
@[legal_model, legal_non_action] inductive Art390ExemptionTrigger where
  | minorCrime
  | keyRoleInBreakthroughOrMajorCase
  | majorMeritoriousService
  deriving DecidableEq, Repr

@[legal_model] def art390ExemptionTriggers : LegalModel (List Art390ExemptionTrigger) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 390 "3"
        "行贿人在被追诉前主动交待行贿行为的，可以从轻或者减轻处罚。其中，犯罪较轻的，对调查突破、侦破重大案件起关键作用的，或者有重大立功表现的，可以减轻或者免除处罚。"
     methods := [.literal]
     conclusion := "唯有在被追诉前主动交待基础上进一步具备犯罪较轻、对调查突破/侦破重大案件起关键作用、或有重大立功表现三者之一的，方可免除处罚。"
     scopeNote := "《法释〔2016〕9号》第14条对“犯罪较轻”“重大案件”“对侦破重大案件起关键作用”给出具体量化与行为界定。" },
   [.minorCrime, .keyRoleInBreakthroughOrMajorCase, .majorMeritoriousService]⟩

@[legal_model] def art390ExemptionTriggerTerms :
    LegalModel.EnumerationMapping art390ExemptionTriggers :=
  { entries := [
      ("犯罪较轻", [.minorCrime]),
      ("对调查突破、侦破重大案件起关键作用", [.keyRoleInBreakthroughOrMajorCase]),
      ("有重大立功表现", [.majorMeritoriousService])] }

/-- 第390条第3款两阶从宽处遇等级。 -/
@[legal_model, legal_non_action] inductive Art390ConfessionLeniency where
  | leniencyOrMitigation
  | mitigationOrExemption
  deriving DecidableEq, Repr

@[legal_model] def art390ConfessionLeniencyTiers :
    LegalModel (List Art390ConfessionLeniency) :=
  ⟨{ source := art390ExemptionTriggers.reading.source
     methods := [.literal]
     conclusion := "第390条第3款区分一般被追诉前主动交待（可以从轻或者减轻处罚）与叠加特殊事由（可以减轻或者免除处罚）两阶。"
     scopeNote := "仅具备第一阶条件时不得直接援引本款免除处罚。" },
   [.leniencyOrMitigation, .mitigationOrExemption]⟩

@[legal_model] def art390ConfessionLeniencyTierTerms :
    LegalModel.EnumerationMapping art390ConfessionLeniencyTiers :=
  { entries := [
      ("可以从轻或者减轻处罚", [.leniencyOrMitigation]),
      ("可以减轻或者免除处罚", [.mitigationOrExemption])] }

/-- `法释〔2012〕22号` 第13条“被追诉前”（刑事立案前）程序时点核验事实。 -/
@[legal_model] structure PreFilingTimingFacts where
  beforeCriminalCaseFiling : FactStatus

/-- `法释〔2012〕22号` 第13条：“被追诉前”是指办案机关对行贿行为刑事立案前。 -/
@[legal_model] def qualifiesPreProsecutionBeforeFiling :
    LegalModel (PreFilingTimingFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2012_22" "最高人民法院、最高人民检察院关于办理行贿刑事案件具体应用法律若干问题的解释",
        "2013-01-01", 13, "1"⟩,
        "刑法第三百九十条第二款规定的“被追诉前”，是指检察机关对行贿人的行贿行为刑事立案前。"⟩
     supporting := [
       ⟨art390ExemptionTriggers.reading.source, .relatedProvision,
        "《刑法修正案（十二）》增设第2款从重条款后，原第390条第2款顺延为现行第390条第3款。"⟩]
     methods := [.literal, .systematic]
     conclusion := "“被追诉前”以对行贿人的行贿行为刑事立案前为法定程序截点；刑事立案后如实供述的不属于被追诉前主动交待。"
     scopeNote := "刑事立案后如实供述罪行的，另依《法释〔2012〕22号》第8条及刑法第67条第3款坦白规则处理。"
     externalFacts := ["主动交待行贿或介绍贿赂行为是否发生在该行为被刑事立案之前。"] },
   fun t => t.beforeCriminalCaseFiling⟩

/-- `法释〔2016〕9号` 第14条第1、2款“犯罪较轻”（可能判处3年即36个月以下）与“重大案件”（已经或可能判处10年即120个月以上或省部/全国较大影响）核验输入。 -/
@[legal_model] structure MinorAndMajorCaseFacts where
  possibleBriberSentenceMonths : Nat
  targetCasePossibleMonths : Nat
  provincialOrNationalMajorImpact : FactStatus

/-- `法释〔2016〕9号` 第14条第1、2款量化界定：返回 `(是否属于犯罪较轻, 被揭破案件是否属于重大案件)`。 -/
@[legal_model] def qualifiesMinorCrimeAndMajorCase :
    LegalModel (MinorAndMajorCaseFacts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
        "2016-04-18", 14, "1"⟩,
        "根据行贿犯罪的事实、情节，可能被判处三年有期徒刑以下刑罚的，可以认定为刑法第三百九十条第二款规定的“犯罪较轻”。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 14, "2"⟩,
        "根据犯罪的事实、情节，已经或者可能被判处十年有期徒刑以上刑罚的，或者案件在本省、自治区、直辖市或者全国范围内有较大影响的，可以认定为刑法第三百九十条第二款规定的“重大案件”。"⟩,
        .authoritativeInterpretation, "重大案件以10年（120个月）以上有期徒刑或省级以上较大影响为认定基准。"⟩,
       ⟨art390ExemptionTriggers.reading.source, .relatedProvision, "对应现行刑法第390条第3款后段二阶从宽事由。"⟩]
     methods := [.literal, .systematic]
     conclusion := "可能判处36个月以下刑罚的满足犯罪较轻基准；所涉受贿等案件可能或已经判处120个月以上刑罚或具省级/全国较大影响的满足重大案件基准。"
     scopeNote := "对侦破重大案件起关键作用的四类具体协助情形另结合第14条第3款核定。"
     assumptions := ["三年有期徒刑=36个月，十年有期徒刑=120个月。"]
     externalFacts := ["行贿人可能判处刑期整月数、关联案件可能或已判刑期整月数及案件影响范围。"] },
   fun m =>
     let isMinor := FactStatus.ofBool (decide (m.possibleBriberSentenceMonths ≤ 36))
     let isMajor :=
       (FactStatus.ofBool (decide (120 ≤ m.targetCasePossibleMonths))).or
         m.provincialOrNationalMajorImpact
     (isMinor, isMajor)⟩

/-- 第390条第3款结合 `法释〔2012〕22号` 第7、13条及 `法释〔2016〕9号` 第14条的立案前主动交待核验事实。 -/
@[legal_model] structure Art390ConfessionFacts where
  timing : PreFilingTimingFacts
  voluntarilyConfessedBribery : FactStatus
  minorCrime : FactStatus
  keyRoleInBreakthroughOrMajorCase : FactStatus
  majorMeritoriousService : FactStatus

/-- 第390条第3款二阶从宽门禁判定：
刑事立案前主动交待解锁第一阶（从轻或减轻），唯有同时具备三项二阶事由之一方升入第二阶（减轻或免除处罚）。 -/
@[legal_model] def evaluateArt390PreFilingConfession :
    LegalModel (Art390ConfessionFacts → FactStatus × Option Art390ConfessionLeniency) :=
  ⟨{ source := art390ExemptionTriggers.reading.source
     supporting := [
       ⟨qualifiesPreProsecutionBeforeFiling.reading.source, .authoritativeInterpretation,
        "被追诉前界定为刑事立案前。"⟩,
       ⟨⟨⟨.pending "fashi_2012_22" "最高人民法院、最高人民检察院关于办理行贿刑事案件具体应用法律若干问题的解释",
          "2013-01-01", 7, "1"⟩,
        "因行贿人在被追诉前主动交待行贿行为而破获相关受贿案件的，对行贿人不适用刑法第六十八条关于立功的规定，依照刑法第三百九十条第二款的规定，可以减轻或者免除处罚。"⟩,
        .authoritativeInterpretation, "因立案前交待本案行贿破获相关受贿案的，适用本款特别从宽而不重复适用第68条一般立功。"⟩,
       ⟨qualifiesMinorCrimeAndMajorCase.reading.source, .authoritativeInterpretation,
        "犯罪较轻与重大案件量化参照第14条。"⟩]
     methods := [.literal, .systematic]
     conclusion := "刑事立案前主动交待行贿行为的，至少解锁从轻或减轻处罚；叠加犯罪较轻、对调查突破/侦破重大案件起关键作用、或重大立功之一的，解锁减轻或免除处罚。"
     scopeNote := "若具备第390条第3款情形，依《法释〔2012〕22号》第10条第2款不受该条第1款一般不适用缓刑和免予刑事处罚的限制。"
     externalFacts := ["刑事立案前时点、主动交待事实及三项二阶从宽事由核定状态。"] },
   fun c =>
     let gate := (qualifiesPreProsecutionBeforeFiling.expected c.timing).and
       c.voluntarilyConfessedBribery
     let secondTier :=
       anyStatus [
         c.minorCrime,
         c.keyRoleInBreakthroughOrMajorCase,
         c.majorMeritoriousService]
     if gate = .established then
       match secondTier with
       | .established => (.established, some .mitigationOrExemption)
       | .negated => (.established, some .leniencyOrMitigation)
       | .undetermined => (.undetermined, none)
     else
       (gate, none)⟩

/-- `贪污贿赂解释（二）`（2026-05-01）第20条国家工作人员不以个人占有为目的用公共财物行贿的两类处断结果。 -/
@[legal_model, legal_non_action] inductive PublicPropertyBriberyDisposition where
  | singleBriberyCrime
  | cumulativeBriberyAndMisconduct
  deriving DecidableEq, Repr

@[legal_model] def publicPropertyBriberyDispositions :
    LegalModel (List PublicPropertyBriberyDisposition) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 20, "1"⟩,
        "国家工作人员不以个人占有为目的，利用职务上的便利，用公共财物向他人行贿，同时构成行贿罪和渎职犯罪的，数罪并罚。"⟩
     methods := [.literal, .systematic]
     conclusion := "国家工作人员不以个人占有为目的利用职务便利以公共财物行贿的，仅构成行贿罪时按行贿罪一罪（并触发第390条第2款第2项从重）论处；同时构成渎职犯罪的实行数罪并罚。"
     scopeNote := "若具有个人非法占有目的，则超出本条“不以个人占有为目的”前提，应另依第382条贪污罪等评价。" },
   [.singleBriberyCrime, .cumulativeBriberyAndMisconduct]⟩

@[legal_model] def publicPropertyBriberyDispositionTerms :
    LegalModel.EnumerationMapping publicPropertyBriberyDispositions :=
  { entries := [
      ("行贿罪", [.singleBriberyCrime]),
      ("同时构成行贿罪和渎职犯罪的，数罪并罚", [.cumulativeBriberyAndMisconduct])] }

/-- `贪污贿赂解释（二）` 第20条核验事实记录。 -/
@[legal_model] structure PublicPropertyBriberyFacts where
  isStateFunctionary : FactStatus
  personalAppropriationPurpose : FactStatus
  usesOfficeConvenience : FactStatus
  usesPublicPropertyToBribe : FactStatus
  constitutesArt390Bribery : FactStatus
  constitutesMisconductInOfficeCrime : FactStatus

/-- `贪污贿赂解释（二）`（2026-05-01）第20条定性分流规则。 -/
@[legal_model] def evaluatePublicPropertyBribery :
    LegalModel (PublicPropertyBriberyFacts → FactStatus × Option PublicPropertyBriberyDisposition) :=
  ⟨{ source := publicPropertyBriberyDispositions.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 390 "2.2" "（二）国家工作人员行贿的；",
        .relatedProvision, "国家工作人员构成行贿罪的同时符合第390条第2款第2项从重处罚情形。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国家工作人员不以个人占有为目的、利用职务便利用公共财物向他人行贿构成行贿罪的，按是否同时构成渎职犯罪分流为一罪或数罪并罚；具个人占有目的的排除适用本条。"
     scopeNote := "数罪并罚的具体合并刑期另依刑法总则第69条核定。"
     externalFacts := ["国家工作人员身份、是否具有个人占有目的、利用职务便利动用公共财物事实、行贿罪与渎职犯罪构成状态。"] },
   fun p =>
     let baseOk :=
       FactStatus.all [
         p.isStateFunctionary,
         p.personalAppropriationPurpose.not,
         p.usesOfficeConvenience,
         p.usesPublicPropertyToBribe,
         p.constitutesArt390Bribery]
     if baseOk = .established then
       match p.constitutesMisconductInOfficeCrime with
       | .established => (.established, some .cumulativeBriberyAndMisconduct)
       | .negated => (.established, some .singleBriberyCrime)
       | .undetermined => (.undetermined, none)
     else
       (baseOk, none)⟩

-- 共用行贿数额与情节核算器的三档充要刻画引理
private theorem evaluateBribeQuantum_iff (q : BribeQuantumInputs) :
    let has1To5 :=
      (q.plot .item1_bribeThreeOrMore = .established ∨ 3 ≤ q.recipientCount) ∨
      q.plot .item2_useIllegalGains = .established ∨
      q.plot .item3_seekPromotionOrAdjustment = .established ∨
      q.plot .item4_foodDrugSafetyEnvIllegalActivity = .established ∨
      q.plot .item5_judicialOfficialAffectJustice = .established
    let qEntry :=
      3_000_000 ≤ q.bribeFen ∨
      (1_000_000 ≤ q.bribeFen ∧
       (has1To5 ∨ q.plot .item6_economicLoss500kTo1m = .established ∨ 50_000_000 ≤ q.economicLossFen))
    let seriousOk :=
      100_000_000 ≤ q.bribeFen ∨
      (50_000_000 ≤ q.bribeFen ∧ has1To5) ∨
      100_000_000 ≤ q.economicLossFen ∨
      q.otherSerious = .established
    let espOk :=
      500_000_000 ≤ q.bribeFen ∨
      (250_000_000 ≤ q.bribeFen ∧ has1To5) ∨
      500_000_000 ≤ q.economicLossFen ∨
      q.otherEspeciallySerious = .established
    ((evaluateBribeQuantum q).1 = .established ↔ qEntry) ∧
    (evaluateBribeQuantum q = (.established, some .especiallySeriousOrEspeciallyMajorLoss) ↔
      qEntry ∧ espOk) ∧
    (evaluateBribeQuantum q = (.established, some .seriousOrMajorLoss) ↔
      qEntry ∧ seriousOk ∧ ¬espOk) ∧
    (evaluateBribeQuantum q = (.established, some .basic) ↔
      qEntry ∧ ¬seriousOk ∧ ¬espOk) := by
  dsimp only
  unfold evaluateBribeQuantum
  dsimp only
  have h15 :
      anyStatus [
        (q.plot .item1_bribeThreeOrMore).or (FactStatus.ofBool (decide (3 ≤ q.recipientCount))),
        q.plot .item2_useIllegalGains,
        q.plot .item3_seekPromotionOrAdjustment,
        q.plot .item4_foodDrugSafetyEnvIllegalActivity,
        q.plot .item5_judicialOfficialAffectJustice] = .established ↔
      ((q.plot .item1_bribeThreeOrMore = .established ∨ 3 ≤ q.recipientCount) ∨
       q.plot .item2_useIllegalGains = .established ∨
       q.plot .item3_seekPromotionOrAdjustment = .established ∨
       q.plot .item4_foodDrugSafetyEnvIllegalActivity = .established ∨
       q.plot .item5_judicialOfficialAffectJustice = .established) := by
    simp [anyStatus, or_established_iff, ofBool_established_iff]
  have hentry :
      ((FactStatus.ofBool (decide (3_000_000 ≤ q.bribeFen))).or
        ((FactStatus.ofBool (decide (1_000_000 ≤ q.bribeFen))).and
          ((anyStatus [
              (q.plot .item1_bribeThreeOrMore).or (FactStatus.ofBool (decide (3 ≤ q.recipientCount))),
              q.plot .item2_useIllegalGains,
              q.plot .item3_seekPromotionOrAdjustment,
              q.plot .item4_foodDrugSafetyEnvIllegalActivity,
              q.plot .item5_judicialOfficialAffectJustice]).or
            ((q.plot .item6_economicLoss500kTo1m).or
              (FactStatus.ofBool (decide (50_000_000 ≤ q.economicLossFen))))))) = .established ↔
      (3_000_000 ≤ q.bribeFen ∨
       (1_000_000 ≤ q.bribeFen ∧
        (((q.plot .item1_bribeThreeOrMore = .established ∨ 3 ≤ q.recipientCount) ∨
          q.plot .item2_useIllegalGains = .established ∨
          q.plot .item3_seekPromotionOrAdjustment = .established ∨
          q.plot .item4_foodDrugSafetyEnvIllegalActivity = .established ∨
          q.plot .item5_judicialOfficialAffectJustice = .established) ∨
         q.plot .item6_economicLoss500kTo1m = .established ∨
         50_000_000 ≤ q.economicLossFen))) := by
    simp [or_established_iff, FactStatus.and_eq_established_iff, ofBool_established_iff, h15]
  have hser :
      anyStatus [
        FactStatus.ofBool (decide (100_000_000 ≤ q.bribeFen)),
        (FactStatus.ofBool (decide (50_000_000 ≤ q.bribeFen))).and
          (anyStatus [
            (q.plot .item1_bribeThreeOrMore).or (FactStatus.ofBool (decide (3 ≤ q.recipientCount))),
            q.plot .item2_useIllegalGains,
            q.plot .item3_seekPromotionOrAdjustment,
            q.plot .item4_foodDrugSafetyEnvIllegalActivity,
            q.plot .item5_judicialOfficialAffectJustice]),
        FactStatus.ofBool (decide (100_000_000 ≤ q.economicLossFen)),
        q.otherSerious] = .established ↔
      (100_000_000 ≤ q.bribeFen ∨
       (50_000_000 ≤ q.bribeFen ∧
        ((q.plot .item1_bribeThreeOrMore = .established ∨ 3 ≤ q.recipientCount) ∨
         q.plot .item2_useIllegalGains = .established ∨
         q.plot .item3_seekPromotionOrAdjustment = .established ∨
         q.plot .item4_foodDrugSafetyEnvIllegalActivity = .established ∨
         q.plot .item5_judicialOfficialAffectJustice = .established)) ∨
       100_000_000 ≤ q.economicLossFen ∨
       q.otherSerious = .established) := by
    simp [anyStatus, or_established_iff, FactStatus.and_eq_established_iff, ofBool_established_iff]
  have hesp :
      anyStatus [
        FactStatus.ofBool (decide (500_000_000 ≤ q.bribeFen)),
        (FactStatus.ofBool (decide (250_000_000 ≤ q.bribeFen))).and
          (anyStatus [
            (q.plot .item1_bribeThreeOrMore).or (FactStatus.ofBool (decide (3 ≤ q.recipientCount))),
            q.plot .item2_useIllegalGains,
            q.plot .item3_seekPromotionOrAdjustment,
            q.plot .item4_foodDrugSafetyEnvIllegalActivity,
            q.plot .item5_judicialOfficialAffectJustice]),
        FactStatus.ofBool (decide (500_000_000 ≤ q.economicLossFen)),
        q.otherEspeciallySerious] = .established ↔
      (500_000_000 ≤ q.bribeFen ∨
       (250_000_000 ≤ q.bribeFen ∧
        ((q.plot .item1_bribeThreeOrMore = .established ∨ 3 ≤ q.recipientCount) ∨
         q.plot .item2_useIllegalGains = .established ∨
         q.plot .item3_seekPromotionOrAdjustment = .established ∨
         q.plot .item4_foodDrugSafetyEnvIllegalActivity = .established ∨
         q.plot .item5_judicialOfficialAffectJustice = .established)) ∨
       500_000_000 ≤ q.economicLossFen ∨
       q.otherEspeciallySerious = .established) := by
    simp [anyStatus, or_established_iff, FactStatus.and_eq_established_iff, ofBool_established_iff]
  split
  · rename_i hme
    have hme' := hentry.mp hme
    split
    · rename_i he
      have he' := hesp.mp he
      exact ⟨⟨fun _ => hme', fun _ => rfl⟩,
             ⟨fun _ => ⟨hme', he'⟩, fun _ => rfl⟩,
             ⟨fun h => (nomatch (Prod.mk.inj h).2), fun ⟨_, _, hne⟩ => False.elim (hne he')⟩,
             ⟨fun h => (nomatch (Prod.mk.inj h).2), fun ⟨_, _, hne⟩ => False.elim (hne he')⟩⟩
    · rename_i hne
      have hne' := fun h => hne (hesp.mpr h)
      split
      · rename_i hs
        have hs' := hser.mp hs
        exact ⟨⟨fun _ => hme', fun _ => rfl⟩,
               ⟨fun h => (nomatch (Prod.mk.inj h).2), fun ⟨_, he⟩ => False.elim (hne' he)⟩,
               ⟨fun _ => ⟨hme', hs', hne'⟩, fun _ => rfl⟩,
               ⟨fun h => (nomatch (Prod.mk.inj h).2), fun ⟨_, hns, _⟩ => False.elim (hns hs')⟩⟩
      · rename_i hns
        have hns' := fun h => hns (hser.mpr h)
        exact ⟨⟨fun _ => hme', fun _ => rfl⟩,
               ⟨fun h => (nomatch (Prod.mk.inj h).2), fun ⟨_, he⟩ => False.elim (hne' he)⟩,
               ⟨fun h => (nomatch (Prod.mk.inj h).2), fun ⟨_, hs, _⟩ => False.elim (hns' hs)⟩,
               ⟨fun _ => ⟨hme', hns', hne'⟩, fun _ => rfl⟩⟩
  · rename_i hnme
    have hnme' := fun h => hnme (hentry.mpr h)
    refine ⟨⟨fun h => False.elim (hnme h), fun h => False.elim (hnme' h)⟩, ?_, ?_, ?_⟩
    · exact ⟨fun h => (nomatch (Prod.mk.inj h).2), fun ⟨h, _⟩ => False.elim (hnme' h)⟩
    · exact ⟨fun h => (nomatch (Prod.mk.inj h).2), fun ⟨h, _⟩ => False.elim (hnme' h)⟩
    · exact ⟨fun h => (nomatch (Prod.mk.inj h).2), fun ⟨h, _⟩ => False.elim (hnme' h)⟩

theorem art390Conviction_and_tiers_iff (f : Art390BriberyFacts) :
    let has1To5 :=
      (f.plot .item1_bribeThreeOrMore = .established ∨ 3 ≤ f.recipientCount) ∨
      f.plot .item2_useIllegalGains = .established ∨
      f.plot .item3_seekPromotionOrAdjustment = .established ∨
      f.plot .item4_foodDrugSafetyEnvIllegalActivity = .established ∨
      f.plot .item5_judicialOfficialAffectJustice = .established
    let entryOk :=
      art389ActiveBriberyConduct.expected f.bribeConduct = .established ∧
      (3_000_000 ≤ f.bribeConduct.amountFen ∨
       (1_000_000 ≤ f.bribeConduct.amountFen ∧
        (has1To5 ∨ f.plot .item6_economicLoss500kTo1m = .established ∨ 50_000_000 ≤ f.economicLossFen)))
    let seriousOk :=
      100_000_000 ≤ f.bribeConduct.amountFen ∨
      (50_000_000 ≤ f.bribeConduct.amountFen ∧ has1To5) ∨
      100_000_000 ≤ f.economicLossFen ∨
      f.otherSerious = .established
    let espOk :=
      500_000_000 ≤ f.bribeConduct.amountFen ∨
      (250_000_000 ≤ f.bribeConduct.amountFen ∧ has1To5) ∨
      500_000_000 ≤ f.economicLossFen ∨
      f.otherEspeciallySerious = .established
    ((evaluateArt390Ladder.expected f).1 = .established ↔ entryOk) ∧
    (evaluateArt390Ladder.expected f = (.established, some .especiallySeriousOrEspeciallyMajorLoss) ↔
      entryOk ∧ espOk) ∧
    (evaluateArt390Ladder.expected f = (.established, some .seriousOrMajorLoss) ↔
      entryOk ∧ seriousOk ∧ ¬espOk) ∧
    (evaluateArt390Ladder.expected f = (.established, some .basic) ↔
      entryOk ∧ ¬seriousOk ∧ ¬espOk) := by
  dsimp only
  let q : BribeQuantumInputs :=
    ⟨f.bribeConduct.amountFen, f.recipientCount, f.economicLossFen,
     f.plot, f.otherSerious, f.otherEspeciallySerious⟩
  have hq := evaluateBribeQuantum_iff q
  dsimp only [q] at hq
  unfold evaluateArt390Ladder
  dsimp only
  split
  · rename_i hconv
    rw [FactStatus.and_eq_established_iff] at hconv
    rcases hconv with ⟨hc, hqe⟩
    have hqentry := hq.1.mp hqe
    cases hqr : evaluateBribeQuantum q with
    | mk qs qt =>
      have hqs : qs = .established := by rw [hqr] at hqe; exact hqe
      subst hqs
      refine ⟨by simp [hc, hqentry], ?_, ?_, ?_⟩
      · constructor
        · intro h
          have hqt : qt = some .especiallySeriousOrEspeciallyMajorLoss := (Prod.mk.inj h).2
          subst hqt
          exact ⟨⟨hc, hqentry⟩, (hq.2.1.mp hqr).2⟩
        · intro ⟨_, hesp⟩
          have hqr' := hq.2.1.mpr ⟨hqentry, hesp⟩
          rw [hqr] at hqr'
          exact Prod.ext rfl (Prod.mk.inj hqr').2
      · constructor
        · intro h
          have hqt : qt = some .seriousOrMajorLoss := (Prod.mk.inj h).2
          subst hqt
          have ⟨_, hs, hne⟩ := hq.2.2.1.mp hqr
          exact ⟨⟨hc, hqentry⟩, hs, hne⟩
        · intro ⟨_, hs, hne⟩
          have hqr' := hq.2.2.1.mpr ⟨hqentry, hs, hne⟩
          rw [hqr] at hqr'
          exact Prod.ext rfl (Prod.mk.inj hqr').2
      · constructor
        · intro h
          have hqt : qt = some .basic := (Prod.mk.inj h).2
          subst hqt
          have ⟨_, hns, hne⟩ := hq.2.2.2.mp hqr
          exact ⟨⟨hc, hqentry⟩, hns, hne⟩
        · intro ⟨_, hns, hne⟩
          have hqr' := hq.2.2.2.mpr ⟨hqentry, hns, hne⟩
          rw [hqr] at hqr'
          exact Prod.ext rfl (Prod.mk.inj hqr').2
  · rename_i hnconv
    have hnot : ¬(art389ActiveBriberyConduct.expected f.bribeConduct = .established ∧
        (3_000_000 ≤ f.bribeConduct.amountFen ∨
         (1_000_000 ≤ f.bribeConduct.amountFen ∧
          (((f.plot .item1_bribeThreeOrMore = .established ∨ 3 ≤ f.recipientCount) ∨
            f.plot .item2_useIllegalGains = .established ∨
            f.plot .item3_seekPromotionOrAdjustment = .established ∨
            f.plot .item4_foodDrugSafetyEnvIllegalActivity = .established ∨
            f.plot .item5_judicialOfficialAffectJustice = .established) ∨
           f.plot .item6_economicLoss500kTo1m = .established ∨
           50_000_000 ≤ f.economicLossFen)))) := by
      intro ⟨hc, hqe⟩
      apply hnconv
      rw [FactStatus.and_eq_established_iff]
      exact ⟨hc, hq.1.mpr hqe⟩
    refine ⟨⟨fun h => False.elim (hnconv h), fun h => False.elim (hnot h)⟩, ?_, ?_, ?_⟩
    · exact ⟨fun h => absurd (Prod.mk.inj h).2 (by decide), fun ⟨h, _⟩ => False.elim (hnot h)⟩
    · exact ⟨fun h => absurd (Prod.mk.inj h).2 (by decide), fun ⟨h, _⟩ => False.elim (hnot h)⟩
    · exact ⟨fun h => absurd (Prod.mk.inj h).2 (by decide), fun ⟨h, _⟩ => False.elim (hnot h)⟩

/-- `法释〔2016〕9号` 第7条第2款第1至5项与第6项的不对称升档定理：
第6项（50万至100万元经济损失）可在 `[1万, 3万)` 区间触发入罪，但在 `[50万, 100万)` 与 `[250万, 500万)` 区间不触发50%折半跨档升格；
而第1至5项在相同数额区间直接升入“情节严重”与“情节特别严重”。 -/
theorem art390Escalation_items1to5_vs_item6_asymmetry (fen : Nat) :
    let benefitOk : IllegitimateBenefitFacts :=
      ⟨fun | .benefitViolatesLawOrPolicy => .established | _ => .negated⟩
    let mkConduct (amt : Nat) : Art389ActiveBriberyFacts :=
      ⟨.established, benefitOk, .negated, .negated, amt, .negated, .negated⟩
    let onlyItem6 : Art7BriberyPlot → FactStatus :=
      fun | .item6_economicLoss500kTo1m => .established | _ => .negated
    let withItem2 : Art7BriberyPlot → FactStatus :=
      fun | .item2_useIllegalGains => .established | _ => .negated
    (1_000_000 ≤ fen → fen < 3_000_000 →
      evaluateArt390Ladder.expected ⟨mkConduct fen, 1, 60_000_000, onlyItem6, .negated, .negated⟩ =
        (.established, some .basic)) ∧
    (50_000_000 ≤ fen → fen < 100_000_000 →
      evaluateArt390Ladder.expected ⟨mkConduct fen, 1, 60_000_000, onlyItem6, .negated, .negated⟩ =
        (.established, some .basic) ∧
      evaluateArt390Ladder.expected ⟨mkConduct fen, 1, 0, withItem2, .negated, .negated⟩ =
        (.established, some .seriousOrMajorLoss)) ∧
    (250_000_000 ≤ fen → fen < 500_000_000 →
      evaluateArt390Ladder.expected ⟨mkConduct fen, 1, 60_000_000, onlyItem6, .negated, .negated⟩ =
        (.established, some .seriousOrMajorLoss) ∧
      evaluateArt390Ladder.expected ⟨mkConduct fen, 1, 0, withItem2, .negated, .negated⟩ =
        (.established, some .especiallySeriousOrEspeciallyMajorLoss)) := by
  dsimp only
  have hcond : ∀ amt : Nat,
      art389ActiveBriberyConduct.expected
        ⟨.established, ⟨fun | .benefitViolatesLawOrPolicy => .established | _ => .negated⟩,
         .negated, .negated, amt, .negated, .negated⟩ = .established := by
    intro amt
    rw [art389ActiveBribery_iff]
    dsimp only
    refine ⟨rfl, Or.inl ?_, Or.inl rfl⟩
    decide
  refine ⟨?_, ?_, ?_⟩
  · intro hlo hhi
    rw [(art390Conviction_and_tiers_iff _).2.2.2]
    dsimp only
    refine ⟨⟨hcond fen, Or.inr ⟨hlo, Or.inr (Or.inl rfl)⟩⟩, ?_, ?_⟩ <;>
      simp <;> omega
  · intro hlo hhi
    constructor
    · rw [(art390Conviction_and_tiers_iff _).2.2.2]
      dsimp only
      refine ⟨⟨hcond fen, Or.inl (by omega)⟩, ?_, ?_⟩ <;>
        simp <;> omega
    · rw [(art390Conviction_and_tiers_iff _).2.2.1]
      dsimp only
      refine ⟨⟨hcond fen, Or.inl (by omega)⟩, Or.inr (Or.inl ⟨hlo, Or.inr (Or.inl rfl)⟩), ?_⟩
      simp; omega
  · intro hlo hhi
    constructor
    · rw [(art390Conviction_and_tiers_iff _).2.2.1]
      dsimp only
      refine ⟨⟨hcond fen, Or.inl (by omega)⟩, Or.inl (by omega), ?_⟩
      simp; omega
    · rw [(art390Conviction_and_tiers_iff _).2.1]
      dsimp only
      exact ⟨⟨hcond fen, Or.inl (by omega)⟩, Or.inr (Or.inl ⟨hlo, Or.inr (Or.inl rfl)⟩)⟩

theorem art390Quantitative_fen_and_recipient_boundaries :
    let benefitOk : IllegitimateBenefitFacts :=
      ⟨fun | .requestsOfficialViolationForHelp => .established | _ => .negated⟩
    let mkConduct (amt : Nat) : Art389ActiveBriberyFacts :=
      ⟨.established, benefitOk, .negated, .negated, amt, .negated, .negated⟩
    let noPlot : Art7BriberyPlot → FactStatus := fun _ => .negated
    let judicialPlot : Art7BriberyPlot → FactStatus :=
      fun | .item5_judicialOfficialAffectJustice => .established | _ => .negated
    -- 无特殊情节：3万元（3_000_000分）、100万元（100_000_000分）、500万元（500_000_000分）±1分边界
    evaluateArt390Ladder.expected ⟨mkConduct 2_999_999, 1, 0, noPlot, .negated, .negated⟩ =
      (.negated, none) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 3_000_000, 1, 0, noPlot, .negated, .negated⟩ =
      (.established, some .basic) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 99_999_999, 1, 0, noPlot, .negated, .negated⟩ =
      (.established, some .basic) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 100_000_000, 1, 0, noPlot, .negated, .negated⟩ =
      (.established, some .seriousOrMajorLoss) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 499_999_999, 1, 0, noPlot, .negated, .negated⟩ =
      (.established, some .seriousOrMajorLoss) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 500_000_000, 1, 0, noPlot, .negated, .negated⟩ =
      (.established, some .especiallySeriousOrEspeciallyMajorLoss) ∧
    -- 具备第7条第2款第1至5项情节（含向2人 vs 3人行贿）：1万元、50万元、250万元±1分边界
    evaluateArt390Ladder.expected ⟨mkConduct 999_999, 1, 0, judicialPlot, .negated, .negated⟩ =
      (.negated, none) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 1_000_000, 1, 0, judicialPlot, .negated, .negated⟩ =
      (.established, some .basic) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 1_000_000, 2, 0, noPlot, .negated, .negated⟩ =
      (.negated, none) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 1_000_000, 3, 0, noPlot, .negated, .negated⟩ =
      (.established, some .basic) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 49_999_999, 3, 0, noPlot, .negated, .negated⟩ =
      (.established, some .basic) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 50_000_000, 3, 0, noPlot, .negated, .negated⟩ =
      (.established, some .seriousOrMajorLoss) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 249_999_999, 1, 0, judicialPlot, .negated, .negated⟩ =
      (.established, some .seriousOrMajorLoss) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 250_000_000, 1, 0, judicialPlot, .negated, .negated⟩ =
      (.established, some .especiallySeriousOrEspeciallyMajorLoss) ∧
    -- 造成经济损失数额：50万元（1.5万行贿额下入罪）、100万元（重大损失二档）、500万元（特别重大损失三档）±1分边界
    evaluateArt390Ladder.expected ⟨mkConduct 1_500_000, 1, 49_999_999, noPlot, .negated, .negated⟩ =
      (.negated, none) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 1_500_000, 1, 50_000_000, noPlot, .negated, .negated⟩ =
      (.established, some .basic) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 3_000_000, 1, 99_999_999, noPlot, .negated, .negated⟩ =
      (.established, some .basic) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 3_000_000, 1, 100_000_000, noPlot, .negated, .negated⟩ =
      (.established, some .seriousOrMajorLoss) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 3_000_000, 1, 499_999_999, noPlot, .negated, .negated⟩ =
      (.established, some .seriousOrMajorLoss) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 3_000_000, 1, 500_000_000, noPlot, .negated, .negated⟩ =
      (.established, some .especiallySeriousOrEspeciallyMajorLoss) ∧
    -- 其他严重/特别严重情节单独升档及三档法定刑配置核验
    evaluateArt390Ladder.expected ⟨mkConduct 3_000_000, 1, 0, noPlot, .established, .negated⟩ =
      (.established, some .seriousOrMajorLoss) ∧
    evaluateArt390Ladder.expected ⟨mkConduct 3_000_000, 1, 0, noPlot, .negated, .established⟩ =
      (.established, some .especiallySeriousOrEspeciallyMajorLoss) ∧
    art390SentenceBand.expected .basic =
      ⟨.upToThreeYearsOrDetention, .mandatoryConcurrentFine, false⟩ ∧
    art390SentenceBand.expected .seriousOrMajorLoss =
      ⟨.threeToTenYears, .mandatoryConcurrentFine, false⟩ ∧
    art390SentenceBand.expected .especiallySeriousOrEspeciallyMajorLoss =
      ⟨.tenYearsOrMoreOrLife, .concurrentFineOrConfiscation, false⟩ := by
  dsimp only
  repeat (first | refine ⟨by decide, ?_⟩ | decide)

@[legal_auxiliary "第390条量刑档位序值（0=未入罪，1=基本档，2=严重/重大损失档，3=特别严重/特别重大损失档）"]
private def art390TierRank : Option Art390SeverityTier → Nat
  | none => 0
  | some .basic => 1
  | some .seriousOrMajorLoss => 2
  | some .especiallySeriousOrEspeciallyMajorLoss => 3

/-- 行贿数额与经济损失双单调性定理：其他情节固定时，行贿数额或经济损失增加绝不降低定罪状态或量刑档位。 -/
theorem art390Amount_monotonic (f : Art390BriberyFacts) (amt₂ loss₂ : Nat)
    (hamt : f.bribeConduct.amountFen ≤ amt₂)
    (hloss : f.economicLossFen ≤ loss₂) :
    let f₂ : Art390BriberyFacts :=
      { f with
        bribeConduct := { f.bribeConduct with amountFen := amt₂ }
        economicLossFen := loss₂ }
    ((evaluateArt390Ladder.expected f).1 = .established →
      (evaluateArt390Ladder.expected f₂).1 = .established) ∧
    art390TierRank (evaluateArt390Ladder.expected f).2 ≤
      art390TierRank (evaluateArt390Ladder.expected f₂).2 := by
  dsimp only
  have hcondMono :
      art389ActiveBriberyConduct.expected f.bribeConduct = .established →
      art389ActiveBriberyConduct.expected
        { f.bribeConduct with amountFen := amt₂ } = .established := by
    rw [art389ActiveBribery_iff, art389ActiveBribery_iff]
    dsimp only
    intro ⟨hg, hm, hex⟩
    refine ⟨hg, ?_, hex⟩
    rcases hm with h1 | ⟨he, h3m⟩ | hk
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨he, by omega⟩)
    · exact Or.inr (Or.inr hk)
  have c1 := art390Conviction_and_tiers_iff f
  have c2 := art390Conviction_and_tiers_iff
    { f with
      bribeConduct := { f.bribeConduct with amountFen := amt₂ }
      economicLossFen := loss₂ }
  dsimp only at c1 c2
  have hentryMono :
      (evaluateArt390Ladder.expected f).1 = .established →
      (evaluateArt390Ladder.expected
        { f with
          bribeConduct := { f.bribeConduct with amountFen := amt₂ }
          economicLossFen := loss₂ }).1 = .established := by
    rw [c1.1, c2.1]
    intro ⟨hc, hq⟩
    refine ⟨hcondMono hc, ?_⟩
    rcases hq with h3m | ⟨h1m, hp⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, ?_⟩
      rcases hp with h15 | h6 | hl
      · exact Or.inl h15
      · exact Or.inr (Or.inl h6)
      · exact Or.inr (Or.inr (by omega))
  refine ⟨hentryMono, ?_⟩
  cases hres1 : (evaluateArt390Ladder.expected f) with
  | mk s1 t1 =>
    cases t1 with
    | none => simp [art390TierRank]
    | some tier1 =>
      have hs1 : s1 = .established := by
        unfold evaluateArt390Ladder at hres1
        dsimp only at hres1
        split at hres1
        · exact (Prod.mk.inj hres1).1.symm
        · exact nomatch (Prod.mk.inj hres1).2
      subst hs1
      have hf1 : (evaluateArt390Ladder.expected f).1 = .established := by rw [hres1]
      have hf2 := hentryMono hf1
      have he2 := c2.1.mp hf2
      cases tier1 with
      | basic =>
        by_cases hesp2 :
            500_000_000 ≤ amt₂ ∨
            (250_000_000 ≤ amt₂ ∧
             ((f.plot .item1_bribeThreeOrMore = .established ∨ 3 ≤ f.recipientCount) ∨
              f.plot .item2_useIllegalGains = .established ∨
              f.plot .item3_seekPromotionOrAdjustment = .established ∨
              f.plot .item4_foodDrugSafetyEnvIllegalActivity = .established ∨
              f.plot .item5_judicialOfficialAffectJustice = .established)) ∨
            500_000_000 ≤ loss₂ ∨
            f.otherEspeciallySerious = .established
        · rw [c2.2.1.mpr ⟨he2, hesp2⟩]; decide
        · by_cases hser2 :
              100_000_000 ≤ amt₂ ∨
              (50_000_000 ≤ amt₂ ∧
               ((f.plot .item1_bribeThreeOrMore = .established ∨ 3 ≤ f.recipientCount) ∨
                f.plot .item2_useIllegalGains = .established ∨
                f.plot .item3_seekPromotionOrAdjustment = .established ∨
                f.plot .item4_foodDrugSafetyEnvIllegalActivity = .established ∨
                f.plot .item5_judicialOfficialAffectJustice = .established)) ∨
              100_000_000 ≤ loss₂ ∨
              f.otherSerious = .established
          · rw [c2.2.2.1.mpr ⟨he2, hser2, hesp2⟩]; decide
          · rw [c2.2.2.2.mpr ⟨he2, hser2, hesp2⟩]; decide
      | seriousOrMajorLoss =>
        have ⟨_, hser1, _⟩ := c1.2.2.1.mp hres1
        have hser2 :
            100_000_000 ≤ amt₂ ∨
            (50_000_000 ≤ amt₂ ∧
             ((f.plot .item1_bribeThreeOrMore = .established ∨ 3 ≤ f.recipientCount) ∨
              f.plot .item2_useIllegalGains = .established ∨
              f.plot .item3_seekPromotionOrAdjustment = .established ∨
              f.plot .item4_foodDrugSafetyEnvIllegalActivity = .established ∨
              f.plot .item5_judicialOfficialAffectJustice = .established)) ∨
            100_000_000 ≤ loss₂ ∨
            f.otherSerious = .established := by
          rcases hser1 with h100 | ⟨h50, h15⟩ | hl100 | hos
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl ⟨by omega, h15⟩)
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr hos))
        by_cases hesp2 :
            500_000_000 ≤ amt₂ ∨
            (250_000_000 ≤ amt₂ ∧
             ((f.plot .item1_bribeThreeOrMore = .established ∨ 3 ≤ f.recipientCount) ∨
              f.plot .item2_useIllegalGains = .established ∨
              f.plot .item3_seekPromotionOrAdjustment = .established ∨
              f.plot .item4_foodDrugSafetyEnvIllegalActivity = .established ∨
              f.plot .item5_judicialOfficialAffectJustice = .established)) ∨
            500_000_000 ≤ loss₂ ∨
            f.otherEspeciallySerious = .established
        · rw [c2.2.1.mpr ⟨he2, hesp2⟩]; decide
        · rw [c2.2.2.1.mpr ⟨he2, hser2, hesp2⟩]; decide
      | especiallySeriousOrEspeciallyMajorLoss =>
        have ⟨_, hesp1⟩ := c1.2.1.mp hres1
        have hesp2 :
            500_000_000 ≤ amt₂ ∨
            (250_000_000 ≤ amt₂ ∧
             ((f.plot .item1_bribeThreeOrMore = .established ∨ 3 ≤ f.recipientCount) ∨
              f.plot .item2_useIllegalGains = .established ∨
              f.plot .item3_seekPromotionOrAdjustment = .established ∨
              f.plot .item4_foodDrugSafetyEnvIllegalActivity = .established ∨
              f.plot .item5_judicialOfficialAffectJustice = .established)) ∨
            500_000_000 ≤ loss₂ ∨
            f.otherEspeciallySerious = .established := by
          rcases hesp1 with h500 | ⟨h250, h15⟩ | hl500 | hoes
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl ⟨by omega, h15⟩)
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr hoes))
        rw [c2.2.1.mpr ⟨he2, hesp2⟩]
        decide

theorem art390HeavyPunishment_allSevenFactors_iff
    (f : Art390BriberyFacts) (heavy : Art390HeavyPunishmentFactor → FactStatus) :
    (art390HeavyPunishmentApplies.expected f heavy = .established ↔
      (evaluateArt390Ladder.expected f).1 = .established ∧
      ∃ k ∈ art390HeavyPunishmentFactors.expected, heavy k = .established) ∧
    (let benefitOk : IllegitimateBenefitFacts :=
       ⟨fun | .benefitViolatesLawOrPolicy => .established | _ => .negated⟩
     let baseFacts : Art390BriberyFacts :=
       ⟨⟨.established, benefitOk, .negated, .negated, 5_000_000, .negated, .negated⟩,
        1, 0, (fun _ => .negated), .negated, .negated⟩
     let nonCrimeFacts : Art390BriberyFacts :=
       { baseFacts with bribeConduct := { baseFacts.bribeConduct with amountFen := 2_000_000 } }
     let single (target : Art390HeavyPunishmentFactor) : Art390HeavyPunishmentFactor → FactStatus :=
       fun k => if k == target then .established else .negated
     art390HeavyPunishmentApplies.expected baseFacts (single .item1_repeatedOrMultipleRecipients) = .established ∧
     art390HeavyPunishmentApplies.expected baseFacts (single .item2_stateFunctionaryBriber) = .established ∧
     art390HeavyPunishmentApplies.expected baseFacts (single .item3_keyNationalProject) = .established ∧
     art390HeavyPunishmentApplies.expected baseFacts (single .item4_promotionOrRankAdjustment) = .established ∧
     art390HeavyPunishmentApplies.expected baseFacts (single .item5_supervisionEnforcementJudicialTarget) = .established ∧
     art390HeavyPunishmentApplies.expected baseFacts (single .item6_keyLivelihoodSectorIllegalActivity) = .established ∧
     art390HeavyPunishmentApplies.expected baseFacts (single .item7_usingIllegalGains) = .established ∧
     art390HeavyPunishmentApplies.expected baseFacts (fun _ => .negated) = .negated ∧
     art390HeavyPunishmentApplies.expected nonCrimeFacts (single .item2_stateFunctionaryBriber) = .negated) := by
  refine ⟨?_, by decide⟩
  unfold art390HeavyPunishmentApplies art390HeavyPunishmentFactors
  simp [FactStatus.and_eq_established_iff, anyStatus, or_established_iff]

theorem art390PreFilingConfession_twoTierGate_iff_and_boundaries (c : Art390ConfessionFacts) :
    (evaluateArt390PreFilingConfession.expected c = (.established, some .mitigationOrExemption) ↔
      c.timing.beforeCriminalCaseFiling = .established ∧
      c.voluntarilyConfessedBribery = .established ∧
      (c.minorCrime = .established ∨
       c.keyRoleInBreakthroughOrMajorCase = .established ∨
       c.majorMeritoriousService = .established)) ∧
    (evaluateArt390PreFilingConfession.expected c = (.established, some .leniencyOrMitigation) ↔
      c.timing.beforeCriminalCaseFiling = .established ∧
      c.voluntarilyConfessedBribery = .established ∧
      c.minorCrime = .negated ∧
      c.keyRoleInBreakthroughOrMajorCase = .negated ∧
      c.majorMeritoriousService = .negated) ∧
    -- 边界核验：立案后交待否定、立案前单纯交待仅第一阶（阻断免罚）、叠加任一二阶事由升第二阶，及第14条36/37月与119/120月边界
    evaluateArt390PreFilingConfession.expected
      ⟨⟨.negated⟩, .established, .established, .established, .established⟩ = (.negated, none) ∧
    evaluateArt390PreFilingConfession.expected
      ⟨⟨.established⟩, .negated, .established, .negated, .negated⟩ = (.negated, none) ∧
    evaluateArt390PreFilingConfession.expected
      ⟨⟨.established⟩, .established, .negated, .negated, .negated⟩ =
      (.established, some .leniencyOrMitigation) ∧
    evaluateArt390PreFilingConfession.expected
      ⟨⟨.established⟩, .established, .established, .negated, .negated⟩ =
      (.established, some .mitigationOrExemption) ∧
    evaluateArt390PreFilingConfession.expected
      ⟨⟨.established⟩, .established, .negated, .established, .negated⟩ =
      (.established, some .mitigationOrExemption) ∧
    evaluateArt390PreFilingConfession.expected
      ⟨⟨.established⟩, .established, .negated, .negated, .established⟩ =
      (.established, some .mitigationOrExemption) ∧
    qualifiesMinorCrimeAndMajorCase.expected ⟨36, 119, .negated⟩ = (.established, .negated) ∧
    qualifiesMinorCrimeAndMajorCase.expected ⟨37, 120, .negated⟩ = (.negated, .established) ∧
    qualifiesMinorCrimeAndMajorCase.expected ⟨37, 60, .established⟩ = (.negated, .established) := by
  refine ⟨?_, ?_, by decide⟩
  · rcases c with ⟨⟨bf⟩, vc, mc, kr, mm⟩
    unfold evaluateArt390PreFilingConfession qualifiesPreProsecutionBeforeFiling
    cases bf <;> cases vc <;> cases mc <;> cases kr <;> cases mm <;> decide
  · rcases c with ⟨⟨bf⟩, vc, mc, kr, mm⟩
    unfold evaluateArt390PreFilingConfession qualifiesPreProsecutionBeforeFiling
    cases bf <;> cases vc <;> cases mc <;> cases kr <;> cases mm <;> decide

theorem art20PublicPropertyBribery_cumulative_iff (p : PublicPropertyBriberyFacts) :
    (evaluatePublicPropertyBribery.expected p =
        (.established, some .cumulativeBriberyAndMisconduct) ↔
      p.isStateFunctionary = .established ∧
      p.personalAppropriationPurpose = .negated ∧
      p.usesOfficeConvenience = .established ∧
      p.usesPublicPropertyToBribe = .established ∧
      p.constitutesArt390Bribery = .established ∧
      p.constitutesMisconductInOfficeCrime = .established) ∧
    (evaluatePublicPropertyBribery.expected p =
        (.established, some .singleBriberyCrime) ↔
      p.isStateFunctionary = .established ∧
      p.personalAppropriationPurpose = .negated ∧
      p.usesOfficeConvenience = .established ∧
      p.usesPublicPropertyToBribe = .established ∧
      p.constitutesArt390Bribery = .established ∧
      p.constitutesMisconductInOfficeCrime = .negated) ∧
    -- 具有个人非法占有目的时排除适用第20条公物行贿规则
    evaluatePublicPropertyBribery.expected
      ⟨.established, .established, .established, .established, .established, .established⟩ =
      (.negated, none) := by
  refine ⟨?_, ?_, by decide⟩
  · rcases p with ⟨s1, s2, s3, s4, s5, s6⟩
    unfold evaluatePublicPropertyBribery
    cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> cases s5 <;> cases s6 <;> decide
  · rcases p with ⟨s1, s2, s3, s4, s5, s6⟩
    unfold evaluatePublicPropertyBribery
    cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> cases s5 <;> cases s6 <;> decide

/-! ## 四、第390条之一对有影响力的人行贿罪与 `法释〔2016〕9号` 第10条第2、3款双轨规则 -/

/-- 第390条之一第1款明文列举的五类有影响力人员行贿对象（在职国家工作人员本人除外）。 -/
@[legal_model, legal_non_action] inductive InfluentialBribeTarget where
  | incumbentCloseRelative
  | incumbentCloselyRelatedPerson
  | departedStateFunctionary
  | departedCloseRelative
  | departedCloselyRelatedPerson
  deriving DecidableEq, Repr

@[legal_model] def influentialBribeTargets : LegalModel (List InfluentialBribeTarget) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 390 1) "1"
        "为谋取不正当利益，向国家工作人员的近亲属或者其他与该国家工作人员关系密切的人，或者向离职的国家工作人员或者其近亲属以及其他与其关系密切的人行贿的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，或者使国家利益遭受重大损失的，处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，或者使国家利益遭受特别重大损失的，处七年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "对有影响力的人行贿罪的对象涵盖在职国家工作人员的近亲属、其他关系密切人，以及离职国家工作人员本人、其近亲属和其他关系密切人五类。"
     scopeNote := "直接向在职国家工作人员行贿（或通过特定关系人转交且在职国家工作人员知情受贿）的，按第389、390条行贿罪评价。" },
   [.incumbentCloseRelative,
    .incumbentCloselyRelatedPerson,
    .departedStateFunctionary,
    .departedCloseRelative,
    .departedCloselyRelatedPerson]⟩

@[legal_model] def influentialBribeTargetTerms :
    LegalModel.EnumerationMapping influentialBribeTargets :=
  { entries := [
      ("国家工作人员的近亲属", [.incumbentCloseRelative]),
      ("其他与该国家工作人员关系密切的人", [.incumbentCloselyRelatedPerson]),
      ("离职的国家工作人员", [.departedStateFunctionary]),
      ("其近亲属", [.departedCloseRelative]),
      ("其他与其关系密切的人", [.departedCloselyRelatedPerson])] }

/-- 第390条之一第1款自然人犯对有影响力的人行贿罪的三档量刑阶梯（封顶十年）。 -/
@[legal_model, legal_non_action] inductive Art390_1IndividualTier where
  | basicUpToThreeYears
  | seriousThreeToSevenYears
  | especiallySeriousSevenToTenYears
  deriving DecidableEq, Repr

@[legal_model] def art390_1IndividualTiers : LegalModel (List Art390_1IndividualTier) :=
  ⟨{ source := influentialBribeTargets.reading.source
     methods := [.literal]
     conclusion := "自然人对有影响力的人行贿分设三年以下、三至七年、七至十年三档有期徒刑，最高法定刑封顶十年且各档均并处罚金。"
     scopeNote := "定罪量刑数额与情节标准依《法释〔2016〕9号》第10条第2款参照行贿罪（第7至9条）执行。" },
   [.basicUpToThreeYears, .seriousThreeToSevenYears, .especiallySeriousSevenToTenYears]⟩

@[legal_model] def art390_1IndividualTierTerms :
    LegalModel.EnumerationMapping art390_1IndividualTiers :=
  { entries := [
      ("处三年以下有期徒刑或者拘役", [.basicUpToThreeYears]),
      ("处三年以上七年以下有期徒刑", [.seriousThreeToSevenYears]),
      ("处七年以上十年以下有期徒刑", [.especiallySeriousSevenToTenYears])] }

/-- 第390条之一第1款自然人对有影响力的人行贿核验事实记录。 -/
@[legal_model] structure Art390_1IndividualFacts where
  benefitFacts : IllegitimateBenefitFacts
  target : InfluentialBribeTarget → FactStatus
  quantum : BribeQuantumInputs

/-- 第390条之一第1款结合 `法释〔2016〕9号` 第10条第2款（准用第7至9条）的自然人定罪与档位判定。 -/
@[legal_model] def evaluateArt390_1Individual :
    LegalModel (Art390_1IndividualFacts → FactStatus × Option Art390_1IndividualTier) :=
  ⟨{ source := influentialBribeTargets.reading.source
     supporting := [
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 10, "2"⟩,
        "刑法第三百九十条之一规定的对有影响力的人行贿罪的定罪量刑适用标准，参照本解释关于行贿罪的规定执行。"⟩,
        .authoritativeInterpretation, "自然人对有影响力的人行贿的入罪与升档标准参照第7至9条行贿罪标准执行。"⟩]
     methods := [.literal, .systematic]
     conclusion := "为谋取不正当利益向五类有影响力人员之一行贿且达第7条追诉标准（3万或1万+情节）的构成本罪，并按100万/50万+情节、500万/250万+情节分入三档。"
     scopeNote := "单位犯本罪不适用第1款三档阶梯，另适用第390条之一第2款与第10条第3款。"
     externalFacts := ["谋取不正当利益事实、行贿对象所属五类有影响力人员身份、行贿数额、损失及情节。"] },
   fun f =>
     let benefitOk := qualifiesSeekingIllegitimateBenefit.expected f.benefitFacts
     let targetOk :=
       anyStatus [
         f.target .incumbentCloseRelative,
         f.target .incumbentCloselyRelatedPerson,
         f.target .departedStateFunctionary,
         f.target .departedCloseRelative,
         f.target .departedCloselyRelatedPerson]
     let qRes := evaluateBribeQuantum f.quantum
     let convicted := FactStatus.all [benefitOk, targetOk, qRes.1]
     if convicted = .established then
       let mappedTier := match qRes.2 with
         | some .basic => some .basicUpToThreeYears
         | some .seriousOrMajorLoss => some .seriousThreeToSevenYears
         | some .especiallySeriousOrEspeciallyMajorLoss => some .especiallySeriousSevenToTenYears
         | none => none
       (.established, mappedTier)
     else
       (convicted, none)⟩

/-- 第390条之一第1款三档对应的法定刑组合（各档均并处罚金、不含没收财产、不含无期徒刑）。 -/
@[legal_model] def art390_1IndividualSentenceBand :
    LegalModel (Art390_1IndividualTier → BriberySentenceBand) :=
  ⟨{ source := influentialBribeTargets.reading.source
     methods := [.literal]
     conclusion := "第390条之一第1款三档分别配置三年以下、三至七年、七至十年有期徒刑，且全部采用必并处罚金配置。"
     scopeNote := "自然人犯罪 `unitFineRequired = false`。" },
   fun
   | .basicUpToThreeYears => ⟨.upToThreeYearsOrDetention, .mandatoryConcurrentFine, false⟩
   | .seriousThreeToSevenYears => ⟨.threeToSevenYears, .mandatoryConcurrentFine, false⟩
   | .especiallySeriousSevenToTenYears => ⟨.sevenToTenYears, .mandatoryConcurrentFine, false⟩⟩

/-- 第390条之一第2款结合 `法释〔2016〕9号` 第10条第3款单位对有影响力的人行贿核验事实记录。 -/
@[legal_model] structure Art390_1UnitFacts where
  isUnitOffender : FactStatus
  benefitFacts : IllegitimateBenefitFacts
  target : InfluentialBribeTarget → FactStatus
  bribeFen : Nat

/-- 第390条之一第2款结合 `法释〔2016〕9号` 第10条第3款：单位对有影响力的人行贿数额达20万元（`20_000_000` 分）以上入罪，
对单位判处罚金，并对直接负责的主管人员和其他直接责任人员处三年以下有期徒刑或者拘役，并处罚金（单一量刑档）。 -/
@[legal_model] def evaluateArt390_1Unit :
    LegalModel (Art390_1UnitFacts → FactStatus × Option BriberySentenceBand) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 390 1) "2"
        "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役，并处罚金。"
     supporting := [
       ⟨influentialBribeTargets.reading.source, .relatedProvision, "前款规定的谋取不正当利益及五类有影响力人员对象要件。"⟩,
       ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
          "2016-04-18", 10, "3"⟩,
        "单位对有影响力的人行贿数额在二十万元以上的，应当依照刑法第三百九十条之一的规定以对有影响力的人行贿罪追究刑事责任。"⟩,
        .authoritativeInterpretation, "单位对有影响力的人行贿入罪数额标准为20万元（20,000,000分）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "单位为谋取不正当利益向五类有影响力人员行贿达20万元以上的，对单位判处罚金，直接责任人员一律适用三年以下有期徒刑或拘役并处罚金单一档位。"
     scopeNote := "《刑法修正案（十二）》提升了第393条单位行贿罪上限至十年，但未增设第390条之一第2款加重档，故责任人法定刑仍封顶36个月。"
     assumptions := ["二十万元=20_000_000分。"]
     externalFacts := ["单位犯罪主体要件、谋取不正当利益、五类有影响力人员对象及单位行贿数额。"] },
   fun u =>
     let benefitOk := qualifiesSeekingIllegitimateBenefit.expected u.benefitFacts
     let targetOk :=
       anyStatus [
         u.target .incumbentCloseRelative,
         u.target .incumbentCloselyRelatedPerson,
         u.target .departedStateFunctionary,
         u.target .departedCloseRelative,
         u.target .departedCloselyRelatedPerson]
     let amountOk := FactStatus.ofBool (decide (20_000_000 ≤ u.bribeFen))
     let convicted := FactStatus.all [u.isUnitOffender, benefitOk, targetOk, amountOk]
     if convicted = .established then
       (.established, some ⟨.upToThreeYearsOrDetention, .mandatoryConcurrentFine, true⟩)
     else
       (convicted, none)⟩

theorem art390_1Individual_ladder_iff (f : Art390_1IndividualFacts) :
    ((evaluateArt390_1Individual.expected f).1 = .established ↔
      qualifiesSeekingIllegitimateBenefit.expected f.benefitFacts = .established ∧
      (∃ t ∈ influentialBribeTargets.expected, f.target t = .established) ∧
      (evaluateBribeQuantum f.quantum).1 = .established) ∧
    (evaluateArt390_1Individual.expected f =
        (.established, some .especiallySeriousSevenToTenYears) ↔
      qualifiesSeekingIllegitimateBenefit.expected f.benefitFacts = .established ∧
      (∃ t ∈ influentialBribeTargets.expected, f.target t = .established) ∧
      evaluateBribeQuantum f.quantum =
        (.established, some .especiallySeriousOrEspeciallyMajorLoss)) := by
  unfold evaluateArt390_1Individual influentialBribeTargets
  dsimp only
  have htarg :
      anyStatus [
        f.target .incumbentCloseRelative,
        f.target .incumbentCloselyRelatedPerson,
        f.target .departedStateFunctionary,
        f.target .departedCloseRelative,
        f.target .departedCloselyRelatedPerson] = .established ↔
      ∃ t ∈ [InfluentialBribeTarget.incumbentCloseRelative, .incumbentCloselyRelatedPerson,
             .departedStateFunctionary, .departedCloseRelative, .departedCloselyRelatedPerson],
        f.target t = .established := by
    simp [anyStatus, or_established_iff]
  split
  · rename_i hconv
    simp only [FactStatus.all, FactStatus.and_eq_established_iff] at hconv
    rcases hconv with ⟨hb, ht, hq, _⟩
    have ht' := htarg.mp ht
    refine ⟨⟨fun _ => ⟨hb, ht', hq⟩, fun _ => rfl⟩, ?_⟩
    cases hqr : evaluateBribeQuantum f.quantum with
    | mk qs qt =>
      have hqs : qs = .established := by rw [hqr] at hq; exact hq
      subst hqs
      cases qt with
      | none =>
        exact ⟨fun h => (nomatch (Prod.mk.inj h).2), fun ⟨_, _, h⟩ => (nomatch (Prod.mk.inj h).2)⟩
      | some tier =>
        cases tier with
        | basic =>
          exact ⟨fun h => (nomatch (Prod.mk.inj h).2), fun ⟨_, _, h⟩ => (nomatch (Prod.mk.inj h).2)⟩
        | seriousOrMajorLoss =>
          exact ⟨fun h => (nomatch (Prod.mk.inj h).2), fun ⟨_, _, h⟩ => (nomatch (Prod.mk.inj h).2)⟩
        | especiallySeriousOrEspeciallyMajorLoss =>
          exact ⟨fun _ => ⟨hb, ht', rfl⟩, fun _ => rfl⟩
  · rename_i hnconv
    have hnot :
        ¬(qualifiesSeekingIllegitimateBenefit.expected f.benefitFacts = .established ∧
          (∃ t ∈ [InfluentialBribeTarget.incumbentCloseRelative, .incumbentCloselyRelatedPerson,
                  .departedStateFunctionary, .departedCloseRelative, .departedCloselyRelatedPerson],
            f.target t = .established) ∧
          (evaluateBribeQuantum f.quantum).1 = .established) := by
      intro ⟨hb, ht', hq⟩
      apply hnconv
      simp [FactStatus.all, hb, htarg.mpr ht', hq, FactStatus.and_established]
    refine ⟨⟨fun h => False.elim (hnconv h), fun h => False.elim (hnot h)⟩, ?_⟩
    constructor
    · intro h; exact nomatch (Prod.mk.inj h).2
    · intro ⟨hb, ht', hqr⟩
      exact False.elim (hnot ⟨hb, ht', by rw [hqr]⟩)

theorem art390_1Unit_conviction_iff (u : Art390_1UnitFacts) :
    evaluateArt390_1Unit.expected u =
        (.established, some ⟨.upToThreeYearsOrDetention, .mandatoryConcurrentFine, true⟩) ↔
      u.isUnitOffender = .established ∧
      qualifiesSeekingIllegitimateBenefit.expected u.benefitFacts = .established ∧
      (∃ t ∈ influentialBribeTargets.expected, u.target t = .established) ∧
      20_000_000 ≤ u.bribeFen := by
  unfold evaluateArt390_1Unit influentialBribeTargets
  dsimp only
  have htarg :
      anyStatus [
        u.target .incumbentCloseRelative,
        u.target .incumbentCloselyRelatedPerson,
        u.target .departedStateFunctionary,
        u.target .departedCloseRelative,
        u.target .departedCloselyRelatedPerson] = .established ↔
      ∃ t ∈ [InfluentialBribeTarget.incumbentCloseRelative, .incumbentCloselyRelatedPerson,
             .departedStateFunctionary, .departedCloseRelative, .departedCloselyRelatedPerson],
        u.target t = .established := by
    simp [anyStatus, or_established_iff]
  split
  · rename_i hconv
    simp only [FactStatus.all, FactStatus.and_eq_established_iff, ofBool_established_iff] at hconv
    rcases hconv with ⟨hu, hb, ht, ha, _⟩
    exact ⟨fun _ => ⟨hu, hb, htarg.mp ht, ha⟩, fun _ => rfl⟩
  · rename_i hnconv
    constructor
    · intro h; exact nomatch (Prod.mk.inj h).2
    · intro ⟨hu, hb, ht', ha⟩
      exfalso
      apply hnconv
      simp [FactStatus.all, hu, hb, htarg.mpr ht', decide_eq_true ha, FactStatus.ofBool,
        FactStatus.and_established]

theorem art390_1_fen_boundaries_and_target_coverage :
    let benefitOk : IllegitimateBenefitFacts :=
      ⟨fun | .unfairCompetitiveAdvantage => .established | _ => .negated⟩
    let singleTarget (x : InfluentialBribeTarget) : InfluentialBribeTarget → FactStatus :=
      fun t => if t == x then .established else .negated
    let noPlot : Art7BriberyPlot → FactStatus := fun _ => .negated
    let promoPlot : Art7BriberyPlot → FactStatus :=
      fun | .item3_seekPromotionOrAdjustment => .established | _ => .negated
    let mkInd (t : InfluentialBribeTarget) (amt : Nat) (p : Art7BriberyPlot → FactStatus) :
        Art390_1IndividualFacts :=
      ⟨benefitOk, singleTarget t, ⟨amt, 1, 0, p, .negated, .negated⟩⟩
    -- 1. 五类有影响力人员对象逐一覆盖核验
    evaluateArt390_1Individual.expected (mkInd .incumbentCloseRelative 3_000_000 noPlot) =
      (.established, some .basicUpToThreeYears) ∧
    evaluateArt390_1Individual.expected (mkInd .incumbentCloselyRelatedPerson 3_000_000 noPlot) =
      (.established, some .basicUpToThreeYears) ∧
    evaluateArt390_1Individual.expected (mkInd .departedStateFunctionary 3_000_000 noPlot) =
      (.established, some .basicUpToThreeYears) ∧
    evaluateArt390_1Individual.expected (mkInd .departedCloseRelative 3_000_000 noPlot) =
      (.established, some .basicUpToThreeYears) ∧
    evaluateArt390_1Individual.expected (mkInd .departedCloselyRelatedPerson 3_000_000 noPlot) =
      (.established, some .basicUpToThreeYears) ∧
    -- 2. 自然人三档±1分边界（1万/3万、50万/100万、250万/500万）
    evaluateArt390_1Individual.expected (mkInd .departedStateFunctionary 999_999 promoPlot) =
      (.negated, none) ∧
    evaluateArt390_1Individual.expected (mkInd .departedStateFunctionary 1_000_000 promoPlot) =
      (.established, some .basicUpToThreeYears) ∧
    evaluateArt390_1Individual.expected (mkInd .departedStateFunctionary 2_999_999 noPlot) =
      (.negated, none) ∧
    evaluateArt390_1Individual.expected (mkInd .departedStateFunctionary 49_999_999 promoPlot) =
      (.established, some .basicUpToThreeYears) ∧
    evaluateArt390_1Individual.expected (mkInd .departedStateFunctionary 50_000_000 promoPlot) =
      (.established, some .seriousThreeToSevenYears) ∧
    evaluateArt390_1Individual.expected (mkInd .departedStateFunctionary 99_999_999 noPlot) =
      (.established, some .basicUpToThreeYears) ∧
    evaluateArt390_1Individual.expected (mkInd .departedStateFunctionary 100_000_000 noPlot) =
      (.established, some .seriousThreeToSevenYears) ∧
    evaluateArt390_1Individual.expected (mkInd .departedStateFunctionary 249_999_999 promoPlot) =
      (.established, some .seriousThreeToSevenYears) ∧
    evaluateArt390_1Individual.expected (mkInd .departedStateFunctionary 250_000_000 promoPlot) =
      (.established, some .especiallySeriousSevenToTenYears) ∧
    evaluateArt390_1Individual.expected (mkInd .departedStateFunctionary 499_999_999 noPlot) =
      (.established, some .seriousThreeToSevenYears) ∧
    evaluateArt390_1Individual.expected (mkInd .departedStateFunctionary 500_000_000 noPlot) =
      (.established, some .especiallySeriousSevenToTenYears) ∧
    -- 3. 单位对有影响力的人行贿20万元（20_000_000分）±1分边界及500万元巨额仍封顶36个月单一档位
    evaluateArt390_1Unit.expected
      ⟨.established, benefitOk, singleTarget .incumbentCloseRelative, 19_999_999⟩ =
      (.negated, none) ∧
    evaluateArt390_1Unit.expected
      ⟨.established, benefitOk, singleTarget .incumbentCloseRelative, 20_000_000⟩ =
      (.established, some ⟨.upToThreeYearsOrDetention, .mandatoryConcurrentFine, true⟩) ∧
    evaluateArt390_1Unit.expected
      ⟨.established, benefitOk, singleTarget .departedStateFunctionary, 500_000_000⟩ =
      (.established, some ⟨.upToThreeYearsOrDetention, .mandatoryConcurrentFine, true⟩) := by
  dsimp only
  repeat (first | refine ⟨by decide, ?_⟩ | decide)

/-- 第390条之一十年封顶与第390条无期徒刑/没收财产上限差距全称定理：
对有影响力的人行贿罪（不论自然人三档还是单位单档）全部档位均设有不高于120个月（十年）的分则有期徒刑上限，
且一律排除无期徒刑与没收财产；而第390条第1款顶档允许无期徒刑及没收财产。 -/
theorem art390_vs_art390_1_tenYearCap_and_noLifeOrConfiscation :
    (∀ tier : Art390_1IndividualTier,
      let band := art390_1IndividualSentenceBand.expected tier
      ∃ hi : Nat,
        (briberyTermMonthBounds.expected band.custodial).2 = some hi ∧
        hi ≤ 120 ∧
        briberyTierAllowsLife.expected band.custodial = false ∧
        band.propertyPenalty = .mandatoryConcurrentFine) ∧
    (briberyTierAllowsLife.expected
      (art390SentenceBand.expected .especiallySeriousOrEspeciallyMajorLoss).custodial = true ∧
     (art390SentenceBand.expected .especiallySeriousOrEspeciallyMajorLoss).propertyPenalty =
      .concurrentFineOrConfiscation) := by
  refine ⟨?_, by decide⟩
  intro tier
  cases tier <;>
    simp [art390_1IndividualSentenceBand, briberyTermMonthBounds, briberyTierAllowsLife]

/-! ## 五、第392条介绍贿赂罪与 `贪污贿赂解释（二）`（2026-05-01）第3条双轨门槛、第17条五向定性转化 -/

/-- `贪污贿赂解释（二）` 第3条区分的两类被介绍行贿主体（介绍个人行贿 vs. 介绍单位行贿）。 -/
@[legal_model, legal_non_action] inductive BriberSubjectKind where
  | naturalPerson
  | unit
  deriving DecidableEq, Repr

/-- `贪污贿赂解释（二）`（2026-05-01）第3条第（一）至（四）项将介绍贿赂“情节严重”数额折半（个人5万、单位25万）的四类情节。 -/
@[legal_model, legal_non_action] inductive Art392SeriousPlot where
  | item1_threeOrMoreRequesters
  | item2_threeOrMoreStateFunctionaries
  | item3_illegitimateBenefitCausingPublicLoss
  | item4_adverseImpactOrSeriousConsequences
  deriving DecidableEq, Repr

@[legal_model] def art392SeriousPlots : LegalModel (List Art392SeriousPlot) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 3, "1"⟩,
        "向国家工作人员介绍贿赂，介绍个人行贿数额在十万元以上、介绍单位行贿数额在五十万元以上的，或者介绍个人行贿数额在五万元以上不满十万元、介绍单位行贿数额在二十五万元以上不满五十万元，具有下列情形之一的，应当认定为刑法第三百九十二条规定的“情节严重”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 3, "1.1"⟩,
        "（一）为三个以上请托人介绍贿赂的；"⟩,
        .authoritativeInterpretation, "第1项为三个以上请托人介绍贿赂。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 3, "1.2"⟩,
        "（二）向三个以上国家工作人员介绍贿赂的；"⟩,
        .authoritativeInterpretation, "第2项向三个以上国家工作人员介绍贿赂。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 3, "1.3"⟩,
        "（三）为请托人谋取不正当利益而介绍贿赂，致使公共财产、国家和人民利益遭受损失的；"⟩,
        .authoritativeInterpretation, "第3项为请托人谋取不正当利益介绍贿赂致公共财产、国家和人民利益受损。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 3, "1.4"⟩,
        "（四）造成恶劣影响或者其他严重后果的。"⟩,
        .authoritativeInterpretation, "第4项造成恶劣影响或者其他严重后果。"⟩]
     methods := [.literal]
     conclusion := "《贪污贿赂解释（二）》第3条确立介绍个人行贿10万元（有四项情节之一5万元）、介绍单位行贿50万元（有四项情节之一25万元）的双轨“情节严重”入罪标准。"
     scopeNote := "介绍单位行贿门槛为介绍个人行贿门槛的整5倍。" },
   [.item1_threeOrMoreRequesters,
    .item2_threeOrMoreStateFunctionaries,
    .item3_illegitimateBenefitCausingPublicLoss,
    .item4_adverseImpactOrSeriousConsequences]⟩

@[legal_model] def art392SeriousPlotTerms :
    LegalModel.EnumerationMapping art392SeriousPlots :=
  { entries := [
      ("为三个以上请托人介绍贿赂", [.item1_threeOrMoreRequesters]),
      ("向三个以上国家工作人员介绍贿赂", [.item2_threeOrMoreStateFunctionaries]),
      ("为请托人谋取不正当利益而介绍贿赂，致使公共财产、国家和人民利益遭受损失",
       [.item3_illegitimateBenefitCausingPublicLoss]),
      ("造成恶劣影响或者其他严重后果", [.item4_adverseImpactOrSeriousConsequences])] }

/-- 第392条第1款结合 `贪污贿赂解释（二）` 第3条、第17条第1款单纯介绍贿赂核验事实记录。 -/
@[legal_model] structure Art392BrokeringFacts where
  communicatedAndBrokeredBetweenRequesterAndOfficial : FactStatus
  bribeRealized : FactStatus
  briberSubject : BriberSubjectKind
  brokeredAmountFen : Nat
  requesterCount : Nat
  stateFunctionaryCount : Nat
  plot : Art392SeriousPlot → FactStatus

/-- `贪污贿赂解释（二）`（2026-05-01）第3条第392条“情节严重”双轨数额与情节判定规则。 -/
@[legal_model] def qualifiesArt392Serious :
    LegalModel (Art392BrokeringFacts → FactStatus) :=
  ⟨{ source := art392SeriousPlots.reading.source
     supporting := art392SeriousPlots.reading.supporting ++
       [⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 392 "1"
         "向国家工作人员介绍贿赂，情节严重的，处三年以下有期徒刑或者拘役，并处罚金。",
         .relatedProvision, "对应刑法第392条第1款“情节严重”入罪要件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "介绍个人行贿达10万元（或达5万元且具备四项情节之一），或介绍单位行贿达50万元（或达25万元且具备四项情节之一）的，认定为情节严重。"
     scopeNote := "请托人达3人以上自动满足第1项，国家工作人员达3人以上自动满足第2项。"
     assumptions := ["5万元=5_000_000分，10万元=10_000_000分，25万元=25_000_000分，50万元=50_000_000分。"]
     externalFacts := ["被介绍行贿主体类别（个人或单位）、介绍行贿数额、请托人人数、受贿公职人员人数及损失后果。"] },
   fun b =>
     let hasAnyPlot :=
       anyStatus [
         (b.plot .item1_threeOrMoreRequesters).or (FactStatus.ofBool (decide (3 ≤ b.requesterCount))),
         (b.plot .item2_threeOrMoreStateFunctionaries).or
           (FactStatus.ofBool (decide (3 ≤ b.stateFunctionaryCount))),
         b.plot .item3_illegitimateBenefitCausingPublicLoss,
         b.plot .item4_adverseImpactOrSeriousConsequences]
     match b.briberSubject with
     | .naturalPerson =>
       (FactStatus.ofBool (decide (10_000_000 ≤ b.brokeredAmountFen))).or
         ((FactStatus.ofBool (decide (5_000_000 ≤ b.brokeredAmountFen))).and hasAnyPlot)
     | .unit =>
       (FactStatus.ofBool (decide (50_000_000 ≤ b.brokeredAmountFen))).or
         ((FactStatus.ofBool (decide (25_000_000 ≤ b.brokeredAmountFen))).and hasAnyPlot)⟩

/-- 第392条第1款结合 `贪污贿赂解释（二）` 第3条、第17条第1款的单纯介绍贿赂罪定罪量刑判定。 -/
@[legal_model] def evaluateArt392PureBrokering :
    LegalModel (Art392BrokeringFacts → FactStatus × Option BriberySentenceBand) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 392 "1"
        "向国家工作人员介绍贿赂，情节严重的，处三年以下有期徒刑或者拘役，并处罚金。"
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 17, "1"⟩,
        "刑法第三百九十二条规定的“介绍贿赂”，是指在请托人和国家工作人员之间沟通关系、撮合条件，使贿赂行为得以实现的行为。"⟩,
        .authoritativeInterpretation, "介绍贿赂须在请托人与国家工作人员间沟通关系、撮合条件并使贿赂得以实现。"⟩,
       ⟨art392SeriousPlots.reading.source, .authoritativeInterpretation, "双轨数额与四类情节标准。"⟩]
     methods := [.literal, .systematic]
     conclusion := "在请托人与国家工作人员间沟通撮合使贿赂实现且达第3条情节严重标准的，构成介绍贿赂罪，处三年以下有期徒刑或者拘役，并处罚金。"
     scopeNote := "若同时共同实施行贿/受贿或截留贿赂款物，则依第17条第2、3款分流，不作单纯介绍贿赂处理。"
     externalFacts := ["沟通撮合事实、贿赂行为是否实现及第3条数额与情节要素。"] },
   fun b =>
     let convicted :=
       FactStatus.all [
         b.communicatedAndBrokeredBetweenRequesterAndOfficial,
         b.bribeRealized,
         qualifiesArt392Serious.expected b]
     if convicted = .established then
       (.established, some ⟨.upToThreeYearsOrDetention, .mandatoryConcurrentFine, false⟩)
     else
       (convicted, none)⟩

/-- 第392条第2款介绍贿赂人被追诉前主动交待：直接解锁“可以减轻处罚或者免除处罚”（无第390条第3款二阶附加门禁）。 -/
@[legal_model] def evaluateArt392PreFilingConfession :
    LegalModel (PreFilingTimingFacts → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 392 "2"
        "介绍贿赂人在被追诉前主动交待介绍贿赂行为的，可以减轻处罚或者免除处罚。"
     supporting := [
       ⟨qualifiesPreProsecutionBeforeFiling.reading.source, .authoritativeInterpretation,
        "被追诉前统一以刑事立案前为法定程序截点。"⟩]
     methods := [.literal, .systematic]
     conclusion := "介绍贿赂人在刑事立案前主动交待介绍贿赂行为的，无需附加犯罪较轻或重大案件突破要件即可解锁减轻或者免除处罚。"
     scopeNote := "体现立法鼓励居间撮合人及早瓦解行受贿秘密同盟的制度激励。"
     externalFacts := ["刑事立案前时点及主动交待介绍贿赂行为事实。"] },
   fun timing voluntarilyConfessed =>
     (qualifiesPreProsecutionBeforeFiling.expected timing).and voluntarilyConfessed⟩

/-- `贪污贿赂解释（二）`（2026-05-01）第17条第1至4款规定的五类居间撮合及衍生行为定罪处断方向。 -/
@[legal_model, legal_non_action] inductive BrokeringDisposition where
  | pureIntroducingBribesArt392
  | heavierOfArt392OrBriberyAccomplice
  | influenceBriberySingleArt388_1
  | cumulativeInfluenceBriberyAndOther
  | fraudArt266
  deriving DecidableEq, Repr

@[legal_model] def brokeringDispositions : LegalModel (List BrokeringDisposition) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 17, "1"⟩,
        "刑法第三百九十二条规定的“介绍贿赂”，是指在请托人和国家工作人员之间沟通关系、撮合条件，使贿赂行为得以实现的行为。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 17, "2"⟩,
        "实施介绍贿赂行为，又与请托人或者国家工作人员共同实施行贿或者受贿行为，同时构成介绍贿赂罪和行贿犯罪或者受贿犯罪共犯的，依照处罚较重的规定定罪处罚。"⟩,
        .authoritativeInterpretation, "第2款介绍贿赂并共同实施行贿或受贿的择一重罪处断。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 17, "3"⟩,
        "介绍贿赂过程中，在国家工作人员不知情的情况下收受请托人的财物占为己有，符合刑法第三百八十八条之一规定的，以利用影响力受贿罪定罪处罚；在国家工作人员不知情的情况下截留部分财物占为己有，同时构成利用影响力受贿罪和其他犯罪的，以利用影响力受贿罪和其他犯罪数罪并罚。"⟩,
        .authoritativeInterpretation, "第3款国家工作人员不知情下全额占为己有定利用影响力受贿罪、部分截留构成两罪的数罪并罚。"⟩,
       ⟨⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
          "2026-05-01", 17, "4"⟩,
        "以非法占有为目的，虚构与国家工作人员关系密切的事实，骗取请托人财物的，以诈骗罪定罪处罚。"⟩,
        .authoritativeInterpretation, "第4款虚构与国家工作人员关系密切骗取请托人财物的定诈骗罪。"⟩]
     methods := [.literal, .systematic]
     conclusion := "《贪污贿赂解释（二）》第17条构建居间贿赂行为五向分流：单纯介绍贿赂罪、与贿赂共犯择一重处、不知情全额收受定利用影响力受贿罪、不知情部分截留数罪并罚、虚构密切关系骗财定诈骗罪。"
     scopeNote := "利用影响力受贿罪数额门槛依《法释〔2016〕9号》第10条第1款参照受贿罪（3万元，或1万元+特殊情节）执行。" },
   [.pureIntroducingBribesArt392,
    .heavierOfArt392OrBriberyAccomplice,
    .influenceBriberySingleArt388_1,
    .cumulativeInfluenceBriberyAndOther,
    .fraudArt266]⟩

@[legal_model] def brokeringDispositionTerms :
    LegalModel.EnumerationMapping brokeringDispositions :=
  { entries := [
      ("沟通关系、撮合条件，使贿赂行为得以实现", [.pureIntroducingBribesArt392]),
      ("依照处罚较重的规定定罪处罚", [.heavierOfArt392OrBriberyAccomplice]),
      ("以利用影响力受贿罪定罪处罚", [.influenceBriberySingleArt388_1]),
      ("以利用影响力受贿罪和其他犯罪数罪并罚", [.cumulativeInfluenceBriberyAndOther]),
      ("以诈骗罪定罪处罚", [.fraudArt266])] }

/-- 介绍贿赂过程中收受请托人财物的截留部分与实际转交国家工作人员部分整数分拆分结构。 -/
@[legal_model] structure BrokeredFundSplit where
  interceptedFen : Nat
  deliveredToOfficialFen : Nat
  deriving DecidableEq, Repr

/-- `贪污贿赂解释（二）` 第17条第3款涉案财物拆分：
`interceptedFen = min rawInterceptedFen totalReceivedFen` 为截留自肥数额，
`deliveredToOfficialFen = totalReceivedFen - rawInterceptedFen` 为实际流向国家工作人员的贿赂数额。 -/
@[legal_model] def splitBrokeredFunds :
    LegalModel (Nat → Nat → BrokeredFundSplit) :=
  ⟨{ source := ⟨⟨.pending "fashi_2026_graft_ii" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释（二）",
        "2026-05-01", 17, "3"⟩,
        "介绍贿赂过程中，在国家工作人员不知情的情况下收受请托人的财物占为己有，符合刑法第三百八十八条之一规定的，以利用影响力受贿罪定罪处罚；在国家工作人员不知情的情况下截留部分财物占为己有，同时构成利用影响力受贿罪和其他犯罪的，以利用影响力受贿罪和其他犯罪数罪并罚。"⟩
     methods := [.literal, .systematic]
     conclusion := "请托人交予中间人的财物总额守恒拆分为中间人截留占为己有部分（评价第388条之一利用影响力受贿罪）与实际转交公职人员部分（评价第392条等其他犯罪）。"
     scopeNote := "当截留额不低于收受总额时转交额为0（全额截留）；当截留额严格介于0与收受总额之间时两翼均为正数（部分截留）。"
     assumptions := ["两翼金额均按同一涉案财物计价基准以整数分核定。"]
     externalFacts := ["请托人交付中间人财物总分值及中间人私自截留占为己有分值。"] },
   fun totalReceivedFen rawInterceptedFen =>
     ⟨min rawInterceptedFen totalReceivedFen, totalReceivedFen - rawInterceptedFen⟩⟩

/-- `贪污贿赂解释（二）`（2026-05-01）第17条第1至4款居间贿赂综合转化核验事实记录。 -/
@[legal_model] structure BrokeringTransformationFacts where
  fabricatedCloseRelationToDefraud : FactStatus
  communicatedAndBrokered : FactStatus
  totalReceivedFromRequesterFen : Nat
  rawInterceptedByBrokerFen : Nat
  officialUnawareOfInterception : FactStatus
  fitsArt388_1SubjectAndInfluence : FactStatus
  hasArt388_1ReducedEntryPlot : FactStatus
  briberSubject : BriberSubjectKind
  bribeRealizedWithOfficial : FactStatus
  requesterCount : Nat
  stateFunctionaryCount : Nat
  art392Plot : Art392SeriousPlot → FactStatus
  coImplementedBriberyAccomplice : FactStatus
  otherCrimeConstitutedOnDeliveredPart : FactStatus

/-- `贪污贿赂解释（二）`（2026-05-01）第17条第1至4款五向定性转化总判定模型。 -/
@[legal_model] def evaluateBrokeringTransformation :
    LegalModel (BrokeringTransformationFacts → FactStatus × Option BrokeringDisposition) :=
  ⟨{ source := brokeringDispositions.reading.source
     supporting := brokeringDispositions.reading.supporting ++
       [⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 392 "1"
         "向国家工作人员介绍贿赂，情节严重的，处三年以下有期徒刑或者拘役，并处罚金。",
         .relatedProvision, "第392条第1款介绍贿赂罪母法依据。"⟩,
        ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 10, "1"⟩,
         "刑法第三百八十八条之一规定的利用影响力受贿罪的定罪量刑适用标准，参照本解释关于受贿罪的规定执行。"⟩,
         .authoritativeInterpretation, "利用影响力受贿罪入罪数额参照受贿罪执行（3万元，或1万元+较重情节）。"⟩,
        ⟨⟨⟨.pending "fashi_2016_9" "最高人民法院、最高人民检察院关于办理贪污贿赂刑事案件适用法律若干问题的解释",
           "2016-04-18", 1, "1"⟩,
         "贪污或者受贿数额在三万元以上不满二十万元的，应当认定为刑法第三百八十三条第一款规定的“数额较大”，依法判处三年以下有期徒刑或者拘役，并处罚金。"⟩,
         .authoritativeInterpretation, "受贿罪（及参照执行的利用影响力受贿罪）数额较大起点为3万元（3,000,000分），具备较重情节时为1万元（1,000,000分）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "先核验是否属虚构密切关系骗财（定诈骗罪）；排除诈骗后，若在国家工作人员不知情下截留款物构成第388条之一利用影响力受贿罪，全额截留或余部不构成他罪的定利用影响力受贿罪一罪，部分截留且余部构成介绍贿赂罪或其他犯罪的实行数罪并罚；不存在不知情截留成罪的，在介绍贿赂达情节严重基础上按是否共同实施行受贿分流为择一重处或单纯介绍贿赂罪。"
     scopeNote := "国家工作人员对收受财物知情并形成受贿故意时不属于第17条第3款“不知情”截留，应转按受贿共犯或第17条第2款评价。"
     assumptions := ["第388条之一利用影响力受贿罪入罪数额参照受贿罪取3万元（3_000_000分）及1万元（1_000_000分）+情节。"]
     externalFacts := ["是否虚构密切关系非法占有、国家工作人员是否不知情、收受总额与截留额、第388条之一主体与影响力要件、共同实施行受贿及余部犯罪构成事实。"] },
   fun f =>
     match f.fabricatedCloseRelationToDefraud with
     | .established => (.established, some .fraudArt266)
     | .undetermined => (.undetermined, none)
     | .negated =>
       let split := splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen
       let art388_1AmountOk :=
         (FactStatus.ofBool (decide (3_000_000 ≤ split.interceptedFen))).or
           ((FactStatus.ofBool (decide (1_000_000 ≤ split.interceptedFen))).and
             f.hasArt388_1ReducedEntryPlot)
       let constitutesArt388_1 :=
         FactStatus.all [
           f.communicatedAndBrokered,
           f.officialUnawareOfInterception,
           f.fitsArt388_1SubjectAndInfluence,
           art388_1AmountOk]
       let deliveredBrokering : Art392BrokeringFacts :=
         ⟨f.communicatedAndBrokered,
          f.bribeRealizedWithOfficial,
          f.briberSubject,
          split.deliveredToOfficialFen,
          f.requesterCount,
          f.stateFunctionaryCount,
          f.art392Plot⟩
       let deliveredArt392 := (evaluateArt392PureBrokering.expected deliveredBrokering).1
       let otherCrimeOnDelivered := deliveredArt392.or f.otherCrimeConstitutedOnDeliveredPart
       match constitutesArt388_1 with
       | .established =>
         if split.deliveredToOfficialFen == 0 then
           (.established, some .influenceBriberySingleArt388_1)
         else
           match otherCrimeOnDelivered with
           | .established => (.established, some .cumulativeInfluenceBriberyAndOther)
           | .negated => (.established, some .influenceBriberySingleArt388_1)
           | .undetermined => (.undetermined, none)
       | .undetermined => (.undetermined, none)
       | .negated =>
         if deliveredArt392 = .established then
           match f.coImplementedBriberyAccomplice with
           | .established => (.established, some .heavierOfArt392OrBriberyAccomplice)
           | .negated => (.established, some .pureIntroducingBribesArt392)
           | .undetermined => (.undetermined, none)
         else
           (deliveredArt392, none)⟩

theorem art392DualThreshold_serious_iff (b : Art392BrokeringFacts) :
    let hasPlot :=
      (b.plot .item1_threeOrMoreRequesters = .established ∨ 3 ≤ b.requesterCount) ∨
      (b.plot .item2_threeOrMoreStateFunctionaries = .established ∨ 3 ≤ b.stateFunctionaryCount) ∨
      b.plot .item3_illegitimateBenefitCausingPublicLoss = .established ∨
      b.plot .item4_adverseImpactOrSeriousConsequences = .established
    let seriousCond :=
      match b.briberSubject with
      | .naturalPerson =>
        10_000_000 ≤ b.brokeredAmountFen ∨ (5_000_000 ≤ b.brokeredAmountFen ∧ hasPlot)
      | .unit =>
        50_000_000 ≤ b.brokeredAmountFen ∨ (25_000_000 ≤ b.brokeredAmountFen ∧ hasPlot)
    (qualifiesArt392Serious.expected b = .established ↔ seriousCond) ∧
    (evaluateArt392PureBrokering.expected b =
        (.established, some ⟨.upToThreeYearsOrDetention, .mandatoryConcurrentFine, false⟩) ↔
      b.communicatedAndBrokeredBetweenRequesterAndOfficial = .established ∧
      b.bribeRealized = .established ∧
      seriousCond) := by
  dsimp only
  have hser :
      qualifiesArt392Serious.expected b = .established ↔
        match b.briberSubject with
        | .naturalPerson =>
          10_000_000 ≤ b.brokeredAmountFen ∨
            (5_000_000 ≤ b.brokeredAmountFen ∧
              ((b.plot .item1_threeOrMoreRequesters = .established ∨ 3 ≤ b.requesterCount) ∨
               (b.plot .item2_threeOrMoreStateFunctionaries = .established ∨ 3 ≤ b.stateFunctionaryCount) ∨
               b.plot .item3_illegitimateBenefitCausingPublicLoss = .established ∨
               b.plot .item4_adverseImpactOrSeriousConsequences = .established))
        | .unit =>
          50_000_000 ≤ b.brokeredAmountFen ∨
            (25_000_000 ≤ b.brokeredAmountFen ∧
              ((b.plot .item1_threeOrMoreRequesters = .established ∨ 3 ≤ b.requesterCount) ∨
               (b.plot .item2_threeOrMoreStateFunctionaries = .established ∨ 3 ≤ b.stateFunctionaryCount) ∨
               b.plot .item3_illegitimateBenefitCausingPublicLoss = .established ∨
               b.plot .item4_adverseImpactOrSeriousConsequences = .established)) := by
    unfold qualifiesArt392Serious
    rcases b with ⟨c1, c2, subj, amt, reqs, offs, pl⟩
    cases subj <;>
      dsimp only <;>
      simp [anyStatus, or_established_iff, FactStatus.and_eq_established_iff,
        ofBool_established_iff]
  refine ⟨hser, ?_⟩
  unfold evaluateArt392PureBrokering
  dsimp only
  split
  · rename_i hconv
    simp only [FactStatus.all, FactStatus.and_eq_established_iff] at hconv
    rcases hconv with ⟨hc, hr, hs, _⟩
    exact ⟨fun _ => ⟨hc, hr, hser.mp hs⟩, fun _ => rfl⟩
  · rename_i hnconv
    constructor
    · intro h; exact nomatch (Prod.mk.inj h).2
    · intro ⟨hc, hr, hs⟩
      exfalso
      apply hnconv
      simp [FactStatus.all, hc, hr, hser.mpr hs, FactStatus.and_established]

theorem art392DualThreshold_fen_and_count_boundaries :
    let noPlot : Art392SeriousPlot → FactStatus := fun _ => .negated
    let lossPlot : Art392SeriousPlot → FactStatus :=
      fun | .item3_illegitimateBenefitCausingPublicLoss => .established | _ => .negated
    let impactPlot : Art392SeriousPlot → FactStatus :=
      fun | .item4_adverseImpactOrSeriousConsequences => .established | _ => .negated
    let mkB (subj : BriberSubjectKind) (amt reqs offs : Nat)
        (p : Art392SeriousPlot → FactStatus) : Art392BrokeringFacts :=
      ⟨.established, .established, subj, amt, reqs, offs, p⟩
    let band : BriberySentenceBand :=
      ⟨.upToThreeYearsOrDetention, .mandatoryConcurrentFine, false⟩
    -- 1. 介绍个人行贿：无情节10万元（9_999_999 vs 10_000_000分）、有情节5万元（4_999_999 vs 5_000_000分）及3名请托人/3名国家工作人员人数边界
    evaluateArt392PureBrokering.expected (mkB .naturalPerson 9_999_999 1 1 noPlot) =
      (.negated, none) ∧
    evaluateArt392PureBrokering.expected (mkB .naturalPerson 10_000_000 1 1 noPlot) =
      (.established, some band) ∧
    evaluateArt392PureBrokering.expected (mkB .naturalPerson 4_999_999 3 1 noPlot) =
      (.negated, none) ∧
    evaluateArt392PureBrokering.expected (mkB .naturalPerson 5_000_000 2 1 noPlot) =
      (.negated, none) ∧
    evaluateArt392PureBrokering.expected (mkB .naturalPerson 5_000_000 3 1 noPlot) =
      (.established, some band) ∧
    evaluateArt392PureBrokering.expected (mkB .naturalPerson 5_000_000 1 2 noPlot) =
      (.negated, none) ∧
    evaluateArt392PureBrokering.expected (mkB .naturalPerson 5_000_000 1 3 noPlot) =
      (.established, some band) ∧
    evaluateArt392PureBrokering.expected (mkB .naturalPerson 5_000_000 1 1 lossPlot) =
      (.established, some band) ∧
    evaluateArt392PureBrokering.expected (mkB .naturalPerson 5_000_000 1 1 impactPlot) =
      (.established, some band) ∧
    -- 2. 介绍单位行贿：无情节50万元（49_999_999 vs 50_000_000分）、有情节25万元（24_999_999 vs 25_000_000分）五倍门槛差
    evaluateArt392PureBrokering.expected (mkB .unit 49_999_999 1 1 noPlot) =
      (.negated, none) ∧
    evaluateArt392PureBrokering.expected (mkB .unit 50_000_000 1 1 noPlot) =
      (.established, some band) ∧
    evaluateArt392PureBrokering.expected (mkB .unit 24_999_999 3 1 noPlot) =
      (.negated, none) ∧
    evaluateArt392PureBrokering.expected (mkB .unit 25_000_000 2 2 noPlot) =
      (.negated, none) ∧
    evaluateArt392PureBrokering.expected (mkB .unit 25_000_000 3 1 noPlot) =
      (.established, some band) ∧
    evaluateArt392PureBrokering.expected (mkB .unit 25_000_000 1 3 noPlot) =
      (.established, some band) ∧
    -- 3. 贿赂未得以实现时不构成第392条既遂入罪
    evaluateArt392PureBrokering.expected
      ⟨.established, .negated, .naturalPerson, 20_000_000, 1, 1, noPlot⟩ =
      (.negated, none) := by
  dsimp only
  repeat (first | refine ⟨by decide, ?_⟩ | decide)

theorem art392PreFilingConfession_iff_and_art390_exemption_contrast
    (timing : PreFilingTimingFacts) (confessed : FactStatus) :
    (evaluateArt392PreFilingConfession.expected timing confessed = .established ↔
      timing.beforeCriminalCaseFiling = .established ∧ confessed = .established) ∧
    -- 对比：同样在刑事立案前主动交待且无犯罪较轻/重大案件突破/重大立功时，第392条第2款直接解锁免除处罚，而第390条第3款仅停留在从轻或减轻处罚
    evaluateArt392PreFilingConfession.expected ⟨.established⟩ .established = .established ∧
    evaluateArt392PreFilingConfession.expected ⟨.negated⟩ .established = .negated ∧
    evaluateArt392PreFilingConfession.expected ⟨.established⟩ .negated = .negated ∧
    evaluateArt390PreFilingConfession.expected
      ⟨⟨.established⟩, .established, .negated, .negated, .negated⟩ =
      (.established, some .leniencyOrMitigation) := by
  refine ⟨?_, by decide⟩
  simp [evaluateArt392PreFilingConfession, qualifiesPreProsecutionBeforeFiling,
    FactStatus.and_eq_established_iff]

theorem brokeredFundSplit_conservation_and_partial_iff (totalFen rawInterceptedFen : Nat) :
    let s := splitBrokeredFunds.expected totalFen rawInterceptedFen
    s.interceptedFen + s.deliveredToOfficialFen = totalFen ∧
    s.interceptedFen ≤ totalFen ∧
    (s.deliveredToOfficialFen = 0 ↔ totalFen ≤ rawInterceptedFen) ∧
    (0 < s.interceptedFen ∧ 0 < s.deliveredToOfficialFen ↔
      0 < rawInterceptedFen ∧ rawInterceptedFen < totalFen) := by
  simp only [splitBrokeredFunds]
  omega

theorem art17BrokeringTransformation_fiveWay_iff (f : BrokeringTransformationFacts) :
    let split := splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen
    let art388_1Est :=
      f.communicatedAndBrokered = .established ∧
      f.officialUnawareOfInterception = .established ∧
      f.fitsArt388_1SubjectAndInfluence = .established ∧
      (3_000_000 ≤ split.interceptedFen ∨
       (1_000_000 ≤ split.interceptedFen ∧ f.hasArt388_1ReducedEntryPlot = .established))
    let art388_1Neg :=
      f.communicatedAndBrokered = .negated ∨
      f.officialUnawareOfInterception = .negated ∨
      f.fitsArt388_1SubjectAndInfluence = .negated ∨
      (¬(3_000_000 ≤ split.interceptedFen) ∧
       (¬(1_000_000 ≤ split.interceptedFen) ∨ f.hasArt388_1ReducedEntryPlot = .negated))
    let remFacts : Art392BrokeringFacts :=
      ⟨f.communicatedAndBrokered, f.bribeRealizedWithOfficial, f.briberSubject,
       split.deliveredToOfficialFen, f.requesterCount, f.stateFunctionaryCount, f.art392Plot⟩
    let remArt392 := (evaluateArt392PureBrokering.expected remFacts).1
    (evaluateBrokeringTransformation.expected f = (.established, some .fraudArt266) ↔
      f.fabricatedCloseRelationToDefraud = .established) ∧
    (evaluateBrokeringTransformation.expected f =
        (.established, some .cumulativeInfluenceBriberyAndOther) ↔
      f.fabricatedCloseRelationToDefraud = .negated ∧
      art388_1Est ∧
      split.deliveredToOfficialFen ≠ 0 ∧
      (remArt392 = .established ∨ f.otherCrimeConstitutedOnDeliveredPart = .established)) ∧
    (evaluateBrokeringTransformation.expected f =
        (.established, some .influenceBriberySingleArt388_1) ↔
      f.fabricatedCloseRelationToDefraud = .negated ∧
      art388_1Est ∧
      (split.deliveredToOfficialFen = 0 ∨
       (remArt392 = .negated ∧ f.otherCrimeConstitutedOnDeliveredPart = .negated))) ∧
    (evaluateBrokeringTransformation.expected f =
        (.established, some .heavierOfArt392OrBriberyAccomplice) ↔
      f.fabricatedCloseRelationToDefraud = .negated ∧
      art388_1Neg ∧
      remArt392 = .established ∧
      f.coImplementedBriberyAccomplice = .established) ∧
    (evaluateBrokeringTransformation.expected f =
        (.established, some .pureIntroducingBribesArt392) ↔
      f.fabricatedCloseRelationToDefraud = .negated ∧
      art388_1Neg ∧
      remArt392 = .established ∧
      f.coImplementedBriberyAccomplice = .negated) := by
  dsimp only
  have h388Est :
      FactStatus.all [
        f.communicatedAndBrokered,
        f.officialUnawareOfInterception,
        f.fitsArt388_1SubjectAndInfluence,
        (FactStatus.ofBool (decide (3_000_000 ≤ (splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen).interceptedFen))).or
          ((FactStatus.ofBool (decide (1_000_000 ≤ (splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen).interceptedFen))).and
            f.hasArt388_1ReducedEntryPlot)] = .established ↔
        (f.communicatedAndBrokered = .established ∧
         f.officialUnawareOfInterception = .established ∧
         f.fitsArt388_1SubjectAndInfluence = .established ∧
         (3_000_000 ≤ (splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen).interceptedFen ∨
          (1_000_000 ≤ (splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen).interceptedFen ∧
           f.hasArt388_1ReducedEntryPlot = .established))) := by
    simp [FactStatus.all, FactStatus.and_eq_established_iff, or_established_iff,
      ofBool_established_iff]
  have h388Neg :
      FactStatus.all [
        f.communicatedAndBrokered,
        f.officialUnawareOfInterception,
        f.fitsArt388_1SubjectAndInfluence,
        (FactStatus.ofBool (decide (3_000_000 ≤ (splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen).interceptedFen))).or
          ((FactStatus.ofBool (decide (1_000_000 ≤ (splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen).interceptedFen))).and
            f.hasArt388_1ReducedEntryPlot)] = .negated ↔
        (f.communicatedAndBrokered = .negated ∨
         f.officialUnawareOfInterception = .negated ∨
         f.fitsArt388_1SubjectAndInfluence = .negated ∨
         (¬(3_000_000 ≤ (splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen).interceptedFen) ∧
          (¬(1_000_000 ≤ (splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen).interceptedFen) ∨
           f.hasArt388_1ReducedEntryPlot = .negated))) := by
    simp [FactStatus.all, and_eq_negated_iff, FactStatus.or_eq_negated_iff,
      ofBool_negated_iff]
  rw [← h388Est, ← h388Neg]
  unfold evaluateBrokeringTransformation
  dsimp only
  generalize hc388 :
    FactStatus.all [
      f.communicatedAndBrokered,
      f.officialUnawareOfInterception,
      f.fitsArt388_1SubjectAndInfluence,
      (FactStatus.ofBool (decide (3_000_000 ≤ (splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen).interceptedFen))).or
        ((FactStatus.ofBool (decide (1_000_000 ≤ (splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen).interceptedFen))).and
          f.hasArt388_1ReducedEntryPlot)] = c388
  generalize hrem :
    (evaluateArt392PureBrokering.expected
      ⟨f.communicatedAndBrokered, f.bribeRealizedWithOfficial, f.briberSubject,
       (splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen).deliveredToOfficialFen,
       f.requesterCount, f.stateFunctionaryCount, f.art392Plot⟩).1 = remArt392
  generalize hdel :
    (splitBrokeredFunds.expected f.totalReceivedFromRequesterFen f.rawInterceptedByBrokerFen).deliveredToOfficialFen = delFen
  rcases f with ⟨fab, _, _, _, _, _, _, _, _, _, _, _, coImp, otherRem⟩
  dsimp only
  by_cases hz : delFen = 0
  · subst hz
    cases fab <;> cases c388 <;> cases remArt392 <;> cases otherRem <;> cases coImp <;> decide
  · have hbeq : (delFen == 0) = false := beq_eq_false_iff_ne.mpr hz
    cases fab <;> cases c388 <;> cases remArt392 <;> cases otherRem <;> cases coImp <;>
      simp [hz, hbeq, FactStatus.or]

theorem art17BrokeringTransformation_interception_and_accomplice_boundaries :
    let noPlot : Art392SeriousPlot → FactStatus := fun _ => .negated
    let mkT (fab : FactStatus) (total rawInt : Nat) (unaware fit388 plot388 : FactStatus)
        (subj : BriberSubjectKind) (coImp otherRem : FactStatus) :
        BrokeringTransformationFacts :=
      ⟨fab, .established, total, rawInt, unaware, fit388, plot388,
       subj, .established, 1, 1, noPlot, coImp, otherRem⟩
    -- 1. 第17条第4款：虚构与国家工作人员关系密切骗取请托人财物 → 定诈骗罪
    evaluateBrokeringTransformation.expected
      (mkT .established 15_000_000 15_000_000 .established .negated .negated .naturalPerson .negated .negated) =
      (.established, some .fraudArt266) ∧
    -- 2. 第17条第3款前段：国家工作人员不知情，全额截留15万元（delivered = 0，即使外部标记余部他罪也不误判部分截留并罚）→ 定利用影响力受贿罪一罪
    evaluateBrokeringTransformation.expected
      (mkT .negated 15_000_000 15_000_000 .established .established .negated .naturalPerson .negated .established) =
      (.established, some .influenceBriberySingleArt388_1) ∧
    -- 3. 截留149,999.99元、余部1分且余部构成他罪（delivered = 1 ≠ 0）→ 数罪并罚（精确锚定 delivered == 0 零值截点）
    evaluateBrokeringTransformation.expected
      (mkT .negated 15_000_000 14_999_999 .established .established .negated .naturalPerson .negated .established) =
      (.established, some .cumulativeInfluenceBriberyAndOther) ∧
    -- 4. 第17条第3款后段：收受个人请托15万元，不知情截留5万元（≥3万第388条之一门槛），转交10万元（≥10万第392条个人门槛）→ 利用影响力受贿罪与介绍贿赂罪数罪并罚
    evaluateBrokeringTransformation.expected
      (mkT .negated 15_000_000 5_000_000 .established .established .negated .naturalPerson .negated .negated) =
      (.established, some .cumulativeInfluenceBriberyAndOther) ∧
    -- 5. 同一笔15万元若系单位请托（截留5万≥3万，转交10万<50万单位介绍贿赂门槛，无其他犯罪）→ 仅构成利用影响力受贿罪一罪
    evaluateBrokeringTransformation.expected
      (mkT .negated 15_000_000 5_000_000 .established .established .negated .unit .negated .negated) =
      (.established, some .influenceBriberySingleArt388_1) ∧
    -- 6. 收受个人请托149,999.99元，截留5万元，转交99,999.99元（差1分未达第392条10万元门槛）→ 仅构成利用影响力受贿罪一罪
    evaluateBrokeringTransformation.expected
      (mkT .negated 14_999_999 5_000_000 .established .established .negated .naturalPerson .negated .negated) =
      (.established, some .influenceBriberySingleArt388_1) ∧
    -- 7. 第388条之一截留入罪数额±1分边界：无情节29,999.99元 vs 30,000.00元，有较重情节9,999.99元 vs 10,000.00元
    evaluateBrokeringTransformation.expected
      (mkT .negated 12_999_999 2_999_999 .established .established .negated .naturalPerson .negated .negated) =
      (.established, some .pureIntroducingBribesArt392) ∧
    evaluateBrokeringTransformation.expected
      (mkT .negated 13_000_000 3_000_000 .established .established .negated .naturalPerson .negated .negated) =
      (.established, some .cumulativeInfluenceBriberyAndOther) ∧
    evaluateBrokeringTransformation.expected
      (mkT .negated 5_999_999 999_999 .established .established .established .naturalPerson .negated .negated) =
      (.negated, none) ∧
    evaluateBrokeringTransformation.expected
      (mkT .negated 6_000_000 1_000_000 .established .established .established .naturalPerson .negated .negated) =
      (.established, some .influenceBriberySingleArt388_1) ∧
    -- 8. 第17条第1款与第2款：无不知情截留时，单纯撮合10万元定第392条介绍贿赂罪，又共同实施行受贿的择一重罪处断
    evaluateBrokeringTransformation.expected
      (mkT .negated 10_000_000 0 .negated .negated .negated .naturalPerson .negated .negated) =
      (.established, some .pureIntroducingBribesArt392) ∧
    evaluateBrokeringTransformation.expected
      (mkT .negated 10_000_000 0 .negated .negated .negated .naturalPerson .established .negated) =
      (.established, some .heavierOfArt392OrBriberyAccomplice) := by
  dsimp only
  repeat (first | refine ⟨by decide, ?_⟩ | decide)

@[legal_model] def briberSubjectKinds : LegalModel (List BriberSubjectKind) :=
  ⟨{ source := art392SeriousPlots.reading.source
     methods := [.literal]
     conclusion := "《贪污贿赂解释（二）》第3条区分介绍个人行贿与介绍单位行贿两类被介绍行贿主体，分别适用不同的定量数额门槛。"
     scopeNote := "仅按被介绍行贿一方为自然人或单位划分介绍贿赂数额轨道。" },
   [.naturalPerson, .unit]⟩

@[legal_model] def briberSubjectKindTerms : LegalModel.EnumerationMapping briberSubjectKinds :=
  { entries := [
      ("介绍个人行贿", [.naturalPerson]),
      ("介绍单位行贿", [.unit])] }

-- 量刑档位严格阶梯序值及全部36个法律模型法源条号、增设号与款项定位回归核验。
example :
    [none, some .basic, some .seriousOrMajorLoss,
     some .especiallySeriousOrEspeciallyMajorLoss].map art390TierRank = [0, 1, 2, 3] := rfl

example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun t =>
        (t.provision.article, t.provision.paragraph)
    [briberyCustodialTiers.reading,
     briberyPropertyPenalties.reading,
     briberyTermMonthBounds.reading,
     briberyMonthsWithinTier.reading,
     briberyTierAllowsLife.reading,
     illegitimateBenefitGrounds.reading,
     qualifiesSeekingIllegitimateBenefit.reading,
     art389BribeModalities.reading,
     art389ExtortedSafeHarbor.reading,
     art389ActiveBriberyConduct.reading,
     officialSolicitationAggravatedLiability.reading,
     art7BriberyEntryPlots.reading,
     art390SeverityTiers.reading,
     evaluateArt390Ladder.reading,
     art390SentenceBand.reading,
     art390HeavyPunishmentFactors.reading,
     art390HeavyPunishmentApplies.reading,
     art390ExemptionTriggers.reading,
     art390ConfessionLeniencyTiers.reading,
     qualifiesPreProsecutionBeforeFiling.reading,
     qualifiesMinorCrimeAndMajorCase.reading,
     evaluateArt390PreFilingConfession.reading,
     publicPropertyBriberyDispositions.reading,
     evaluatePublicPropertyBribery.reading,
     influentialBribeTargets.reading,
     art390_1IndividualTiers.reading,
     evaluateArt390_1Individual.reading,
     art390_1IndividualSentenceBand.reading,
     evaluateArt390_1Unit.reading,
     art392SeriousPlots.reading,
     qualifiesArt392Serious.reading,
     evaluateArt392PureBrokering.reading,
     evaluateArt392PreFilingConfession.reading,
     brokeringDispositions.reading,
     splitBrokeredFunds.reading,
     evaluateBrokeringTransformation.reading].map positions =
    [[(390, "1"), (.inserted 390 1, "1"), (392, "1")],
     [(390, "1"), (.inserted 390 1, "1"), (392, "1")],
     [(390, "1"), (.inserted 390 1, "1")],
     [(390, "1")],
     [(390, "1"), (.inserted 390 1, "1")],
     [(12, "1"), (12, "2")],
     [(12, "1"), (12, "2")],
     [(389, "1"), (389, "2")],
     [(389, "3"), (389, "1")],
     [(389, "1"), (389, "2"), (389, "3"), (7, "1")],
     [(385, "1"), (386, "1")],
     [(7, "2"), (7, "2.1"), (7, "2.2"), (7, "2.3"), (7, "2.4"), (7, "2.5"), (7, "2.6")],
     [(390, "1")],
     [(390, "1"), (389, "1"), (7, "1"), (7, "2"), (8, "1"), (8, "2"), (9, "1"), (9, "2")],
     [(390, "1")],
     [(390, "2"), (390, "2.1"), (390, "2.2"), (390, "2.3"), (390, "2.4"), (390, "2.5"), (390, "2.6"), (390, "2.7")],
     [(390, "2"), (390, "2.1"), (390, "2.2"), (390, "2.3"), (390, "2.4"), (390, "2.5"), (390, "2.6"), (390, "2.7"), (390, "1")],
     [(390, "3")],
     [(390, "3")],
     [(13, "1"), (390, "3")],
     [(14, "1"), (14, "2"), (390, "3")],
     [(390, "3"), (13, "1"), (7, "1"), (14, "1")],
     [(20, "1")],
     [(20, "1"), (390, "2.2")],
     [(.inserted 390 1, "1")],
     [(.inserted 390 1, "1")],
     [(.inserted 390 1, "1"), (10, "2")],
     [(.inserted 390 1, "1")],
     [(.inserted 390 1, "2"), (.inserted 390 1, "1"), (10, "3")],
     [(3, "1"), (3, "1.1"), (3, "1.2"), (3, "1.3"), (3, "1.4")],
     [(3, "1"), (3, "1.1"), (3, "1.2"), (3, "1.3"), (3, "1.4"), (392, "1")],
     [(392, "1"), (17, "1"), (3, "1")],
     [(392, "2"), (13, "1")],
     [(17, "1"), (17, "2"), (17, "3"), (17, "4")],
     [(17, "3")],
     [(17, "1"), (17, "2"), (17, "3"), (17, "4"), (392, "1"), (10, "1"), (1, "1")]] := rfl

end CnLaw.Semantics.Criminal.GeneralProvisions.BribeOfferingAndMediation
