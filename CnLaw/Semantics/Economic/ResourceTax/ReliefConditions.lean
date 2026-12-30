import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 资源税的自用例外、税收减免、核算要件与第16条全部法定用语界定
《中华人民共和国资源税法》（`cn_05_056`，2019-08-26 通过，2020-09-01 施行，权威版别键 `"2019-08-26"`）
官方分条语料：`corpus/national/cn_05_056/articles/第005条.md` 至 `第008条.md`、`第016条.md`
参考原文链接：https://shanghai.chinatax.gov.cn/zcfw/zcfgk/zys/202005/t453526.html
-/

namespace CnLaw.Semantics.Economic.ResourceTax.ReliefConditions
open CnLaw CnLaw.Organization

@[legal_auxiliary "区分在同一减征条款中任一成立与全部不成立"]
private theorem alternative (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值析取否定的逻辑等价引理。"]
private theorem alternative_negated (x y : FactStatus) :
    x.or y = .negated ↔ x = .negated ∧ y = .negated := by
  cases x <;> cases y <;> decide

/-- 限本纳税人开采或生产的应税产品自用。输出仅指是否命中不缴税例外。 -/
@[legal_model] def continuousUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2019-08-26", 5, "1"⟩,
        "纳税人开采或者生产应税产品自用的，应当依照本法规定缴纳资源税；但是，自用于连续生产应税产品的，不缴纳资源税。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.pending "mof-sta-2025-12" "财政部 税务总局关于明确资源税有关政策执行口径的公告",
        "2025-12-01", 6, "1"⟩,
        "纳税人开采或者生产应税产品并将其自用于连续生产应税产品，是指纳税人将应税产品作为直接材料生产最终应税产品并构成最终应税产品的实体。"⟩,
        .relatedProvision, "第六部分明确直接材料与实体要求。"⟩]
     conclusion := "连续生产的最终产品须应税，自用产品作直接材料并构成最终产品实体。"
     scopeNote := "依财政部、税务总局公告2025年第12号第六部分核对连续生产事实，不追调已处理事项。"
     externalFacts := ["最终应税产品、用作直接材料、构成该产品实体。"] },
   fun taxable direct physical => taxable.and (direct.and physical)⟩

theorem continuous_use_iff (t d p : FactStatus) :
    continuousUse.expected t d p = .established ↔
      t = .established ∧ d = .established ∧ p = .established := by
  simp only [continuousUse, FactStatus.and_eq_established_iff]

theorem physical_input_only (p : FactStatus) :
    continuousUse.expected .established .established p = p := by
  cases p <;> rfl

@[legal_source] def art5p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 5, "1"⟩
  quotation := "纳税人开采或者生产应税产品自用的，应当依照本法规定缴纳资源税；但是，自用于连续生产应税产品的，不缴纳资源税。"

/-- 第5条完整自用纳税义务判断：自用应税产品须缴税，但自用于连续生产应税产品的免除该义务。 -/
@[legal_model] def selfUseTaxDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  art5p1.literalModel
    "纳税人自用开采或生产的应税产品时，仅当未用于连续生产应税产品才负缴纳资源税义务；用于连续生产应税产品的直接排除纳税义务。"
    "输入 `forContinuousProduction` 可直接接入 `continuousUse.expected`；不替代其他法定免税减税事由。"
    (fun selfUse forContinuousProduction => selfUse.and forContinuousProduction.not)
    (externalFacts := ["是否开采或者生产应税产品自用、是否自用于连续生产应税产品。"])

theorem selfUseTaxDuty_established_iff (s c : FactStatus) :
    selfUseTaxDuty.expected s c = .established ↔ s = .established ∧ c = .negated := by
  cases s <;> cases c <;> decide

theorem selfUseTaxDuty_negated_iff (s c : FactStatus) :
    selfUseTaxDuty.expected s c = .negated ↔ s = .negated ∨ c = .established := by
  cases s <;> cases c <;> decide

/-- 同一座矿山的设计开采月数、原设计储量及剩余储量。 -/
@[legal_model] def byReserve :
    LegalModel (Nat → Nat → Nat → Option Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2019-08-26", 16, "1.7"⟩,
        "（七）衰竭期矿山，是指设计开采年限超过十五年，且剩余可开采储量下降到原设计可开采储量的百分之二十以下或者剩余开采年限不超过五年的矿山。衰竭期矿山以开采企业下属的单个矿山为单位确定。"⟩
     methods := [.literal]
     conclusion := "设计年限超过十五年，并且剩余可采储量不超过原设计量的五分之一。"
     scopeNote := "限依法采用储量标准的单矿山。零设计量不能形成有效比例。"
     externalFacts := ["设计开采年限折为整月，原设计与当前可采储量采用同一计量单位。"] },
   fun design initial remaining =>
     if initial = 0 then none else some (decide (180 < design ∧ 5*remaining ≤ initial))⟩

theorem reserves_missing (d i r : Nat) :
    byReserve.expected d i r = none ↔ i = 0 := by
  by_cases h : i = 0 <;> simp [byReserve, h]

theorem reserve_threshold (d i r : Nat) (hi : 0 < i) :
    byReserve.expected d i r = some true ↔ 180 < d ∧ 5*r ≤ i := by
  simp [byReserve, Nat.ne_of_gt hi]

theorem reserve_boundary (d r : Nat) (hd : 180 < d) (hr : 0 < r) :
    byReserve.expected d (5*r) r = some true ∧
    byReserve.expected d (5*r) (r+1) = some false := by
  have k : 5*r ≠ 0 := by omega
  have h : ¬ 5*(r+1) ≤ 5*r := by omega
  simp [byReserve, k, h, hd]

@[legal_model] def byRemainingLife :
    LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2019-08-26", 16, "1.7"⟩,
        "（七）衰竭期矿山，是指设计开采年限超过十五年，且剩余可开采储量下降到原设计可开采储量的百分之二十以下或者剩余开采年限不超过五年的矿山。衰竭期矿山以开采企业下属的单个矿山为单位确定。"⟩
     methods := [.literal]
     conclusion := "年限路径同样要求设计开采年限超过十五年，剩余年限至多五年。"
     scopeNote := "限以年限标准核实的同一座矿山。年限是已核定的期间长度，不计算日期终点。"
     externalFacts := ["设计开采年限与剩余开采年限均精确表示为整月。"] },
   fun design remaining => decide (180 < design ∧ remaining ≤ 60)⟩

theorem life_threshold (d r : Nat) :
    byRemainingLife.expected d r = true ↔ 180 < d ∧ r ≤ 60 := by
  simp [byRemainingLife]

theorem short_design (d r i : Nat) (hd : d ≤ 180) (hi : 0 < i) :
    byRemainingLife.expected d r = false ∧ byReserve.expected d i r = some false := by
  simp [byRemainingLife, byReserve, Nat.not_lt.mpr hd, Nat.ne_of_gt hi]

theorem distinct_measures (d : Nat) (hd : 180 < d) :
    byRemainingLife.expected d 60 = true ∧ byReserve.expected d 100 21 = some false ∧
    byRemainingLife.expected d 61 = false ∧ byReserve.expected d 100 20 = some true := by
  simp [byRemainingLife, byReserve, hd]

/-- 天然气，硫化氢含量单位为毫克每立方米，开采油气田水深为厘米。 -/
@[legal_model] def gasReduction :
    LegalModel (Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2019-08-26", 6, "2.2"⟩,
        "（二）高含硫天然气、三次采油和从深水油气田开采的原油、天然气，减征百分之三十资源税；"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_056", "2019-08-26", 16, "1.2"⟩,
        "（二）高含硫天然气，是指硫化氢含量在每立方米三十克以上的天然气。"⟩, .relatedProvision, "三十克包含本数。"⟩,
       ⟨⟨⟨.registered "cn_05_056", "2019-08-26", 16, "1.4"⟩,
        "（四）深水油气田，是指水深超过三百米的油气田。"⟩, .relatedProvision, "三百米不含本数。"⟩]
     conclusion := "高含硫或来自深水油气田任一成立，即入围本项百分之三十减征。"
     scopeNote := "限可按第六条第二款第二项申报的天然气，只核两个门槛和第八条的核算条件，不叠加。"
     externalFacts := ["硫化氢实测浓度、该油气田水深、第八条核算条件是否满足。"] },
   fun sulphur depth accounting =>
     if 30000 ≤ sulphur ∨ 30000 < depth then accounting else .negated⟩

theorem gas_reduction_iff (s d : Nat) (a : FactStatus) :
    gasReduction.expected s d a = .established ↔
      (30000 ≤ s ∨ 30000 < d) ∧ a = .established := by
  by_cases h : 30000 ≤ s ∨ 30000 < d <;> simp [gasReduction, h]

theorem gas_boundaries (a : FactStatus) :
    gasReduction.expected 30000 30000 a = a ∧
    gasReduction.expected 29999 30000 a = .negated ∧
    gasReduction.expected 29999 30001 a = a := by
  cases a <;> decide

@[legal_model] def mineReduction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2019-08-26", 6, "2.4"⟩,
        "（四）从衰竭期矿山开采的矿产品，减征百分之三十资源税。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_056", "2019-08-26", 16, "1.7"⟩,
        "（七）衰竭期矿山，是指设计开采年限超过十五年，且剩余可开采储量下降到原设计可开采储量的百分之二十以下或者剩余开采年限不超过五年的矿山。衰竭期矿山以开采企业下属的单个矿山为单位确定。"⟩, .relatedProvision, "单座矿山的年限和储量标准。"⟩,
       ⟨⟨⟨.pending "mof-sta-2025-12" "财政部 税务总局关于明确资源税有关政策执行口径的公告",
        "2025-12-01", 8, "3"⟩,
        "矿山可开采储量增加，不再符合衰竭期条件的，纳税人应当停止享受该项优惠政策，且在矿山再次进入衰竭期时，不得重复享受该项优惠政策。"⟩,
        .relatedProvision, "第八部分第（三）项的再进入限制。"⟩]
     conclusion := "矿产品来自已核定的衰竭期矿山，同时通过核算及其他适用条件，命中百分之三十减征。"
     scopeNote := "按实际选定的一项指标判断。申报材料、累计限额与不得重复享受另行核定。"
     externalFacts := ["相应矿产品的衰竭期资格、第八条核算条件、其余申报限制是否满足。"] },
   fun depleted accounting restrictions => depleted.and (accounting.and restrictions)⟩

theorem mine_reduction_iff (d a r : FactStatus) :
    mineReduction.expected d a r = .established ↔
      d = .established ∧ a = .established ∧ r = .established := by
  simp only [mineReduction, FactStatus.and_eq_established_iff]

theorem mine_reentry_blocked (d a : FactStatus) :
    mineReduction.expected d a .negated = .negated := by
  cases d <;> cases a <;> rfl

@[legal_model] def provincialGround :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2019-08-26", 7, "1"⟩,
        "有下列情形之一的，省、自治区、直辖市可以决定免征或者减征资源税："⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_05_056", "2019-08-26", 7, "1.1"⟩,
        "（一）纳税人开采或者生产应税产品过程中，因意外事故或者自然灾害等原因遭受重大损失；"⟩, .relatedProvision, "损失须重大且发生于开采或生产应税产品的过程中。"⟩,
       ⟨⟨⟨.registered "cn_05_056", "2019-08-26", 7, "1.2"⟩,
        "（二）纳税人开采共伴生矿、低品位矿、尾矿。"⟩, .relatedProvision, "三类开采对象分别判断。"⟩]
     conclusion := "重大损失或开采任一列举矿类，可以进入省级决定范围。"
     scopeNote := "仅判定授权范围。还须查具体省级决定及其适用条件。"
     externalFacts := ["开采或生产中因意外事故、自然灾害等遭受重大损失。",
                       "是否开采共伴生矿、低品位矿、尾矿。"] },
   fun loss associated lowGrade tailings => loss.or (associated.or (lowGrade.or tailings))⟩

theorem provincial_ground_iff (x a l t : FactStatus) :
    provincialGround.expected x a l t = .established ↔
      x = .established ∨ a = .established ∨ l = .established ∨ t = .established := by
  simp only [provincialGround, alternative]

theorem tailings_without_loss (x : FactStatus) :
    provincialGround.expected x .negated .negated .established = .established := by
  cases x <;> rfl

@[legal_model] def records : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_056", "2019-08-26", 8, "1"⟩,
        "纳税人的免税、减税项目，应当单独核算销售额或者销售数量；未单独核算或者不能准确提供销售额或者销售数量的，不予免税或者减税。"⟩
     methods := [.literal]
     conclusion := "适用计征口径的销售额或销售数量既须单独核算，也须能准确提供。"
     scopeNote := "只评价第八条核算要求，不因通过核算就认定享受减免。"
     externalFacts := ["依计征方式确定的销售额或数量是否单独核算、能否准确提供。"] },
   fun separate accurate => separate.and accurate⟩

theorem accounting_iff (s a : FactStatus) :
    records.expected s a = .established ↔ s = .established ∧ a = .established :=
  FactStatus.and_eq_established_iff s a

theorem inaccurate_records (s d : Nat) (mode : FactStatus) :
    gasReduction.expected s d (records.expected mode .negated) = .negated := by
  have h : records.expected mode .negated = .negated := by cases mode <;> rfl
  rw [h]
  simp [gasReduction]

theorem reduction_pending (d : Nat) :
    gasReduction.expected 30000 d (records.expected .established .undetermined) = .undetermined := by
  simp [gasReduction, records, FactStatus.established_and]

/-! ## 第6条全款补充模型：法定免征、四档法定减征与国务院规定减免及备案 -/

@[legal_source] def art6p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 6, "1"⟩
  quotation := "有下列情形之一的，免征资源税：\n（一）开采原油以及在油田范围内运输原油过程中用于加热的原油、天然气；\n（二）煤炭开采企业因安全生产需要抽采的煤成（层）气。"

/-- 第6条第1款：法定免征资源税的两类独立情形（需结合第8条核算要求）。 -/
@[legal_model] def statutoryExemption :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  art6p1.literalModel
    "用于加热原油的原油/天然气，或煤炭开采企业因安全生产需要抽采的煤成（层）气，任一成立且满足第8条单独核算要求即免征资源税。"
    "限第6条第1款明列的两项法定免征情形，不涵盖第6条第3款国务院另行规定或第7条省级决定。"
    (fun heatingOilGas safetyCoalbedMethane accounting =>
      (heatingOilGas.or safetyCoalbedMethane).and accounting)
    (supporting := [.related records.reading.source "第8条要求免税项目单独核算并准确提供销售额或销售数量。"])
    (externalFacts := ["是否用于开采或油田范围内运输原油加热、是否属煤炭开采企业因安全生产需要抽采的煤成（层）气、是否通过第8条核算。"])

theorem statutoryExemption_established_iff (h c a : FactStatus) :
    statutoryExemption.expected h c a = .established ↔
      (h = .established ∨ c = .established) ∧ a = .established := by
  simp only [statutoryExemption, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, alternative]

theorem statutoryExemption_negated_iff (h c a : FactStatus) :
    statutoryExemption.expected h c a = .negated ↔
      (h = .negated ∧ c = .negated) ∨ a = .negated := by
  simp only [statutoryExemption, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_negated_iff, alternative_negated]

/-- 第6条第2款明列的四项法定减征档次。 -/
@[legal_model, legal_non_action] inductive StatutoryReductionCategory where
  | lowAbundanceOilGas
  | highSulfurTertiaryOrDeepwater
  | heavyOrHighPourOil
  | depletedMine
  deriving DecidableEq, Repr

/-- 第6条第2款四项法定减征比例（百分比整数：20%、30%、40%、30%）。 -/
@[legal_model] def statutoryReductionPercent : StatutoryReductionCategory → Nat
  | .lowAbundanceOilGas => 20
  | .highSulfurTertiaryOrDeepwater => 30
  | .heavyOrHighPourOil => 40
  | .depletedMine => 30

@[legal_source] def art6p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 6, "2"⟩
  quotation := "有下列情形之一的，减征资源税：\n（一）从低丰度油气田开采的原油、天然气，减征百分之二十资源税；\n（二）高含硫天然气、三次采油和从深水油气田开采的原油、天然气，减征百分之三十资源税；\n（三）稠油、高凝油减征百分之四十资源税；\n（四）从衰竭期矿山开采的矿产品，减征百分之三十资源税。"

@[legal_model] def statutoryReductionTierModel :
    LegalModel (StatutoryReductionCategory → FactStatus → FactStatus → Option Nat) :=
  art6p2.literalModel
    "符合第6条第2款所列四类情形之一且满足第8条核算要求时，分别对应减征 20%、30%、40%、30% 资源税。"
    "当资格或核算未确认成立时返回 none；多项减征竞合的择一适用规则另依财政部、税务总局配套公告。"
    (fun cat qualified accounting =>
      match qualified.and accounting with
      | .established => some (statutoryReductionPercent cat)
      | _ => none)
    (supporting := [.related records.reading.source "第8条规定未单独核算或不能准确提供的不予减税。"])
    (externalFacts := ["对应第16条法定定义的资格认定及第8条核算条件。"])

theorem statutoryReductionTier_some_iff (cat : StatutoryReductionCategory) (q a : FactStatus) (p : Nat) :
    statutoryReductionTierModel.expected cat q a = some p ↔
      q = .established ∧ a = .established ∧ p = statutoryReductionPercent cat := by
  cases q <;> cases a <;>
    simp [statutoryReductionTierModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.and, eq_comm]

theorem statutoryReductionPercent_values :
    statutoryReductionPercent .lowAbundanceOilGas = 20 ∧
    statutoryReductionPercent .highSulfurTertiaryOrDeepwater = 30 ∧
    statutoryReductionPercent .heavyOrHighPourOil = 40 ∧
    statutoryReductionPercent .depletedMine = 30 := by
  decide

@[legal_source] def art6p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 6, "3"⟩
  quotation := "根据国民经济和社会发展需要，国务院对有利于促进资源节约集约利用、保护环境等情形可以规定免征或者减征资源税，报全国人民代表大会常务委员会备案。"

/-- 第6条第3款：国务院规定免征或减征资源税的实体条件与向全国人大常委会备案的程序要求（双分量独立判定）。 -/
@[legal_model] def stateCouncilRelief :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  art6p3.literalModel
    "国务院基于国民经济和社会发展需要，对有利于促进资源节约集约利用、保护环境等情形可规定免征或减征资源税，并负向全国人大常委会备案的法定程序义务。"
    "第1分量刻画授权实体条件是否具备，第2分量刻画含备案程序在内的完整程序合规状态。"
    (fun nationalNeed promotesConservationAndEnv filedWithNpcsc =>
      let substantive := nationalNeed.and promotesConservationAndEnv
      (substantive, substantive.and filedWithNpcsc))
    (externalFacts := ["是否基于国民经济和社会发展需要、是否有利于资源节约集约利用或保护环境等情形、是否报全国人大常委会备案。"])

theorem stateCouncilRelief_iff (n p f : FactStatus) :
    ((stateCouncilRelief.expected n p f).1 = .established ↔ n = .established ∧ p = .established) ∧
    ((stateCouncilRelief.expected n p f).1 = .negated ↔ n = .negated ∨ p = .negated) ∧
    ((stateCouncilRelief.expected n p f).2 = .established ↔
      n = .established ∧ p = .established ∧ f = .established) ∧
    ((stateCouncilRelief.expected n p f).2 = .negated ↔
      n = .negated ∨ p = .negated ∨ f = .negated) := by
  cases n <;> cases p <;> cases f <;> decide

/-! ## 第7条第2款补充模型：省级减免具体办法的提出、决定与备案程序 -/

@[legal_model] structure ProvincialReliefProcedureFacts where
  withinArt7p1Ground : FactStatus
  proposedByProvincialGovt : FactStatus
  decidedBySameLevelPcsc : FactStatus
  filedWithNpcsc : FactStatus
  filedWithStateCouncil : FactStatus
  deriving DecidableEq, Repr

@[legal_source] def art7p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 7, "2"⟩
  quotation := "前款规定的免征或者减征资源税的具体办法，由省、自治区、直辖市人民政府提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"

@[legal_model] def provincialReliefProcedure :
    LegalModel (ProvincialReliefProcedureFacts → FactStatus) :=
  art7p2.literalModel
    "第7条第1款授权范围内的免税或减税具体办法，须由省级政府提出、报同级人大常委会决定，并报全国人大常委会和国务院备案。"
    "严格限定于前款（第7条第1款）规定的两类情形，不创设超出第7条第1款范围的地方税收减免权。"
    (fun f => FactStatus.all
      [f.withinArt7p1Ground, f.proposedByProvincialGovt, f.decidedBySameLevelPcsc,
       f.filedWithNpcsc, f.filedWithStateCouncil])
    (supporting := [.related provincialGround.reading.source "第7条第1款限定省级免征或减征的两类法定情形。"])
    (externalFacts := ["具体办法是否限于第7条第1款情形、省级政府提出、同级人大常委会决定及两级备案事实。"])

theorem provincialReliefProcedure_established_iff (f : ProvincialReliefProcedureFacts) :
    provincialReliefProcedure.expected f = .established ↔
      f.withinArt7p1Ground = .established ∧
      f.proposedByProvincialGovt = .established ∧
      f.decidedBySameLevelPcsc = .established ∧
      f.filedWithNpcsc = .established ∧
      f.filedWithStateCouncil = .established := by
  simp [provincialReliefProcedure, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_established_iff]

theorem provincialReliefProcedure_negated_iff (f : ProvincialReliefProcedureFacts) :
    provincialReliefProcedure.expected f = .negated ↔
      f.withinArt7p1Ground = .negated ∨
      f.proposedByProvincialGovt = .negated ∨
      f.decidedBySameLevelPcsc = .negated ∨
      f.filedWithNpcsc = .negated ∨
      f.filedWithStateCouncil = .negated := by
  simp [provincialReliefProcedure, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all, FactStatus.and_eq_negated_iff]

/-! ## 第16条其余五项法定用语精确数值与枚举模型（第16条第1、3、5、6项；第2、4、7项已有模型） -/

/-- 第16条第（一）项：四类低丰度油气田。 -/
@[legal_model, legal_non_action] inductive OilGasFieldKind where
  | onshoreOil
  | onshoreGas
  | offshoreOil
  | offshoreGas
  deriving DecidableEq, Repr

/-- 第16条第（一）项：每平方公里可开采储量丰度（单位：立方米/平方公里，严格小于阈值）。
- 陆上低丰度油田：< 250,000 m³/km²（二十五万）
- 陆上低丰度气田：< 250,000,000 m³/km²（二亿五千万）
- 海上低丰度油田：< 600,000 m³/km²（六十万）
- 海上低丰度气田：< 600,000,000 m³/km²（六亿） -/
@[legal_model] def lowAbundanceThreshold : OilGasFieldKind → Nat
  | .onshoreOil => 250000
  | .onshoreGas => 250000000
  | .offshoreOil => 600000
  | .offshoreGas => 600000000

@[legal_source] def art16p1i1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 16, "1.1"⟩
  quotation := "（一）低丰度油气田，包括陆上低丰度油田、陆上低丰度气田、海上低丰度油田、海上低丰度气田。陆上低丰度油田是指每平方公里原油可开采储量丰度低于二十五万立方米的油田；陆上低丰度气田是指每平方公里天然气可开采储量丰度低于二亿五千万立方米的气田；海上低丰度油田是指每平方公里原油可开采储量丰度低于六十万立方米的油田；海上低丰度气田是指每平方公里天然气可开采储量丰度低于六亿立方米的气田。"

@[legal_model] def isLowAbundanceField :
    LegalModel (OilGasFieldKind → Nat → Bool) :=
  art16p1i1.literalModel
    "四类油气田每平方公里可开采储量丰度严格低于对应法定立方米阈值时，认定为低丰度油气田。"
    "输入丰度采用整立方米/平方公里精确值，恰好等于阈值时不满足“低于”。"
    (fun k abundancePerSqKm => decide (abundancePerSqKm < lowAbundanceThreshold k))
    (externalFacts := ["油气田类型（陆上/海上、油田/气田）及经核定的每平方公里可开采储量丰度。"])

theorem isLowAbundanceField_iff (k : OilGasFieldKind) (a : Nat) :
    isLowAbundanceField.expected k a = true ↔ a < lowAbundanceThreshold k := by
  simp [isLowAbundanceField, LawSource.SourceText.literalModel, LegalModel.literal]

theorem isLowAbundanceField_boundaries :
    isLowAbundanceField.expected .onshoreOil 249999 = true ∧
    isLowAbundanceField.expected .onshoreOil 250000 = false ∧
    isLowAbundanceField.expected .onshoreGas 249999999 = true ∧
    isLowAbundanceField.expected .onshoreGas 250000000 = false ∧
    isLowAbundanceField.expected .offshoreOil 599999 = true ∧
    isLowAbundanceField.expected .offshoreOil 600000 = false ∧
    isLowAbundanceField.expected .offshoreGas 599999999 = true ∧
    isLowAbundanceField.expected .offshoreGas 600000000 = false := by
  decide

/-- 第16条第（三）项：三次采油列举驱油方式及“等方式”开放兜底。 -/
@[legal_model, legal_non_action] inductive TertiaryRecoveryMethod where
  | polymerFlooding
  | compositeFlooding
  | foamFlooding
  | waterAlternatingGas
  | co2Flooding
  | microbialFlooding
  | otherEquivalentMethod
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第16条第（三）项“等方式”开放兜底的外部核定状态，非原文明列六种具体驱油方式之一。"]
  TertiaryRecoveryMethod.otherEquivalentMethod

@[legal_source] def art16p1i3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 16, "1.3"⟩
  quotation := "（三）三次采油，是指二次采油后继续以聚合物驱、复合驱、泡沫驱、气水交替驱、二氧化碳驱、微生物驱等方式进行采油。"

@[legal_model] def isTertiaryRecovery :
    LegalModel (FactStatus → TertiaryRecoveryMethod → FactStatus → FactStatus) :=
  art16p1i3.literalModel
    "须在二次采油之后继续采油；采用原文明列六种驱油方式之一即符合方式要件，采用其他方式须经外部核定是否属法定“等方式”。"
    "对非列举的 `otherEquivalentMethod` 不默认自动放行，必须由 `otherMethodRecognized` 外部认定状态决定。"
    (fun afterSecondary method otherMethodRecognized =>
      let methodOk := match method with
        | .otherEquivalentMethod => otherMethodRecognized
        | _ => .established
      afterSecondary.and methodOk)
    (externalFacts := ["是否处于二次采油后阶段、具体驱油方式以及非列举方式是否获法定认可。"])

theorem isTertiaryRecovery_listed_iff (after : FactStatus) (m : TertiaryRecoveryMethod)
    (h : m ≠ .otherEquivalentMethod) (otherOk : FactStatus) :
    isTertiaryRecovery.expected after m otherOk = after := by
  cases m
  · cases after <;> rfl
  · cases after <;> rfl
  · cases after <;> rfl
  · cases after <;> rfl
  · cases after <;> rfl
  · cases after <;> rfl
  · exact absurd rfl h

theorem isTertiaryRecovery_other_iff (after otherOk : FactStatus) :
    (isTertiaryRecovery.expected after .otherEquivalentMethod otherOk = .established ↔
      after = .established ∧ otherOk = .established) ∧
    (isTertiaryRecovery.expected after .otherEquivalentMethod otherOk = .negated ↔
      after = .negated ∨ otherOk = .negated) := by
  cases after <;> cases otherOk <;> decide

/-- 第16条第（五）项：稠油认定（粘度 ≥ 50 毫帕·秒或密度 ≥ 0.92 克/立方厘米 = 920 毫克/立方厘米）。
注：法定原文写作“每秒五十毫帕”，工程实务按原油动力粘度标准 50 mPa·s 核对，本模型以精确整数表达数值门槛并如实注明原文措辞差异。 -/
@[legal_source] def art16p1i5 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 16, "1.5"⟩
  quotation := "（五）稠油，是指地层原油粘度大于或等于每秒五十毫帕或原油密度大于或等于每立方厘米零点九二克的原油。"

@[legal_model] def isHeavyOil :
    LegalModel (Nat → Nat → Bool) :=
  art16p1i5.literalModel
    "地层原油粘度指标达到或超过 50（单位按实务动力粘度毫帕·秒，原文作“每秒五十毫帕”），或原油密度达到或超过 920 毫克/立方厘米（0.92 g/cm³），任一满足即属稠油。"
    "两项指标均含等号；密度输入单位为毫克每立方厘米（mg/cm³）以保证精确整数比较。原文“每秒五十毫帕”与动力粘度量纲差异另见全仓缺陷审计模块。"
    (fun viscosityMilliPaS densityMgPerCm3 =>
      decide (50 ≤ viscosityMilliPaS ∨ 920 ≤ densityMgPerCm3))
    (externalFacts := ["地层原油粘度实测整数值与原油密度（毫克/立方厘米）。"])

theorem isHeavyOil_iff (v d : Nat) :
    isHeavyOil.expected v d = true ↔ 50 ≤ v ∨ 920 ≤ d := by
  simp [isHeavyOil, LawSource.SourceText.literalModel, LegalModel.literal]

theorem isHeavyOil_boundaries :
    isHeavyOil.expected 50 919 = true ∧
    isHeavyOil.expected 49 920 = true ∧
    isHeavyOil.expected 49 919 = false := by
  decide

/-- 第16条第（六）项：高凝油认定（凝固点严格高于 40.0 °C，输入为 0.1 °C 整数即 > 400）。 -/
@[legal_source] def art16p1i6 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 16, "1.6"⟩
  quotation := "（六）高凝油，是指凝固点高于四十摄氏度的原油。"

@[legal_model] def isHighPourPointOil :
    LegalModel (Int → Bool) :=
  art16p1i6.literalModel
    "原油凝固点严格高于四十摄氏度（按 0.1 摄氏度有符号整数计严格大于 400）的，认定为高凝油；恰好等于四十摄氏度不含本数。"
    "输入采用有符号整数（单位 0.1 °C），可精确表达负凝固点与 40.0 °C / 40.1 °C 边界。"
    (fun pourPointTenthC => decide (400 < pourPointTenthC))
    (externalFacts := ["原油实测凝固点（0.1 °C 整数）。"])

theorem isHighPourPointOil_iff (t : Int) :
    isHighPourPointOil.expected t = true ↔ 400 < t := by
  simp [isHighPourPointOil, LawSource.SourceText.literalModel, LegalModel.literal]

theorem isHighPourPointOil_boundaries :
    isHighPourPointOil.expected 400 = false ∧
    isHighPourPointOil.expected 401 = true ∧
    isHighPourPointOil.expected (-100) = false := by
  decide

/-! ## 枚举词项映射（绑定第6条与第16条枚举构造子） -/

@[legal_model] def reductionCategoriesModel : LegalModel (List StatutoryReductionCategory) :=
  art6p2.literalModel
    "第6条第2款明列四项法定减征类别。"
    "对应第6条第2款（一）至（四）项。"
    [.lowAbundanceOilGas, .highSulfurTertiaryOrDeepwater, .heavyOrHighPourOil, .depletedMine]

@[legal_model] def reductionCategoriesMapping :
    LegalModel.EnumerationMapping reductionCategoriesModel :=
  reductionCategoriesModel.mapAtoms
    [("从低丰度油气田开采的原油、天然气", .lowAbundanceOilGas),
     ("高含硫天然气、三次采油和从深水油气田开采的原油、天然气", .highSulfurTertiaryOrDeepwater),
     ("稠油、高凝油", .heavyOrHighPourOil),
     ("从衰竭期矿山开采的矿产品", .depletedMine)]

@[legal_model] def oilGasFieldKindsModel : LegalModel (List OilGasFieldKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 16) "1.1"
    "（一）低丰度油气田，包括陆上低丰度油田、陆上低丰度气田、海上低丰度油田、海上低丰度气田。").literalModel
    "第16条第（一）项明列四类低丰度油气田。"
    "对应第16条第（一）项首句列举范围。"
    [.onshoreOil, .onshoreGas, .offshoreOil, .offshoreGas]

@[legal_model] def oilGasFieldKindsMapping :
    LegalModel.EnumerationMapping oilGasFieldKindsModel :=
  oilGasFieldKindsModel.mapAtoms
    [("陆上低丰度油田", .onshoreOil),
     ("陆上低丰度气田", .onshoreGas),
     ("海上低丰度油田", .offshoreOil),
     ("海上低丰度气田", .offshoreGas)]

@[legal_model] def tertiaryMethodsListedModel : LegalModel (List TertiaryRecoveryMethod) :=
  art16p1i3.literalModel
    "第16条第（三）项明列六种三次采油驱油方式。"
    "不含开放兜底 `otherEquivalentMethod`。"
    [.polymerFlooding, .compositeFlooding, .foamFlooding,
     .waterAlternatingGas, .co2Flooding, .microbialFlooding]

@[legal_model] def tertiaryMethodsListedMapping :
    LegalModel.EnumerationMapping tertiaryMethodsListedModel :=
  tertiaryMethodsListedModel.mapAtoms
    [("聚合物驱", .polymerFlooding),
     ("复合驱", .compositeFlooding),
     ("泡沫驱", .foamFlooding),
     ("气水交替驱", .waterAlternatingGas),
     ("二氧化碳驱", .co2Flooding),
     ("微生物驱", .microbialFlooding)]

/-! ## 逐条机器核验投影（第5、6、7、8、16条，对应 `CnLawNational.N.Economic.S056` `i_9`–`i_15`、`i_29`） -/

@[legal_model, legal_non_action] inductive ReliefNormClause where
  | art5p1SelfUseDuty
  | art6p1StatutoryExemptions
  | art6p2StatutoryReductions
  | art6p3StateCouncilReliefPower
  | art6p3NpcscFilingGap
  | art7p1ProvincialReliefPower
  | art7p2PrevParaScopeGap
  | art7p2ProvincialProcedure
  | art8p1SeparateAccountingDuty
  | art8p1ReliefDeniedPenalty
  | art16p1IntroHeading
  | art16p1i1LowAbundance
  | art16p1i2HighSulfurGas
  | art16p1i3TertiaryRecovery
  | art16p1i4DeepwaterField
  | art16p1i5HeavyOil
  | art16p1i6HighPourPointOil
  | art16p1i7DepletedMine
  deriving DecidableEq, Repr

-- 第5条第1款（i_9）
@[legal_model] def art5p1Model : LegalModel (List ReliefNormClause) :=
  art5p1.literalModel
    "纳税人开采或者生产应税产品自用的应当缴纳资源税，但自用于连续生产应税产品的不缴纳。"
    "仅核对第5条第1款。"
    [.art5p1SelfUseDuty]

@[legal_model] def art5p1Mapping : LegalModel.EnumerationMapping art5p1Model :=
  art5p1Model.mapSingleExplicit
    "纳税人开采或者生产应税产品自用的，应当依照本法规定缴纳资源税；但是，自用于连续生产应税产品的，不缴纳资源税。"
    [.art5p1SelfUseDuty]

@[norm_projection] def art5p1Projection : LegalModel.EnumerationProjection art5p1Model :=
  art5p1Mapping.statement .duty "纳税人"
    (decode := art5p1Mapping.decodeExact
      "缴纳资源税"
      "纳税人开采或者生产应税产品自用的，应当依照本法规定缴纳资源税；但是，自用于连续生产应税产品的，不缴纳资源税。")
    (prerequisites := ["开采或者生产应税产品自用"])
    (exceptions := ["自用于连续生产应税产品"])

-- 第6条第1款（i_10，合并换行印刷项）
@[legal_model] def art6p1Model : LegalModel (List ReliefNormClause) :=
  art6p1.literalModel
    "开采及油田内运输原油加热用原油天然气与煤矿安全抽采煤成（层）气免征资源税。"
    "仅核对第6条第1款（含两项法定免征情形）。"
    [.art6p1StatutoryExemptions]

@[legal_model] def art6p1Mapping : LegalModel.EnumerationMapping art6p1Model :=
  art6p1Model.mapSingleExplicit
    "有下列情形之一的，免征资源税：\n（一）开采原油以及在油田范围内运输原油过程中用于加热的原油、天然气；\n（二）煤炭开采企业因安全生产需要抽采的煤成（层）气。"
    [.art6p1StatutoryExemptions]

@[norm_projection] def art6p1Projection : LegalModel.EnumerationProjection art6p1Model :=
  art6p1Mapping.statement .exemption "纳税人"
    (decode := art6p1Mapping.decodeExact
      "免征资源税"
      "有下列情形之一的，免征资源税：\n（一）开采原油以及在油田范围内运输原油过程中用于加热的原油、天然气；\n（二）煤炭开采企业因安全生产需要抽采的煤成（层）气。")
    (prerequisites := [
      "开采原油以及在油田范围内运输原油过程中用于加热的原油、天然气",
      "煤炭开采企业因安全生产需要抽采的煤成（层）气"])
    (joinPrintedLines := true)

-- 第6条第2款（i_11，合并换行印刷项）
@[legal_model] def art6p2Model : LegalModel (List ReliefNormClause) :=
  art6p2.literalModel
    "低丰度油气田减20%，高含硫/三次采油/深水油气田减30%，稠油/高凝油减40%，衰竭期矿山减30%。"
    "仅核对第6条第2款（含四项法定减征情形及比例）。"
    [.art6p2StatutoryReductions]

@[legal_model] def art6p2Mapping : LegalModel.EnumerationMapping art6p2Model :=
  art6p2Model.mapSingleExplicit
    "有下列情形之一的，减征资源税：\n（一）从低丰度油气田开采的原油、天然气，减征百分之二十资源税；\n（二）高含硫天然气、三次采油和从深水油气田开采的原油、天然气，减征百分之三十资源税；\n（三）稠油、高凝油减征百分之四十资源税；\n（四）从衰竭期矿山开采的矿产品，减征百分之三十资源税。"
    [.art6p2StatutoryReductions]

@[norm_projection] def art6p2Projection : LegalModel.EnumerationProjection art6p2Model :=
  art6p2Mapping.statement .exemption "纳税人"
    (decode := art6p2Mapping.decodeExact
      "减征资源税"
      "有下列情形之一的，减征资源税：\n（一）从低丰度油气田开采的原油、天然气，减征百分之二十资源税；\n（二）高含硫天然气、三次采油和从深水油气田开采的原油、天然气，减征百分之三十资源税；\n（三）稠油、高凝油减征百分之四十资源税；\n（四）从衰竭期矿山开采的矿产品，减征百分之三十资源税。")
    (prerequisites := [
      "从低丰度油气田开采的原油、天然气",
      "高含硫天然气、三次采油和从深水油气田开采的原油、天然气",
      "稠油、高凝油",
      "从衰竭期矿山开采的矿产品"])
    (quantityConstraint := some "减征百分之二十；减征百分之三十；减征百分之四十；减征百分之三十")
    (joinPrintedLines := true)

-- 第6条第3款（i_12）：上游抽取省略「报全国人民代表大会常务委员会备案」，
-- 收窄带投影映射至已提取的国务院减免规定权，备案义务另作无投影字符映射。
@[legal_model] def art6p3Model : LegalModel (List ReliefNormClause) :=
  art6p3.literalModel
    "国务院可根据国民经济和社会发展需要规定促进资源节约集约利用、保护环境等情形的免征或减征（不含上游抽取省略的全国人大常委会备案要求）。"
    "仅核对第6条第3款上游已提取部分；全国人大常委会备案义务另作无投影字符映射。"
    [.art6p3StateCouncilReliefPower]

@[legal_model] def art6p3Mapping : LegalModel.EnumerationMapping art6p3Model :=
  art6p3Model.mapSingleExplicit
    "根据国民经济和社会发展需要，国务院对有利于促进资源节约集约利用、保护环境等情形可以规定免征或者减征资源税"
    [.art6p3StateCouncilReliefPower]

@[norm_projection] def art6p3Projection : LegalModel.EnumerationProjection art6p3Model :=
  art6p3Mapping.statement .authority "国务院"
    (decode := art6p3Mapping.decodeExact
      "规定免征或者减征资源税"
      "根据国民经济和社会发展需要，国务院对有利于促进资源节约集约利用、保护环境等情形可以规定免征或者减征资源税")
    (prerequisites := ["根据国民经济和社会发展需要，有利于促进资源节约集约利用、保护环境等情形"])

/-- 第6条第3款上游抽取省略的全国人大常委会备案要求（无投影字符映射，诚实反映上游缺口）。 -/
@[legal_model] def art6p3FilingGapModel : LegalModel (List ReliefNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 6) "3"
    "报全国人民代表大会常务委员会备案。").literalModel
    "国务院依第6条第3款规定免征或减征资源税的，须报全国人民代表大会常务委员会备案。"
    "上游抽取记录 i_12 省略备案义务；仅作无投影字符映射，不伪报第6条完整通过。"
    [.art6p3NpcscFilingGap]

@[legal_model] def art6p3FilingGapMapping : LegalModel.EnumerationMapping art6p3FilingGapModel :=
  art6p3FilingGapModel.mapSingleExplicit "报全国人民代表大会常务委员会备案。" [.art6p3NpcscFilingGap]

-- 第7条第1款（i_13，合并换行印刷项）
@[legal_model] def art7p1Model : LegalModel (List ReliefNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 7) "1"
    "有下列情形之一的，省、自治区、直辖市可以决定免征或者减征资源税：\n（一）纳税人开采或者生产应税产品过程中，因意外事故或者自然灾害等原因遭受重大损失；\n（二）纳税人开采共伴生矿、低品位矿、尾矿。").literalModel
    "发生重大损失或开采共伴生矿、低品位矿、尾矿的，省级可决定免征或减征资源税。"
    "仅核对第7条第1款（含两项法定情形）。"
    [.art7p1ProvincialReliefPower]

@[legal_model] def art7p1Mapping : LegalModel.EnumerationMapping art7p1Model :=
  art7p1Model.mapSingleExplicit
    "有下列情形之一的，省、自治区、直辖市可以决定免征或者减征资源税：\n（一）纳税人开采或者生产应税产品过程中，因意外事故或者自然灾害等原因遭受重大损失；\n（二）纳税人开采共伴生矿、低品位矿、尾矿。"
    [.art7p1ProvincialReliefPower]

@[norm_projection] def art7p1Projection : LegalModel.EnumerationProjection art7p1Model :=
  art7p1Mapping.statement .authority "省、自治区、直辖市"
    (decode := art7p1Mapping.decodeExact
      "决定免征或者减征资源税"
      "有下列情形之一的，省、自治区、直辖市可以决定免征或者减征资源税：\n（一）纳税人开采或者生产应税产品过程中，因意外事故或者自然灾害等原因遭受重大损失；\n（二）纳税人开采共伴生矿、低品位矿、尾矿。")
    (prerequisites := [
      "纳税人开采或者生产应税产品过程中，因意外事故或者自然灾害等原因遭受重大损失",
      "纳税人开采共伴生矿、低品位矿、尾矿"])
    (joinPrintedLines := true)

-- 第7条第2款（i_14）：上游抽取省略范围限定词「前款规定的」，收窄带投影映射并单独无投影映射该限定词。
@[legal_model] def art7p2Model : LegalModel (List ReliefNormClause) :=
  art7p2.literalModel
    "免征或减征资源税具体办法由省级政府提出，报同级人大常委会决定并双备案（不含上游抽取省略的「前款规定的」范围限定）。"
    "仅核对第7条第2款上游已提取部分；「前款规定的」另作无投影字符映射。"
    [.art7p2ProvincialProcedure]

@[legal_model] def art7p2Mapping : LegalModel.EnumerationMapping art7p2Model :=
  art7p2Model.mapSingleExplicit
    "免征或者减征资源税的具体办法，由省、自治区、直辖市人民政府提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"
    [.art7p2ProvincialProcedure]

@[norm_projection] def art7p2Projection : LegalModel.EnumerationProjection art7p2Model :=
  art7p2Mapping.statement .procedure "省、自治区、直辖市人民政府"
    (decode := art7p2Mapping.decodeExact
      "提出免征或者减征资源税的具体办法，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案"
      "免征或者减征资源税的具体办法，由省、自治区、直辖市人民政府提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。")

/-- 第7条第2款上游抽取省略的「前款规定的」范围限定（无投影字符映射）。 -/
@[legal_model] def art7p2PrevParaGapModel : LegalModel (List ReliefNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 7) "2"
    "前款规定的").literalModel
    "第7条第2款具体办法严格限于第7条第1款规定的两类免征或减征情形。"
    "上游抽取记录 i_14 省略范围限定「前款规定的」；仅作无投影字符映射。"
    [.art7p2PrevParaScopeGap]

@[legal_model] def art7p2PrevParaGapMapping : LegalModel.EnumerationMapping art7p2PrevParaGapModel :=
  art7p2PrevParaGapModel.mapSingleExplicit "前款规定的" [.art7p2PrevParaScopeGap]

-- 第8条第1款前句（i_15[0]）
@[legal_model] def art8p1s1Model : LegalModel (List ReliefNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 8) "1"
    "纳税人的免税、减税项目，应当单独核算销售额或者销售数量；").literalModel
    "纳税人的免税、减税项目应当单独核算销售额或者销售数量。"
    "仅核对第8条第1款前句。"
    [.art8p1SeparateAccountingDuty]

@[legal_model] def art8p1s1Mapping : LegalModel.EnumerationMapping art8p1s1Model :=
  art8p1s1Model.mapSingleExplicit
    "纳税人的免税、减税项目，应当单独核算销售额或者销售数量；"
    [.art8p1SeparateAccountingDuty]

@[norm_projection] def art8p1s1Projection : LegalModel.EnumerationProjection art8p1s1Model :=
  art8p1s1Mapping.statement .duty "纳税人"
    (decode := art8p1s1Mapping.decodeExact
      "单独核算免税、减税项目的销售额或者销售数量"
      "纳税人的免税、减税项目，应当单独核算销售额或者销售数量；")
    (prerequisites := ["有免税、减税项目"])

-- 第8条第1款后句（i_15[1]）
@[legal_model] def art8p1s2Model : LegalModel (List ReliefNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 8) "1"
    "未单独核算或者不能准确提供销售额或者销售数量的，不予免税或者减税。").literalModel
    "未单独核算或者不能准确提供销售额或者销售数量的，不予免税或者减税。"
    "仅核对第8条第1款后句。"
    [.art8p1ReliefDeniedPenalty]

@[legal_model] def art8p1s2Mapping : LegalModel.EnumerationMapping art8p1s2Model :=
  art8p1s2Model.mapSingleExplicit
    "未单独核算或者不能准确提供销售额或者销售数量的，不予免税或者减税。"
    [.art8p1ReliefDeniedPenalty]

@[norm_projection] def art8p1s2Projection : LegalModel.EnumerationProjection art8p1s2Model :=
  art8p1s2Mapping.statement .penalty "纳税人"
    (decode := art8p1s2Mapping.decodeExact
      "不予免税或者减税"
      "未单独核算或者不能准确提供销售额或者销售数量的，不予免税或者减税。")
    (prerequisites := ["未单独核算或者不能准确提供销售额或者销售数量"])

-- 第16条第1款导语（因7项子定义各有不同被定义主体 `who`，适配器 `.intro` 结构上不支持异质主体，作无投影原文字符映射）
@[legal_model] def art16p1IntroModel : LegalModel (List ReliefNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 16) "1"
    "本法下列用语的含义是：").literalModel
    "第16条第1款导语引出本法七项法定用语定义。"
    "7项子定义记录分别以各自被定义术语作主体 `who`，故导语仅作原文字符映射而不附 `.intro` 投影。"
    [.art16p1IntroHeading]

@[legal_model] def art16p1IntroMapping : LegalModel.EnumerationMapping art16p1IntroModel :=
  art16p1IntroModel.mapSingleExplicit "本法下列用语的含义是：" [.art16p1IntroHeading]

-- 第16条第1款第（一）项（i_29[0]）
@[legal_model] def art16p1i1Model : LegalModel (List ReliefNormClause) :=
  art16p1i1.literalModel
    "界定低丰度油气田的四类细分类型及对应储量丰度上限。"
    "仅核对第16条第1款第（一）项。"
    [.art16p1i1LowAbundance]

@[legal_model] def art16p1i1Mapping : LegalModel.EnumerationMapping art16p1i1Model :=
  art16p1i1Model.mapSingleExplicit
    "（一）低丰度油气田，包括陆上低丰度油田、陆上低丰度气田、海上低丰度油田、海上低丰度气田。陆上低丰度油田是指每平方公里原油可开采储量丰度低于二十五万立方米的油田；陆上低丰度气田是指每平方公里天然气可开采储量丰度低于二亿五千万立方米的气田；海上低丰度油田是指每平方公里原油可开采储量丰度低于六十万立方米的油田；海上低丰度气田是指每平方公里天然气可开采储量丰度低于六亿立方米的气田。"
    [.art16p1i1LowAbundance]

@[norm_projection] def art16p1i1Projection : LegalModel.EnumerationProjection art16p1i1Model :=
  art16p1i1Mapping.statement .composition "低丰度油气田"
    (decode := art16p1i1Mapping.decodeExact
      "包括陆上低丰度油田、陆上低丰度气田、海上低丰度油田、海上低丰度气田；陆上低丰度油田是指每平方公里原油可开采储量丰度低于二十五万立方米的油田；陆上低丰度气田是指每平方公里天然气可开采储量丰度低于二亿五千万立方米的气田；海上低丰度油田是指每平方公里原油可开采储量丰度低于六十万立方米的油田；海上低丰度气田是指每平方公里天然气可开采储量丰度低于六亿立方米的气田"
      "（一）低丰度油气田，包括陆上低丰度油田、陆上低丰度气田、海上低丰度油田、海上低丰度气田。陆上低丰度油田是指每平方公里原油可开采储量丰度低于二十五万立方米的油田；陆上低丰度气田是指每平方公里天然气可开采储量丰度低于二亿五千万立方米的气田；海上低丰度油田是指每平方公里原油可开采储量丰度低于六十万立方米的油田；海上低丰度气田是指每平方公里天然气可开采储量丰度低于六亿立方米的气田。")
    (quantityConstraint := some "陆上油田低于二十五万立方米/平方公里；陆上气田低于二亿五千万立方米/平方公里；海上油田低于六十万立方米/平方公里；海上气田低于六亿立方米/平方公里")

-- 第16条第1款第（二）项（i_29[1]）
@[legal_model] def art16p1i2Model : LegalModel (List ReliefNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 16) "1.2"
    "（二）高含硫天然气，是指硫化氢含量在每立方米三十克以上的天然气。").literalModel
    "界定高含硫天然气的硫化氢含量下限。"
    "仅核对第16条第1款第（二）项。"
    [.art16p1i2HighSulfurGas]

@[legal_model] def art16p1i2Mapping : LegalModel.EnumerationMapping art16p1i2Model :=
  art16p1i2Model.mapSingleExplicit
    "（二）高含硫天然气，是指硫化氢含量在每立方米三十克以上的天然气。"
    [.art16p1i2HighSulfurGas]

@[norm_projection] def art16p1i2Projection : LegalModel.EnumerationProjection art16p1i2Model :=
  art16p1i2Mapping.statement .composition "高含硫天然气"
    (decode := art16p1i2Mapping.decodeExact
      "是指硫化氢含量在每立方米三十克以上的天然气"
      "（二）高含硫天然气，是指硫化氢含量在每立方米三十克以上的天然气。")
    (quantityConstraint := some "硫化氢含量在每立方米三十克以上")

-- 第16条第1款第（三）项（i_29[2]）
@[legal_model] def art16p1i3Model : LegalModel (List ReliefNormClause) :=
  art16p1i3.literalModel
    "界定三次采油的阶段前提与驱油方式列举。"
    "仅核对第16条第1款第（三）项。"
    [.art16p1i3TertiaryRecovery]

@[legal_model] def art16p1i3Mapping : LegalModel.EnumerationMapping art16p1i3Model :=
  art16p1i3Model.mapSingleExplicit
    "（三）三次采油，是指二次采油后继续以聚合物驱、复合驱、泡沫驱、气水交替驱、二氧化碳驱、微生物驱等方式进行采油。"
    [.art16p1i3TertiaryRecovery]

@[norm_projection] def art16p1i3Projection : LegalModel.EnumerationProjection art16p1i3Model :=
  art16p1i3Mapping.statement .composition "三次采油"
    (decode := art16p1i3Mapping.decodeExact
      "是指二次采油后继续以聚合物驱、复合驱、泡沫驱、气水交替驱、二氧化碳驱、微生物驱等方式进行采油"
      "（三）三次采油，是指二次采油后继续以聚合物驱、复合驱、泡沫驱、气水交替驱、二氧化碳驱、微生物驱等方式进行采油。")

-- 第16条第1款第（四）项（i_29[3]）
@[legal_model] def art16p1i4Model : LegalModel (List ReliefNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 16) "1.4"
    "（四）深水油气田，是指水深超过三百米的油气田。").literalModel
    "界定深水油气田的水深阈值（超过三百米）。"
    "仅核对第16条第1款第（四）项。"
    [.art16p1i4DeepwaterField]

@[legal_model] def art16p1i4Mapping : LegalModel.EnumerationMapping art16p1i4Model :=
  art16p1i4Model.mapSingleExplicit
    "（四）深水油气田，是指水深超过三百米的油气田。"
    [.art16p1i4DeepwaterField]

@[norm_projection] def art16p1i4Projection : LegalModel.EnumerationProjection art16p1i4Model :=
  art16p1i4Mapping.statement .composition "深水油气田"
    (decode := art16p1i4Mapping.decodeExact
      "是指水深超过三百米的油气田"
      "（四）深水油气田，是指水深超过三百米的油气田。")
    (quantityConstraint := some "水深超过三百米")

-- 第16条第1款第（五）项（i_29[4]）
@[legal_model] def art16p1i5Model : LegalModel (List ReliefNormClause) :=
  art16p1i5.literalModel
    "界定稠油的粘度或密度指标下限。"
    "仅核对第16条第1款第（五）项。"
    [.art16p1i5HeavyOil]

@[legal_model] def art16p1i5Mapping : LegalModel.EnumerationMapping art16p1i5Model :=
  art16p1i5Model.mapSingleExplicit
    "（五）稠油，是指地层原油粘度大于或等于每秒五十毫帕或原油密度大于或等于每立方厘米零点九二克的原油。"
    [.art16p1i5HeavyOil]

@[norm_projection] def art16p1i5Projection : LegalModel.EnumerationProjection art16p1i5Model :=
  art16p1i5Mapping.statement .composition "稠油"
    (decode := art16p1i5Mapping.decodeExact
      "是指地层原油粘度大于或等于每秒五十毫帕或原油密度大于或等于每立方厘米零点九二克的原油"
      "（五）稠油，是指地层原油粘度大于或等于每秒五十毫帕或原油密度大于或等于每立方厘米零点九二克的原油。")
    (quantityConstraint := some "粘度大于或等于每秒五十毫帕或密度大于或等于每立方厘米零点九二克")

-- 第16条第1款第（六）项（i_29[5]）
@[legal_model] def art16p1i6Model : LegalModel (List ReliefNormClause) :=
  art16p1i6.literalModel
    "界定高凝油的凝固点高于四十摄氏度。"
    "仅核对第16条第1款第（六）项。"
    [.art16p1i6HighPourPointOil]

@[legal_model] def art16p1i6Mapping : LegalModel.EnumerationMapping art16p1i6Model :=
  art16p1i6Model.mapSingleExplicit
    "（六）高凝油，是指凝固点高于四十摄氏度的原油。"
    [.art16p1i6HighPourPointOil]

@[norm_projection] def art16p1i6Projection : LegalModel.EnumerationProjection art16p1i6Model :=
  art16p1i6Mapping.statement .composition "高凝油"
    (decode := art16p1i6Mapping.decodeExact
      "是指凝固点高于四十摄氏度的原油"
      "（六）高凝油，是指凝固点高于四十摄氏度的原油。")
    (quantityConstraint := some "凝固点高于四十摄氏度")

-- 第16条第1款第（七）项（i_29[6]）
@[legal_model] def art16p1i7Model : LegalModel (List ReliefNormClause) :=
  byReserve.reading.source.literalModel
    "界定衰竭期矿山的设计年限、储量比例/剩余年限门槛及单矿山认定单位。"
    "仅核对第16条第1款第（七）项。"
    [.art16p1i7DepletedMine]

@[legal_model] def art16p1i7Mapping : LegalModel.EnumerationMapping art16p1i7Model :=
  art16p1i7Model.mapSingleExplicit
    "（七）衰竭期矿山，是指设计开采年限超过十五年，且剩余可开采储量下降到原设计可开采储量的百分之二十以下或者剩余开采年限不超过五年的矿山。衰竭期矿山以开采企业下属的单个矿山为单位确定。"
    [.art16p1i7DepletedMine]

@[norm_projection] def art16p1i7Projection : LegalModel.EnumerationProjection art16p1i7Model :=
  art16p1i7Mapping.statement .composition "衰竭期矿山"
    (decode := art16p1i7Mapping.decodeExact
      "是指设计开采年限超过十五年，且剩余可开采储量下降到原设计可开采储量的百分之二十以下或者剩余开采年限不超过五年的矿山；衰竭期矿山以开采企业下属的单个矿山为单位确定"
      "（七）衰竭期矿山，是指设计开采年限超过十五年，且剩余可开采储量下降到原设计可开采储量的百分之二十以下或者剩余开采年限不超过五年的矿山。衰竭期矿山以开采企业下属的单个矿山为单位确定。")
    (quantityConstraint := some "设计开采年限超过十五年；剩余可开采储量下降到原设计可开采储量的百分之二十以下或者剩余开采年限不超过五年")

end CnLaw.Semantics.Economic.ResourceTax.ReliefConditions
