import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国资源税法》第1至4条：纳税人、税目税率、计征方式与分别核算

- 法律编号与权威版别：`cn_05_056`，2019年8月26日第十三届全国人民代表大会常务委员会第十二次会议通过，
  自2020年9月1日起施行（权威版别键 `"2019-08-26"`）。
- 官方文本来源：仓内固定分条语料 `corpus/national/cn_05_056/articles/第001条.md` 至 `第004条.md`
  （全国人大网公布文本，对应镜像锚点 `lexifina/china-law@8cfb75cfc5/法律/资源税法`）。
- 建模范围与口径：
  1. 第1条：中华人民共和国领域及管辖其他海域开发应税资源的单位和个人的纳税义务，以及应税资源范围由《税目税率表》确定；
  2. 第2条：税目税率执行、幅度税率由省级政府统筹三项法定因素提出并经同级人大常委会决定与两级备案、原矿与选矿分别定率；
  3. 第3条：从价/从量计征规则、省级选择计征方式的决定与备案程序、应纳税额精确整数计算与矿产品涵盖原矿和选矿产品；
  4. 第4条：不同税目分别核算销售额或销售数量的义务，以及未分别核算或不能准确提供时从高适用税率（同计征口径可比税率取最大值，
     跨口径未统一换算时失败关闭返回 `none`）。
- 模型边界：不替代《资源税税目税率表》具体数值查询或各省人大常委会已通过的适用税率表。
-/

namespace CnLaw.Semantics.Economic.ResourceTax.TaxScopeAndRates
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的逻辑等价引理。"]
private theorem either_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取否定的逻辑等价引理。"]
private theorem either_negated (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第1条：纳税人身份、纳税义务与应税资源范围 -/

@[legal_source] def art1p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 1, "1"⟩
  quotation := "在中华人民共和国领域和中华人民共和国管辖的其他海域开发应税资源的单位和个人，为资源税的纳税人，应当依照本法规定缴纳资源税。"

@[legal_source] def art1p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 1, "2"⟩
  quotation := "应税资源的具体范围，由本法所附《资源税税目税率表》（以下称《税目税率表》）确定。"

/-- 第1条第1款主体及属地开发要件输入。 -/
@[legal_model] structure TaxpayerFacts where
  isEntityOrIndividual : FactStatus
  inPrcTerritory : FactStatus
  inPrcJurisdictionalWaters : FactStatus
  developsTaxableResource : FactStatus
  deriving DecidableEq, Repr

/-- 第1条第1款：在中华人民共和国领域或其管辖的其他海域开发应税资源的单位和个人，为纳税人并负资源税缴纳义务。 -/
@[legal_model] def taxpayerDuty (f : TaxpayerFacts) : FactStatus :=
  FactStatus.all
    [f.isEntityOrIndividual, f.inPrcTerritory.or f.inPrcJurisdictionalWaters, f.developsTaxableResource]

@[legal_model] def taxpayerDutyModel : LegalModel (TaxpayerFacts → FactStatus) :=
  art1p1.literalModel
    "单位或个人在中华人民共和国领域或者我国管辖的其他海域开发应税资源的，为资源税纳税人并负依法纳税义务。"
    "仅判定第1条第1款一般纳税人资格与纳税义务触发状态；免税、减税及自用连续生产例外见第5至7条。"
    taxpayerDuty
    (externalFacts := ["开发主体是否为单位或个人、开发地点是否在领域或管辖海域内、所开发对象是否属《税目税率表》应税资源。"])

theorem taxpayerDuty_established_iff (f : TaxpayerFacts) :
    taxpayerDutyModel.expected f = .established ↔
      f.isEntityOrIndividual = .established ∧
      (f.inPrcTerritory = .established ∨ f.inPrcJurisdictionalWaters = .established) ∧
      f.developsTaxableResource = .established := by
  simp [taxpayerDutyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    taxpayerDuty, FactStatus.all, FactStatus.and_eq_established_iff, either_established]

theorem taxpayerDuty_negated_iff (f : TaxpayerFacts) :
    taxpayerDutyModel.expected f = .negated ↔
      f.isEntityOrIndividual = .negated ∨
      (f.inPrcTerritory = .negated ∧ f.inPrcJurisdictionalWaters = .negated) ∨
      f.developsTaxableResource = .negated := by
  simp [taxpayerDutyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    taxpayerDuty, FactStatus.all, FactStatus.and_eq_negated_iff, either_negated]

/-- 第1条第2款：特定资源是否落入应税资源范围，须为自然资源且列入本法所附《税目税率表》。 -/
@[legal_model] def taxableResourceScope (isNaturalResource listedInSchedule : FactStatus) : FactStatus :=
  isNaturalResource.and listedInSchedule

@[legal_model] def taxableResourceScopeModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  art1p2.literalModel
    "应税资源的具体范围严格以本法所附《资源税税目税率表》列明为准，须同时具备自然资源属性与入表要件。"
    "未列入《税目税率表》的资源不自动纳入资源税征税范围；水资源税试点另依第14条。"
    taxableResourceScope
    (externalFacts := ["对象是否属自然资源、是否列入《资源税税目税率表》。"])

theorem taxableResourceScope_iff (r listed : FactStatus) :
    (taxableResourceScopeModel.expected r listed = .established ↔
      r = .established ∧ listed = .established) ∧
    (taxableResourceScopeModel.expected r listed = .negated ↔
      r = .negated ∨ listed = .negated) := by
  cases r <;> cases listed <;> decide

/-! ## 第2条：税目税率执行、幅度税率确定程序与原矿选矿分别定率 -/

@[legal_source] def art2p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 2, "1"⟩
  quotation := "资源税的税目、税率，依照《税目税率表》执行。"

/-- 第2条第2款第一句：实行幅度税率时的具体适用税率确定与备案要件。
税率以万分比整数（基点，如 2% = 200）或同量纲精确整数表达，避免浮点误差。 -/
@[legal_model] structure BracketRateFacts where
  isBracketRateItem : FactStatus
  minRate : Nat
  maxRate : Nat
  proposedRate : Nat
  consideredGrade : FactStatus
  consideredMiningConditions : FactStatus
  consideredEcologicalImpact : FactStatus
  proposedByProvincialGovt : FactStatus
  decidedBySameLevelPcsc : FactStatus
  filedWithNpcsc : FactStatus
  filedWithStateCouncil : FactStatus
  deriving DecidableEq, Repr

/-- 校验所提税率是否落在法定闭区间 `[minRate, maxRate]` 内；若区间下限高于上限则失败关闭为 `.undetermined`。 -/
@[legal_model] def rateWithinBracket (minRate maxRate proposedRate : Nat) : FactStatus :=
  if maxRate < minRate then .undetermined
  else FactStatus.ofBool (decide (minRate ≤ proposedRate ∧ proposedRate ≤ maxRate))

/-- 第2条第2款第一句综合合规判定：幅度税率适用前提、三项统筹考量、幅度边界、省级政府提出、同级人大常委会决定及两级备案。 -/
@[legal_model] def bracketRateCompliant (f : BracketRateFacts) : FactStatus :=
  FactStatus.all
    [f.isBracketRateItem,
     rateWithinBracket f.minRate f.maxRate f.proposedRate,
     f.consideredGrade,
     f.consideredMiningConditions,
     f.consideredEcologicalImpact,
     f.proposedByProvincialGovt,
     f.decidedBySameLevelPcsc,
     f.filedWithNpcsc,
     f.filedWithStateCouncil]

@[legal_model] def bracketRateModel : LegalModel (BracketRateFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 2) "2"
    "《税目税率表》中规定实行幅度税率的，其具体适用税率由省、自治区、直辖市人民政府统筹考虑该应税资源的品位、开采条件以及对生态环境的影响等情况，在《税目税率表》规定的税率幅度内提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。").literalModel
    "实行幅度税率的，具体适用税率须由省级政府统筹考虑品位、开采条件及生态环境影响等情况，在法定幅度内提出，经同级人大常委会决定，并报全国人大常委会和国务院备案。"
    "对非幅度税率（固定税率）项目不适用本程序；上下限倒置视为无效输入保持待核。"
    bracketRateCompliant
    (supporting := [.related art2p1 "第2条第1款确立依照《税目税率表》执行税目税率的一般原则。"])
    (assumptions := ["幅度上下限及拟定税率须采用相同精确整数计量口径（如万分比或分/单位）。"])
    (externalFacts := ["是否属幅度税率税目、三项统筹考量是否履行、决定与双备案是否完成。"])

theorem rateWithinBracket_status (lo hi r : Nat) :
    (rateWithinBracket lo hi r = .established ↔ lo ≤ hi ∧ lo ≤ r ∧ r ≤ hi) ∧
    (rateWithinBracket lo hi r = .negated ↔ lo ≤ hi ∧ (r < lo ∨ hi < r)) ∧
    (rateWithinBracket lo hi r = .undetermined ↔ hi < lo) := by
  by_cases hinv : hi < lo
  · simp [rateWithinBracket, hinv]
    omega
  · by_cases hrange : lo ≤ r ∧ r ≤ hi
    · simp [rateWithinBracket, hinv, hrange, FactStatus.ofBool]
      omega
    · simp [rateWithinBracket, hinv, hrange, FactStatus.ofBool]
      omega

theorem bracketRateCompliant_established_iff (f : BracketRateFacts) :
    bracketRateModel.expected f = .established ↔
      f.isBracketRateItem = .established ∧
      f.minRate ≤ f.maxRate ∧ f.minRate ≤ f.proposedRate ∧ f.proposedRate ≤ f.maxRate ∧
      f.consideredGrade = .established ∧
      f.consideredMiningConditions = .established ∧
      f.consideredEcologicalImpact = .established ∧
      f.proposedByProvincialGovt = .established ∧
      f.decidedBySameLevelPcsc = .established ∧
      f.filedWithNpcsc = .established ∧
      f.filedWithStateCouncil = .established := by
  have hr := (rateWithinBracket_status f.minRate f.maxRate f.proposedRate).1
  simp [bracketRateModel, LawSource.SourceText.literalModel, LegalModel.literal,
    bracketRateCompliant, FactStatus.all, FactStatus.and_eq_established_iff, hr, and_assoc]

theorem bracketRateCompliant_negated_iff (f : BracketRateFacts) :
    bracketRateModel.expected f = .negated ↔
      f.isBracketRateItem = .negated ∨
      (f.minRate ≤ f.maxRate ∧ (f.proposedRate < f.minRate ∨ f.maxRate < f.proposedRate)) ∨
      f.consideredGrade = .negated ∨
      f.consideredMiningConditions = .negated ∨
      f.consideredEcologicalImpact = .negated ∨
      f.proposedByProvincialGovt = .negated ∨
      f.decidedBySameLevelPcsc = .negated ∨
      f.filedWithNpcsc = .negated ∨
      f.filedWithStateCouncil = .negated := by
  have hr := (rateWithinBracket_status f.minRate f.maxRate f.proposedRate).2.1
  simp [bracketRateModel, LawSource.SourceText.literalModel, LegalModel.literal,
    bracketRateCompliant, FactStatus.all, FactStatus.and_eq_negated_iff, hr]

/-- 第2条第2款第二句：《税目税率表》规定征税对象为原矿或者选矿的，应当分别确定具体适用税率。 -/
@[legal_model] def separateOreRatesDuty (inSchedule objectIsRawOre objectIsDressedOre : FactStatus) :
    FactStatus :=
  inSchedule.and (objectIsRawOre.or objectIsDressedOre)

@[legal_model] def separateOreRatesModel : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 2) "2"
    "《税目税率表》中规定征税对象为原矿或者选矿的，应当分别确定具体适用税率。").literalModel
    "《税目税率表》规定征税对象为原矿或者选矿的，省级确定税率时应当分别确定原矿和选矿的具体适用税率。"
    "仅判定分别确定具体适用税率义务是否触发，不评判原矿与选矿税率差值的合理性。"
    separateOreRatesDuty
    (externalFacts := ["税目是否列入《税目税率表》、表内是否规定征税对象为原矿或选矿。"])

theorem separateOreRates_iff (s r d : FactStatus) :
    (separateOreRatesModel.expected s r d = .established ↔
      s = .established ∧ (r = .established ∨ d = .established)) ∧
    (separateOreRatesModel.expected s r d = .negated ↔
      s = .negated ∨ (r = .negated ∧ d = .negated)) := by
  cases s <;> cases r <;> cases d <;> decide

/-! ## 第3条：计征方式、省级选择程序、应纳税额计算与矿产品范围 -/

@[legal_source] def art3p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 3, "1"⟩
  quotation := "资源税按照《税目税率表》实行从价计征或者从量计征。"

@[legal_source] def art3p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 3, "2"⟩
  quotation := "《税目税率表》中规定可以选择实行从价计征或者从量计征的，具体计征方式由省、自治区、直辖市人民政府提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"

@[legal_source] def art3p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 3, "3"⟩
  quotation := "实行从价计征的，应纳税额按照应税资源产品（以下称应税产品）的销售额乘以具体适用税率计算。实行从量计征的，应纳税额按照应税产品的销售数量乘以具体适用税率计算。"

@[legal_source] def art3p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_056", "2019-08-26", 3, "4"⟩
  quotation := "应税产品为矿产品的，包括原矿和选矿产品。"

/-- 第3条第1款明列的两类法定计征方式。 -/
@[legal_model, legal_non_action] inductive LevyMode where
  | adValorem
  | specificVolume
  deriving DecidableEq, Repr

@[legal_model] def levyModesModel : LegalModel (List LevyMode) :=
  art3p1.literalModel
    "资源税的法定计征方式为从价计征与从量计征两类。"
    "仅列出第3条第1款明示的两类计征方式，不扩展其他计征模式。"
    [.adValorem, .specificVolume]

@[legal_model] def levyModesMapping : LegalModel.EnumerationMapping levyModesModel :=
  levyModesModel.mapAtoms [("从价计征", .adValorem), ("从量计征", .specificVolume)]

/-- 第3条第4款明列的矿产品两类形态。 -/
@[legal_model, legal_non_action] inductive MineralForm where
  | rawOre
  | dressedOre
  deriving DecidableEq, Repr

@[legal_model] def mineralFormsModel : LegalModel (List MineralForm) :=
  art3p4.literalModel
    "应税产品为矿产品的，包括原矿和选矿产品。"
    "仅界定第3条第4款矿产品包含的两类形态，不涵盖非矿产品应税资源。"
    [.rawOre, .dressedOre]

@[legal_model] def mineralFormsMapping : LegalModel.EnumerationMapping mineralFormsModel :=
  mineralFormsModel.mapAtoms [("原矿", .rawOre), ("选矿产品", .dressedOre)]

/-- 第3条第2款：可选计征方式由省级政府提出、同级人大常委会决定并双备案。 -/
@[legal_model] structure LevyChoiceProcedureFacts where
  scheduleAllowsChoice : FactStatus
  proposedByProvincialGovt : FactStatus
  decidedBySameLevelPcsc : FactStatus
  filedWithNpcsc : FactStatus
  filedWithStateCouncil : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def levyChoiceCompliant (f : LevyChoiceProcedureFacts) : FactStatus :=
  FactStatus.all
    [f.scheduleAllowsChoice, f.proposedByProvincialGovt, f.decidedBySameLevelPcsc,
     f.filedWithNpcsc, f.filedWithStateCouncil]

@[legal_model] def levyChoiceModel : LegalModel (LevyChoiceProcedureFacts → FactStatus) :=
  art3p2.literalModel
    "《税目税率表》允许选择从价或从量计征的，须经省级政府提出、同级人大常委会决定，并报全国人大常委会和国务院备案。"
    "对《税目税率表》已固定唯一计征方式的税目，不得经地方程序变更计征方式。"
    levyChoiceCompliant
    (externalFacts := ["《税目税率表》是否允许选择计征方式、省级提出、同级人大常委会决定及两级备案事实。"])

theorem levyChoice_established_iff (f : LevyChoiceProcedureFacts) :
    levyChoiceModel.expected f = .established ↔
      f.scheduleAllowsChoice = .established ∧
      f.proposedByProvincialGovt = .established ∧
      f.decidedBySameLevelPcsc = .established ∧
      f.filedWithNpcsc = .established ∧
      f.filedWithStateCouncil = .established := by
  simp [levyChoiceModel, LawSource.SourceText.literalModel, LegalModel.literal,
    levyChoiceCompliant, FactStatus.all, FactStatus.and_eq_established_iff]

theorem levyChoice_negated_iff (f : LevyChoiceProcedureFacts) :
    levyChoiceModel.expected f = .negated ↔
      f.scheduleAllowsChoice = .negated ∨
      f.proposedByProvincialGovt = .negated ∨
      f.decidedBySameLevelPcsc = .negated ∨
      f.filedWithNpcsc = .negated ∨
      f.filedWithStateCouncil = .negated := by
  simp [levyChoiceModel, LawSource.SourceText.literalModel, LegalModel.literal,
    levyChoiceCompliant, FactStatus.all, FactStatus.and_eq_negated_iff]

/-- 第3条第3款精确整数应纳税额核验（无浮点近似）：
- 从价计征：以整数分计销售额 `salesFen` 与有理税率 `rateNum / rateDen`（`rateDen > 0`），返回精确分子 `salesFen * rateNum` 与分母 `rateDen`；
  分母为 0 时失败关闭返回 `none`；
- 从量计征：以精确销售数量 `salesQty` 与单位税额 `unitRateFen`（分/单位），返回精确分子 `salesQty * unitRateFen` 与分母 `1`。 -/
@[legal_model] def computeTaxRational (mode : LevyMode) (base rateNum rateDen : Nat) : Option (Nat × Nat) :=
  match mode with
  | .adValorem =>
    if rateDen = 0 then none
    else some (base * rateNum, rateDen)
  | .specificVolume =>
    some (base * rateNum, 1)

@[legal_model] def taxAmountModel : LegalModel (LevyMode → Nat → Nat → Nat → Option (Nat × Nat)) :=
  art3p3.literalModel
    "从价计征按销售额乘以具体适用税率计算，从量计征按销售数量乘以具体适用税率计算，均以精确有理数表达不作截断。"
    "从价计征分母为零返回 none；具体应税销售额扣减口径与申报四舍五入进位另依财政部与税务总局配套规章。"
    computeTaxRational
    (assumptions := ["从价模式以 `(base = 销售额分, rateNum, rateDen)` 表达精确比例税率；从量模式以 `(base = 销售数量, rateNum = 单位税额分, 分母 = 1)` 表达定额税率。"])
    (externalFacts := ["计征方式、应税产品销售额或销售数量及具体适用税率。"])

theorem taxAmount_adValorem_zero_den (sales num : Nat) :
    taxAmountModel.expected .adValorem sales num 0 = none :=
  rfl

theorem taxAmount_adValorem_pos_den (sales num den : Nat) (h : 0 < den) :
    taxAmountModel.expected .adValorem sales num den = some (sales * num, den) := by
  simp [taxAmountModel, LawSource.SourceText.literalModel, LegalModel.literal,
    computeTaxRational, Nat.ne_of_gt h]

theorem taxAmount_specific (qty unitRateFen den : Nat) :
    taxAmountModel.expected .specificVolume qty unitRateFen den = some (qty * unitRateFen, 1) :=
  rfl

/-! ## 第4条：不同税目分别核算与从高适用税率 -/

/-- 第4条两段后果：
1. `.1`：是否负有分别核算销售额或销售数量的义务（开采或生产不同税目应税产品即触发）；
2. `.2`：是否触发“从高适用税率”不利后果（不同税目成立，且未分别核算或不能准确提供任一成立）。 -/
@[legal_model] def multiItemAccounting (multipleItems separatelyAccounted accuratelyProvided : FactStatus) :
    FactStatus × FactStatus :=
  (multipleItems, multipleItems.and (separatelyAccounted.not.or accuratelyProvided.not))

@[legal_model] def multiItemAccountingModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  (LawSource.SourceText.mk ⟨.registered "cn_05_056", "2019-08-26", 4, "1"⟩
    "纳税人开采或者生产不同税目应税产品的，应当分别核算不同税目应税产品的销售额或者销售数量；未分别核算或者不能准确提供不同税目应税产品的销售额或者销售数量的，从高适用税率。").literalModel
    "开采或生产不同税目应税产品即负分别核算义务；在存在不同税目时，未分别核算或者不能准确提供任一成立即触发从高适用税率。"
    multiItemAccounting
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 4) "1"
        "纳税人开采或者生产不同税目应税产品的，应当分别核算不同税目应税产品的销售额或者销售数量；") "第4条前句确立分别核算义务。",
      .related (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 4) "1"
        "未分别核算或者不能准确提供不同税目应税产品的销售额或者销售数量的，从高适用税率。") "第4条后句确立未分别核算或不能准确提供时从高适用税率。"])
    (scopeNote := "仅判定分别核算义务与从高适用税率规则的触发状态；当混售标的跨越从价与从量两种不可直接比大小的税率口径时，如何确定“高税率”属待补充解释口径。")
    (externalFacts := ["是否开采或生产不同税目应税产品、是否分别核算、能否准确提供销售额或销售数量。"])

theorem multiItemAccounting_duty_eq (m s a : FactStatus) :
    (multiItemAccountingModel.expected m s a).1 = m :=
  rfl

theorem multiItemAccounting_highestRate_established_iff (m s a : FactStatus) :
    (multiItemAccountingModel.expected m s a).2 = .established ↔
      m = .established ∧ (s = .negated ∨ a = .negated) := by
  cases m <;> cases s <;> cases a <;> decide

theorem multiItemAccounting_highestRate_negated_iff (m s a : FactStatus) :
    (multiItemAccountingModel.expected m s a).2 = .negated ↔
      m = .negated ∨ (s = .established ∧ a = .established) := by
  cases m <;> cases s <;> cases a <;> decide

/-- 在触发从高适用税率时，仅当两个候选税目同属同一计征方式（同为从价或同为从量）方可确定较大税率；
跨计征方式（一从价一从量）因无唯一单价无关序关系，遵循反隐藏冲突原则失败关闭返回 `none`。 -/
@[legal_model] def comparableHigherRate (m1 : LevyMode) (r1 : Nat) (m2 : LevyMode) (r2 : Nat) :
    Option Nat :=
  if m1 == m2 then some (Nat.max r1 r2) else none

@[legal_model] def comparableHigherRateModel :
    LegalModel (LevyMode → Nat → LevyMode → Nat → Option Nat) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 4) "1"
    "未分别核算或者不能准确提供不同税目应税产品的销售额或者销售数量的，从高适用税率。").literalModel
    "同为从价或同为从量且同量纲的两项税率可按较大值确定从高适用税率；跨从价与从量口径无法脱离价格唯一比较，返回 none。"
    "遵循反隐藏冲突铁律，不擅自假设单位售价将从价税率与从量定额强行比较。"
    comparableHigherRate
    (externalFacts := ["两个税目各自的计征方式与同口径适用税率数值。"])

theorem comparableHigherRate_same_mode (m : LevyMode) (r1 r2 : Nat) :
    comparableHigherRateModel.expected m r1 m r2 = some (Nat.max r1 r2) := by
  cases m <;> rfl

theorem comparableHigherRate_cross_mode_none (r1 r2 : Nat) :
    comparableHigherRateModel.expected .adValorem r1 .specificVolume r2 = none ∧
    comparableHigherRateModel.expected .specificVolume r1 .adValorem r2 = none :=
  ⟨rfl, rfl⟩

/-! ## 逐条机器核验投影（第1至4条，对应 `CnLawNational.N.Economic.S056` `i_0`–`i_8`） -/

@[legal_model, legal_non_action] inductive ScopeRatesNormClause where
  | art1p1TaxpayerDuty
  | art1p2TaxableScope
  | art2p1ScheduleRates
  | art2p2BracketRateActor
  | art2p2BracketRateProcedure
  | art2p2BracketRateConsiderationsGap
  | art2p2SeparateOreRates
  | art3p1LevyModes
  | art3p2LevyChoiceProcedure
  | art3p3TaxCalculation
  | art3p4MineralProductScope
  | art4p1SeparateAccountingDuty
  | art4p1HighestRatePenalty
  deriving DecidableEq, Repr

-- 第1条第1款（i_0）
@[legal_model] def art1p1Model : LegalModel (List ScopeRatesNormClause) :=
  art1p1.literalModel
    "在中华人民共和国领域和管辖的其他海域开发应税资源的单位和个人为纳税人并依法缴纳资源税。"
    "仅核对第1条第1款。"
    [.art1p1TaxpayerDuty]

@[legal_model] def art1p1Mapping : LegalModel.EnumerationMapping art1p1Model :=
  art1p1Model.mapSingleExplicit
    "在中华人民共和国领域和中华人民共和国管辖的其他海域开发应税资源的单位和个人，为资源税的纳税人，应当依照本法规定缴纳资源税。"
    [.art1p1TaxpayerDuty]

@[norm_projection] def art1p1Projection : LegalModel.EnumerationProjection art1p1Model :=
  art1p1Mapping.statement .duty
    "在中华人民共和国领域和中华人民共和国管辖的其他海域开发应税资源的单位和个人"
    (decode := art1p1Mapping.decodeExact
      "缴纳资源税"
      "在中华人民共和国领域和中华人民共和国管辖的其他海域开发应税资源的单位和个人，为资源税的纳税人，应当依照本法规定缴纳资源税。")
    (prerequisites := ["在中华人民共和国领域和中华人民共和国管辖的其他海域开发应税资源"])

-- 第1条第2款（i_1）
@[legal_model] def art1p2Model : LegalModel (List ScopeRatesNormClause) :=
  art1p2.literalModel
    "应税资源的具体范围由《资源税税目税率表》确定。"
    "仅核对第1条第2款。"
    [.art1p2TaxableScope]

@[legal_model] def art1p2Mapping : LegalModel.EnumerationMapping art1p2Model :=
  art1p2Model.mapSingleExplicit
    "应税资源的具体范围，由本法所附《资源税税目税率表》（以下称《税目税率表》）确定。"
    [.art1p2TaxableScope]

@[norm_projection] def art1p2Projection : LegalModel.EnumerationProjection art1p2Model :=
  art1p2Mapping.statement .composition "应税资源"
    (decode := art1p2Mapping.decodeExact
      "具体范围由本法所附《资源税税目税率表》确定"
      "应税资源的具体范围，由本法所附《资源税税目税率表》（以下称《税目税率表》）确定。")

-- 第2条第1款（i_2）
@[legal_model] def art2p1Model : LegalModel (List ScopeRatesNormClause) :=
  art2p1.literalModel
    "资源税的税目、税率依照《税目税率表》执行。"
    "仅核对第2条第1款。"
    [.art2p1ScheduleRates]

@[legal_model] def art2p1Mapping : LegalModel.EnumerationMapping art2p1Model :=
  art2p1Model.mapSingleExplicit
    "资源税的税目、税率，依照《税目税率表》执行。"
    [.art2p1ScheduleRates]

@[norm_projection] def art2p1Projection : LegalModel.EnumerationProjection art2p1Model :=
  art2p1Mapping.statement .duty "纳税人"
    (decode := art2p1Mapping.decodeExact
      "依照《税目税率表》执行资源税的税目、税率"
      "资源税的税目、税率，依照《税目税率表》执行。")

-- 第2条第2款第一句（i_3[0]）：上游抽取省略「统筹考虑该应税资源的品位、开采条件以及对生态环境的影响等情况」，
-- 按诚实原则收窄带投影映射至已抽取区间，并将遗漏三项统筹考量单独作无投影字符映射。
@[legal_model] def art2p2s1Model : LegalModel (List ScopeRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 2) "2"
    "《税目税率表》中规定实行幅度税率的，其具体适用税率由省、自治区、直辖市人民政府统筹考虑该应税资源的品位、开采条件以及对生态环境的影响等情况，在《税目税率表》规定的税率幅度内提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。").literalModel
    "实行幅度税率的，具体适用税率由省级政府在税率幅度内提出，报同级人大常委会决定并报全国人大常委会和国务院备案（不含上游抽取省略的三项统筹考量要素）。"
    "仅核对第2条第2款第一句上游已提取部分；三项统筹考量要素另作无投影字符映射。"
    [.art2p2BracketRateActor, .art2p2BracketRateProcedure]

@[legal_model] def art2p2s1Mapping : LegalModel.EnumerationMapping art2p2s1Model :=
  art2p2s1Model.mapAtoms
    [("《税目税率表》中规定实行幅度税率的，其具体适用税率由省、自治区、直辖市人民政府", .art2p2BracketRateActor),
     ("在《税目税率表》规定的税率幅度内提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。",
      .art2p2BracketRateProcedure)]

@[norm_projection] def art2p2s1Projection : LegalModel.EnumerationProjection art2p2s1Model :=
  art2p2s1Mapping.statement .procedure "省、自治区、直辖市人民政府"
    (decode := fun text => do
      guard (text == "在税率幅度内提出具体适用税率，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案")
      let a ← art2p2s1Mapping.decode "《税目税率表》中规定实行幅度税率的，其具体适用税率由省、自治区、直辖市人民政府"
      let b ← art2p2s1Mapping.decode "在《税目税率表》规定的税率幅度内提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"
      return a ++ b)
    (prerequisites := ["《税目税率表》中规定实行幅度税率"])

/-- 第2条第2款第一句上游抽取省略的统筹考量要素（无 `@[norm_projection]`，诚实暴露上游抽取缺口）。 -/
@[legal_model] def art2p2s1ConsiderationsGapModel : LegalModel (List ScopeRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 2) "2"
    "统筹考虑该应税资源的品位、开采条件以及对生态环境的影响等情况").literalModel
    "省级政府提出幅度税率具体适用税率时须统筹考虑应税资源的品位、开采条件及对生态环境的影响等情况。"
    "上游抽取记录 i_3[0] 省略该三项统筹考量要件；仅作无投影字符映射，不将第2条伪报为完整通过。"
    [.art2p2BracketRateConsiderationsGap]

@[legal_model] def art2p2s1ConsiderationsGapMapping :
    LegalModel.EnumerationMapping art2p2s1ConsiderationsGapModel :=
  art2p2s1ConsiderationsGapModel.mapSingleExplicit
    "统筹考虑该应税资源的品位、开采条件以及对生态环境的影响等情况"
    [.art2p2BracketRateConsiderationsGap]

-- 第2条第2款第二句（i_3[1]）
@[legal_model] def art2p2s2Model : LegalModel (List ScopeRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 2) "2"
    "《税目税率表》中规定征税对象为原矿或者选矿的，应当分别确定具体适用税率。").literalModel
    "征税对象为原矿或者选矿的，应当分别确定具体适用税率。"
    "仅核对第2条第2款第二句。"
    [.art2p2SeparateOreRates]

@[legal_model] def art2p2s2Mapping : LegalModel.EnumerationMapping art2p2s2Model :=
  art2p2s2Model.mapSingleExplicit
    "《税目税率表》中规定征税对象为原矿或者选矿的，应当分别确定具体适用税率。"
    [.art2p2SeparateOreRates]

@[norm_projection] def art2p2s2Projection : LegalModel.EnumerationProjection art2p2s2Model :=
  art2p2s2Mapping.statement .duty "省、自治区、直辖市人民政府"
    (decode := art2p2s2Mapping.decodeExact
      "分别确定具体适用税率"
      "《税目税率表》中规定征税对象为原矿或者选矿的，应当分别确定具体适用税率。")
    (prerequisites := ["《税目税率表》中规定征税对象为原矿或者选矿"])

-- 第3条第1款（i_4）
@[legal_model] def art3p1Model : LegalModel (List ScopeRatesNormClause) :=
  art3p1.literalModel
    "资源税按照《税目税率表》实行从价计征或者从量计征。"
    "仅核对第3条第1款。"
    [.art3p1LevyModes]

@[legal_model] def art3p1Mapping : LegalModel.EnumerationMapping art3p1Model :=
  art3p1Model.mapSingleExplicit
    "资源税按照《税目税率表》实行从价计征或者从量计征。"
    [.art3p1LevyModes]

@[norm_projection] def art3p1Projection : LegalModel.EnumerationProjection art3p1Model :=
  art3p1Mapping.statement .duty "纳税人"
    (decode := art3p1Mapping.decodeExact
      "按照《税目税率表》实行从价计征或者从量计征"
      "资源税按照《税目税率表》实行从价计征或者从量计征。")

-- 第3条第2款（i_5）
@[legal_model] def art3p2Model : LegalModel (List ScopeRatesNormClause) :=
  art3p2.literalModel
    "可选择从价或从量计征的，由省级政府提出具体计征方式，报同级人大常委会决定并双备案。"
    "仅核对第3条第2款。"
    [.art3p2LevyChoiceProcedure]

@[legal_model] def art3p2Mapping : LegalModel.EnumerationMapping art3p2Model :=
  art3p2Model.mapSingleExplicit
    "《税目税率表》中规定可以选择实行从价计征或者从量计征的，具体计征方式由省、自治区、直辖市人民政府提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"
    [.art3p2LevyChoiceProcedure]

@[norm_projection] def art3p2Projection : LegalModel.EnumerationProjection art3p2Model :=
  art3p2Mapping.statement .procedure "省、自治区、直辖市人民政府"
    (decode := art3p2Mapping.decodeExact
      "提出具体计征方式，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案"
      "《税目税率表》中规定可以选择实行从价计征或者从量计征的，具体计征方式由省、自治区、直辖市人民政府提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。")
    (prerequisites := ["《税目税率表》中规定可以选择实行从价计征或者从量计征"])

-- 第3条第3款（i_6）
@[legal_model] def art3p3Model : LegalModel (List ScopeRatesNormClause) :=
  art3p3.literalModel
    "从价计征按销售额乘以具体适用税率计算，从量计征按销售数量乘以具体适用税率计算。"
    "仅核对第3条第3款。"
    [.art3p3TaxCalculation]

@[legal_model] def art3p3Mapping : LegalModel.EnumerationMapping art3p3Model :=
  art3p3Model.mapSingleExplicit
    "实行从价计征的，应纳税额按照应税资源产品（以下称应税产品）的销售额乘以具体适用税率计算。实行从量计征的，应纳税额按照应税产品的销售数量乘以具体适用税率计算。"
    [.art3p3TaxCalculation]

@[norm_projection] def art3p3Projection : LegalModel.EnumerationProjection art3p3Model :=
  art3p3Mapping.statement .procedure "纳税人"
    (decode := art3p3Mapping.decodeExact
      "从价计征的应纳税额按照销售额乘以具体适用税率计算；从量计征的应纳税额按照销售数量乘以具体适用税率计算"
      "实行从价计征的，应纳税额按照应税资源产品（以下称应税产品）的销售额乘以具体适用税率计算。实行从量计征的，应纳税额按照应税产品的销售数量乘以具体适用税率计算。")
    (prerequisites := ["实行从价计征或从量计征"])

-- 第3条第4款（i_7）
@[legal_model] def art3p4Model : LegalModel (List ScopeRatesNormClause) :=
  art3p4.literalModel
    "应税产品为矿产品的，包括原矿和选矿产品。"
    "仅核对第3条第4款。"
    [.art3p4MineralProductScope]

@[legal_model] def art3p4Mapping : LegalModel.EnumerationMapping art3p4Model :=
  art3p4Model.mapSingleExplicit
    "应税产品为矿产品的，包括原矿和选矿产品。"
    [.art3p4MineralProductScope]

@[norm_projection] def art3p4Projection : LegalModel.EnumerationProjection art3p4Model :=
  art3p4Mapping.statement .composition "应税产品"
    (decode := art3p4Mapping.decodeExact
      "为矿产品的，包括原矿和选矿产品"
      "应税产品为矿产品的，包括原矿和选矿产品。")

-- 第4条第1款前句（i_8[0]）
@[legal_model] def art4p1s1Model : LegalModel (List ScopeRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 4) "1"
    "纳税人开采或者生产不同税目应税产品的，应当分别核算不同税目应税产品的销售额或者销售数量；").literalModel
    "纳税人开采或者生产不同税目应税产品的，应当分别核算销售额或者销售数量。"
    "仅核对第4条第1款前句。"
    [.art4p1SeparateAccountingDuty]

@[legal_model] def art4p1s1Mapping : LegalModel.EnumerationMapping art4p1s1Model :=
  art4p1s1Model.mapSingleExplicit
    "纳税人开采或者生产不同税目应税产品的，应当分别核算不同税目应税产品的销售额或者销售数量；"
    [.art4p1SeparateAccountingDuty]

@[norm_projection] def art4p1s1Projection : LegalModel.EnumerationProjection art4p1s1Model :=
  art4p1s1Mapping.statement .duty "纳税人"
    (decode := art4p1s1Mapping.decodeExact
      "分别核算不同税目应税产品的销售额或者销售数量"
      "纳税人开采或者生产不同税目应税产品的，应当分别核算不同税目应税产品的销售额或者销售数量；")
    (prerequisites := ["开采或者生产不同税目应税产品"])

-- 第4条第1款后句（i_8[1]）
@[legal_model] def art4p1s2Model : LegalModel (List ScopeRatesNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_056", "2019-08-26"⟩ (.ordinary 4) "1"
    "未分别核算或者不能准确提供不同税目应税产品的销售额或者销售数量的，从高适用税率。").literalModel
    "未分别核算或者不能准确提供不同税目应税产品销售额或者销售数量的，从高适用税率。"
    "仅核对第4条第1款后句。"
    [.art4p1HighestRatePenalty]

@[legal_model] def art4p1s2Mapping : LegalModel.EnumerationMapping art4p1s2Model :=
  art4p1s2Model.mapSingleExplicit
    "未分别核算或者不能准确提供不同税目应税产品的销售额或者销售数量的，从高适用税率。"
    [.art4p1HighestRatePenalty]

@[norm_projection] def art4p1s2Projection : LegalModel.EnumerationProjection art4p1s2Model :=
  art4p1s2Mapping.statement .penalty "纳税人"
    (decode := art4p1s2Mapping.decodeExact
      "从高适用税率"
      "未分别核算或者不能准确提供不同税目应税产品的销售额或者销售数量的，从高适用税率。")
    (prerequisites := ["未分别核算或者不能准确提供不同税目应税产品的销售额或者销售数量"])

end CnLaw.Semantics.Economic.ResourceTax.TaxScopeAndRates
