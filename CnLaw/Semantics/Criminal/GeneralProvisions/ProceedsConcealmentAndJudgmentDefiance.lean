import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》掩饰、隐瞒犯罪所得、犯罪所得收益罪与拒不执行判决、裁定罪（第312、313条）

版本：2023-12-29 第十四届全国人大常委会第七次会议《中华人民共和国刑法修正案（十二）》修正、
2024-03-01 施行现行有效文本（`cn_08_001`，版别 `"2024-03-01"`，2026-12-17 核对现行有效公布文本）。

配套司法解释（2026-12-17 核对官方公布文本；仓外镜像登记见 `results/judicial_links/sources.jsonl`，代码内暂以待登记标识标注）：
1. 《最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释》
   （2025-08-26 施行，待登记标识 `fashi_2025_concealment`，同时废止法释〔2015〕11号及法释〔2021〕8号）第1至12条；
2. 《最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释》
   （法释〔2024〕13号，2024-12-01 施行，待登记标识 `fashi_2024_13`，同时废止法释〔2015〕16号）第1至16条。

统一货币计量单位：人民币整数“分”（`1 元 = 100 分`，`1 万元 = 1_000_000 分`），全程无浮点与无近似除法。
自由刑统一按公历整月比较上下限（`1 年 = 12 个月`），依《刑法》第99条“以上、以下、以内，包括本数”。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.ProceedsConcealmentAndJudgmentDefiance

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取成立的充要等价式，供各条要件证明化简"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立的充要等价式，供消极要件与除外门禁证明化简"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "布尔转三值逻辑成立的充要等价式"]
private theorem ofBool_eq_established_iff (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "布尔转三值逻辑否定成立的充要等价式"]
private theorem ofBool_eq_negated_iff (b : Bool) :
    FactStatus.ofBool b = .negated ↔ b = false := by
  cases b <;> decide

/-- 公历整月数落入给定上下限区间（依《刑法》第99条“以上、以下、以内，包括本数”）的通用闭区间核对模型。 -/
@[legal_model] def withinMonthBounds : LegalModel ((Nat × Nat) → Nat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
        "本法所称以上、以下、以内，包括本数。"
     methods := [.literal]
     conclusion := "法定刑幅度上下限按第99条包含本数，给定整月数须同时不低于下限且不超过上限。"
     scopeNote := "供第312条、第313条及相关竞合罪名各档自由刑整月数上下限统一核对。"
     assumptions := ["自由刑按公历整月比较上下限，1年=12个月。"] },
   fun bounds months => decide (bounds.1 ≤ months ∧ months ≤ bounds.2)⟩

/-! ## 一、第312条：掩饰、隐瞒犯罪所得、犯罪所得收益罪 × 2025-08-26 两高解释（第1至12条） -/

/-- 2025年掩饰、隐瞒解释第1条第1款界定的两类行为对象。 -/
@[legal_model, legal_non_action] inductive Art312ProceedsObjectKind where
  | criminalProceeds
  | proceedsIncome
  deriving DecidableEq, Repr

@[legal_model] def art312ProceedsObjectKinds : LegalModel (List Art312ProceedsObjectKind) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 1, "1"⟩,
        "刑法第三百一十二条规定的“犯罪所得”，是指通过犯罪得到的赃款、赃物或其他财产性利益；“犯罪所得收益”，是指通过犯罪所得获取的孳息等财产性利益。"⟩
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 312 "1"
        "明知是犯罪所得及其产生的收益而予以窝藏、转移、收购、代为销售或者以其他方法掩饰、隐瞒的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。",
        .relatedProvision, "第312条第1款掩饰、隐瞒行为所指向的两类对象。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第312条行为对象涵盖通过犯罪得到的赃款、赃物或其他财产性利益（犯罪所得）以及通过犯罪所得获取的孳息等财产性利益（犯罪所得收益）。"
     scopeNote := "依2025年解释第1条第1款区分上游直接所得与派生孳息等财产性利益，服务选择性罪名适用。" },
   [.criminalProceeds, .proceedsIncome]⟩

@[legal_model] def art312ProceedsObjectKindTerms :
    LegalModel.EnumerationMapping art312ProceedsObjectKinds :=
  { entries := [
      ("犯罪所得", [.criminalProceeds]),
      ("犯罪所得收益", [.proceedsIncome])] }

/-- 《刑法》第312条第1款明列的五类掩饰、隐瞒行为方式。 -/
@[legal_model, legal_non_action] inductive Art312StatutoryConductMode where
  | harboring
  | transferring
  | purchasing
  | sellingAsAgent
  | otherConcealmentMethod
  deriving DecidableEq, Repr

@[legal_model] def art312StatutoryConductModes : LegalModel (List Art312StatutoryConductMode) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 312 "1"
        "明知是犯罪所得及其产生的收益而予以窝藏、转移、收购、代为销售或者以其他方法掩饰、隐瞒的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "第312条第1款客观行为方式由窝藏、转移、收购、代为销售及以其他方法掩饰、隐瞒五类构成。"
     scopeNote := "四类明列手段之外的兜底手段由2025年解释第1条第2款细化。" },
   [.harboring, .transferring, .purchasing, .sellingAsAgent, .otherConcealmentMethod]⟩

@[legal_model] def art312StatutoryConductModeTerms :
    LegalModel.EnumerationMapping art312StatutoryConductModes :=
  { entries := [
      ("窝藏", [.harboring]),
      ("转移", [.transferring]),
      ("收购", [.purchasing]),
      ("代为销售", [.sellingAsAgent]),
      ("以其他方法", [.otherConcealmentMethod])] }

/-- 2025年掩饰、隐瞒解释第1条第2款明列归入第312条“其他方法”的九类典型手段。 -/
@[legal_model, legal_non_action] inductive Art312OtherMethodExample where
  | brokerSale
  | receiving
  | possessing
  | using
  | processing
  | providingAccount
  | convertingToCashOrSecurities
  | transferringViaSettlement
  | crossBorderAssetTransfer
  deriving DecidableEq, Repr

@[legal_model] def art312OtherMethodExamples : LegalModel (List Art312OtherMethodExample) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 1, "2"⟩,
        "刑法第三百一十二条规定的“其他方法”，包括任何足以掩饰、隐瞒犯罪所得及其收益的行为手段，如居间介绍买卖，收受，持有，使用，加工，提供资金账户，将财产转换为现金、金融票据、有价证券，通过转账或者其他支付结算方式转移资金，跨境转移资产等。"⟩
     supporting := [
       ⟨art312StatutoryConductModes.reading.source, .relatedProvision, "第312条第1款‘以其他方法掩饰、隐瞒’母法依据。"⟩]
     methods := [.literal, .systematic]
     conclusion := "居间介绍买卖、收受、持有、使用、加工、提供资金账户、财产转换、转账或其他支付结算转移资金、跨境转移资产等足以掩饰、隐瞒犯罪所得及其收益的手段，均属第312条规定的‘其他方法’。"
     scopeNote := "原文以‘如……等’作例示性列举，实质判断以是否足以掩饰、隐瞒犯罪所得及其收益为准。" },
   [.brokerSale, .receiving, .possessing, .using, .processing,
    .providingAccount, .convertingToCashOrSecurities,
    .transferringViaSettlement, .crossBorderAssetTransfer]⟩

@[legal_model] def art312OtherMethodExampleTerms :
    LegalModel.EnumerationMapping art312OtherMethodExamples :=
  { entries := [
      ("居间介绍买卖", [.brokerSale]),
      ("收受", [.receiving]),
      ("持有", [.possessing]),
      ("使用", [.using]),
      ("加工", [.processing]),
      ("提供资金账户", [.providingAccount]),
      ("将财产转换为现金、金融票据、有价证券", [.convertingToCashOrSecurities]),
      ("通过转账或者其他支付结算方式转移资金", [.transferringViaSettlement]),
      ("跨境转移资产", [.crossBorderAssetTransfer])] }

/-- 2025年掩饰、隐瞒解释第2条规定的两类主观“明知”形态。 -/
@[legal_model, legal_non_action] inductive Art312MensReaMode where
  | actualKnow
  | shouldKnow
  deriving DecidableEq, Repr

@[legal_model] def art312MensReaModes : LegalModel (List Art312MensReaMode) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 2, "1"⟩,
        "刑法第三百一十二条规定的“明知”，包括知道或者应当知道。应当根据行为人所接触、接收的信息，经手他人犯罪所得及其收益的情况，犯罪所得及其收益的种类、数额，犯罪所得及其收益的转移、转换方式，交易行为、资金账户的异常情况，结合行为人的职业经历、与上游犯罪人之间的关系以及其供述和辩解等综合审查判断。"⟩
     methods := [.literal]
     conclusion := "第312条‘明知’涵盖知道或者应当知道两类主观认知状态。"
     scopeNote := "第2条后段所列接触信息、异常交易、职业经历等综合审查要素在个案证据层核定。" },
   [.actualKnow, .shouldKnow]⟩

@[legal_model] def art312MensReaModeTerms :
    LegalModel.EnumerationMapping art312MensReaModes :=
  { entries := [
      ("知道", [.actualKnow]),
      ("应当知道", [.shouldKnow])] }

/-- 第312条主观“明知”与客观行为方式核定输入。 -/
@[legal_model] structure Art312MensReaAndConductFacts where
  actualKnow : FactStatus
  shouldKnow : FactStatus
  objectKind : Option Art312ProceedsObjectKind
  conductMode : Option Art312StatutoryConductMode
  otherMethodSufficient : FactStatus
  deriving DecidableEq, Repr

/-- 依第312条第1款与2025年解释第1条、第2条核定“明知＋指向犯罪所得或收益＋适格掩饰隐瞒手段”基础行为要件：
当行为方式为 `.otherConcealmentMethod` 时，依解释第1条第2款须同时满足“足以掩饰、隐瞒犯罪所得及其收益”（`otherMethodSufficient`）；
四类明列方式（窝藏、转移、收购、代为销售）直接满足行为手段要件。 -/
@[legal_model] def evalArt312MensReaAndConduct :
    LegalModel (Art312MensReaAndConductFacts → FactStatus) :=
  ⟨{ source := art312MensReaModes.reading.source
     supporting := [
       ⟨art312ProceedsObjectKinds.reading.source, .authoritativeInterpretation, "第1条第1款界定犯罪所得与犯罪所得收益。"⟩,
       ⟨art312OtherMethodExamples.reading.source, .authoritativeInterpretation, "第1条第2款界定‘其他方法’须足以掩饰、隐瞒犯罪所得及其收益。"⟩,
       ⟨art312StatutoryConductModes.reading.source, .relatedProvision, "第312条第1款明知与五类行为方式。"⟩]
     methods := [.literal, .systematic]
     conclusion := "行为人知道或应当知道系犯罪所得或犯罪所得收益，并实施窝藏、转移、收购、代为销售或足以掩饰、隐瞒的其他方法时，主客观基础行为要件成立。"
     scopeNote := "仅核定主客观行为基础要件，入罪门槛与量刑档位由第3条、第5条模型另行评定。" },
   fun f =>
     let mensRea := f.actualKnow.or f.shouldKnow
     let hasObject := FactStatus.ofBool f.objectKind.isSome
     let conductOk :=
       match f.conductMode with
       | none => .negated
       | some .otherConcealmentMethod => f.otherMethodSufficient
       | some .harboring
       | some .transferring
       | some .purchasing
       | some .sellingAsAgent => .established
     (mensRea.and hasObject).and conductOk⟩

/-- 2025年掩饰、隐瞒解释第10条第2款明列的不影响本罪认定的四类上游未追责原因。 -/
@[legal_model, legal_non_action] inductive UpstreamNonConvictionReason where
  | offenderNotYetApprehended
  | offenderDeceased
  | lacksCriminalResponsibilityCapacity
  | otherStatutoryNonProsecutionReason
  deriving DecidableEq, Repr

@[legal_model] def upstreamNonConvictionReasons : LegalModel (List UpstreamNonConvictionReason) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 10, "2"⟩,
        "上游犯罪事实经查证属实，但行为人尚未到案的，或者因行为人死亡、不具有刑事责任能力等原因依法不予追究刑事责任的，不影响掩饰、隐瞒犯罪所得、犯罪所得收益罪的认定。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 10, "1"⟩,
        "认定掩饰、隐瞒犯罪所得、犯罪所得收益罪，以上游犯罪事实存在为前提。"⟩,
        .authoritativeInterpretation, "第10条第1款上游犯罪事实存在前提。"⟩]
     methods := [.literal, .systematic]
     conclusion := "上游犯罪事实经查证属实后，上游行为人尚未到案，或因死亡、不具有刑事责任能力等原因依法不予追究刑事责任的，均不阻却第312条认定。"
     scopeNote := "仅适用于上游犯罪事实本身已经查证属实的情形，不免除对上游事实的证明责任。" },
   [.offenderNotYetApprehended, .offenderDeceased,
    .lacksCriminalResponsibilityCapacity, .otherStatutoryNonProsecutionReason]⟩

@[legal_model] def upstreamNonConvictionReasonTerms :
    LegalModel.EnumerationMapping upstreamNonConvictionReasons :=
  { entries := [
      ("行为人尚未到案的", [.offenderNotYetApprehended]),
      ("行为人死亡", [.offenderDeceased]),
      ("不具有刑事责任能力", [.lacksCriminalResponsibilityCapacity]),
      ("等原因依法不予追究刑事责任的", [.otherStatutoryNonProsecutionReason])] }

/-- 上游犯罪前提核定事实结构。 -/
@[legal_model] structure Art312UpstreamFacts where
  upstreamFactVerified : FactStatus
  upstreamConvictedByCourt : FactStatus
  nonConvictionReason : Option UpstreamNonConvictionReason
  deriving DecidableEq, Repr

/-- 2025年掩饰、隐瞒解释第10条第1款、第2款上游犯罪前提判定模型：
上游犯罪事实存在并经查证属实即可满足前提；上游已依法裁判，或虽未裁判／不予追责但属第10条第2款法定情形的，均满足上游前提。 -/
@[legal_model] def evalArt312UpstreamPremise : LegalModel (Art312UpstreamFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 10, "1"⟩,
        "认定掩饰、隐瞒犯罪所得、犯罪所得收益罪，以上游犯罪事实存在为前提。"⟩
     supporting := [
       ⟨upstreamNonConvictionReasons.reading.source, .authoritativeInterpretation,
        "第10条第2款上游查证属实但尚未到案、死亡或不具刑事责任能力等不予追责不影响认定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "上游犯罪前提成立当且仅当上游犯罪事实经查证属实，且上游已裁判或具有尚未到案、死亡、不具刑事责任能力等法定未追责情形。"
     scopeNote := "若上游犯罪事实本身被否定，即便附有未到案等程序标记亦严格否定本罪前提。" },
   fun f =>
     f.upstreamFactVerified.and
       (f.upstreamConvictedByCourt.or (FactStatus.ofBool f.nonConvictionReason.isSome))⟩

/-- 《刑法》第312条第1款规定的两档法定刑幅度。 -/
@[legal_model, legal_non_action] inductive Art312Tier where
  | basicUpToThreeYears
  | seriousThreeToSevenYears
  deriving DecidableEq, Repr

@[legal_model] def art312Tiers : LegalModel (List Art312Tier) :=
  ⟨{ source := art312StatutoryConductModes.reading.source
     methods := [.literal]
     conclusion := "第312条第1款分设基本档（三年以下有期徒刑、拘役或者管制，并处或者单处罚金）与情节严重档（三年以上七年以下有期徒刑，并处罚金）。"
     scopeNote := "单位犯本罪时直接责任人员同样适用该两档法定刑，并对单位另判处罚金。" },
   [.basicUpToThreeYears, .seriousThreeToSevenYears]⟩

@[legal_model] def art312TierTerms : LegalModel.EnumerationMapping art312Tiers :=
  { entries := [
      ("处三年以下有期徒刑、拘役或者管制，并处或者单处罚金", [.basicUpToThreeYears]),
      ("处三年以上七年以下有期徒刑，并处罚金", [.seriousThreeToSevenYears])] }

/-- 第312条各档法定刑配置：整月上下限、是否可处管制、是否允许单处罚金、是否必并处罚金。 -/
@[legal_model] structure Art312PenaltyProfile where
  monthBounds : Nat × Nat
  allowsPublicSurveillance : Bool
  allowsStandaloneFine : Bool
  requiresMandatoryConcurrentFine : Bool
  deriving DecidableEq, Repr

@[legal_model] def art312TierPenaltyProfile : LegalModel (Art312Tier → Art312PenaltyProfile) :=
  ⟨{ source := art312StatutoryConductModes.reading.source
     supporting := [
       ⟨withinMonthBounds.reading.source, .relatedProvision, "三年、七年上下限按第99条包含本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第312条基本档自由刑为0至36个月，可处管制，并处或单处罚金；情节严重档自由刑为36至84个月，不适用管制且必须并处罚金。"
     scopeNote := "仅表征自由刑整月幅度及管制、罚金选科或并科结构，具体罚金数额由个案裁量。"
     assumptions := ["1年=12个整月。"] },
   fun
   | .basicUpToThreeYears =>
     { monthBounds := (0, 36)
       allowsPublicSurveillance := true
       allowsStandaloneFine := true
       requiresMandatoryConcurrentFine := false }
   | .seriousThreeToSevenYears =>
     { monthBounds := (36, 84)
       allowsPublicSurveillance := false
       allowsStandaloneFine := false
       requiresMandatoryConcurrentFine := true }⟩

/-- 单次掩饰、隐瞒行为数额记录（2025年解释第6条）。 -/
@[legal_model] structure Art312SingleActRecord where
  conductMode : Art312StatutoryConductMode
  valueAtConcealmentFen : Nat
  transactionPriceFen : Nat
  administrativelyPenalized : Bool
  prosecutable : Bool
  deriving DecidableEq, Repr

/-- 2025年掩饰、隐瞒解释第6条第1款单次行为数额核定模型：
原则上以实施掩饰、隐瞒行为时的实际价值为准；仅在行为方式为收购（`.purchasing`）或代为销售（`.sellingAsAgent`）
且收购／代为销售价格高于实际价值时，以较高的收购或代为销售价格计算。 -/
@[legal_model] def art312SingleActValuation : LegalModel (Art312SingleActRecord → Nat) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 6, "1"⟩,
        "掩饰、隐瞒犯罪所得及其收益的数额，应当以实施掩饰、隐瞒行为时为准。收购或者代为销售财物的价格高于其实际价值的，以收购或者代为销售的价格计算。"⟩
     methods := [.literal]
     conclusion := "收购或代为销售价格高于行为时实际价值的按该价格计，其余行为方式或价格不高于实际价值的按行为时实际价值计。"
     scopeNote := "价格覆盖规则严格限于收购或代为销售且成交价高于行为时实际价值的情形。" },
   fun r =>
     match r.conductMode with
     | .purchasing | .sellingAsAgent =>
       Nat.max r.valueAtConcealmentFen r.transactionPriceFen
     | .harboring | .transferring | .otherConcealmentMethod =>
       r.valueAtConcealmentFen⟩

/-- 2025年掩饰、隐瞒解释第6条第2款多次行为累计计算模型：
仅对未经行政处罚且依法应当追诉的多次掩饰、隐瞒行为累计计算数额。 -/
@[legal_model] def accumulateArt312UnpenalizedAmounts :
    LegalModel (List Art312SingleActRecord → Nat) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 6, "2"⟩,
        "多次实施掩饰、隐瞒犯罪所得及其收益行为，未经行政处罚，依法应当追诉的，犯罪所得、犯罪所得收益的数额应当累计计算。"⟩
     supporting := [
       ⟨art312SingleActValuation.reading.source, .authoritativeInterpretation, "第6条第1款单次行为数额核定规则。"⟩]
     methods := [.literal, .systematic]
     conclusion := "未经行政处罚且依法应予追诉的各次掩饰、隐瞒数额按单次核定值累加；已受行政处罚或依法不予追诉的不计入累计总额。"
     scopeNote := "已受行政处罚的单次行为不再纳入刑事追诉数额累计。" },
   fun records =>
     records.foldl
       (fun acc r =>
         if !r.administrativelyPenalized && r.prosecutable then
           acc + art312SingleActValuation.expected r
         else acc)
       0⟩

/-- 2025年掩饰、隐瞒解释第4条规定的四类不起诉或免予刑事处罚适用情形。 -/
@[legal_model, legal_non_action] inductive Art312LeniencyProng where
  | statutoryLeniencyPlot
  | forCloseRelativeFirstOrOccasional
  | majorRoleAssistingUpstreamInvestigation
  | otherMinorPlotLowHarm
  deriving DecidableEq, Repr

@[legal_model] def art312LeniencyProngs : LegalModel (List Art312LeniencyProng) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 4, "1"⟩,
        "掩饰、隐瞒犯罪所得及其收益，行为人认罪认罚并积极配合追缴犯罪所得及其收益，且具有下列情形之一，情节轻微的，可以不起诉或者免予刑事处罚："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 4, "1.1"⟩,
        "（一）具有法定从宽处罚情节的；"⟩,
        .authoritativeInterpretation, "第4条第1项法定从宽处罚情节。"⟩,
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 4, "1.2"⟩,
        "（二）为近亲属掩饰、隐瞒犯罪所得及其收益，且系初犯、偶犯的；"⟩,
        .authoritativeInterpretation, "第4条第2项为近亲属掩饰隐瞒且系初犯偶犯。"⟩,
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 4, "1.3"⟩,
        "（三）配合司法机关追查上游犯罪起较大作用的；"⟩,
        .authoritativeInterpretation, "第4条第3项配合追查上游犯罪起较大作用。"⟩,
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 4, "1.4"⟩,
        "（四）其他情节轻微、危害不大的。"⟩,
        .authoritativeInterpretation, "第4条第4项其他情节轻微、危害不大。"⟩]
     methods := [.literal, .systematic]
     conclusion := "2025年解释第4条在原解释基础上新增‘配合司法机关追查上游犯罪起较大作用’等四项从宽情形，统一以认罪认罚、积极配合追缴与情节轻微为共同前提。"
     scopeNote := "各分项仅在认罪认罚、积极配合追缴且情节轻微前提下触发裁量从宽资格。" },
   [.statutoryLeniencyPlot, .forCloseRelativeFirstOrOccasional,
    .majorRoleAssistingUpstreamInvestigation, .otherMinorPlotLowHarm]⟩

@[legal_model] def art312LeniencyProngTerms :
    LegalModel.EnumerationMapping art312LeniencyProngs :=
  { entries := [
      ("具有法定从宽处罚情节的", [.statutoryLeniencyPlot]),
      ("为近亲属掩饰、隐瞒犯罪所得及其收益，且系初犯、偶犯的", [.forCloseRelativeFirstOrOccasional]),
      ("配合司法机关追查上游犯罪起较大作用的", [.majorRoleAssistingUpstreamInvestigation]),
      ("其他情节轻微、危害不大的", [.otherMinorPlotLowHarm])] }

/-- 2025年解释第4条不起诉／免予刑事处罚门禁输入事实。 -/
@[legal_model] structure Art312LeniencyFacts where
  pleadsGuiltyAndAcceptsPunishment : FactStatus
  activelyCooperatesInRecovery : FactStatus
  minorCircumstances : FactStatus
  notSeriousPlot : FactStatus
  hasStatutoryLeniencyPlot : FactStatus
  forCloseRelative : FactStatus
  isFirstOrOccasionalOffender : FactStatus
  majorRoleAssistingUpstreamInvestigation : FactStatus
  otherMinorPlotLowHarm : FactStatus
  deriving DecidableEq, Repr

/-- 2025年掩饰、隐瞒解释第4条不起诉或者免予刑事处罚资格判定模型。 -/
@[legal_model] def evalArt312Art4LeniencyGate : LegalModel (Art312LeniencyFacts → FactStatus) :=
  ⟨{ source := art312LeniencyProngs.reading.source
     supporting := art312LeniencyProngs.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "同时满足认罪认罚、积极配合追缴、情节轻微（且不属情节严重）并具备四项法定情形之一（其中近亲属情形须同时系初犯、偶犯）时，开启不起诉或免予刑事处罚门禁。"
     scopeNote := "表征法定‘可以不起诉或者免予刑事处罚’的资格门禁，不替代检法机关裁量决定。" },
   fun f =>
     let commonGate :=
       ((f.pleadsGuiltyAndAcceptsPunishment.and f.activelyCooperatesInRecovery).and
         f.minorCircumstances).and f.notSeriousPlot
     let prong2 := f.forCloseRelative.and f.isFirstOrOccasionalOffender
     let anyProng :=
       ((f.hasStatutoryLeniencyPlot.or prong2).or
         f.majorRoleAssistingUpstreamInvestigation).or f.otherMinorPlotLowHarm
     commonGate.and anyProng⟩

/-- 2025年掩饰、隐瞒解释第5条第1款第2项明列的十四类特定设施与特定款物。 -/
@[legal_model, legal_non_action] inductive Art312SpecificFundOrFacilityKind where
  | electricPowerEquipment
  | transportFacility
  | broadcastTvFacility
  | publicTelecomFacility
  | militaryFacility
  | disasterRelief
  | emergencyRescue
  | floodControl
  | specialCare
  | resettlement
  | generalRelief
  | epidemicPrevention
  | socialDonation
  | socialInsuranceFund
  deriving DecidableEq, Repr

@[legal_model] def art312SpecificFundOrFacilityKinds :
    LegalModel (List Art312SpecificFundOrFacilityKind) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 5, "1.2"⟩,
        "（二）明知掩饰、隐瞒的犯罪所得及其收益系电力设备、交通设施、广播电视设施、公用电信设施、军事设施或者救灾、抢险、防汛、优抚、移民、救济、防疫、社会捐助、社会保险基金等特定款物，仍实施掩饰、隐瞒行为的；"⟩
     methods := [.literal]
     conclusion := "2025年解释第5条第1款第2项明列电力设备等五类公共／军事设施及救灾、抢险、防汛、优抚、移民、救济、防疫、社会捐助、社会保险基金九类特定款物。"
     scopeNote := "与2025年解释第5条第1款第2项逐字对应，含新增防疫、社会捐助、社会保险基金三类。" },
   [.electricPowerEquipment, .transportFacility, .broadcastTvFacility,
    .publicTelecomFacility, .militaryFacility, .disasterRelief,
    .emergencyRescue, .floodControl, .specialCare, .resettlement,
    .generalRelief, .epidemicPrevention, .socialDonation, .socialInsuranceFund]⟩

@[legal_model] def art312SpecificFundOrFacilityKindTerms :
    LegalModel.EnumerationMapping art312SpecificFundOrFacilityKinds :=
  { entries := [
      ("电力设备", [.electricPowerEquipment]),
      ("交通设施", [.transportFacility]),
      ("广播电视设施", [.broadcastTvFacility]),
      ("公用电信设施", [.publicTelecomFacility]),
      ("军事设施", [.militaryFacility]),
      ("救灾", [.disasterRelief]),
      ("抢险", [.emergencyRescue]),
      ("防汛", [.floodControl]),
      ("优抚", [.specialCare]),
      ("移民", [.resettlement]),
      ("救济", [.generalRelief]),
      ("防疫", [.epidemicPrevention]),
      ("社会捐助", [.socialDonation]),
      ("社会保险基金", [.socialInsuranceFund])] }

/-- 2025年掩饰、隐瞒解释第5条第1款规定的五项“情节严重”加重情形。 -/
@[legal_model, legal_non_action] inductive Art312SeriousPlotItem where
  | repeatedConcealmentActs
  | knowingSpecificFacilityOrFund
  | refuseCooperationPreventingRecovery
  | causingStatutoryMajorLoss
  | otherSeriousCircumstances
  deriving DecidableEq, Repr

@[legal_model] def art312SeriousPlotItems : LegalModel (List Art312SeriousPlotItem) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 5, "1"⟩,
        "上游犯罪为非法采矿罪等定罪量刑数额标准相对较高的犯罪，掩饰、隐瞒犯罪所得及其收益的数额达到五百万元以上，且具有下列情形之一的，可以认定为刑法第三百一十二条第一款规定的“情节严重”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 5, "1.1"⟩,
        "（一）多次实施掩饰、隐瞒行为的；"⟩,
        .authoritativeInterpretation, "第5条第1款第1项多次实施掩饰、隐瞒行为。"⟩,
       ⟨art312SpecificFundOrFacilityKinds.reading.source,
        .authoritativeInterpretation, "第5条第1款第2项明知系特定设施或特定款物仍实施掩饰、隐瞒。"⟩,
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 5, "1.3"⟩,
        "（三）拒不配合财物追缴，致使赃款、赃物无法追缴的；"⟩,
        .authoritativeInterpretation, "第5条第1款第3项拒不配合追缴致无法追缴。"⟩,
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 5, "1.4"⟩,
        "（四）造成损失二百五十万元以上的；"⟩,
        .authoritativeInterpretation, "第5条第1款第4项高数额上游犯罪赛道造成损失250万元以上。"⟩,
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 5, "1.5"⟩,
        "（五）其他情节严重的情形。"⟩,
        .authoritativeInterpretation, "第5条第1款第5项兜底严重情形。"⟩]
     methods := [.literal, .systematic]
     conclusion := "2025年解释第5条废止旧解释纯10万元升档标准，改采‘数额达标＋五类加重情节之一’的双重限定。"
     scopeNote := "第1款第4项250万元损失适用于高数额标准上游犯罪，普通上游犯罪由第2款折算为25万元。" },
   [.repeatedConcealmentActs, .knowingSpecificFacilityOrFund,
    .refuseCooperationPreventingRecovery, .causingStatutoryMajorLoss,
    .otherSeriousCircumstances]⟩

@[legal_model] def art312SeriousPlotItemTerms :
    LegalModel.EnumerationMapping art312SeriousPlotItems :=
  { entries := [
      ("多次实施掩饰、隐瞒行为的", [.repeatedConcealmentActs]),
      ("特定款物，仍实施掩饰、隐瞒行为的", [.knowingSpecificFacilityOrFund]),
      ("拒不配合财物追缴，致使赃款、赃物无法追缴的", [.refuseCooperationPreventingRecovery]),
      ("造成损失二百五十万元以上的", [.causingStatutoryMajorLoss]),
      ("其他情节严重的情形", [.otherSeriousCircumstances])] }

/-- 2025年解释第5条第1款与第2款区分的两类上游犯罪数额赛道。 -/
@[legal_model, legal_non_action] inductive Art312UpstreamThresholdTrack where
  | highAmountStandardCrime
  | ordinaryStandardCrime
  deriving DecidableEq, Repr

/-- 2025年解释第5条“情节严重”核定事实结构（金额单位：整数分）。 -/
@[legal_model] structure Art312SeriousPlotFacts where
  upstreamTrack : Art312UpstreamThresholdTrack
  concealedAmountFen : Nat
  causedLossFen : Nat
  repeatedConcealmentActs : FactStatus
  knowingSpecificFacilityOrFund : FactStatus
  specificTarget : Option Art312SpecificFundOrFacilityKind
  refuseCooperationPreventingRecovery : FactStatus
  otherSeriousCircumstances : FactStatus
  sentencingBalancedWithUpstream : FactStatus
  deriving DecidableEq, Repr

/-- 2025年掩饰、隐瞒解释第5条第1至3款“情节严重”双轨数额加情节模型：
1. 上游为非法采矿罪等定罪量刑数额标准相对较高犯罪（`.highAmountStandardCrime`）：
   须 `concealedAmountFen ≥ 500_000_000`（500万元）**且**具备第（一）（二）（三）（五）项情形之一或 `causedLossFen ≥ 250_000_000`（250万元）；
2. 上游为其他犯罪（`.ordinaryStandardCrime`）：
   须 `concealedAmountFen ≥ 50_000_000`（50万元）**且**具备第（一）（二）（三）（五）项情形之一或 `causedLossFen ≥ 25_000_000`（25万元）；
3. 依第5条第3款，均须满足与上游犯罪保持量刑均衡（`sentencingBalancedWithUpstream`）。 -/
@[legal_model] def evalArt312SeriousPlot : LegalModel (Art312SeriousPlotFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 5, "2"⟩,
        "上游犯罪为前款规定以外的其他犯罪，掩饰、隐瞒犯罪所得及其收益的数额达到五十万元以上，且具有前款规定第（一）（二）（三）（五）项情形之一，或者造成损失二十五万元以上的，可以认定为刑法第三百一十二条第一款规定的“情节严重”。"⟩
     supporting := [
       ⟨art312SeriousPlotItems.reading.source, .authoritativeInterpretation,
        "第5条第1款非法采矿等高数额标准上游犯罪500万元加情节（含损失250万元）门槛。"⟩,
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 5, "3"⟩,
        "认定“情节严重”，应当注意与上游犯罪保持量刑均衡。"⟩,
        .authoritativeInterpretation, "第5条第3款与上游犯罪保持量刑均衡要求。"⟩,
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 12, "1"⟩,
        "本解释自2025年8月26日起施行。《最高人民法院关于审理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释》（法释〔2015〕11号）及《最高人民法院关于修改〈关于审理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释〉的决定》（法释〔2021〕8号）同时废止。最高人民法院、最高人民检察院此前发布的司法解释与本解释不一致的，以本解释为准。"⟩,
        .authoritativeInterpretation, "第12条自2025-08-26起废止法释〔2015〕11号纯10万元升档规则。"⟩]
     methods := [.literal, .systematic]
     conclusion := "2025年解释第5条确立500万元／250万元损失与50万元／25万元损失的10:1双轨‘数额＋情节’升档标准，并以与上游犯罪量刑均衡为制约。"
     scopeNote := "第2款‘且具有前款规定第（一）（二）（三）（五）项情形之一，或者造成损失二十五万元以上的’按体系解释系将第1款第（四）项‘造成损失二百五十万元以上’同步按1:10折算替换入‘且’字统摄的加重情节集合。" },
   fun f =>
     let amountThreshold :=
       match f.upstreamTrack with
       | .highAmountStandardCrime => 500_000_000
       | .ordinaryStandardCrime => 50_000_000
     let lossThreshold :=
       match f.upstreamTrack with
       | .highAmountStandardCrime => 250_000_000
       | .ordinaryStandardCrime => 25_000_000
     let amountOk := FactStatus.ofBool (decide (amountThreshold ≤ f.concealedAmountFen))
     let lossOk := FactStatus.ofBool (decide (lossThreshold ≤ f.causedLossFen))
     let specificPlot :=
       f.knowingSpecificFacilityOrFund.and (FactStatus.ofBool f.specificTarget.isSome)
     let nonLossPlots :=
       ((f.repeatedConcealmentActs.or specificPlot).or
         f.refuseCooperationPreventingRecovery).or f.otherSeriousCircumstances
     (amountOk.and (nonLossPlots.or lossOk)).and f.sentencingBalancedWithUpstream⟩

/-- 第312条完整案件事实与综合评估结果。 -/
@[legal_model] structure Art312Facts where
  upstream : Art312UpstreamFacts
  mensReaAndConduct : Art312MensReaAndConductFacts
  reachesComprehensiveConvictionStandard : FactStatus
  seriousPlot : Art312SeriousPlotFacts
  deriving DecidableEq, Repr

@[legal_model] structure Art312EvaluationResult where
  conviction : FactStatus
  tier : Option Art312Tier
  deriving DecidableEq, Repr

/-- 2025年掩饰、隐瞒解释第3条结合《刑法》第312条第1款的完整定罪选档模型。 -/
@[legal_model] def art312Evaluation : LegalModel (Art312Facts → Art312EvaluationResult) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 3, "1"⟩,
        "办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件，应当综合考虑上游犯罪的性质和社会危害，掩饰、隐瞒犯罪所得及其收益的情节、后果和妨害司法秩序的程度等，依法定罪处罚。"⟩
     supporting := [
       ⟨art312StatutoryConductModes.reading.source, .relatedProvision, "第312条第1款两档法定刑。"⟩,
       ⟨evalArt312UpstreamPremise.reading.source, .authoritativeInterpretation, "第10条第1款上游犯罪事实存在前提。"⟩,
       ⟨evalArt312SeriousPlot.reading.source, .authoritativeInterpretation, "第5条‘情节严重’升档标准。"⟩]
     methods := [.literal, .systematic]
     conclusion := "同时具备上游犯罪事实前提、主客观掩饰隐瞒要件及第3条综合入罪标准时构成第312条犯罪；进而按第5条‘情节严重’三值状态选定基本档、情节严重档或保留未决。"
     scopeNote := "当情节严重要件处于未决状态时保持刑档 none，不提前坍缩为基本档。" },
   fun f =>
     let conv :=
       ((evalArt312UpstreamPremise.expected f.upstream).and
         (evalArt312MensReaAndConduct.expected f.mensReaAndConduct)).and
         f.reachesComprehensiveConvictionStandard
     let serious := evalArt312SeriousPlot.expected f.seriousPlot
     if conv = .established then
       match serious with
       | .established => { conviction := .established, tier := some .seriousThreeToSevenYears }
       | .negated => { conviction := .established, tier := some .basicUpToThreeYears }
       | .undetermined => { conviction := .established, tier := none }
     else
       { conviction := conv, tier := none }⟩

/-- 2025年掩饰、隐瞒解释第7、8、9条界定的四类司法解释定罪处断路径。 -/
@[legal_model, legal_non_action] inductive Art312JiDispositionRoute where
  | directPredatoryCrime
  | upstreamJointAccomplice
  | heavierConcurrentCrime
  | art312ConcealmentCrime
  deriving DecidableEq, Repr

@[legal_model] def art312JiDispositionRoutes : LegalModel (List Art312JiDispositionRoute) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 9, "1"⟩,
        "明知是犯罪所得及其收益而予以掩饰、隐瞒，构成掩饰、隐瞒犯罪所得、犯罪所得收益罪，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 8, "1"⟩,
        "对犯罪所得及其收益实施盗窃、抢劫、诈骗、抢夺等行为，构成犯罪的，分别以盗窃、抢劫、诈骗、抢夺等犯罪定罪处罚。"⟩,
        .authoritativeInterpretation, "第8条对犯罪所得实施盗窃、抢劫、诈骗、抢夺的直接按各该罪定罪。"⟩,
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 7, "1"⟩,
        "事前与盗窃、抢劫、诈骗、抢夺等行为人通谋，掩饰、隐瞒犯罪所得及其收益，构成犯罪的，分别以盗窃、抢劫、诈骗、抢夺等犯罪的共犯论处。"⟩,
        .authoritativeInterpretation, "第7条事前通谋按上游犯罪共犯论处。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 349 "3"
        "犯前两款罪，事先通谋的，以走私、贩卖、运输、制造毒品罪的共犯论处。",
        .relatedProvision, "第349条第3款毒品犯罪事先通谋以共犯论处。"⟩]
     methods := [.literal, .systematic]
     conclusion := "2025年解释第7至9条区分直接侵害赃物的侵财本罪、事前通谋的上游犯罪共犯、想象竞合较重他罪及第312条本罪四类处断路径。"
     scopeNote := "第191条洗钱罪与第349条毒赃罪特别法分流由母法三法条枚举另行绑定。" },
   [.directPredatoryCrime, .upstreamJointAccomplice,
    .heavierConcurrentCrime, .art312ConcealmentCrime]⟩

@[legal_model] def art312JiDispositionRouteTerms :
    LegalModel.EnumerationMapping art312JiDispositionRoutes :=
  { entries := [
      ("分别以盗窃、抢劫、诈骗、抢夺等犯罪定罪处罚", [.directPredatoryCrime]),
      ("共犯论处", [.upstreamJointAccomplice]),
      ("依照处罚较重的规定定罪处罚", [.heavierConcurrentCrime]),
      ("构成掩饰、隐瞒犯罪所得、犯罪所得收益罪", [.art312ConcealmentCrime])] }

/-- 涉犯罪所得行为联读《刑法》第191、349、312条后的六态综合分流输出。 -/
@[legal_model, legal_non_action] inductive Art312ChargeRoute where
  | directPredatoryCrimeOnProceeds
  | upstreamCrimeJointAccomplice
  | art191MoneyLaundering
  | art349DrugProceedsHarboring
  | otherHeavierConcurrentCrime
  | art312ConcealmentOfProceeds
  deriving DecidableEq, Repr

/-- 涉犯罪所得罪名分流判定输入。 -/
@[legal_model] structure Art312RoutingFacts where
  commitsTheftRobberyFraudOrSnatchingOnProceeds : Bool
  priorConspiracyWithUpstreamOffender : Bool
  concealsArt191SevenPredicateSourceAndNature : Bool
  harborsOrTransfersArt349DrugProceeds : Bool
  constitutesArt312BaseCrime : Bool
  concurrentOtherCrimeHasHeavierPenalty : Bool
  deriving DecidableEq, Repr

/-- 2025年解释第7、8、9条结合《刑法》第191、349、312条的罪名分流模型。 -/
@[legal_model] def evalArt312ChargeRouting :
    LegalModel (Art312RoutingFacts → Option Art312ChargeRoute) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 7, "1"⟩,
        "事前与盗窃、抢劫、诈骗、抢夺等行为人通谋，掩饰、隐瞒犯罪所得及其收益，构成犯罪的，分别以盗窃、抢劫、诈骗、抢夺等犯罪的共犯论处。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 8, "1"⟩,
        "对犯罪所得及其收益实施盗窃、抢劫、诈骗、抢夺等行为，构成犯罪的，分别以盗窃、抢劫、诈骗、抢夺等犯罪定罪处罚。"⟩,
        .authoritativeInterpretation, "第8条直接针对犯罪所得实施侵财犯罪优先按各该侵财罪定罪。"⟩,
       ⟨art312JiDispositionRoutes.reading.source, .authoritativeInterpretation, "第9条想象竞合从一重罪处罚。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 191 "1"
        "为掩饰、隐瞒毒品犯罪、黑社会性质的组织犯罪、恐怖活动犯罪、走私犯罪、贪污贿赂犯罪、破坏金融管理秩序犯罪、金融诈骗犯罪的所得及其产生的收益的来源和性质，有下列行为之一的，没收实施以上犯罪的所得及其产生的收益，处五年以下有期徒刑或者拘役，并处或者单处罚金；情节严重的，处五年以上十年以下有期徒刑，并处罚金：",
        .relatedProvision, "第191条洗钱罪特别法优先于第312条与第349条。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 349 "1"
        "包庇走私、贩卖、运输、制造毒品的犯罪分子的，为犯罪分子窝藏、转移、隐瞒毒品或者犯罪所得的财物的，处三年以下有期徒刑、拘役或者管制；情节严重的，处三年以上十年以下有期徒刑。",
        .relatedProvision, "第349条第1款毒赃犯罪特别规定优先于第312条一般规定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "直接盗抢骗抢夺赃物定各该侵财罪；事前通谋定上游犯罪共犯；未事前通谋时，符合第191条洗钱罪或第349条毒赃罪特别要件的分别优先适用第191条、第349条，与更重他罪竞合的从一重，其余适用第312条。"
     scopeNote := "洗钱罪与毒赃罪具体构成要件由对应专条核定，此处在要件已满足前提下执行特别法与择重优先。" },
   fun f =>
     if f.commitsTheftRobberyFraudOrSnatchingOnProceeds then
       some .directPredatoryCrimeOnProceeds
     else if f.priorConspiracyWithUpstreamOffender then
       some .upstreamCrimeJointAccomplice
     else if f.concealsArt191SevenPredicateSourceAndNature then
       some .art191MoneyLaundering
     else if f.harborsOrTransfersArt349DrugProceeds then
       some .art349DrugProceedsHarboring
     else if !f.constitutesArt312BaseCrime then
       none
     else if f.concurrentOtherCrimeHasHeavierPenalty then
       some .otherHeavierConcurrentCrime
     else
       some .art312ConcealmentOfProceeds⟩

/-- 《刑法》涉赃犯罪三法条（第312条一般涉赃、第191条洗钱罪、第349条窝藏转移隐瞒毒赃罪）。 -/
@[legal_model, legal_non_action] inductive ProceedsCrimeStatute where
  | art312GeneralProceeds
  | art191MoneyLaundering
  | art349DrugProceeds
  deriving DecidableEq, Repr

@[legal_model] def proceedsCrimeStatutes : LegalModel (List ProceedsCrimeStatute) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 191 "1"
        "为掩饰、隐瞒毒品犯罪、黑社会性质的组织犯罪、恐怖活动犯罪、走私犯罪、贪污贿赂犯罪、破坏金融管理秩序犯罪、金融诈骗犯罪的所得及其产生的收益的来源和性质，有下列行为之一的，没收实施以上犯罪的所得及其产生的收益，处五年以下有期徒刑或者拘役，并处或者单处罚金；情节严重的，处五年以上十年以下有期徒刑，并处罚金："
     supporting := [
       ⟨art312StatutoryConductModes.reading.source, .relatedProvision, "第312条第1款掩饰、隐瞒犯罪所得、犯罪所得收益一般规定。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 349 "1"
        "包庇走私、贩卖、运输、制造毒品的犯罪分子的，为犯罪分子窝藏、转移、隐瞒毒品或者犯罪所得的财物的，处三年以下有期徒刑、拘役或者管制；情节严重的，处三年以上十年以下有期徒刑。",
        .relatedProvision, "第349条第1款窝藏、转移、隐瞒毒赃特别规定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "《刑法》对事后涉赃行为形成第312条一般法与第191条洗钱罪、第349条窝藏转移隐瞒毒赃罪两项特别法的三法条体系。"
     scopeNote := "三项罪名均出自《刑法》2024-03-01现行有效版本。" },
   [.art312GeneralProceeds, .art191MoneyLaundering, .art349DrugProceeds]⟩

@[legal_model] def proceedsCrimeStatuteTerms :
    LegalModel.EnumerationMapping proceedsCrimeStatutes :=
  { entries := [
      ("窝藏、转移、收购、代为销售或者以其他方法掩饰、隐瞒的", [.art312GeneralProceeds]),
      ("所得及其产生的收益的来源和性质", [.art191MoneyLaundering]),
      ("窝藏、转移、隐瞒毒品或者犯罪所得的财物的", [.art349DrugProceeds])] }

@[legal_model] def proceedsTriadCeilingMonths :
    LegalModel (ProceedsCrimeStatute → Nat × Nat) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 191 "1"
        "为掩饰、隐瞒毒品犯罪、黑社会性质的组织犯罪、恐怖活动犯罪、走私犯罪、贪污贿赂犯罪、破坏金融管理秩序犯罪、金融诈骗犯罪的所得及其产生的收益的来源和性质，有下列行为之一的，没收实施以上犯罪的所得及其产生的收益，处五年以下有期徒刑或者拘役，并处或者单处罚金；情节严重的，处五年以上十年以下有期徒刑，并处罚金："
     supporting := [
       ⟨art312StatutoryConductModes.reading.source, .relatedProvision, "第312条第1款最高刑36个月／84个月。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 349 "1"
        "包庇走私、贩卖、运输、制造毒品的犯罪分子的，为犯罪分子窝藏、转移、隐瞒毒品或者犯罪所得的财物的，处三年以下有期徒刑、拘役或者管制；情节严重的，处三年以上十年以下有期徒刑。",
        .relatedProvision, "第349条第1款最高刑36个月／120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第312条两档上限为(36, 84)个月，第349条为(36, 120)个月，第191条洗钱罪为(60, 120)个月；两项特别法最高法定刑均严于第312条。"
     scopeNote := "仅比较三项涉赃罪名两档有期徒刑最高月数上限，不含附加刑与没收规定。"
     assumptions := ["1年=12个整月。"] },
   fun
   | .art312GeneralProceeds => (36, 84)
   | .art191MoneyLaundering => (60, 120)
   | .art349DrugProceeds => (36, 120)⟩

/-- 第312条第2款与2025年解释第11条单位双罚制 vs. 盗用单位名义私分转自然人犯罪输入与输出。 -/
@[legal_model] structure Art312UnitFacts where
  committedInUnitName : FactStatus
  authorizedUnitCollectiveOrRepresentativeWill : FactStatus
  usurpedUnitName : FactStatus
  illegalGainsDividedPrivatelyByIndividuals : FactStatus
  naturalPersonEquivalentCase : Art312Facts
  deriving DecidableEq, Repr

@[legal_model] structure Art312UnitResult where
  treatedAsUnitCrime : FactStatus
  unitFineApplicable : FactStatus
  punishedStrictlyAsNaturalPerson : FactStatus
  responsiblePersonTier : Option Art312Tier
  deriving DecidableEq, Repr

@[legal_model] def evalArt312UnitLiability : LegalModel (Art312UnitFacts → Art312UnitResult) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 312 "2"
        "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     supporting := [
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 11, "1"⟩,
        "单位实施掩饰、隐瞒犯罪所得及其收益犯罪的，依照本解释规定的相应自然人犯罪的定罪量刑标准，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员定罪处罚。"⟩,
        .authoritativeInterpretation, "第11条第1款单位犯罪适用与自然人1:1相同的定罪量刑标准并实行双罚制。"⟩,
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 11, "2"⟩,
        "盗用单位名义实施掩饰、隐瞒犯罪所得及其收益行为，违法所得由行为人私分的，依照刑法和司法解释有关自然人犯罪的规定定罪处罚。"⟩,
        .authoritativeInterpretation, "第11条第2款盗用单位名义且违法所得由行为人私分的按自然人犯罪定罪处罚。"⟩]
     methods := [.literal, .systematic]
     conclusion := "真实单位犯罪按自然人同标准实行对单位判处罚金并依第312条第1款处罚直接责任人员；盗用单位名义且违法所得私分的排除单位罚金，径按自然人犯罪定罪量刑。"
     scopeNote := "盗用单位名义但违法所得归单位所有的情形不在第11条第2款自然人穿透范围内。" },
   fun f =>
     let baseEval := art312Evaluation.expected f.naturalPersonEquivalentCase
     let usurpedPierce := f.usurpedUnitName.and f.illegalGainsDividedPrivatelyByIndividuals
     let genuineUnit :=
       ((f.committedInUnitName.and f.authorizedUnitCollectiveOrRepresentativeWill).and
         usurpedPierce.not).and baseEval.conviction
     let naturalRoute := usurpedPierce.and baseEval.conviction
     { treatedAsUnitCrime := genuineUnit
       unitFineApplicable := genuineUnit
       punishedStrictlyAsNaturalPerson := naturalRoute
       responsiblePersonTier :=
         if genuineUnit = .established ∨ naturalRoute = .established then baseEval.tier
         else none }⟩

/-! ### 第312条核心形式化定理（12项公开定理） -/

/-- 定理1：第312条第1款两档法定刑整月区间（`0–36`月 vs `36–84`月）及管制、单处罚金／必并处罚金结构边界。 -/
theorem art312MonthBounds_and_fine_modality_edges :
    art312TierPenaltyProfile.expected .basicUpToThreeYears =
      { monthBounds := (0, 36)
        allowsPublicSurveillance := true
        allowsStandaloneFine := true
        requiresMandatoryConcurrentFine := false } ∧
    art312TierPenaltyProfile.expected .seriousThreeToSevenYears =
      { monthBounds := (36, 84)
        allowsPublicSurveillance := false
        allowsStandaloneFine := false
        requiresMandatoryConcurrentFine := true } ∧
    withinMonthBounds.expected
      (art312TierPenaltyProfile.expected .basicUpToThreeYears).monthBounds 0 = true ∧
    withinMonthBounds.expected
      (art312TierPenaltyProfile.expected .basicUpToThreeYears).monthBounds 36 = true ∧
    withinMonthBounds.expected
      (art312TierPenaltyProfile.expected .basicUpToThreeYears).monthBounds 37 = false ∧
    withinMonthBounds.expected
      (art312TierPenaltyProfile.expected .seriousThreeToSevenYears).monthBounds 35 = false ∧
    withinMonthBounds.expected
      (art312TierPenaltyProfile.expected .seriousThreeToSevenYears).monthBounds 36 = true ∧
    withinMonthBounds.expected
      (art312TierPenaltyProfile.expected .seriousThreeToSevenYears).monthBounds 84 = true ∧
    withinMonthBounds.expected
      (art312TierPenaltyProfile.expected .seriousThreeToSevenYears).monthBounds 85 = false := by
  decide

/-- `none` 表示已确认不存在所列行为，不能编码为待查明。 -/
theorem art312_no_conduct_negated (f : Art312MensReaAndConductFacts)
    (h : f.conductMode = none) :
    evalArt312MensReaAndConduct.expected f = .negated := by
  cases f with
  | mk a b o c s =>
    cases c with
    | none => cases a <;> cases b <;> cases o <;> rfl
    | some c => cases h

/-- 上游事实待核且程序分支成立时，前提仍待核。 -/
theorem art312_upstream_undetermined (f : Art312UpstreamFacts)
    (h : f.upstreamFactVerified = .undetermined)
    (hp : f.upstreamConvictedByCourt.or (FactStatus.ofBool f.nonConvictionReason.isSome) = .established) :
    evalArt312UpstreamPremise.expected f = .undetermined := by
  simp [evalArt312UpstreamPremise, h, hp, FactStatus.and]

/-- 定理2：第312条第1款结合2025年解释第1条、第2条“明知（知道∨应当知道）＋对象＋五类行为方式”充要等价式。 -/
theorem art312MensRea_and_conduct_iff (f : Art312MensReaAndConductFacts) :
    evalArt312MensReaAndConduct.expected f = .established ↔
      (f.actualKnow = .established ∨ f.shouldKnow = .established) ∧
      f.objectKind.isSome = true ∧
      ((f.conductMode = some .harboring ∨
        f.conductMode = some .transferring ∨
        f.conductMode = some .purchasing ∨
        f.conductMode = some .sellingAsAgent) ∨
       (f.conductMode = some .otherConcealmentMethod ∧
        f.otherMethodSufficient = .established)) := by
  rcases f with ⟨ak, sk, obj, mode, suff⟩
  cases ak <;> cases sk <;> cases suff
  all_goals
    cases obj with
    | none =>
      cases mode with
      | none => decide
      | some m => cases m <;> decide
    | some o =>
      cases o <;>
      (cases mode with
       | none => decide
       | some m => cases m <;> decide)

/-- 定理3：2025年解释第10条上游犯罪事实前提与上游未到案、死亡、不具刑事责任能力等不予追责例外充要定理。 -/
theorem art312UpstreamPremise_non_conviction_exceptions_iff (f : Art312UpstreamFacts) :
    (evalArt312UpstreamPremise.expected f = .established ↔
      f.upstreamFactVerified = .established ∧
      (f.upstreamConvictedByCourt = .established ∨ f.nonConvictionReason.isSome = true)) ∧
    (f.upstreamFactVerified = .negated →
      evalArt312UpstreamPremise.expected f = .negated) := by
  rcases f with ⟨vf, conv, rsn⟩
  cases vf <;> cases conv
  all_goals
    cases rsn with
    | none => decide
    | some r => cases r <;> decide

/-- 定理4：2025年解释第6条单次行为计价（仅收购／代为销售高价覆盖行为时实际价值）与未经行政处罚累计计算定理。 -/
theorem art312SingleActValuation_and_cumulative_amount_iff
    (r : Art312SingleActRecord) :
    (art312SingleActValuation.expected r =
      if (r.conductMode = .purchasing ∨ r.conductMode = .sellingAsAgent) ∧
         r.valueAtConcealmentFen < r.transactionPriceFen then
        r.transactionPriceFen
      else
        r.valueAtConcealmentFen) ∧
    (art312SingleActValuation.expected
      { conductMode := .purchasing
        valueAtConcealmentFen := 10_000_000
        transactionPriceFen := 10_000_000
        administrativelyPenalized := false
        prosecutable := true } = 10_000_000) ∧
    (art312SingleActValuation.expected
      { conductMode := .purchasing
        valueAtConcealmentFen := 10_000_000
        transactionPriceFen := 10_000_001
        administrativelyPenalized := false
        prosecutable := true } = 10_000_001) ∧
    (art312SingleActValuation.expected
      { conductMode := .transferring
        valueAtConcealmentFen := 10_000_000
        transactionPriceFen := 15_000_000
        administrativelyPenalized := false
        prosecutable := true } = 10_000_000) ∧
    (accumulateArt312UnpenalizedAmounts.expected
      [ { conductMode := .sellingAsAgent
          valueAtConcealmentFen := 20_000_000
          transactionPriceFen := 30_000_000
          administrativelyPenalized := false
          prosecutable := true },
        { conductMode := .harboring
          valueAtConcealmentFen := 25_000_000
          transactionPriceFen := 40_000_000
          administrativelyPenalized := true
          prosecutable := true },
        { conductMode := .transferring
          valueAtConcealmentFen := 20_000_000
          transactionPriceFen := 20_000_000
          administrativelyPenalized := false
          prosecutable := true } ] = 50_000_000) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  rcases r with ⟨mode, val, price, _, _⟩
  cases mode <;> by_cases h : val < price <;>
    simp [art312SingleActValuation, Nat.max_def, h] <;> omega

/-- 定理5：2025年解释第4条不起诉或者免予刑事处罚门禁充要等价式（含近亲属必系初犯偶犯合取限制）。 -/
theorem art312Art4LeniencyExemptionGate_iff (f : Art312LeniencyFacts) :
    evalArt312Art4LeniencyGate.expected f = .established ↔
      f.pleadsGuiltyAndAcceptsPunishment = .established ∧
      f.activelyCooperatesInRecovery = .established ∧
      f.minorCircumstances = .established ∧
      f.notSeriousPlot = .established ∧
      (f.hasStatutoryLeniencyPlot = .established ∨
       (f.forCloseRelative = .established ∧ f.isFirstOrOccasionalOffender = .established) ∨
       f.majorRoleAssistingUpstreamInvestigation = .established ∨
       f.otherMinorPlotLowHarm = .established) := by
  simp only [evalArt312Art4LeniencyGate, FactStatus.and_eq_established_iff, either,
    and_assoc, or_assoc]

/-- 定理6：2025年解释第5条“情节严重”10:1双轨（500万／250万损失 vs 50万／25万损失）加量刑均衡充要等价式。 -/
theorem art312SeriousPlot_dual_track_2025_iff (f : Art312SeriousPlotFacts) :
    evalArt312SeriousPlot.expected f = .established ↔
      ((f.upstreamTrack = .highAmountStandardCrime ∧
        500_000_000 ≤ f.concealedAmountFen ∧
        (f.repeatedConcealmentActs = .established ∨
         (f.knowingSpecificFacilityOrFund = .established ∧ f.specificTarget.isSome = true) ∨
         f.refuseCooperationPreventingRecovery = .established ∨
         f.otherSeriousCircumstances = .established ∨
         250_000_000 ≤ f.causedLossFen)) ∨
       (f.upstreamTrack = .ordinaryStandardCrime ∧
        50_000_000 ≤ f.concealedAmountFen ∧
        (f.repeatedConcealmentActs = .established ∨
         (f.knowingSpecificFacilityOrFund = .established ∧ f.specificTarget.isSome = true) ∨
         f.refuseCooperationPreventingRecovery = .established ∨
         f.otherSeriousCircumstances = .established ∨
         25_000_000 ≤ f.causedLossFen))) ∧
      f.sentencingBalancedWithUpstream = .established := by
  rcases f with ⟨track, amt, loss, rep, spec, tgt, ref, oth, bal⟩
  cases track <;>
    simp only [evalArt312SeriousPlot, FactStatus.and_eq_established_iff, either,
      ofBool_eq_established_iff, decide_eq_true_eq, reduceCtorEq, false_and, true_and,
      false_or, or_false, or_assoc]

/-- 定理7：2025年解释第5条双轨精确`±1`分边界及废止法释〔2015〕11号纯10万元升档规则的规范位移见证。 -/
theorem art312SeriousPlot_2025_fen_boundaries_and_repeal_shift :
    let ordBase : Art312SeriousPlotFacts := {
      upstreamTrack := .ordinaryStandardCrime
      concealedAmountFen := 50_000_000
      causedLossFen := 0
      repeatedConcealmentActs := .negated
      knowingSpecificFacilityOrFund := .negated
      specificTarget := none
      refuseCooperationPreventingRecovery := .negated
      otherSeriousCircumstances := .negated
      sentencingBalancedWithUpstream := .established
    }
    let highBase : Art312SeriousPlotFacts :=
      { ordBase with upstreamTrack := .highAmountStandardCrime, concealedAmountFen := 500_000_000 }
    -- 旧法10万元（甚至100万元）纯数额无第5条加重情节及25万元损失时，2025年新解释下不构成“情节严重”
    evalArt312SeriousPlot.expected { ordBase with concealedAmountFen := 10_000_000 } = .negated ∧
    evalArt312SeriousPlot.expected { ordBase with concealedAmountFen := 100_000_000 } = .negated ∧
    -- 普通上游赛道：50万元数额±1分边界与25万元损失±1分边界
    evalArt312SeriousPlot.expected
      { ordBase with concealedAmountFen := 49_999_999, repeatedConcealmentActs := .established } = .negated ∧
    evalArt312SeriousPlot.expected
      { ordBase with concealedAmountFen := 50_000_000, repeatedConcealmentActs := .established } = .established ∧
    evalArt312SeriousPlot.expected
      { ordBase with causedLossFen := 24_999_999 } = .negated ∧
    evalArt312SeriousPlot.expected
      { ordBase with causedLossFen := 25_000_000 } = .established ∧
    -- 非法采矿等高数额上游赛道：500万元数额±1分边界与250万元损失±1分边界
    evalArt312SeriousPlot.expected
      { highBase with concealedAmountFen := 499_999_999, repeatedConcealmentActs := .established } = .negated ∧
    evalArt312SeriousPlot.expected
      { highBase with concealedAmountFen := 500_000_000, repeatedConcealmentActs := .established } = .established ∧
    evalArt312SeriousPlot.expected
      { highBase with causedLossFen := 249_999_999 } = .negated ∧
    evalArt312SeriousPlot.expected
      { highBase with causedLossFen := 250_000_000 } = .established := by
  decide

/-- 定理8：第312条“情节严重”关于掩饰隐瞒数额与造成损失金额的双变量单调性。 -/
theorem art312SeriousPlot_amount_and_loss_monotonic
    (f : Art312SeriousPlotFacts) (amt' loss' : Nat)
    (hamt : f.concealedAmountFen ≤ amt') (hloss : f.causedLossFen ≤ loss')
    (h : evalArt312SeriousPlot.expected f = .established) :
    evalArt312SeriousPlot.expected
      { f with concealedAmountFen := amt', causedLossFen := loss' } = .established := by
  rw [art312SeriousPlot_dual_track_2025_iff] at h ⊢
  rcases h with ⟨htrack | htrack, hbal⟩
  · refine ⟨Or.inl ⟨htrack.1, Nat.le_trans htrack.2.1 hamt, ?_⟩, hbal⟩
    rcases htrack.2.2 with h1 | h2 | h3 | h4 | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_trans h5 hloss))))
  · refine ⟨Or.inr ⟨htrack.1, Nat.le_trans htrack.2.1 hamt, ?_⟩, hbal⟩
    rcases htrack.2.2 with h1 | h2 | h3 | h4 | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_trans h5 hloss))))

/-- 定理9：第312条定罪与两档选档全链路充要等价式（含加重情节未决时保留档位 `none`）。 -/
theorem art312Evaluation_conviction_and_tier_iff (f : Art312Facts) :
    ((art312Evaluation.expected f).conviction = .established ↔
      evalArt312UpstreamPremise.expected f.upstream = .established ∧
      evalArt312MensReaAndConduct.expected f.mensReaAndConduct = .established ∧
      f.reachesComprehensiveConvictionStandard = .established) ∧
    ((art312Evaluation.expected f).tier = some .basicUpToThreeYears ↔
      (art312Evaluation.expected f).conviction = .established ∧
      evalArt312SeriousPlot.expected f.seriousPlot = .negated) ∧
    ((art312Evaluation.expected f).tier = some .seriousThreeToSevenYears ↔
      (art312Evaluation.expected f).conviction = .established ∧
      evalArt312SeriousPlot.expected f.seriousPlot = .established) := by
  simp only [art312Evaluation]
  generalize hu : evalArt312UpstreamPremise.expected f.upstream = u
  generalize hm : evalArt312MensReaAndConduct.expected f.mensReaAndConduct = m
  generalize hs : evalArt312SeriousPlot.expected f.seriousPlot = s
  rcases hc : f.reachesComprehensiveConvictionStandard with _ | _ | _ <;>
    cases u <;> cases m <;> cases s <;> dsimp only <;> decide

/-- 定理10：涉赃行为六态分流（直接侵财、事前通谋共犯、第191条洗钱罪、第349条毒赃罪、较重竞合他罪、第312条本罪）充要等价式。 -/
theorem art312ChargeRouting_concurrence_and_special_law_iff (f : Art312RoutingFacts) :
    (evalArt312ChargeRouting.expected f = some .directPredatoryCrimeOnProceeds ↔
      f.commitsTheftRobberyFraudOrSnatchingOnProceeds = true) ∧
    (evalArt312ChargeRouting.expected f = some .upstreamCrimeJointAccomplice ↔
      f.commitsTheftRobberyFraudOrSnatchingOnProceeds = false ∧
      f.priorConspiracyWithUpstreamOffender = true) ∧
    (evalArt312ChargeRouting.expected f = some .art191MoneyLaundering ↔
      f.commitsTheftRobberyFraudOrSnatchingOnProceeds = false ∧
      f.priorConspiracyWithUpstreamOffender = false ∧
      f.concealsArt191SevenPredicateSourceAndNature = true) ∧
    (evalArt312ChargeRouting.expected f = some .art349DrugProceedsHarboring ↔
      f.commitsTheftRobberyFraudOrSnatchingOnProceeds = false ∧
      f.priorConspiracyWithUpstreamOffender = false ∧
      f.concealsArt191SevenPredicateSourceAndNature = false ∧
      f.harborsOrTransfersArt349DrugProceeds = true) ∧
    (evalArt312ChargeRouting.expected f = some .otherHeavierConcurrentCrime ↔
      f.commitsTheftRobberyFraudOrSnatchingOnProceeds = false ∧
      f.priorConspiracyWithUpstreamOffender = false ∧
      f.concealsArt191SevenPredicateSourceAndNature = false ∧
      f.harborsOrTransfersArt349DrugProceeds = false ∧
      f.constitutesArt312BaseCrime = true ∧
      f.concurrentOtherCrimeHasHeavierPenalty = true) ∧
    (evalArt312ChargeRouting.expected f = some .art312ConcealmentOfProceeds ↔
      f.commitsTheftRobberyFraudOrSnatchingOnProceeds = false ∧
      f.priorConspiracyWithUpstreamOffender = false ∧
      f.concealsArt191SevenPredicateSourceAndNature = false ∧
      f.harborsOrTransfersArt349DrugProceeds = false ∧
      f.constitutesArt312BaseCrime = true ∧
      f.concurrentOtherCrimeHasHeavierPenalty = false) := by
  rcases f with ⟨b1, b2, b3, b4, b5, b6⟩
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

/-- 定理11：第312条（最高84个月）与第191条洗钱罪（60／120个月）、第349条毒赃罪（36／120个月）的法定刑上限严格阶梯。 -/
theorem art312_vs_art191_and_art349_ceiling_asymmetry :
    proceedsTriadCeilingMonths.expected .art312GeneralProceeds = (36, 84) ∧
    proceedsTriadCeilingMonths.expected .art191MoneyLaundering = (60, 120) ∧
    proceedsTriadCeilingMonths.expected .art349DrugProceeds = (36, 120) ∧
    (proceedsTriadCeilingMonths.expected .art312GeneralProceeds).1 <
      (proceedsTriadCeilingMonths.expected .art191MoneyLaundering).1 ∧
    (proceedsTriadCeilingMonths.expected .art312GeneralProceeds).2 <
      (proceedsTriadCeilingMonths.expected .art191MoneyLaundering).2 ∧
    (proceedsTriadCeilingMonths.expected .art312GeneralProceeds).2 <
      (proceedsTriadCeilingMonths.expected .art349DrugProceeds).2 := by
  decide

/-- 定理12：第312条第2款与2025年解释第11条单位犯罪双罚制 vs. 盗用单位名义私分违法所得按自然人犯罪穿透定理。 -/
theorem art312UnitDualPunishment_vs_usurpedName_iff (f : Art312UnitFacts) :
    ((evalArt312UnitLiability.expected f).unitFineApplicable = .established ↔
      f.committedInUnitName = .established ∧
      f.authorizedUnitCollectiveOrRepresentativeWill = .established ∧
      (f.usurpedUnitName = .negated ∨ f.illegalGainsDividedPrivatelyByIndividuals = .negated) ∧
      (art312Evaluation.expected f.naturalPersonEquivalentCase).conviction = .established) ∧
    ((evalArt312UnitLiability.expected f).punishedStrictlyAsNaturalPerson = .established ↔
      f.usurpedUnitName = .established ∧
      f.illegalGainsDividedPrivatelyByIndividuals = .established ∧
      (art312Evaluation.expected f.naturalPersonEquivalentCase).conviction = .established) ∧
    (f.usurpedUnitName = .established →
      f.illegalGainsDividedPrivatelyByIndividuals = .established →
      (evalArt312UnitLiability.expected f).unitFineApplicable = .negated) := by
  simp only [evalArt312UnitLiability]
  generalize hb : (art312Evaluation.expected f.naturalPersonEquivalentCase).conviction = bc
  rcases f with ⟨cn, au, us, div, _⟩
  dsimp only at hb ⊢
  cases cn <;> cases au <;> cases us <;> cases div <;> cases bc <;> decide

/-! ## 二、第313条：拒不执行判决、裁定罪 × 法释〔2024〕13号（2024-12-01 施行，第1至16条） -/

/-- 法释〔2024〕13号第1条第1款明列的四类负有执行义务主体角色。 -/
@[legal_model, legal_non_action] inductive Art313ObligorRole where
  | personSubjectToExecution
  | executionAssistanceObligor
  | guarantor
  | otherExecutionObligor
  deriving DecidableEq, Repr

@[legal_model] def art313ObligorRoles : LegalModel (List Art313ObligorRole) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_13"
        "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
        "2024-12-01", 1, "1"⟩,
        "被执行人、协助执行义务人、担保人等负有执行义务的人，对人民法院的判决、裁定有能力执行而拒不执行，情节严重的，应当依照刑法第三百一十三条的规定，以拒不执行判决、裁定罪处罚。"⟩
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 313 "1"
        "对人民法院的判决、裁定有能力执行而拒不执行，情节严重的，处三年以下有期徒刑、拘役或者罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。",
        .relatedProvision, "第313条第1款拒不执行判决、裁定罪母法规定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第313条犯罪主体涵盖被执行人、协助执行义务人、担保人等负有执行义务的人。"
     scopeNote := "案外人非执行义务主体，仅在符合第8条通谋协助四要件时以共犯论处。" },
   [.personSubjectToExecution, .executionAssistanceObligor,
    .guarantor, .otherExecutionObligor]⟩

@[legal_model] def art313ObligorRoleTerms :
    LegalModel.EnumerationMapping art313ObligorRoles :=
  { entries := [
      ("被执行人", [.personSubjectToExecution]),
      ("协助执行义务人", [.executionAssistanceObligor]),
      ("担保人", [.guarantor]),
      ("等负有执行义务的人", [.otherExecutionObligor])] }

/-- 法释〔2024〕13号第1条第2款规定的两类执行义务主体形态（自然人与单位）。 -/
@[legal_model, legal_non_action] inductive Art313SubjectKind where
  | naturalPerson
  | unitSubject
  deriving DecidableEq, Repr

@[legal_model] def art313SubjectKinds : LegalModel (List Art313SubjectKind) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_13"
        "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
        "2024-12-01", 1, "2"⟩,
        "本解释所称负有执行义务的人，包括自然人和单位。"⟩
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 313 "2"
        "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。",
        .relatedProvision, "第313条第2款单位犯拒不执行判决、裁定罪双罚制。"⟩]
     methods := [.literal]
     conclusion := "负有执行义务的人既包括自然人，也包括单位。"
     scopeNote := "单位作为负有执行义务主体构成犯罪时依第313条第2款实行双罚制。" },
   [.naturalPerson, .unitSubject]⟩

@[legal_model] def art313SubjectKindTerms :
    LegalModel.EnumerationMapping art313SubjectKinds :=
  { entries := [
      ("自然人", [.naturalPerson]),
      ("单位", [.unitSubject])] }

/-- 法释〔2024〕13号第2条界定的五类执行依据文书形态。 -/
@[legal_model, legal_non_action] inductive Art313EnforcedTitleKind where
  | directCourtJudgmentOrOrder
  | courtOrderEnforcingPaymentOrder
  | courtOrderEnforcingEffectiveMediation
  | courtOrderEnforcingArbitralAward
  | courtOrderEnforcingNotarizedDebtInstrument
  deriving DecidableEq, Repr

@[legal_model] def art313EnforcedTitleKinds : LegalModel (List Art313EnforcedTitleKind) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_13"
        "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
        "2024-12-01", 2, "1"⟩,
        "刑法第三百一十三条规定的“人民法院的判决、裁定”，是指人民法院依法作出的具有执行内容并已发生法律效力的判决、裁定。人民法院为依法执行支付令、生效的调解书、仲裁裁决、公证债权文书等所作的裁定属于该条规定的裁定。"⟩
     methods := [.literal, .systematic]
     conclusion := "第313条所称‘人民法院的判决、裁定’须具有执行内容并已发生法律效力，且涵盖人民法院为执行支付令、生效调解书、仲裁裁决、公证债权文书等依法作出的执行裁定。"
     scopeNote := "仲裁裁决、公证债权文书、调解书及支付令须经人民法院依法作出执行裁定方进入第313条范围。" },
   [.directCourtJudgmentOrOrder, .courtOrderEnforcingPaymentOrder,
    .courtOrderEnforcingEffectiveMediation, .courtOrderEnforcingArbitralAward,
    .courtOrderEnforcingNotarizedDebtInstrument]⟩

@[legal_model] def art313EnforcedTitleKindTerms :
    LegalModel.EnumerationMapping art313EnforcedTitleKinds :=
  { entries := [
      ("具有执行内容并已发生法律效力的判决、裁定", [.directCourtJudgmentOrOrder]),
      ("支付令", [.courtOrderEnforcingPaymentOrder]),
      ("生效的调解书", [.courtOrderEnforcingEffectiveMediation]),
      ("仲裁裁决", [.courtOrderEnforcingArbitralAward]),
      ("公证债权文书", [.courtOrderEnforcingNotarizedDebtInstrument])] }

/-- 第313条适格主体与适格生效判决、裁定核定输入。 -/
@[legal_model] structure Art313ScopeFacts where
  obligorRole : Option Art313ObligorRole
  subjectKind : Art313SubjectKind
  titleKind : Option Art313EnforcedTitleKind
  issuedByPeoplesCourtAccordingToLaw : FactStatus
  hasExecutableContent : FactStatus
  hasTakenLegalEffect : FactStatus
  deriving DecidableEq, Repr

/-- 法释〔2024〕13号第1条、第2条适格执行义务主体与适格生效裁判文书核定模型：
对支付令、调解书、仲裁裁决、公证债权文书等非直接判决，必须经人民法院依法作出具有执行内容并已发生法律效力的裁定（`issuedByPeoplesCourtAccordingToLaw`）。 -/
@[legal_model] def evalArt313QualifyingTitleAndObligor :
    LegalModel (Art313ScopeFacts → FactStatus) :=
  ⟨{ source := art313EnforcedTitleKinds.reading.source
     supporting := [
       ⟨art313ObligorRoles.reading.source, .authoritativeInterpretation, "第1条第1款四类负有执行义务的人。"⟩,
       ⟨art313SubjectKinds.reading.source, .authoritativeInterpretation, "第1条第2款涵盖自然人与单位。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 15, "1"⟩,
        "拒不执行判决、裁定刑事案件，一般由执行法院所在地人民法院管辖。"⟩,
        .authoritativeInterpretation, "第15条一般由执行法院所在地法院管辖。"⟩]
     methods := [.literal, .systematic]
     conclusion := "适格主体与文书要件成立当且仅当行为人属负有执行义务的人，且所指向文书系人民法院依法作出的具有执行内容并已发生法律效力的判决或裁定（含执行支付令、生效调解书、仲裁裁决、公证债权文书的法院裁定）。"
     scopeNote := "管辖归属（第15条一般由执行法院所在地法院管辖）属程序管辖规范，不改变实体构成。" },
   fun f =>
     let hasRole := FactStatus.ofBool f.obligorRole.isSome
     let hasTitle := FactStatus.ofBool f.titleKind.isSome
     (((hasRole.and hasTitle).and f.issuedByPeoplesCourtAccordingToLaw).and
       f.hasExecutableContent).and f.hasTakenLegalEffect⟩

/-- 《刑法》第313条第1款规定的两档法定刑幅度（经《刑法修正案（九）》增设“情节特别严重”档）。 -/
@[legal_model, legal_non_action] inductive Art313Tier where
  | seriousUpToThreeYearsOrFine
  | especiallySeriousThreeToSevenYears
  deriving DecidableEq, Repr

@[legal_model] def art313Tiers : LegalModel (List Art313Tier) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 313 "1"
        "对人民法院的判决、裁定有能力执行而拒不执行，情节严重的，处三年以下有期徒刑、拘役或者罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "第313条第1款以‘情节严重’为入罪起点（三年以下有期徒刑、拘役或者罚金），‘情节特别严重’升入三年以上七年以下有期徒刑并处罚金。"
     scopeNote := "与第312条不同，第313条以情节严重为入罪起点，且第一档不设管制、罚金为选科主刑替代。" },
   [.seriousUpToThreeYearsOrFine, .especiallySeriousThreeToSevenYears]⟩

@[legal_model] def art313TierTerms : LegalModel.EnumerationMapping art313Tiers :=
  { entries := [
      ("处三年以下有期徒刑、拘役或者罚金", [.seriousUpToThreeYearsOrFine]),
      ("处三年以上七年以下有期徒刑，并处罚金", [.especiallySeriousThreeToSevenYears])] }

/-- 第313条两档法定刑配置。 -/
@[legal_model] structure Art313PenaltyProfile where
  monthBounds : Nat × Nat
  allowsPublicSurveillance : Bool
  allowsAlternativeStandaloneFine : Bool
  requiresMandatoryConcurrentFine : Bool
  deriving DecidableEq, Repr

@[legal_model] def art313TierPenaltyProfile : LegalModel (Art313Tier → Art313PenaltyProfile) :=
  ⟨{ source := art313Tiers.reading.source
     supporting := [
       ⟨withinMonthBounds.reading.source, .relatedProvision, "三年、七年上下限按第99条包含本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第313条情节严重档自由刑为0至36个月或单处罚金（不设管制，罚金为选科而非并科）；情节特别严重档自由刑为36至84个月且必须并处罚金。"
     scopeNote := "仅核对两档有期徒刑整月区间及管制、罚金并科／选科差异。"
     assumptions := ["1年=12个整月。"] },
   fun
   | .seriousUpToThreeYearsOrFine =>
     { monthBounds := (0, 36)
       allowsPublicSurveillance := false
       allowsAlternativeStandaloneFine := true
       requiresMandatoryConcurrentFine := false }
   | .especiallySeriousThreeToSevenYears =>
     { monthBounds := (36, 84)
       allowsPublicSurveillance := false
       allowsAlternativeStandaloneFine := false
       requiresMandatoryConcurrentFine := true }⟩

/-- 法释〔2024〕13号第5条“有能力执行”与扣除生活必需费用核定输入（金额单位：整数分）。 -/
@[legal_model] structure Art313AbilityFacts where
  involvesPropertyPaymentObligation : Bool
  grossAvailablePropertyFen : Nat
  obligorAndDependentsNecessaryLivingFen : Nat
  involvesSpecificActObligation : Bool
  canPerformSpecificActFullOrPartial : FactStatus
  deriving DecidableEq, Repr

/-- 法释〔2024〕13号第5条第1款、第2款执行能力核定模型：
1. 给付财产义务：扣除负有执行义务的人及其所扶养家属的生活必需费用后仍有可供执行余额（`obligorAndDependentsNecessaryLivingFen < grossAvailablePropertyFen`），即具备全部或部分执行给付财产义务能力；
2. 履行特定行为义务：具备全部或部分履行特定行为义务能力（`canPerformSpecificActFullOrPartial`）。 -/
@[legal_model] def evalArt313ExecutionAbility : LegalModel (Art313AbilityFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_13"
        "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
        "2024-12-01", 5, "1"⟩,
        "有能力执行是指负有执行义务的人有全部执行或者部分执行给付财产义务或履行特定行为义务的能力。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 5, "2"⟩,
        "在认定负有执行义务的人的执行能力时，应当扣除负有执行义务的人及其所扶养家属的生活必需费用。"⟩,
        .authoritativeInterpretation, "第5条第2款强制扣除义务人及所扶养家属生活必需费用。"⟩]
     methods := [.literal, .systematic]
     conclusion := "扣除本人及所扶养家属生活必需费用后存在正额可供执行财产（哪怕仅够部分执行），或具备履行特定行为义务能力的，即认定‘有能力执行’。"
     scopeNote := "生活必需费用具体金额由执行法院依当地生活标准与扶养人口核定后输入。" },
   fun f =>
     let propAbility :=
       if f.involvesPropertyPaymentObligation then
         FactStatus.ofBool
           (decide (f.obligorAndDependentsNecessaryLivingFen < f.grossAvailablePropertyFen))
       else
         .negated
     let actAbility :=
       if f.involvesSpecificActObligation then f.canPerformSpecificActFullOrPartial
       else .negated
     propAbility.or actAbility⟩

/-- 法释〔2024〕13号第6条“诉讼开始后、裁判生效前隐藏、转移财产”输入事实。 -/
@[legal_model] structure Art313PreJudgmentFacts where
  forPurposeOfEvadingExecution : FactStatus
  afterDefendantReceivedResponseNoticeOrLitigationStarted : FactStatus
  beforeJudgmentOrOrderEffective : FactStatus
  concealedOrTransferredProperty : FactStatus
  verifiedTrueAfterJudgmentEffective : FactStatus
  demandedToExecutePostEffectivenessAndRefused : FactStatus
  deriving DecidableEq, Repr

/-- 法释〔2024〕13号第6条两款所列的可认定条件。这里只核对事实，不推定已采纳。 -/
@[legal_model] def evalArt313PreJudgmentConcealment :
    LegalModel (Art313PreJudgmentFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_13"
        "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
        "2024-12-01", 6, "1"⟩,
        "行为人为逃避执行义务，在诉讼开始后、裁判生效前实施隐藏、转移财产等行为，在判决、裁定生效后经查证属实，要求其执行而拒不执行的，可以认定其有能力执行而拒不执行，情节严重，以拒不执行判决、裁定罪追究刑事责任。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 6, "2"⟩,
        "前款所指诉讼开始后，一般是指被告接到人民法院应诉通知后。"⟩,
        .authoritativeInterpretation, "第6条第2款界定‘诉讼开始后’一般指被告接到人民法院应诉通知后。"⟩]
     methods := [.literal, .systematic]
     conclusion := "为逃避执行义务，在诉讼开始后、裁判生效前隐藏、转移财产，裁判生效后查证属实且经要求执行仍拒不执行的，可以认定‘有能力执行而拒不执行，情节严重’。"
     scopeNote := "诉讼开始后一般指被告接到人民法院应诉通知后。起点有争议而未查明时保留待核。六项事实成立只表示具备可认定条件。" },
   fun f =>
     ((((f.forPurposeOfEvadingExecution.and
          f.afterDefendantReceivedResponseNoticeOrLitigationStarted).and
         f.beforeJudgmentOrOrderEffective).and
        f.concealedOrTransferredProperty).and
       f.verifiedTrueAfterJudgmentEffective).and
      f.demandedToExecutePostEffectivenessAndRefused⟩

/-- 法释〔2024〕13号第3条第1至10项明列的“有能力执行而拒不执行，情节严重”十类情形。 -/
@[legal_model, legal_non_action] inductive Art313SeriousCircumstance where
  | maliciousGratuitousDisposalExtensionOrShamTransfer
  | unreasonablyHighPricePurchaseOrGuaranteeDepletingAssets
  | tamperingAbilityEvidenceOrObstructingWitnesses
  | refuseOrFalsePropertyReportOrViolateConsumptionBanAfterMeasures
  | refuseDeliverPropertyOrVacatePremisesAfterMeasures
  | refuseAssistPersonalRightsAffirmativeDutyAfterMeasures
  | violateProtectionOrderOrOccupationBanAfterMeasures
  | intimidateInsultTumultOrPullShoveObstructingSiteEntry
  | damageOrSnatchExecutionMaterialsVehiclesEquipmentOrCredentials
  | otherSeriousRefusalToExecute
  deriving DecidableEq, Repr

@[legal_model] def art313SeriousCircumstances : LegalModel (List Art313SeriousCircumstance) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_13"
        "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
        "2024-12-01", 3, "1"⟩,
        "负有执行义务的人有能力执行而拒不执行，且具有下列情形之一，应当认定为全国人民代表大会常务委员会关于刑法第三百一十三条的解释中规定的“其他有能力执行而拒不执行，情节严重的情形”："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 3, "1.1"⟩,
        "（一）以放弃债权、放弃债权担保等方式恶意无偿处分财产权益，或者恶意延长到期债权的履行期限，或者以虚假和解、虚假转让等方式处分财产权益，致使判决、裁定无法执行的；"⟩,
        .authoritativeInterpretation, "第3条第1项恶意无偿处分、延长到期债权或虚假和解／虚假转让等处分财产权益，致判决、裁定无法执行。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 3, "1.2"⟩,
        "（二）实施以明显不合理的高价受让他人财产、为他人的债务提供担保等恶意减损责任财产的行为，致使判决、裁定无法执行的；"⟩,
        .authoritativeInterpretation, "第3条第2项明显不合理高价受让或为他人债务提供担保减损责任财产。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 3, "1.3"⟩,
        "（三）伪造、毁灭、隐匿有关履行能力的重要证据，以暴力、威胁、贿买方法阻止他人作证或者指使、贿买、胁迫他人作伪证，妨碍人民法院查明负有执行义务的人财产情况，致使判决、裁定无法执行的；"⟩,
        .authoritativeInterpretation, "第3条第3项伪造毁灭隐匿履行能力证据或妨害作证。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 3, "1.4"⟩,
        "（四）具有拒绝报告或者虚假报告财产情况、违反人民法院限制消费令等拒不执行行为，经采取罚款、拘留等强制措施后仍拒不执行的；"⟩,
        .authoritativeInterpretation, "第3条第4项拒报虚报财产或违反限消令经罚款拘留后仍拒不执行。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 3, "1.5"⟩,
        "（五）经采取罚款、拘留等强制措施后仍拒不交付法律文书指定交付的财物、票证或者拒不迁出房屋、退出土地，致使判决、裁定无法执行的；"⟩,
        .authoritativeInterpretation, "第3条第5项经罚款拘留后仍拒不交付财物票证或迁出房屋退出土地。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 3, "1.6"⟩,
        "（六）经采取罚款、拘留等强制措施后仍拒不履行协助行使人身权益等作为义务，致使判决、裁定无法执行，情节恶劣的；"⟩,
        .authoritativeInterpretation, "第3条第6项经罚款拘留后仍拒不履行协助行使人身权益等作为义务且情节恶劣。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 3, "1.7"⟩,
        "（七）经采取罚款、拘留等强制措施后仍违反人身安全保护令、禁止从事相关职业决定等不作为义务，造成被害人轻微伤以上伤害或者严重影响被害人正常的工作生活的；"⟩,
        .authoritativeInterpretation, "第3条第7项经罚款拘留后仍违反人身安全保护令或从业禁止决定造成法定危害。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 3, "1.8"⟩,
        "（八）以恐吓、辱骂、聚众哄闹、威胁等方法或者以拉拽、推搡等消极抗拒行为，阻碍执行人员进入执行现场，致使执行工作无法进行，情节恶劣的；"⟩,
        .authoritativeInterpretation, "第3条第8项恐吓辱骂聚众哄闹或拉拽推搡阻碍进入现场，致执行工作无法进行且情节恶劣。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 3, "1.9"⟩,
        "（九）毁损、抢夺执行案件材料、执行公务车辆和其他执行器械、执行人员服装以及执行公务证件，致使执行工作无法进行的；"⟩,
        .authoritativeInterpretation, "第3条第9项毁损抢夺执行案件材料、车辆器械、服装证件致执行无法进行。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 3, "1.10"⟩,
        "（十）其他有能力执行而拒不执行，情节严重的情形。"⟩,
        .authoritativeInterpretation, "第3条第10项其他情节严重情形。"⟩]
     methods := [.literal, .systematic]
     conclusion := "法释〔2024〕13号第3条细化十项‘情节严重’情形，其中第4至7项以‘经采取罚款、拘留等强制措施后仍拒不执行／违反’为必经前置程序。"
     scopeNote := "涵盖法释〔2024〕13号第3条全部十项细化情形，与全国人大常委会立法解释衔接。" },
   [.maliciousGratuitousDisposalExtensionOrShamTransfer,
    .unreasonablyHighPricePurchaseOrGuaranteeDepletingAssets,
    .tamperingAbilityEvidenceOrObstructingWitnesses,
    .refuseOrFalsePropertyReportOrViolateConsumptionBanAfterMeasures,
    .refuseDeliverPropertyOrVacatePremisesAfterMeasures,
    .refuseAssistPersonalRightsAffirmativeDutyAfterMeasures,
    .violateProtectionOrderOrOccupationBanAfterMeasures,
    .intimidateInsultTumultOrPullShoveObstructingSiteEntry,
    .damageOrSnatchExecutionMaterialsVehiclesEquipmentOrCredentials,
    .otherSeriousRefusalToExecute]⟩

@[legal_model] def art313SeriousCircumstanceTerms :
    LegalModel.EnumerationMapping art313SeriousCircumstances :=
  { entries := [
      ("虚假和解、虚假转让等方式处分财产权益", [.maliciousGratuitousDisposalExtensionOrShamTransfer]),
      ("以明显不合理的高价受让他人财产、为他人的债务提供担保", [.unreasonablyHighPricePurchaseOrGuaranteeDepletingAssets]),
      ("伪造、毁灭、隐匿有关履行能力的重要证据", [.tamperingAbilityEvidenceOrObstructingWitnesses]),
      ("拒绝报告或者虚假报告财产情况、违反人民法院限制消费令", [.refuseOrFalsePropertyReportOrViolateConsumptionBanAfterMeasures]),
      ("拒不交付法律文书指定交付的财物、票证或者拒不迁出房屋、退出土地", [.refuseDeliverPropertyOrVacatePremisesAfterMeasures]),
      ("拒不履行协助行使人身权益等作为义务", [.refuseAssistPersonalRightsAffirmativeDutyAfterMeasures]),
      ("违反人身安全保护令、禁止从事相关职业决定等不作为义务", [.violateProtectionOrderOrOccupationBanAfterMeasures]),
      ("以拉拽、推搡等消极抗拒行为，阻碍执行人员进入执行现场", [.intimidateInsultTumultOrPullShoveObstructingSiteEntry]),
      ("毁损、抢夺执行案件材料、执行公务车辆和其他执行器械", [.damageOrSnatchExecutionMaterialsVehiclesEquipmentOrCredentials]),
      ("其他有能力执行而拒不执行，情节严重的情形", [.otherSeriousRefusalToExecute])] }

/-- 法释〔2024〕13号第3条与第7条“情节严重”结构化核定输入：
显式检验第4至7项的罚款／拘留等强制措施前置要件、第1至3项与第5至6项的“致使判决、裁定无法执行（全部或部分）”、
第8至9项的“致使执行工作无法进行”及第6、8项的“情节恶劣”与第7项的“轻微伤以上伤害或严重影响正常工作生活”。 -/
@[legal_model] structure Art313SeriousFacts where
  circumstance : Option Art313SeriousCircumstance
  priorFineOrDetentionMeasureTaken : FactStatus
  causesFullInabilityToExecuteAfterCourtMeasures : FactStatus
  causesPartialInabilityToExecuteAfterCourtMeasures : FactStatus
  causesExecutionWorkUnableToProceed : FactStatus
  egregiousCircumstances : FactStatus
  causesMinorInjuryOrSeverelyAffectsVictimLife : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def evalArt313SeriousPlot : LegalModel (Art313SeriousFacts → FactStatus) :=
  ⟨{ source := art313SeriousCircumstances.reading.source
     supporting :=
       art313SeriousCircumstances.reading.supporting ++
       [⟨⟨⟨.pending "fashi_2024_13"
            "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
            "2024-12-01", 7, "1"⟩,
          "全国人民代表大会常务委员会关于刑法第三百一十三条的解释和本解释中规定的“致使判决、裁定无法执行”，一般是指人民法院依据法律及相关规定采取执行措施后仍无法执行的情形，包括判决、裁定全部无法执行，也包括部分无法执行。"⟩,
          .authoritativeInterpretation, "第7条明确‘致使判决、裁定无法执行’包含全部无法执行与部分无法执行。"⟩,
        ⟨⟨⟨.pending "fashi_2024_13"
            "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
            "2024-12-01", 12, "1"⟩,
          "对被告人以拒不执行判决、裁定罪追诉时，对其故意毁损、无偿处分、以明显不合理价格处分、虚假转让等方式违法处置的财产,应当依法予以追缴或者责令退赔，交由执行法院依法处置。"⟩,
          .authoritativeInterpretation, "第12条违法处置财产依法追缴或责令退赔交执行法院处置。"⟩,
        ⟨⟨⟨.pending "fashi_2024_13"
            "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
            "2024-12-01", 13, "1"⟩,
          "人民检察院应当结合侦查移送情况对涉案财产进行审查，在提起公诉时对涉案财产提出明确处理意见。人民法院应当依法作出判决，对涉案财产作出处理。"⟩,
          .authoritativeInterpretation, "第13条检法对涉案财产审查与判决处理衔接。"⟩]
     methods := [.literal, .systematic]
     conclusion := "按第3条各款项法定结构逐项核验前置强制措施、全部或部分无法执行后果、执行工作无法进行及恶劣情节／被害后果。"
     scopeNote := "第12条、第13条涉案违法处置财产追缴退赔属追诉附随财产处置义务。" },
   fun f =>
     let unableToExecute :=
       f.causesFullInabilityToExecuteAfterCourtMeasures.or
         f.causesPartialInabilityToExecuteAfterCourtMeasures
     match f.circumstance with
     | none => .negated
     | some .maliciousGratuitousDisposalExtensionOrShamTransfer
     | some .unreasonablyHighPricePurchaseOrGuaranteeDepletingAssets
     | some .tamperingAbilityEvidenceOrObstructingWitnesses =>
       unableToExecute
     | some .refuseOrFalsePropertyReportOrViolateConsumptionBanAfterMeasures =>
       f.priorFineOrDetentionMeasureTaken
     | some .refuseDeliverPropertyOrVacatePremisesAfterMeasures =>
       f.priorFineOrDetentionMeasureTaken.and unableToExecute
     | some .refuseAssistPersonalRightsAffirmativeDutyAfterMeasures =>
       (f.priorFineOrDetentionMeasureTaken.and unableToExecute).and f.egregiousCircumstances
     | some .violateProtectionOrderOrOccupationBanAfterMeasures =>
       f.priorFineOrDetentionMeasureTaken.and f.causesMinorInjuryOrSeverelyAffectsVictimLife
     | some .intimidateInsultTumultOrPullShoveObstructingSiteEntry =>
       f.causesExecutionWorkUnableToProceed.and f.egregiousCircumstances
     | some .damageOrSnatchExecutionMaterialsVehiclesEquipmentOrCredentials =>
       f.causesExecutionWorkUnableToProceed
     | some .otherSeriousRefusalToExecute =>
       .established⟩

/-- 法释〔2024〕13号第4条首次专门界定的五类“情节特别严重”（三年以上七年以下有期徒刑，并处罚金）情形。 -/
@[legal_model, legal_non_action] inductive Art313EspeciallySeriousCircumstance where
  | falseLitigationArbitrationOrNotarizationObstructingExecution
  | crowdStormingExecutionSite
  | violentPersonalAttackOnExecutionPersonnel
  | causingApplicantSuicideSelfHarmOrOtherSevereConsequences
  | otherEspeciallySeriousCircumstances
  deriving DecidableEq, Repr

@[legal_model] def art313EspeciallySeriousCircumstances :
    LegalModel (List Art313EspeciallySeriousCircumstance) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_13"
        "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
        "2024-12-01", 4, "1"⟩,
        "负有执行义务的人有能力执行而拒不执行，且具有下列情形之一，应当认定属于“情节特别严重”的情形："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 4, "1.1"⟩,
        "（一）通过虚假诉讼、虚假仲裁、虚假公证等方式妨害执行，致使判决、裁定无法执行的；"⟩,
        .authoritativeInterpretation, "第4条第1项通过虚假诉讼、虚假仲裁、虚假公证妨害执行致无法执行。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 4, "1.2"⟩,
        "（二）聚众冲击执行现场，致使执行工作无法进行的；"⟩,
        .authoritativeInterpretation, "第4条第2项聚众冲击执行现场致执行工作无法进行。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 4, "1.3"⟩,
        "（三）以围攻、扣押、殴打等暴力方法对执行人员进行人身攻击，致使执行工作无法进行的；"⟩,
        .authoritativeInterpretation, "第4条第3项以围攻、扣押、殴打等暴力方法对执行人员人身攻击致执行工作无法进行。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 4, "1.4"⟩,
        "（四）因拒不执行，致使申请执行人自杀、自残或者造成其他严重后果的；"⟩,
        .authoritativeInterpretation, "第4条第4项致使申请执行人自杀、自残或造成其他严重后果。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 4, "1.5"⟩,
        "（五）其他情节特别严重的情形。"⟩,
        .authoritativeInterpretation, "第4条第5项兜底情节特别严重情形。"⟩]
     methods := [.literal, .systematic]
     conclusion := "法释〔2024〕13号第4条适用于有能力执行而拒不执行的义务人。虚假诉讼、虚假仲裁、虚假公证等妨害执行须致判决、裁定无法执行。聚众冲击执行现场或暴力人身攻击执行人员须致执行工作无法进行。第4项要求因拒不执行致申请执行人自杀、自残或造成其他严重后果。第5项为其他情节特别严重的情形。"
     scopeNote := "第1至4项按各自因果关系判断。行为已明而相应结果待核时，该项仍待核。第5项须另有认定依据。" },
   [.falseLitigationArbitrationOrNotarizationObstructingExecution,
    .crowdStormingExecutionSite,
    .violentPersonalAttackOnExecutionPersonnel,
    .causingApplicantSuicideSelfHarmOrOtherSevereConsequences,
    .otherEspeciallySeriousCircumstances]⟩

@[legal_model] def art313EspeciallySeriousCircumstanceTerms :
    LegalModel.EnumerationMapping art313EspeciallySeriousCircumstances :=
  { entries := [
      ("通过虚假诉讼、虚假仲裁、虚假公证等方式妨害执行", [.falseLitigationArbitrationOrNotarizationObstructingExecution]),
      ("聚众冲击执行现场", [.crowdStormingExecutionSite]),
      ("以围攻、扣押、殴打等暴力方法对执行人员进行人身攻击", [.violentPersonalAttackOnExecutionPersonnel]),
      ("致使申请执行人自杀、自残或者造成其他严重后果的", [.causingApplicantSuicideSelfHarmOrOtherSevereConsequences]),
      ("其他情节特别严重的情形", [.otherEspeciallySeriousCircumstances])] }

/-- 法释〔2024〕13号第4条“情节特别严重”结构化核定输入。 -/
@[legal_model] structure Art313EspeciallySeriousFacts where
  circumstance : Option Art313EspeciallySeriousCircumstance
  causesFullOrPartialInabilityToExecute : FactStatus
  causesExecutionWorkUnableToProceed : FactStatus
  causesSuicideSelfHarmOrSevereConsequence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def evalArt313EspeciallySeriousPlot :
    LegalModel (Art313EspeciallySeriousFacts → FactStatus) :=
  ⟨{ source := art313EspeciallySeriousCircumstances.reading.source
     supporting := art313EspeciallySeriousCircumstances.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "第4条第1项须致使判决裁定无法执行，第2、3项须致使执行工作无法进行，第4项须致使申请执行人自杀、自残或造成其他严重后果。"
     scopeNote := "同时构成虚假诉讼罪、袭警罪等其他犯罪时另依第9条按处罚较重的规定定罪处罚。" },
   fun f =>
     match f.circumstance with
     | none => .negated
     | some .falseLitigationArbitrationOrNotarizationObstructingExecution =>
       f.causesFullOrPartialInabilityToExecute
     | some .crowdStormingExecutionSite
     | some .violentPersonalAttackOnExecutionPersonnel =>
       f.causesExecutionWorkUnableToProceed
     | some .causingApplicantSuicideSelfHarmOrOtherSevereConsequences =>
       f.causesSuicideSelfHarmOrSevereConsequence
     | some .otherEspeciallySeriousCircumstances =>
       .established⟩

/-- 法释〔2024〕13号第8条案外人共犯构成要件输入。 -/
@[legal_model] structure Art313OutsiderFacts where
  knowsObligorAbleAndRefusesExecution : FactStatus
  colludesWithObligor : FactStatus
  assistsConcealingOrTransferringProperty : FactStatus
  causesFullOrPartialInabilityToExecute : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def evalArt313OutsiderAccomplice :
    LegalModel (Art313OutsiderFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_13"
        "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
        "2024-12-01", 8, "1"⟩,
        "案外人明知负有执行义务的人有能力执行而拒不执行人民法院的判决、裁定，与其通谋，协助实施隐藏、转移财产等拒不执行行为，致使判决、裁定无法执行的，以拒不执行判决、裁定罪的共犯论处。"⟩
     methods := [.literal]
     conclusion := "案外人虽非执行义务主体，但同时满足明知义务人有能力执行而拒不执行、与其通谋、协助隐藏转移财产等拒不执行行为并致使判决裁定无法执行四要件时，以本罪共犯论处。"
     scopeNote := "案外人欠缺通谋或未致使判决裁定无法执行的，不构成本罪共犯。" },
   fun f =>
     ((f.knowsObligorAbleAndRefusesExecution.and f.colludesWithObligor).and
       f.assistsConcealingOrTransferringProperty).and
      f.causesFullOrPartialInabilityToExecute⟩

/-- 法释〔2024〕13号第10条明列的六类涉民生支付义务（构成犯罪的应当依法从重处罚）。 -/
@[legal_model, legal_non_action] inductive Art313LivelihoodObligationKind where
  | elderlySupportFee
  | mutualSupportFee
  | childUpbringingFee
  | bereavementPension
  | medicalExpenses
  | laborRemuneration
  deriving DecidableEq, Repr

@[legal_model] def art313LivelihoodObligationKinds :
    LegalModel (List Art313LivelihoodObligationKind) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_13"
        "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
        "2024-12-01", 10, "1"⟩,
        "拒不执行支付赡养费、扶养费、抚养费、抚恤金、医疗费用、劳动报酬等判决、裁定，构成犯罪的，应当依法从重处罚。"⟩
     methods := [.literal]
     conclusion := "拒不执行赡养费、扶养费、抚养费、抚恤金、医疗费用、劳动报酬六类民生给付裁判构成犯罪的，由2015年旧解释‘可以酌情从重’升级为‘应当依法从重处罚’。"
     scopeNote := "与法释〔2024〕13号第10条逐字对应（将2015年解释‘抚育费’更新为‘抚养费’并改为必从重）。" },
   [.elderlySupportFee, .mutualSupportFee, .childUpbringingFee,
    .bereavementPension, .medicalExpenses, .laborRemuneration]⟩

@[legal_model] def art313LivelihoodObligationKindTerms :
    LegalModel.EnumerationMapping art313LivelihoodObligationKinds :=
  { entries := [
      ("赡养费", [.elderlySupportFee]),
      ("扶养费", [.mutualSupportFee]),
      ("抚养费", [.childUpbringingFee]),
      ("抚恤金", [.bereavementPension]),
      ("医疗费用", [.medicalExpenses]),
      ("劳动报酬", [.laborRemuneration])] }

/-- 法释〔2024〕13号第11条履行执行义务的诉讼阶段。 -/
@[legal_model, legal_non_action] inductive Art313PerformanceStage where
  | noPerformance
  | beforePublicProsecution
  | afterProsecutionBeforeFirstInstancePronouncement
  | afterFirstInstancePronouncement
  deriving DecidableEq, Repr

/-- 第313条案件综合评定输入与输出（涵盖第1、2、3、4、5、6、10、11、16条）。 -/
@[legal_model] structure Art313CaseFacts where
  scope : Art313ScopeFacts
  postJudgmentAbility : Art313AbilityFacts
  refusesPostJudgmentExecution : FactStatus
  seriousPlot : Art313SeriousFacts
  preJudgmentConcealment : Art313PreJudgmentFacts
  /-- 个案是否依法采纳第6条认定。缺少判断材料时填待核，明确不采纳才填否。 -/
  art6FindingAdopted : FactStatus
  especiallySeriousPlot : Art313EspeciallySeriousFacts
  remarkablyMinorAndLowHarm : FactStatus
  livelihoodTarget : Option Art313LivelihoodObligationKind
  performanceStage : Art313PerformanceStage
  performedFullOrPartialObligation : FactStatus
  minorCriminalCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art313CaseResult where
  conviction : FactStatus
  tier : Option Art313Tier
  mandatoryHeavyPunishment : FactStatus
  canDeclineProsecution : FactStatus
  canMitigateOrExemptPunishment : FactStatus
  deriving DecidableEq, Repr

/-- 法释〔2024〕13号第11条联读第1至6条、第10条、第16条的定罪、两档选档、涉民生必从重及分阶段从宽模型：
1. 入罪路径有二：（甲）生效后有能力执行＋拒不执行＋第3条情节严重（或第4条情节特别严重）；或（乙）第6条六项事实成立且个案已依法采纳该认定；
2. 依第11条前段，“情节显著轻微危害不大的，不认为是犯罪”（`remarkablyMinorAndLowHarm.not` 为入罪消极门禁）；
3. 依第10条，涉六类民生支付裁判且构成犯罪的，应当依法从重处罚；
4. 依第11条中后段，履行全部或部分执行义务且犯罪情节轻微（不属情节特别严重）的：在提起公诉前履行可依法不起诉（亦可在审理阶段从轻或免罚），提起公诉后至一审宣告判决前履行不再开启不起诉门禁但可依法从轻或者免除处罚，一审宣告判决后履行不触发第11条门禁。 -/
@[legal_model] def evalArt313EvaluationAndLeniency :
    LegalModel (Art313CaseFacts → Art313CaseResult) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_13"
        "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
        "2024-12-01", 11, "1"⟩,
        "实施刑法第三百一十三条规定的拒不执行判决、裁定行为，情节显著轻微危害不大的，不认为是犯罪；在提起公诉前，履行全部或者部分执行义务，犯罪情节轻微的，可以依法不起诉。在一审宣告判决前，履行全部或者部分执行义务，犯罪情节轻微的，可以依法从轻或者免除处罚。"⟩
     supporting := [
       ⟨art313Tiers.reading.source, .relatedProvision, "第313条第1款两档法定刑。"⟩,
       ⟨art313ObligorRoles.reading.source, .authoritativeInterpretation, "第1条第1款定罪基础规范。"⟩,
       ⟨evalArt313PreJudgmentConcealment.reading.source, .authoritativeInterpretation, "第6条可认定条件与个案采纳分开核对。"⟩,
       ⟨art313LivelihoodObligationKinds.reading.source, .authoritativeInterpretation, "第10条六类涉民生义务应当依法从重处罚。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 16, "1"⟩,
        "本解释自2024年12月1日起施行。《最高人民法院关于审理拒不执行判决、裁定刑事案件适用法律若干问题的解释》（法释〔2015〕16号）同时废止。最高人民法院、最高人民检察院此前发布的司法解释和规范性文件与本解释不一致的，以本解释为准。"⟩,
        .authoritativeInterpretation, "第16条自2024-12-01起施行并废止法释〔2015〕16号。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第6条路径须同时具备可认定条件和依法采纳的判断。综合核定第313条入罪条件、显著轻微出罪门禁、情节严重／特别严重选档、六类民生给付必从重及公诉前不起诉／一审宣判前从轻免罚双阶段从宽。"
     scopeNote := "采纳未明时不能单凭第6条确定入罪，通常路径独立判断。不起诉与从轻免罚均为法定裁量从宽资格门禁，受制于犯罪情节轻微且非情节特别严重。" },
   fun f =>
     let scopeOk := evalArt313QualifyingTitleAndObligor.expected f.scope
     let espSerious := evalArt313EspeciallySeriousPlot.expected f.especiallySeriousPlot
     let postRoute :=
       ((evalArt313ExecutionAbility.expected f.postJudgmentAbility).and
         f.refusesPostJudgmentExecution).and
         ((evalArt313SeriousPlot.expected f.seriousPlot).or espSerious)
     let preRoute := (evalArt313PreJudgmentConcealment.expected f.preJudgmentConcealment).and
       f.art6FindingAdopted
     let conv := (scopeOk.and (postRoute.or preRoute)).and f.remarkablyMinorAndLowHarm.not
     let tier :=
       if conv = .established then
         match espSerious with
         | .established => some Art313Tier.especiallySeriousThreeToSevenYears
         | .negated => some Art313Tier.seriousUpToThreeYearsOrFine
         | .undetermined => none
       else
         none
     let heavy := conv.and (FactStatus.ofBool f.livelihoodTarget.isSome)
     let leniencyCore :=
       ((conv.and f.performedFullOrPartialObligation).and f.minorCriminalCircumstances).and
         espSerious.not
     let canNonPros :=
       match f.performanceStage with
       | .beforePublicProsecution => leniencyCore
       | .noPerformance
       | .afterProsecutionBeforeFirstInstancePronouncement
       | .afterFirstInstancePronouncement => .negated
     let canMitExempt :=
       match f.performanceStage with
       | .beforePublicProsecution
       | .afterProsecutionBeforeFirstInstancePronouncement => leniencyCore
       | .noPerformance
       | .afterFirstInstancePronouncement => .negated
     { conviction := conv
       tier := tier
       mandatoryHeavyPunishment := heavy
       canDeclineProsecution := canNonPros
       canMitigateOrExemptPunishment := canMitExempt }⟩

/-- 法释〔2024〕13号第9条与《刑法》第307条之一第3款涉及的五类竞合罪名。 -/
@[legal_model, legal_non_action] inductive Art313ConcurrentOffence where
  | art313RefusingExecution
  | art277ObstructionOfOfficialDuty
  | art277AssaultingPolice
  | art314IllegalDisposalOfSealedProperty
  | art307AFalseLitigation
  deriving DecidableEq, Repr

@[legal_model] def art313ConcurrentOffences : LegalModel (List Art313ConcurrentOffence) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_13"
        "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
        "2024-12-01", 9, "1"⟩,
        "负有执行义务的人有能力执行而拒不执行人民法院的判决、裁定，同时构成拒不执行判决、裁定罪，妨害公务罪，袭警罪，非法处置查封、扣押、冻结的财产罪等犯罪的，依照处罚较重的规定定罪处罚。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 4, "1.1"⟩,
        "（一）通过虚假诉讼、虚假仲裁、虚假公证等方式妨害执行，致使判决、裁定无法执行的；"⟩,
        .authoritativeInterpretation, "第4条第1项通过虚假诉讼妨害执行，致判决、裁定无法执行。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 307 1) "1"
        "以捏造的事实提起民事诉讼，妨害司法秩序或者严重侵害他人合法权益的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。",
        .relatedProvision, "第307条之一第1款虚假诉讼罪。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 307 1) "3"
        "有第一款行为，非法占有他人财产或者逃避合法债务，又构成其他犯罪的，依照处罚较重的规定定罪从重处罚。",
        .relatedProvision, "第307条之一第3款通过虚假诉讼逃避合法债务与他罪竞合时择一重罪并从重处罚。"⟩]
     methods := [.literal, .systematic]
     conclusion := "拒不执行行为与妨害公务罪、袭警罪、非法处置查封扣押冻结财产罪及虚假诉讼罪发生想象竞合时，统一依处罚较重的规定定罪处罚（涉虚假诉讼逃避合法债务的并依法从重处罚）。"
     scopeNote := "列举法释〔2024〕13号第9条明列四罪及第4条第1项衔接之刑法第307条之一虚假诉讼罪。" },
   [.art313RefusingExecution, .art277ObstructionOfOfficialDuty,
    .art277AssaultingPolice, .art314IllegalDisposalOfSealedProperty,
    .art307AFalseLitigation]⟩

@[legal_model] def art313ConcurrentOffenceTerms :
    LegalModel.EnumerationMapping art313ConcurrentOffences :=
  { entries := [
      ("拒不执行判决、裁定罪", [.art313RefusingExecution]),
      ("妨害公务罪", [.art277ObstructionOfOfficialDuty]),
      ("袭警罪", [.art277AssaultingPolice]),
      ("非法处置查封、扣押、冻结的财产罪", [.art314IllegalDisposalOfSealedProperty]),
      ("虚假诉讼", [.art307AFalseLitigation])] }

/-- 第313条及四类典型竞合罪名各具体档位的最高有期徒刑整月数对照场景。 -/
@[legal_model, legal_non_action] inductive Art313ConcurrentScenario where
  | art313SeriousTier1
  | art313EspeciallySeriousTier2
  | art314IllegalDisposalSingleTier
  | art277Para1ObstructionSingleTier
  | art277Para5AssaultPoliceBasic
  | art277Para5AssaultPoliceSevereWeaponOrVehicle
  | art307AFalseLitigationBasic
  | art307AFalseLitigationSerious
  deriving DecidableEq, Repr

@[legal_model] def art313ConcurrentCeilingMonths :
    LegalModel (Art313ConcurrentScenario → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 314 "1"
        "隐藏、转移、变卖、故意毁损已被司法机关查封、扣押、冻结的财产，情节严重的，处三年以下有期徒刑、拘役或者罚金。"
     supporting := [
       ⟨art313Tiers.reading.source, .relatedProvision, "第313条第1款两档最高刑分别为36个月与84个月。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 277 "1"
        "以暴力、威胁方法阻碍国家机关工作人员依法执行职务的，处三年以下有期徒刑、拘役、管制或者罚金。",
        .relatedProvision, "第277条第1款妨害公务罪最高刑36个月。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 277 "5"
        "暴力袭击正在依法执行职务的人民警察的，处三年以下有期徒刑、拘役或者管制；使用枪支、管制刀具，或者以驾驶机动车撞击等手段，严重危及其人身安全的，处三年以上七年以下有期徒刑。",
        .relatedProvision, "第277条第5款袭警罪两档最高刑分别为36个月与84个月。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 307 1) "1"
        "以捏造的事实提起民事诉讼，妨害司法秩序或者严重侵害他人合法权益的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。",
        .relatedProvision, "第307条之一第1款虚假诉讼罪两档最高刑分别为36个月与84个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第314条与第277条第1款最高自由刑均封顶于36个月，而第313条‘情节特别严重’、第277条第5款加重袭警及第307条之一加重虚假诉讼均达84个月。"
     scopeNote := "仅比较各竞合罪名对应档位的有期徒刑整月数上限。"
     assumptions := ["1年=12个整月。"] },
   fun
   | .art313SeriousTier1 => 36
   | .art313EspeciallySeriousTier2 => 84
   | .art314IllegalDisposalSingleTier => 36
   | .art277Para1ObstructionSingleTier => 36
   | .art277Para5AssaultPoliceBasic => 36
   | .art277Para5AssaultPoliceSevereWeaponOrVehicle => 84
   | .art307AFalseLitigationBasic => 36
   | .art307AFalseLitigationSerious => 84⟩

/-- 法释〔2024〕13号第9条与《刑法》第307条之一第3款竞合择重判定输入与结果。 -/
@[legal_model] structure Art313ConcurrenceFacts where
  art313Tier : Art313Tier
  otherOffence : Art313ConcurrentOffence
  otherScenario : Art313ConcurrentScenario
  evadesLawfulDebtViaFalseLitigation : Bool
  deriving DecidableEq, Repr

@[legal_model] structure Art313ConcurrenceResult where
  selectedOffence : Art313ConcurrentOffence
  selectedCeilingMonths : Nat
  mandatoryHeavyPunishmentUnderArt307APara3 : Bool
  deriving DecidableEq, Repr

@[legal_model] def evalArt313ConcurrenceRouting :
    LegalModel (Art313ConcurrenceFacts → Art313ConcurrenceResult) :=
  ⟨{ source := art313ConcurrentOffences.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 307 1) "3"
        "有第一款行为，非法占有他人财产或者逃避合法债务，又构成其他犯罪的，依照处罚较重的规定定罪从重处罚。",
        .relatedProvision, "第307条之一第3款虚假诉讼逃避合法债务择重并从重处罚。"⟩,
       ⟨art313ConcurrentCeilingMonths.reading.source, .relatedProvision, "各竞合罪名法定最高刑比较基准。"⟩]
     methods := [.literal, .systematic]
     conclusion := "比较第313条当前档位与竞合他罪档位的最高法定刑：他罪最高刑严格更重时定他罪，否则维持第313条（同为36个月时第313条为主罪；同为84个月时第313条并处罚金不轻于无罚金之第277条第5款）；若系捏造事实提起民事诉讼逃避合法债务构成竞合，依第307条之一第3款并须从重处罚。"
     scopeNote := "同为36个月或同为84个月上限时维持第313条本罪评价，涉虚假诉讼逃避合法债务的叠加第307条之一第3款从重处罚。" },
   fun f =>
     let c313 :=
       match f.art313Tier with
       | .seriousUpToThreeYearsOrFine =>
         art313ConcurrentCeilingMonths.expected .art313SeriousTier1
       | .especiallySeriousThreeToSevenYears =>
         art313ConcurrentCeilingMonths.expected .art313EspeciallySeriousTier2
     let cOther := art313ConcurrentCeilingMonths.expected f.otherScenario
     let pickOther := decide (c313 < cOther)
     let heavy307A :=
       (f.otherOffence == .art307AFalseLitigation) && f.evadesLawfulDebtViaFalseLitigation
     if pickOther then
       { selectedOffence := f.otherOffence
         selectedCeilingMonths := cOther
         mandatoryHeavyPunishmentUnderArt307APara3 := heavy307A }
     else
       { selectedOffence := .art313RefusingExecution
         selectedCeilingMonths := c313
         mandatoryHeavyPunishmentUnderArt307APara3 := heavy307A }⟩

/-- 《刑法》第313条第2款结合法释〔2024〕13号第1条第2款单位拒不执行双罚制模型。 -/
@[legal_model] structure Art313UnitFacts where
  obligorUnitCase : Art313CaseFacts
  hasDirectlyResponsiblePersonnel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art313UnitResult where
  unitFineApplicable : FactStatus
  responsiblePersonnelPunishedUnderPara1 : FactStatus
  responsiblePersonnelTier : Option Art313Tier
  deriving DecidableEq, Repr

@[legal_model] def evalArt313UnitLiability : LegalModel (Art313UnitFacts → Art313UnitResult) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 313 "2"
        "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     supporting := [
       ⟨art313SubjectKinds.reading.source, .authoritativeInterpretation, "法释〔2024〕13号第1条第2款确认负有执行义务的人包括单位。"⟩,
       ⟨art313Tiers.reading.source, .relatedProvision, "第313条第1款直接责任人员两档刑罚基准。"⟩]
     methods := [.literal, .systematic]
     conclusion := "负有执行义务的单位构成第313条犯罪时，对单位判处罚金，并对直接负责的主管人员和其他直接责任人员依第313条第1款两档规定处罚。"
     scopeNote := "自然人主体直接适用第313条第1款，不触发第2款对单位判处罚金。" },
   fun f =>
     let isUnit := FactStatus.ofBool (f.obligorUnitCase.scope.subjectKind == .unitSubject)
     let baseRes := evalArt313EvaluationAndLeniency.expected f.obligorUnitCase
     let unitConv := isUnit.and baseRes.conviction
     let personConv := unitConv.and f.hasDirectlyResponsiblePersonnel
     { unitFineApplicable := unitConv
       responsiblePersonnelPunishedUnderPara1 := personConv
       responsiblePersonnelTier :=
         if personConv = .established then baseRes.tier else none }⟩

/-- 法释〔2024〕13号第14条第1款、第2款申请执行人刑事自诉立案与宣判前和解／撤诉模型。 -/
@[legal_model] structure Art313PrivateProsecutionFacts where
  hasEvidenceRefusalInfringedPersonalOrPropertyRights : FactStatus
  oughtToPursueCriminalLiability : FactStatus
  applicantPreviouslyFiledComplaint : FactStatus
  policeOrProcuratorateDeclinedCriminalPursuit : FactStatus
  meetsCrimProcArt210Item3 : FactStatus
  beforeJudgmentPronouncement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure Art313PrivateProsecutionResult where
  eligibleForPrivateProsecutionFiling : FactStatus
  maySettleOrWithdrawPrivateProsecution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def evalArt313PrivateProsecution :
    LegalModel (Art313PrivateProsecutionFacts → Art313PrivateProsecutionResult) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_13"
        "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
        "2024-12-01", 14, "1"⟩,
        "申请执行人有证据证明同时具有下列情形，人民法院认为符合刑事诉讼法第二百一十条第三项规定的，以自诉案件立案审理："⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 14, "1.1"⟩,
        "（一）负有执行义务的人拒不执行判决、裁定，侵犯了申请执行人的人身、财产权利，应当依法追究刑事责任的；"⟩,
        .authoritativeInterpretation, "第14条第1款第1项侵犯人身财产权利且应追究刑事责任。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 14, "1.2"⟩,
        "（二）申请执行人曾经提出控告，而公安机关或者人民检察院对负有执行义务的人不予追究刑事责任的。"⟩,
        .authoritativeInterpretation, "第14条第1款第2项曾经提出控告而公安或检察机关不予追究刑事责任。"⟩,
       ⟨⟨⟨.pending "fashi_2024_13"
          "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
          "2024-12-01", 14, "2"⟩,
        "自诉人在判决宣告前，可以同被告人自行和解或者撤回自诉。"⟩,
        .authoritativeInterpretation, "第14条第2款自诉人在判决宣告前可自行和解或撤回自诉。"⟩]
     methods := [.literal, .systematic]
     conclusion := "拒执自诉立案严格要求‘拒执侵权应追责＋曾控告且公检不予追责＋符合刑诉法第210条第3项’同时成立；立案后自诉人仅在判决宣告前可自行和解或撤回自诉。"
     scopeNote := "未经控告或公安、检察机关正在依法追究刑事责任的，不符合第14条第1款第2项自诉立案条件。" },
   fun f =>
     let item1 :=
       f.hasEvidenceRefusalInfringedPersonalOrPropertyRights.and f.oughtToPursueCriminalLiability
     let item2 :=
       f.applicantPreviouslyFiledComplaint.and f.policeOrProcuratorateDeclinedCriminalPursuit
     let filing := (item1.and item2).and f.meetsCrimProcArt210Item3
     { eligibleForPrivateProsecutionFiling := filing
       maySettleOrWithdrawPrivateProsecution := filing.and f.beforeJudgmentPronouncement }⟩

/-! ### 第313条核心形式化定理（12项公开定理） -/

/-- 定理13：第313条第1款两档法定刑整月区间（`0–36`月 vs `36–84`月）及与第312条第1款管制／罚金配置差异定理。 -/
theorem art313MonthBounds_and_art312_penalty_asymmetry :
    art313TierPenaltyProfile.expected .seriousUpToThreeYearsOrFine =
      { monthBounds := (0, 36)
        allowsPublicSurveillance := false
        allowsAlternativeStandaloneFine := true
        requiresMandatoryConcurrentFine := false } ∧
    art313TierPenaltyProfile.expected .especiallySeriousThreeToSevenYears =
      { monthBounds := (36, 84)
        allowsPublicSurveillance := false
        allowsAlternativeStandaloneFine := false
        requiresMandatoryConcurrentFine := true } ∧
    -- 第312条基本档可处管制，第313条基本档不设管制
    (art312TierPenaltyProfile.expected .basicUpToThreeYears).allowsPublicSurveillance = true ∧
    (art313TierPenaltyProfile.expected .seriousUpToThreeYearsOrFine).allowsPublicSurveillance = false ∧
    withinMonthBounds.expected
      (art313TierPenaltyProfile.expected .seriousUpToThreeYearsOrFine).monthBounds 0 = true ∧
    withinMonthBounds.expected
      (art313TierPenaltyProfile.expected .seriousUpToThreeYearsOrFine).monthBounds 36 = true ∧
    withinMonthBounds.expected
      (art313TierPenaltyProfile.expected .seriousUpToThreeYearsOrFine).monthBounds 37 = false ∧
    withinMonthBounds.expected
      (art313TierPenaltyProfile.expected .especiallySeriousThreeToSevenYears).monthBounds 35 = false ∧
    withinMonthBounds.expected
      (art313TierPenaltyProfile.expected .especiallySeriousThreeToSevenYears).monthBounds 36 = true ∧
    withinMonthBounds.expected
      (art313TierPenaltyProfile.expected .especiallySeriousThreeToSevenYears).monthBounds 84 = true ∧
    withinMonthBounds.expected
      (art313TierPenaltyProfile.expected .especiallySeriousThreeToSevenYears).monthBounds 85 = false := by
  decide

/-- 定理14：法释〔2024〕13号第1条、第2条适格执行义务主体与生效执行裁判文书（含执行仲裁裁决／调解书／支付令／公证债权文书的法院裁定）充要等价式。 -/
theorem art313QualifyingInstrument_and_obligor_iff (f : Art313ScopeFacts) :
    evalArt313QualifyingTitleAndObligor.expected f = .established ↔
      f.obligorRole.isSome = true ∧
      f.titleKind.isSome = true ∧
      f.issuedByPeoplesCourtAccordingToLaw = .established ∧
      f.hasExecutableContent = .established ∧
      f.hasTakenLegalEffect = .established := by
  simp only [evalArt313QualifyingTitleAndObligor, FactStatus.and_eq_established_iff,
    ofBool_eq_established_iff, and_assoc]

/-- 定理15：法释〔2024〕13号第5条“有能力执行”强制扣除本人及所扶养家属生活必需费用的充要等价式、精确`±1`分边界与单调性。 -/
theorem art313AbilityToExecute_living_expense_deduction_iff (f : Art313AbilityFacts) :
    (evalArt313ExecutionAbility.expected f = .established ↔
      (f.involvesPropertyPaymentObligation = true ∧
       f.obligorAndDependentsNecessaryLivingFen < f.grossAvailablePropertyFen) ∨
      (f.involvesSpecificActObligation = true ∧
       f.canPerformSpecificActFullOrPartial = .established)) ∧
    -- 财产总额恰好等于生活必需费用时（余额0分），不认定有财产给付执行能力；超出1分即具备部分执行能力
    (evalArt313ExecutionAbility.expected
      { involvesPropertyPaymentObligation := true
        grossAvailablePropertyFen := 3_600_000
        obligorAndDependentsNecessaryLivingFen := 3_600_000
        involvesSpecificActObligation := false
        canPerformSpecificActFullOrPartial := .negated } = .negated) ∧
    (evalArt313ExecutionAbility.expected
      { involvesPropertyPaymentObligation := true
        grossAvailablePropertyFen := 3_600_001
        obligorAndDependentsNecessaryLivingFen := 3_600_000
        involvesSpecificActObligation := false
        canPerformSpecificActFullOrPartial := .negated } = .established) := by
  refine ⟨?_, by decide, by decide⟩
  rcases f with ⟨prop, gross, liv, act, canAct⟩
  cases prop <;> cases act <;> cases canAct <;>
    simp [evalArt313ExecutionAbility, either, ofBool_eq_established_iff]

/-- 定理16：法释〔2024〕13号第6条可认定条件成立当且仅当六项事实成立。未涉及个案是否采纳或定罪。 -/
theorem art313PreJudgmentConcealment_art6_iff (f : Art313PreJudgmentFacts) :
    evalArt313PreJudgmentConcealment.expected f = .established ↔
      f.forPurposeOfEvadingExecution = .established ∧
      f.afterDefendantReceivedResponseNoticeOrLitigationStarted = .established ∧
      f.beforeJudgmentOrOrderEffective = .established ∧
      f.concealedOrTransferredProperty = .established ∧
      f.verifiedTrueAfterJudgmentEffective = .established ∧
      f.demandedToExecutePostEffectivenessAndRefused = .established := by
  simp only [evalArt313PreJudgmentConcealment, FactStatus.and_eq_established_iff, and_assoc]

/-- 定理17：法释〔2024〕13号第3条与第7条“情节严重”充要定理，证成第4至7项必经“罚款、拘留等强制措施”前置门禁而第1至3项、第8至9项无此限制，且“部分无法执行”同属“致使判决、裁定无法执行”。 -/
theorem art313SeriousPlot_art3_compulsory_measure_gate_iff (f : Art313SeriousFacts) :
    (evalArt313SeriousPlot.expected f = .established ↔
      let unable :=
        f.causesFullInabilityToExecuteAfterCourtMeasures = .established ∨
        f.causesPartialInabilityToExecuteAfterCourtMeasures = .established
      ((f.circumstance = some .maliciousGratuitousDisposalExtensionOrShamTransfer ∨
        f.circumstance = some .unreasonablyHighPricePurchaseOrGuaranteeDepletingAssets ∨
        f.circumstance = some .tamperingAbilityEvidenceOrObstructingWitnesses) ∧ unable) ∨
      (f.circumstance = some .refuseOrFalsePropertyReportOrViolateConsumptionBanAfterMeasures ∧
       f.priorFineOrDetentionMeasureTaken = .established) ∨
      (f.circumstance = some .refuseDeliverPropertyOrVacatePremisesAfterMeasures ∧
       f.priorFineOrDetentionMeasureTaken = .established ∧ unable) ∨
      (f.circumstance = some .refuseAssistPersonalRightsAffirmativeDutyAfterMeasures ∧
       f.priorFineOrDetentionMeasureTaken = .established ∧ unable ∧
       f.egregiousCircumstances = .established) ∨
      (f.circumstance = some .violateProtectionOrderOrOccupationBanAfterMeasures ∧
       f.priorFineOrDetentionMeasureTaken = .established ∧
       f.causesMinorInjuryOrSeverelyAffectsVictimLife = .established) ∨
      (f.circumstance = some .intimidateInsultTumultOrPullShoveObstructingSiteEntry ∧
       f.causesExecutionWorkUnableToProceed = .established ∧
       f.egregiousCircumstances = .established) ∨
      (f.circumstance = some .damageOrSnatchExecutionMaterialsVehiclesEquipmentOrCredentials ∧
       f.causesExecutionWorkUnableToProceed = .established) ∨
      f.circumstance = some .otherSeriousRefusalToExecute) ∧
    -- 未先采取罚款、拘留等强制措施时，第4至7项均严格否定
    (f.priorFineOrDetentionMeasureTaken = .negated →
      (f.circumstance = some .refuseOrFalsePropertyReportOrViolateConsumptionBanAfterMeasures ∨
       f.circumstance = some .refuseDeliverPropertyOrVacatePremisesAfterMeasures ∨
       f.circumstance = some .refuseAssistPersonalRightsAffirmativeDutyAfterMeasures ∨
       f.circumstance = some .violateProtectionOrderOrOccupationBanAfterMeasures) →
      evalArt313SeriousPlot.expected f = .negated) := by
  rcases f with ⟨circ, meas, fullU, partU, workU, egr, harm⟩
  constructor
  · cases circ with
    | none => simp [evalArt313SeriousPlot]
    | some c =>
      cases c <;>
        simp [evalArt313SeriousPlot, FactStatus.and_eq_established_iff, either, and_assoc]
  · intro hmeas hcirc
    dsimp only at hmeas hcirc
    subst hmeas
    rcases hcirc with h | h | h | h <;>
      simp [evalArt313SeriousPlot, h, FactStatus.and]

/-- 定理18：法释〔2024〕13号第4条五类情形各自的成立条件，以及定罪条件成立后按特别严重情节选档的充要条件。 -/
theorem art313EspeciallySeriousPlot_art4_escalation_iff
    (f : Art313EspeciallySeriousFacts) (cf : Art313CaseFacts) :
    (evalArt313EspeciallySeriousPlot.expected f = .established ↔
      (f.circumstance = some .falseLitigationArbitrationOrNotarizationObstructingExecution ∧
       f.causesFullOrPartialInabilityToExecute = .established) ∨
      ((f.circumstance = some .crowdStormingExecutionSite ∨
        f.circumstance = some .violentPersonalAttackOnExecutionPersonnel) ∧
       f.causesExecutionWorkUnableToProceed = .established) ∨
      (f.circumstance = some .causingApplicantSuicideSelfHarmOrOtherSevereConsequences ∧
       f.causesSuicideSelfHarmOrSevereConsequence = .established) ∨
      f.circumstance = some .otherEspeciallySeriousCircumstances) ∧
    ((evalArt313EvaluationAndLeniency.expected cf).tier =
        some .especiallySeriousThreeToSevenYears ↔
      (evalArt313EvaluationAndLeniency.expected cf).conviction = .established ∧
      evalArt313EspeciallySeriousPlot.expected cf.especiallySeriousPlot = .established) ∧
    ((evalArt313EvaluationAndLeniency.expected cf).tier =
        some .seriousUpToThreeYearsOrFine ↔
      (evalArt313EvaluationAndLeniency.expected cf).conviction = .established ∧
      evalArt313EspeciallySeriousPlot.expected cf.especiallySeriousPlot = .negated) := by
  refine ⟨?_, ?_⟩
  · rcases f with ⟨circ, u1, u2, u3⟩
    cases circ with
    | none => simp [evalArt313EspeciallySeriousPlot]
    | some c => cases c <;> cases u1 <;> cases u2 <;> cases u3 <;> decide
  · simp only [evalArt313EvaluationAndLeniency]
    generalize hes : evalArt313EspeciallySeriousPlot.expected cf.especiallySeriousPlot = es
    generalize hconv :
      ((evalArt313QualifyingTitleAndObligor.expected cf.scope).and
        ((((evalArt313ExecutionAbility.expected cf.postJudgmentAbility).and
            cf.refusesPostJudgmentExecution).and
            ((evalArt313SeriousPlot.expected cf.seriousPlot).or es)).or
          ((evalArt313PreJudgmentConcealment.expected cf.preJudgmentConcealment).and cf.art6FindingAdopted))).and
        cf.remarkablyMinorAndLowHarm.not = conv
    cases conv <;> cases es <;> decide

/-- 定理19：法释〔2024〕13号第8条案外人共犯四要件合取充要等价式。 -/
theorem art313OutsiderAccomplice_art8_iff (f : Art313OutsiderFacts) :
    evalArt313OutsiderAccomplice.expected f = .established ↔
      f.knowsObligorAbleAndRefusesExecution = .established ∧
      f.colludesWithObligor = .established ∧
      f.assistsConcealingOrTransferringProperty = .established ∧
      f.causesFullOrPartialInabilityToExecute = .established := by
  simp only [evalArt313OutsiderAccomplice, FactStatus.and_eq_established_iff, and_assoc]

/-- 定理20：法释〔2024〕13号第10条六类涉民生支付裁判（赡养费、扶养费、抚养费、抚恤金、医疗费用、劳动报酬）必从重处罚充要等价式。 -/
theorem art313LivelihoodMandatoryHeavy_art10_iff (cf : Art313CaseFacts) :
    (evalArt313EvaluationAndLeniency.expected cf).mandatoryHeavyPunishment = .established ↔
      (evalArt313EvaluationAndLeniency.expected cf).conviction = .established ∧
      cf.livelihoodTarget.isSome = true := by
  simp only [evalArt313EvaluationAndLeniency]
  generalize hl : cf.livelihoodTarget.isSome = lv
  generalize hconv :
    ((evalArt313QualifyingTitleAndObligor.expected cf.scope).and
      ((((evalArt313ExecutionAbility.expected cf.postJudgmentAbility).and
          cf.refusesPostJudgmentExecution).and
          ((evalArt313SeriousPlot.expected cf.seriousPlot).or
            (evalArt313EspeciallySeriousPlot.expected cf.especiallySeriousPlot))).or
        ((evalArt313PreJudgmentConcealment.expected cf.preJudgmentConcealment).and cf.art6FindingAdopted))).and
      cf.remarkablyMinorAndLowHarm.not = conv
  cases conv <;> cases lv <;> decide

/-- 定理21：法释〔2024〕13号第11条“显著轻微出罪、公诉前履行不起诉、一审宣判前履行从轻或免罚、宣判后履行门禁关闭”三阶充要与阶段不对称定理。 -/
theorem art313StageLeniencyAndExemption_art11_iff (cf : Art313CaseFacts) :
    (cf.remarkablyMinorAndLowHarm = .established →
      (evalArt313EvaluationAndLeniency.expected cf).conviction = .negated) ∧
    ((evalArt313EvaluationAndLeniency.expected cf).canDeclineProsecution = .established ↔
      cf.performanceStage = .beforePublicProsecution ∧
      (evalArt313EvaluationAndLeniency.expected cf).conviction = .established ∧
      cf.performedFullOrPartialObligation = .established ∧
      cf.minorCriminalCircumstances = .established ∧
      evalArt313EspeciallySeriousPlot.expected cf.especiallySeriousPlot = .negated) ∧
    ((evalArt313EvaluationAndLeniency.expected cf).canMitigateOrExemptPunishment = .established ↔
      (cf.performanceStage = .beforePublicProsecution ∨
       cf.performanceStage = .afterProsecutionBeforeFirstInstancePronouncement) ∧
      (evalArt313EvaluationAndLeniency.expected cf).conviction = .established ∧
      cf.performedFullOrPartialObligation = .established ∧
      cf.minorCriminalCircumstances = .established ∧
      evalArt313EspeciallySeriousPlot.expected cf.especiallySeriousPlot = .negated) := by
  refine ⟨?_, ?_⟩
  · intro hm
    simp only [evalArt313EvaluationAndLeniency, hm]
    generalize hpre :
      (evalArt313QualifyingTitleAndObligor.expected cf.scope).and
        ((((evalArt313ExecutionAbility.expected cf.postJudgmentAbility).and
            cf.refusesPostJudgmentExecution).and
            ((evalArt313SeriousPlot.expected cf.seriousPlot).or
              (evalArt313EspeciallySeriousPlot.expected cf.especiallySeriousPlot))).or
          ((evalArt313PreJudgmentConcealment.expected cf.preJudgmentConcealment).and cf.art6FindingAdopted)) = pre
    cases pre <;> decide
  · simp only [evalArt313EvaluationAndLeniency]
    generalize hes : evalArt313EspeciallySeriousPlot.expected cf.especiallySeriousPlot = es
    generalize hconv :
      ((evalArt313QualifyingTitleAndObligor.expected cf.scope).and
        ((((evalArt313ExecutionAbility.expected cf.postJudgmentAbility).and
            cf.refusesPostJudgmentExecution).and
            ((evalArt313SeriousPlot.expected cf.seriousPlot).or es)).or
          ((evalArt313PreJudgmentConcealment.expected cf.preJudgmentConcealment).and cf.art6FindingAdopted))).and
        cf.remarkablyMinorAndLowHarm.not = conv
    generalize hst : cf.performanceStage = st
    generalize hp : cf.performedFullOrPartialObligation = p
    generalize hmc : cf.minorCriminalCircumstances = mc
    cases conv <;> cases es <;> cases st <;> cases p <;> cases mc <;> decide

/-- 定理22：法释〔2024〕13号第9条与《刑法》第277、307条之一、314条想象竞合择一重罪及虚假诉讼逃债从重处罚充要与实例定理。 -/
theorem art313ConcurrenceRouting_art9_iff (f : Art313ConcurrenceFacts) :
    ((evalArt313ConcurrenceRouting.expected f).selectedOffence = f.otherOffence ↔
      f.otherOffence = .art313RefusingExecution ∨
      (f.art313Tier = .seriousUpToThreeYearsOrFine ∧
       (f.otherScenario = .art313EspeciallySeriousTier2 ∨
        f.otherScenario = .art277Para5AssaultPoliceSevereWeaponOrVehicle ∨
        f.otherScenario = .art307AFalseLitigationSerious))) ∧
    ((evalArt313ConcurrenceRouting.expected f).mandatoryHeavyPunishmentUnderArt307APara3 = true ↔
      f.otherOffence = .art307AFalseLitigation ∧ f.evadesLawfulDebtViaFalseLitigation = true) ∧
    -- 第313条“情节特别严重”（84个月）与第314条非法处置查封扣押冻结财产罪（36个月）或第277条第1款妨害公务罪（36个月）竞合时，定第313条
    (evalArt313ConcurrenceRouting.expected
      { art313Tier := .especiallySeriousThreeToSevenYears
        otherOffence := .art314IllegalDisposalOfSealedProperty
        otherScenario := .art314IllegalDisposalSingleTier
        evadesLawfulDebtViaFalseLitigation := false }).selectedOffence = .art313RefusingExecution ∧
    -- 第313条第一档（36个月）与持枪／管制刀具／驾车撞击袭警（第277条第5款后段，84个月）竞合时，择重定袭警罪
    (evalArt313ConcurrenceRouting.expected
      { art313Tier := .seriousUpToThreeYearsOrFine
        otherOffence := .art277AssaultingPolice
        otherScenario := .art277Para5AssaultPoliceSevereWeaponOrVehicle
        evadesLawfulDebtViaFalseLitigation := false }).selectedOffence = .art277AssaultingPolice := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · rcases f with ⟨t, off, sc, ev⟩
    cases t <;> cases off <;> cases sc <;> cases ev <;> decide
  · rcases f with ⟨t, off, sc, ev⟩
    cases t <;> cases off <;> cases sc <;> cases ev <;> decide

/-- 定理23：第313条第2款结合法释〔2024〕13号第1条第2款单位拒不执行判决、裁定罪双罚制充要等价式。 -/
theorem art313UnitDualPunishment_iff (f : Art313UnitFacts) :
    ((evalArt313UnitLiability.expected f).unitFineApplicable = .established ↔
      f.obligorUnitCase.scope.subjectKind = .unitSubject ∧
      (evalArt313EvaluationAndLeniency.expected f.obligorUnitCase).conviction = .established) ∧
    ((evalArt313UnitLiability.expected f).responsiblePersonnelPunishedUnderPara1 = .established ↔
      f.obligorUnitCase.scope.subjectKind = .unitSubject ∧
      (evalArt313EvaluationAndLeniency.expected f.obligorUnitCase).conviction = .established ∧
      f.hasDirectlyResponsiblePersonnel = .established) ∧
    (f.obligorUnitCase.scope.subjectKind = .naturalPerson →
      (evalArt313UnitLiability.expected f).unitFineApplicable = .negated) := by
  simp only [evalArt313UnitLiability]
  generalize hb : (evalArt313EvaluationAndLeniency.expected f.obligorUnitCase).conviction = bc
  generalize hsk : f.obligorUnitCase.scope.subjectKind = sk
  generalize hp : f.hasDirectlyResponsiblePersonnel = p
  cases sk <;> cases p <;> cases bc <;> decide

/-- 定理24：法释〔2024〕13号第14条申请执行人刑事自诉立案双要件合取及判决宣告前自行和解／撤回自诉充要等价式。 -/
theorem art313PrivateProsecution_art14_iff (f : Art313PrivateProsecutionFacts) :
    ((evalArt313PrivateProsecution.expected f).eligibleForPrivateProsecutionFiling = .established ↔
      f.hasEvidenceRefusalInfringedPersonalOrPropertyRights = .established ∧
      f.oughtToPursueCriminalLiability = .established ∧
      f.applicantPreviouslyFiledComplaint = .established ∧
      f.policeOrProcuratorateDeclinedCriminalPursuit = .established ∧
      f.meetsCrimProcArt210Item3 = .established) ∧
    ((evalArt313PrivateProsecution.expected f).maySettleOrWithdrawPrivateProsecution = .established ↔
      (evalArt313PrivateProsecution.expected f).eligibleForPrivateProsecutionFiling = .established ∧
      f.beforeJudgmentPronouncement = .established) := by
  rcases f with ⟨e1, e2, e3, e4, e5, e6⟩
  cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> cases e5 <;> cases e6 <;> decide

/-! ## 三、编译期独立分支见证与法源条号锚点核验 -/

-- 锁定第312条与第313条关键三值未决（undetermined）失败关闭行为与独立分支见证，消灭全部变异盲区。
example :
    let base312 : Art312Facts := {
      upstream := {
        upstreamFactVerified := .established
        upstreamConvictedByCourt := .negated
        nonConvictionReason := some .offenderNotYetApprehended
      }
      mensReaAndConduct := {
        actualKnow := .negated
        shouldKnow := .established
        objectKind := some .proceedsIncome
        conductMode := some .otherConcealmentMethod
        otherMethodSufficient := .established
      }
      reachesComprehensiveConvictionStandard := .established
      seriousPlot := {
        upstreamTrack := .ordinaryStandardCrime
        concealedAmountFen := 60_000_000
        causedLossFen := 0
        repeatedConcealmentActs := .undetermined
        knowingSpecificFacilityOrFund := .negated
        specificTarget := none
        refuseCooperationPreventingRecovery := .negated
        otherSeriousCircumstances := .negated
        sentencingBalancedWithUpstream := .established
      }
    }
    -- 加重情节未决时：定罪成立但刑档返回 none 失败关闭
    art312Evaluation.expected base312 = { conviction := .established, tier := none } ∧
    -- 每一项非损失加重情节均可独立触发50万元升档
    (art312Evaluation.expected
      { base312 with seriousPlot :=
          { base312.seriousPlot with
              repeatedConcealmentActs := .negated
              knowingSpecificFacilityOrFund := .established
              specificTarget := some .socialInsuranceFund } }).tier =
      some .seriousThreeToSevenYears ∧
    (art312Evaluation.expected
      { base312 with seriousPlot :=
          { base312.seriousPlot with
              repeatedConcealmentActs := .negated
              refuseCooperationPreventingRecovery := .established } }).tier =
      some .seriousThreeToSevenYears ∧
    (art312Evaluation.expected
      { base312 with seriousPlot :=
          { base312.seriousPlot with
              repeatedConcealmentActs := .negated
              otherSeriousCircumstances := .established } }).tier =
      some .seriousThreeToSevenYears ∧
    -- 不构成第312条基础犯罪且无其他涉赃犯罪时，罪名分流返回 none
    evalArt312ChargeRouting.expected
      { commitsTheftRobberyFraudOrSnatchingOnProceeds := false
        priorConspiracyWithUpstreamOffender := false
        concealsArt191SevenPredicateSourceAndNature := false
        harborsOrTransfersArt349DrugProceeds := false
        constitutesArt312BaseCrime := false
        concurrentOtherCrimeHasHeavierPenalty := true } = none := by
  decide

-- 通常路径明确不成立时，逐项检验第6条条件、采纳与显著轻微排除事由。
example (f : Art313CaseFacts)
    (hs : evalArt313QualifyingTitleAndObligor.expected f.scope = .established)
    (ha : evalArt313ExecutionAbility.expected f.postJudgmentAbility = .negated) :
    (evalArt313EvaluationAndLeniency.expected f).conviction =
      ((evalArt313PreJudgmentConcealment.expected f.preJudgmentConcealment).and
        f.art6FindingAdopted).and f.remarkablyMinorAndLowHarm.not := by
  simp only [evalArt313EvaluationAndLeniency, hs, ha]
  cases f.refusesPostJudgmentExecution <;>
    cases evalArt313PreJudgmentConcealment.expected f.preJudgmentConcealment <;>
    cases f.art6FindingAdopted <;> rfl

-- 第4条各项的结果不可互换。通常路径独立成立时，特别严重的结果只影响选档和从宽。
example :
    let assess := evalArt313EvaluationAndLeniency.expected
    let f : Art313CaseFacts :=
      ⟨⟨some .personSubjectToExecution, .naturalPerson, some .directCourtJudgmentOrOrder,
        .established, .established, .established⟩,
       ⟨true, 101, 100, false, .negated⟩, .established,
       ⟨some .refuseOrFalsePropertyReportOrViolateConsumptionBanAfterMeasures,
        .established, .negated, .negated, .negated, .negated, .negated⟩,
       ⟨.established, .established, .established, .established, .established, .established⟩,
       .undetermined, ⟨none, .negated, .negated, .negated⟩, .negated, some .laborRemuneration,
       .beforePublicProsecution, .established, .established⟩
    let check := fun (plot : FactStatus → Art313EspeciallySeriousFacts) =>
      let g := fun x => assess { f with especiallySeriousPlot := plot x }
      -- 排除第3条和第6条后，只有本项能支持入罪。
      let alone := fun x => assess { f with
        art6FindingAdopted := .negated
        seriousPlot := { f.seriousPlot with priorFineOrDetentionMeasureTaken := .negated }
        especiallySeriousPlot := plot x }
      alone .negated = ⟨.negated, none, .negated, .negated, .negated⟩ ∧
      alone .undetermined = ⟨.undetermined, none, .undetermined, .undetermined, .undetermined⟩ ∧
      alone .established = ⟨.established, some .especiallySeriousThreeToSevenYears,
        .established, .negated, .negated⟩ ∧
      g .negated = ⟨.established, some .seriousUpToThreeYearsOrFine, .established,
        .established, .established⟩ ∧
      g .undetermined = ⟨.established, none, .established, .undetermined, .undetermined⟩ ∧
      g .established = ⟨.established, some .especiallySeriousThreeToSevenYears, .established,
        .negated, .negated⟩
    check (fun x => ⟨some .falseLitigationArbitrationOrNotarizationObstructingExecution,
      x, .negated, .negated⟩) ∧
    check (fun x => ⟨some .crowdStormingExecutionSite, .negated, x, .negated⟩) ∧
    check (fun x => ⟨some .violentPersonalAttackOnExecutionPersonnel, .negated, x, .negated⟩) ∧
    check (fun x => ⟨some .causingApplicantSuicideSelfHarmOrOtherSevereConsequences,
      .negated, .negated, x⟩) ∧
    (assess { f with art6FindingAdopted := .negated }).conviction = .established ∧
    (assess { f with art6FindingAdopted := .negated, seriousPlot :=
      { f.seriousPlot with priorFineOrDetentionMeasureTaken := .negated } }).conviction = .negated := by
  decide

example :
    let base313 : Art313CaseFacts := {
      scope := {
        obligorRole := some .personSubjectToExecution
        subjectKind := .unitSubject
        titleKind := some .courtOrderEnforcingArbitralAward
        issuedByPeoplesCourtAccordingToLaw := .established
        hasExecutableContent := .established
        hasTakenLegalEffect := .established
      }
      postJudgmentAbility := {
        involvesPropertyPaymentObligation := false
        grossAvailablePropertyFen := 0
        obligorAndDependentsNecessaryLivingFen := 100_000
        involvesSpecificActObligation := false
        canPerformSpecificActFullOrPartial := .negated
      }
      refusesPostJudgmentExecution := .negated
      seriousPlot := {
        circumstance := none
        priorFineOrDetentionMeasureTaken := .negated
        causesFullInabilityToExecuteAfterCourtMeasures := .negated
        causesPartialInabilityToExecuteAfterCourtMeasures := .negated
        causesExecutionWorkUnableToProceed := .negated
        egregiousCircumstances := .negated
        causesMinorInjuryOrSeverelyAffectsVictimLife := .negated
      }
      preJudgmentConcealment := {
        forPurposeOfEvadingExecution := .established
        afterDefendantReceivedResponseNoticeOrLitigationStarted := .established
        beforeJudgmentOrOrderEffective := .established
        concealedOrTransferredProperty := .established
        verifiedTrueAfterJudgmentEffective := .established
        demandedToExecutePostEffectivenessAndRefused := .established
      }
      art6FindingAdopted := .established
      especiallySeriousPlot := {
        circumstance := none
        causesFullOrPartialInabilityToExecute := .negated
        causesExecutionWorkUnableToProceed := .negated
        causesSuicideSelfHarmOrSevereConsequence := .negated
      }
      remarkablyMinorAndLowHarm := .negated
      livelihoodTarget := some .laborRemuneration
      performanceStage := .beforePublicProsecution
      performedFullOrPartialObligation := .established
      minorCriminalCircumstances := .established
    }
    -- 第6条事实齐备且已采纳，名义财产为零。另验采纳未明、明确不采纳与生效后查证未明。
    evalArt313EvaluationAndLeniency.expected base313 =
      { conviction := .established
        tier := some .seriousUpToThreeYearsOrFine
        mandatoryHeavyPunishment := .established
        canDeclineProsecution := .established
        canMitigateOrExemptPunishment := .established } ∧
    evalArt313EvaluationAndLeniency.expected { base313 with art6FindingAdopted := .undetermined } =
      ⟨.undetermined, none, .undetermined, .undetermined, .undetermined⟩ ∧
    evalArt313EvaluationAndLeniency.expected { base313 with art6FindingAdopted := .negated } =
      ⟨.negated, none, .negated, .negated, .negated⟩ ∧
    evalArt313EvaluationAndLeniency.expected { base313 with
        preJudgmentConcealment := { base313.preJudgmentConcealment with
          verifiedTrueAfterJudgmentEffective := .undetermined } } =
      ⟨.undetermined, none, .undetermined, .undetermined, .undetermined⟩ ∧
    (evalArt313EvaluationAndLeniency.expected { base313 with
        preJudgmentConcealment := { base313.preJudgmentConcealment with
          verifiedTrueAfterJudgmentEffective := .negated } }).conviction = .negated ∧
    (evalArt313EvaluationAndLeniency.expected { base313 with
        preJudgmentConcealment := { base313.preJudgmentConcealment with
          demandedToExecutePostEffectivenessAndRefused := .undetermined } }).conviction =
      .undetermined ∧
    (evalArt313EvaluationAndLeniency.expected { base313 with
        remarkablyMinorAndLowHarm := .established }).conviction = .negated ∧
    -- 单位双罚制：有直接责任人员时返回第一档，无直接责任人员时个人刑档为 none
    evalArt313UnitLiability.expected
      { obligorUnitCase := base313, hasDirectlyResponsiblePersonnel := .established } =
      { unitFineApplicable := .established
        responsiblePersonnelPunishedUnderPara1 := .established
        responsiblePersonnelTier := some .seriousUpToThreeYearsOrFine } ∧
    evalArt313UnitLiability.expected
      { obligorUnitCase := base313, hasDirectlyResponsiblePersonnel := .negated } =
      { unitFineApplicable := .established
        responsiblePersonnelPunishedUnderPara1 := .negated
        responsiblePersonnelTier := none } ∧
    -- 锁定全部竞合场景整月上限值
    art313ConcurrentCeilingMonths.expected .art313SeriousTier1 = 36 ∧
    art313ConcurrentCeilingMonths.expected .art313EspeciallySeriousTier2 = 84 ∧
    art313ConcurrentCeilingMonths.expected .art314IllegalDisposalSingleTier = 36 ∧
    art313ConcurrentCeilingMonths.expected .art277Para1ObstructionSingleTier = 36 ∧
    art313ConcurrentCeilingMonths.expected .art277Para5AssaultPoliceBasic = 36 ∧
    art313ConcurrentCeilingMonths.expected .art277Para5AssaultPoliceSevereWeaponOrVehicle = 84 ∧
    art313ConcurrentCeilingMonths.expected .art307AFalseLitigationBasic = 36 ∧
    art313ConcurrentCeilingMonths.expected .art307AFalseLitigationSerious = 84 := by
  decide

-- 锁定第312条单位犯罪直接责任人员刑档在真实单位犯罪、盗用名义自然人犯罪及无罪场景下的完整分支。
example :
    let okCase : Art312Facts := {
      upstream := {
        upstreamFactVerified := .established
        upstreamConvictedByCourt := .established
        nonConvictionReason := none
      }
      mensReaAndConduct := {
        actualKnow := .established
        shouldKnow := .negated
        objectKind := some .criminalProceeds
        conductMode := some .sellingAsAgent
        otherMethodSufficient := .negated
      }
      reachesComprehensiveConvictionStandard := .established
      seriousPlot := {
        upstreamTrack := .ordinaryStandardCrime
        concealedAmountFen := 10_000_000
        causedLossFen := 0
        repeatedConcealmentActs := .negated
        knowingSpecificFacilityOrFund := .negated
        specificTarget := none
        refuseCooperationPreventingRecovery := .negated
        otherSeriousCircumstances := .negated
        sentencingBalancedWithUpstream := .established
      }
    }
    (evalArt312UnitLiability.expected
      { committedInUnitName := .established
        authorizedUnitCollectiveOrRepresentativeWill := .established
        usurpedUnitName := .negated
        illegalGainsDividedPrivatelyByIndividuals := .negated
        naturalPersonEquivalentCase := okCase }).responsiblePersonTier =
      some .basicUpToThreeYears ∧
    (evalArt312UnitLiability.expected
      { committedInUnitName := .established
        authorizedUnitCollectiveOrRepresentativeWill := .negated
        usurpedUnitName := .established
        illegalGainsDividedPrivatelyByIndividuals := .established
        naturalPersonEquivalentCase := okCase }).responsiblePersonTier =
      some .basicUpToThreeYears ∧
    (evalArt312UnitLiability.expected
      { committedInUnitName := .negated
        authorizedUnitCollectiveOrRepresentativeWill := .negated
        usurpedUnitName := .negated
        illegalGainsDividedPrivatelyByIndividuals := .negated
        naturalPersonEquivalentCase := okCase }).responsiblePersonTier = none ∧
    accumulateArt312UnpenalizedAmounts.expected
      [ { conductMode := .purchasing
          valueAtConcealmentFen := 10_000_000
          transactionPriceFen := 10_000_000
          administrativelyPenalized := false
          prosecutable := false } ] = 0 := by
  decide

-- 锁定全部42项 LegalModel 主法源与支持法源的条号及款项定位，防止任何法源条号字面量漂移。
example :
    ([withinMonthBounds.reading.source] ++ withinMonthBounds.supporting ++
     [art312ProceedsObjectKinds.reading.source] ++ art312ProceedsObjectKinds.supporting ++
     [art312StatutoryConductModes.reading.source] ++ art312StatutoryConductModes.supporting ++
     [art312OtherMethodExamples.reading.source] ++ art312OtherMethodExamples.supporting ++
     [art312MensReaModes.reading.source] ++ art312MensReaModes.supporting ++
     [evalArt312MensReaAndConduct.reading.source] ++ evalArt312MensReaAndConduct.supporting ++
     [upstreamNonConvictionReasons.reading.source] ++ upstreamNonConvictionReasons.supporting ++
     [evalArt312UpstreamPremise.reading.source] ++ evalArt312UpstreamPremise.supporting ++
     [art312Tiers.reading.source] ++ art312Tiers.supporting ++
     [art312TierPenaltyProfile.reading.source] ++ art312TierPenaltyProfile.supporting ++
     [art312SingleActValuation.reading.source] ++ art312SingleActValuation.supporting ++
     [accumulateArt312UnpenalizedAmounts.reading.source] ++ accumulateArt312UnpenalizedAmounts.supporting ++
     [art312LeniencyProngs.reading.source] ++ art312LeniencyProngs.supporting ++
     [evalArt312Art4LeniencyGate.reading.source] ++ evalArt312Art4LeniencyGate.supporting ++
     [art312SpecificFundOrFacilityKinds.reading.source] ++ art312SpecificFundOrFacilityKinds.supporting ++
     [art312SeriousPlotItems.reading.source] ++ art312SeriousPlotItems.supporting ++
     [evalArt312SeriousPlot.reading.source] ++ evalArt312SeriousPlot.supporting ++
     [art312Evaluation.reading.source] ++ art312Evaluation.supporting ++
     [art312JiDispositionRoutes.reading.source] ++ art312JiDispositionRoutes.supporting ++
     [evalArt312ChargeRouting.reading.source] ++ evalArt312ChargeRouting.supporting ++
     [proceedsCrimeStatutes.reading.source] ++ proceedsCrimeStatutes.supporting ++
     [proceedsTriadCeilingMonths.reading.source] ++ proceedsTriadCeilingMonths.supporting ++
     [evalArt312UnitLiability.reading.source] ++ evalArt312UnitLiability.supporting ++
     [art313ObligorRoles.reading.source] ++ art313ObligorRoles.supporting ++
     [art313SubjectKinds.reading.source] ++ art313SubjectKinds.supporting ++
     [art313EnforcedTitleKinds.reading.source] ++ art313EnforcedTitleKinds.supporting ++
     [evalArt313QualifyingTitleAndObligor.reading.source] ++ evalArt313QualifyingTitleAndObligor.supporting ++
     [art313Tiers.reading.source] ++ art313Tiers.supporting ++
     [art313TierPenaltyProfile.reading.source] ++ art313TierPenaltyProfile.supporting ++
     [evalArt313ExecutionAbility.reading.source] ++ evalArt313ExecutionAbility.supporting ++
     [evalArt313PreJudgmentConcealment.reading.source] ++ evalArt313PreJudgmentConcealment.supporting ++
     [art313SeriousCircumstances.reading.source] ++ art313SeriousCircumstances.supporting ++
     [evalArt313SeriousPlot.reading.source] ++ evalArt313SeriousPlot.supporting ++
     [art313EspeciallySeriousCircumstances.reading.source] ++ art313EspeciallySeriousCircumstances.supporting ++
     [evalArt313EspeciallySeriousPlot.reading.source] ++ evalArt313EspeciallySeriousPlot.supporting ++
     [evalArt313OutsiderAccomplice.reading.source] ++ evalArt313OutsiderAccomplice.supporting ++
     [art313LivelihoodObligationKinds.reading.source] ++ art313LivelihoodObligationKinds.supporting ++
     [evalArt313EvaluationAndLeniency.reading.source] ++ evalArt313EvaluationAndLeniency.supporting ++
     [art313ConcurrentOffences.reading.source] ++ art313ConcurrentOffences.supporting ++
     [art313ConcurrentCeilingMonths.reading.source] ++ art313ConcurrentCeilingMonths.supporting ++
     [evalArt313ConcurrenceRouting.reading.source] ++ evalArt313ConcurrenceRouting.supporting ++
     [evalArt313UnitLiability.reading.source] ++ evalArt313UnitLiability.supporting ++
     [evalArt313PrivateProsecution.reading.source] ++ evalArt313PrivateProsecution.supporting).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(99, "1"),
     (1, "1"), (312, "1"),
     (312, "1"),
     (1, "2"), (312, "1"),
     (2, "1"),
     (2, "1"), (1, "1"), (1, "2"), (312, "1"),
     (10, "2"), (10, "1"),
     (10, "1"), (10, "2"),
     (312, "1"),
     (312, "1"), (99, "1"),
     (6, "1"),
     (6, "2"), (6, "1"),
     (4, "1"), (4, "1.1"), (4, "1.2"), (4, "1.3"), (4, "1.4"),
     (4, "1"), (4, "1.1"), (4, "1.2"), (4, "1.3"), (4, "1.4"),
     (5, "1.2"),
     (5, "1"), (5, "1.1"), (5, "1.2"), (5, "1.3"), (5, "1.4"), (5, "1.5"),
     (5, "2"), (5, "1"), (5, "3"), (12, "1"),
     (3, "1"), (312, "1"), (10, "1"), (5, "2"),
     (9, "1"), (8, "1"), (7, "1"), (349, "3"),
     (7, "1"), (8, "1"), (9, "1"), (191, "1"), (349, "1"),
     (191, "1"), (312, "1"), (349, "1"),
     (191, "1"), (312, "1"), (349, "1"),
     (312, "2"), (11, "1"), (11, "2"),
     (1, "1"), (313, "1"),
     (1, "2"), (313, "2"),
     (2, "1"),
     (2, "1"), (1, "1"), (1, "2"), (15, "1"),
     (313, "1"),
     (313, "1"), (99, "1"),
     (5, "1"), (5, "2"),
     (6, "1"), (6, "2"),
     (3, "1"), (3, "1.1"), (3, "1.2"), (3, "1.3"), (3, "1.4"), (3, "1.5"),
     (3, "1.6"), (3, "1.7"), (3, "1.8"), (3, "1.9"), (3, "1.10"),
     (3, "1"), (3, "1.1"), (3, "1.2"), (3, "1.3"), (3, "1.4"), (3, "1.5"),
     (3, "1.6"), (3, "1.7"), (3, "1.8"), (3, "1.9"), (3, "1.10"),
     (7, "1"), (12, "1"), (13, "1"),
     (4, "1"), (4, "1.1"), (4, "1.2"), (4, "1.3"), (4, "1.4"), (4, "1.5"),
     (4, "1"), (4, "1.1"), (4, "1.2"), (4, "1.3"), (4, "1.4"), (4, "1.5"),
     (8, "1"),
     (10, "1"),
     (11, "1"), (313, "1"), (1, "1"), (6, "1"), (10, "1"), (16, "1"),
     (9, "1"), (4, "1.1"), (.inserted 307 1, "1"), (.inserted 307 1, "3"),
     (314, "1"), (313, "1"), (277, "1"), (277, "5"), (.inserted 307 1, "1"),
     (9, "1"), (.inserted 307 1, "3"), (314, "1"),
     (313, "2"), (1, "2"), (313, "1"),
     (14, "1"), (14, "1.1"), (14, "1.2"), (14, "2")] := by
  decide


@[legal_model] def art312UpstreamThresholdTracks :
    LegalModel (List Art312UpstreamThresholdTrack) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 5, "2"⟩,
        "上游犯罪为前款规定以外的其他犯罪，掩饰、隐瞒犯罪所得及其收益的数额达到五十万元以上，且具有前款规定第（一）（二）（三）（五）项情形之一，或者造成损失二十五万元以上的，可以认定为刑法第三百一十二条第一款规定的“情节严重”。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 5, "1"⟩,
        "上游犯罪为非法采矿罪等定罪量刑数额标准相对较高的犯罪，掩饰、隐瞒犯罪所得及其收益的数额达到五百万元以上，且具有下列情形之一的，可以认定为刑法第三百一十二条第一款规定的“情节严重”："⟩,
        .authoritativeInterpretation, "第5条第1款非法采矿罪等高数额标准上游犯罪赛道。"⟩]
     methods := [.literal]
     conclusion := "2025年解释第5条第1款与第2款按上游犯罪是否为非法采矿罪等高数额标准犯罪划分两类升档赛道。"
     scopeNote := "仅划分第5条第1款与第2款两类上游犯罪数额赛道。" },
   [.highAmountStandardCrime, .ordinaryStandardCrime]⟩

@[legal_model] def art312UpstreamThresholdTrackTerms :
    LegalModel.EnumerationMapping art312UpstreamThresholdTracks :=
  { entries := [
      ("非法采矿罪", [.highAmountStandardCrime]),
      ("前款规定以外的其他犯罪", [.ordinaryStandardCrime])] }

@[legal_model] def art312ChargeRoutes : LegalModel (List Art312ChargeRoute) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_concealment"
        "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
        "2025-08-26", 9, "1"⟩,
        "明知是犯罪所得及其收益而予以掩饰、隐瞒，构成掩饰、隐瞒犯罪所得、犯罪所得收益罪，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。"⟩
     supporting := [
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 8, "1"⟩,
        "对犯罪所得及其收益实施盗窃、抢劫、诈骗、抢夺等行为，构成犯罪的，分别以盗窃、抢劫、诈骗、抢夺等犯罪定罪处罚。"⟩,
        .authoritativeInterpretation, "第8条直接针对犯罪所得实施侵财犯罪按各该侵财罪定罪。"⟩,
       ⟨⟨⟨.pending "fashi_2025_concealment"
          "最高人民法院、最高人民检察院关于办理掩饰、隐瞒犯罪所得、犯罪所得收益刑事案件适用法律若干问题的解释",
          "2025-08-26", 7, "1"⟩,
        "事前与盗窃、抢劫、诈骗、抢夺等行为人通谋，掩饰、隐瞒犯罪所得及其收益，构成犯罪的，分别以盗窃、抢劫、诈骗、抢夺等犯罪的共犯论处。"⟩,
        .authoritativeInterpretation, "第7条事前通谋按上游犯罪共犯论处。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 191 "1"
        "为掩饰、隐瞒毒品犯罪、黑社会性质的组织犯罪、恐怖活动犯罪、走私犯罪、贪污贿赂犯罪、破坏金融管理秩序犯罪、金融诈骗犯罪的所得及其产生的收益的来源和性质，有下列行为之一的，没收实施以上犯罪的所得及其产生的收益，处五年以下有期徒刑或者拘役，并处或者单处罚金；情节严重的，处五年以上十年以下有期徒刑，并处罚金：",
        .relatedProvision, "第191条洗钱罪特别法分流。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 349 "1"
        "包庇走私、贩卖、运输、制造毒品的犯罪分子的，为犯罪分子窝藏、转移、隐瞒毒品或者犯罪所得的财物的，处三年以下有期徒刑、拘役或者管制；情节严重的，处三年以上十年以下有期徒刑。",
        .relatedProvision, "第349条第1款毒赃犯罪特别规定分流。"⟩]
     methods := [.literal, .systematic]
     conclusion := "联读2025年解释第7至9条与刑法第191、349、312条，形成六类涉犯罪所得罪名分流结果。"
     scopeNote := "仅列举六类罪名分流目标。" },
   [.directPredatoryCrimeOnProceeds, .upstreamCrimeJointAccomplice,
    .art191MoneyLaundering, .art349DrugProceedsHarboring,
    .otherHeavierConcurrentCrime, .art312ConcealmentOfProceeds]⟩

@[legal_model] def art312ChargeRouteTerms :
    LegalModel.EnumerationMapping art312ChargeRoutes :=
  { entries := [
      ("盗窃、抢劫、诈骗、抢夺", [.directPredatoryCrimeOnProceeds]),
      ("共犯论处", [.upstreamCrimeJointAccomplice]),
      ("同时构成其他犯罪的", [.art191MoneyLaundering, .art349DrugProceedsHarboring, .otherHeavierConcurrentCrime]),
      ("掩饰、隐瞒犯罪所得、犯罪所得收益罪", [.art312ConcealmentOfProceeds])] }

@[legal_model] def art313PerformanceStages : LegalModel (List Art313PerformanceStage) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_13"
        "最高人民法院、最高人民检察院关于办理拒不执行判决、裁定刑事案件适用法律若干问题的解释",
        "2024-12-01", 11, "1"⟩,
        "实施刑法第三百一十三条规定的拒不执行判决、裁定行为，情节显著轻微危害不大的，不认为是犯罪；在提起公诉前，履行全部或者部分执行义务，犯罪情节轻微的，可以依法不起诉。在一审宣告判决前，履行全部或者部分执行义务，犯罪情节轻微的，可以依法从轻或者免除处罚。"⟩
     methods := [.literal]
     conclusion := "法释〔2024〕13号第11条按未履行、提起公诉前履行、提起公诉后一审宣判前履行及一审宣判后划分履行阶段。"
     scopeNote := "仅划分第11条分阶段从宽的诉讼时点。" },
   [.noPerformance, .beforePublicProsecution,
    .afterProsecutionBeforeFirstInstancePronouncement, .afterFirstInstancePronouncement]⟩

@[legal_model] def art313PerformanceStageTerms :
    LegalModel.EnumerationMapping art313PerformanceStages :=
  { entries := [
      ("拒不执行判决、裁定行为", [.noPerformance]),
      ("在提起公诉前", [.beforePublicProsecution]),
      ("在一审宣告判决前", [.afterProsecutionBeforeFirstInstancePronouncement, .afterFirstInstancePronouncement])] }

@[legal_model] def art313ConcurrentScenarios : LegalModel (List Art313ConcurrentScenario) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 314 "1"
        "隐藏、转移、变卖、故意毁损已被司法机关查封、扣押、冻结的财产，情节严重的，处三年以下有期徒刑、拘役或者罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 313 "1"
        "对人民法院的判决、裁定有能力执行而拒不执行，情节严重的，处三年以下有期徒刑、拘役或者罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。",
        .relatedProvision, "第313条第1款两档最高刑分别为36个月与84个月。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 277 "1"
        "以暴力、威胁方法阻碍国家机关工作人员依法执行职务的，处三年以下有期徒刑、拘役、管制或者罚金。",
        .relatedProvision, "第277条第1款妨害公务罪最高刑36个月。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 277 "5"
        "暴力袭击正在依法执行职务的人民警察的，处三年以下有期徒刑、拘役或者管制；使用枪支、管制刀具，或者以驾驶机动车撞击等手段，严重危及其人身安全的，处三年以上七年以下有期徒刑。",
        .relatedProvision, "第277条第5款袭警罪两档最高刑分别为36个月与84个月。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 307 1) "1"
        "以捏造的事实提起民事诉讼，妨害司法秩序或者严重侵害他人合法权益的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。",
        .relatedProvision, "第307条之一第1款虚假诉讼罪两档最高刑分别为36个月与84个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "汇总刑法第313、314、277条第1款与第5款及第307条之一各竞合档位以供法定最高刑比较。"
     scopeNote := "仅列举八类竞合档位场景。" },
   [.art313SeriousTier1, .art313EspeciallySeriousTier2,
    .art314IllegalDisposalSingleTier, .art277Para1ObstructionSingleTier,
    .art277Para5AssaultPoliceBasic, .art277Para5AssaultPoliceSevereWeaponOrVehicle,
    .art307AFalseLitigationBasic, .art307AFalseLitigationSerious]⟩

@[legal_model] def art313ConcurrentScenarioTerms :
    LegalModel.EnumerationMapping art313ConcurrentScenarios :=
  { entries := [
      ("有能力执行而拒不执行", [.art313SeriousTier1]),
      ("情节特别严重的", [.art313EspeciallySeriousTier2]),
      ("已被司法机关查封", [.art314IllegalDisposalSingleTier]),
      ("阻碍国家机关工作人员", [.art277Para1ObstructionSingleTier]),
      ("暴力袭击正在依法执行职务", [.art277Para5AssaultPoliceBasic]),
      ("使用枪支、管制刀具", [.art277Para5AssaultPoliceSevereWeaponOrVehicle]),
      ("以捏造的事实提起民事诉讼", [.art307AFalseLitigationBasic]),
      ("妨害司法秩序", [.art307AFalseLitigationSerious])] }

end CnLaw.Semantics.Criminal.GeneralProvisions.ProceedsConcealmentAndJudgmentDefiance
