import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Administrative.AdministrativePenalty.Limitation
import CnLaw.Semantics.Shared.StatutoryTimePeriodBridge

/-!
# 《行政处罚法》第 36 条追责期限的精确公历与三态事实入口

旧模块 `CnLaw.Semantics.AdministrativePenaltyLimitation` 保留原有公开签名，但第 36 条采用
730/1825 个整日的平年近似，并把“发现日不晚于发生日”（含同日发现与非法时序倒置）统一
返回 `none`。本模块不改动旧接口，新增精确入口：

- 依据 `CnLaw.Kernel.TimePeriod` 按公历二年/五年计算期限，固定 `.noRollover`：第 36 条本身
  没有节假日顺延规定；第 85 条的工作日规则只列举“二日”“三日”“五日”“七日”，不能直接套用到
  二年/五年追责期限。
- 第 36 条第 1 款五年档拆分为“涉及公民生命健康安全、金融安全”（二选一或并列）与“有危害
  后果”两项独立事实，使用强 Kleene `FactStatus.or` / `FactStatus.and`，待核事实不静默降格。
- 一般二年、一般五年、连续/继续状态、发现日、法律另有规定、缺失日期、未终了状态分别处理。
- 起算日是否计入存在合法解释分歧：本条只说“从违法行为发生之日起计算”，没有明文排除起算日；
  民事期间首日不计入规则能否类推适用于行政处罚追责期限，亦未见有权解释明确。本入口不设默认
  起算规则，要求调用方显式传入 `StartRule`，并以 `Interpretation.Candidate` 与 `DisagreeOn`
  登记两条候选解释在边界日上的实质分歧。
- 结果区分确定结论（在期限内、不再给予处罚、本条不适用）与未知原因；非法日期、时序倒置、
  事实缺失或未核实均保持未知，不冒判“不适用”。
- 本模块导入旧模块与 `Shared.StatutoryTimePeriodBridge` 以保留同条既有接口可达性，但精确
  判定不调用共享桥接中“默认排除起算日 + 单布尔领域要件”的近似口径。
-/

namespace CnLaw.Semantics.AdministrativePenaltyLimitationExact

open CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.Organization
open CnLaw.TimePeriod
open CnLaw.Semantics.AdministrativePenaltyLimitation

/-! ## 1. 事实、结论与未知原因类型 -/

/-- 违法行为状态：普通违法行为、有连续或者继续状态、或状态尚未核实。 -/
@[legal_auxiliary "事实状态辅助枚举：区分普通、连续/继续及未核实状态，不直接对应法条列举。"]
inductive ConductStatus where
  | ordinary
  | continuous
  | undetermined
  deriving DecidableEq, Repr

/-- 第 36 条追责期限档次。 -/
@[legal_auxiliary "纯期限档次辅助枚举：表示二年档与五年档。"]
inductive LimitationTier where
  | twoYears
  | fiveYears
  deriving DecidableEq, Repr

/-- 第 36 条项下的三类确定结论。`notApplicableUnderArticle36` 表示法律另有规定时本条期间不适用，
不表示已经按其他规范得出结论。 -/
@[legal_auxiliary "结论分类辅助枚举：区分期限内、不再处罚与本条不适用。"]
inductive LimitationStatus where
  | withinPeriod
  | timeBarred
  | notApplicableUnderArticle36
  deriving DecidableEq, Repr

/-- 未知原因：非法日期、时序倒置、缺失日期、未核实状态、法律另有规定未核实、
五年档特别要件未核实。 -/
@[legal_auxiliary "未知原因辅助枚举：区分非法日期、时序、缺失日期与未核实事实。"]
inductive LimitationUnknownReason where
  | invalidDate
  | chronologyViolation
  | missingOccurrenceDate
  | missingDiscoveryDate
  | missingEndDate
  | unverifiedConductStatus
  | unverifiedOtherLaw
  | unverifiedTierCondition
  deriving DecidableEq, Repr

/-- 第 36 条追责期限判定结果。 -/
@[legal_auxiliary "判定结果辅助枚举：包装确定结论或未知原因。"]
inductive LimitationDecision where
  | decided (status : LimitationStatus)
  | unknown (reason : LimitationUnknownReason)
  deriving DecidableEq, Repr

/-- 第 36 条追责期限事实。日期均为可选公历日；缺失或非法均不默认为及时。
`ongoingAtDiscovery` 仅在连续/继续状态且终了日缺失时使用。 -/
@[legal_model] structure LimitationFacts where
  otherLawProvides : FactStatus
  lifeHealthSafety : FactStatus
  financialSecurity : FactStatus
  harmfulConsequence : FactStatus
  conductStatus : ConductStatus
  occurrenceDate : Option Ymd
  endDate : Option Ymd
  discoveryDate : Option Ymd
  ongoingAtDiscovery : FactStatus := .undetermined
  deriving DecidableEq, Repr

/-- 第 36 条第 1 款五年档特别要件：涉及公民生命健康安全或金融安全，并且有危害后果。 -/
@[legal_auxiliary "纯事实要件合成辅助：将五年档领域要件与危害后果按强 Kleene 逻辑合取，不独立作出法律判断。"]
def specialFiveYearCondition (f : LimitationFacts) : FactStatus :=
  FactStatus.and (FactStatus.or f.lifeHealthSafety f.financialSecurity) f.harmfulConsequence

/-- 纯日期合法性辅助：检查可选公历日均为合法 `Ymd`。 -/
@[legal_auxiliary "纯日期合法性辅助：检查可选公历日均为合法 Ymd，不构成独立法律判断。"]
def optionYmdValid : Option Ymd → Bool
  | none => true
  | some d => d.valid

/-- 纯日期合法性辅助：三项日期均为空或合法时返回真。 -/
@[legal_auxiliary "纯日期合法性辅助：汇总三项可选公历日的合法性，不构成独立法律判断。"]
def factsDatesValid (f : LimitationFacts) : Bool :=
  optionYmdValid f.occurrenceDate && optionYmdValid f.endDate &&
    optionYmdValid f.discoveryDate

/-- 终了日早于发生日属时序倒置判定谓词：发生日与终了日均已提供时比较二者先后，
任一日期缺失时不构成倒置。普通、连续/继续与状态待核三分支共用本谓词。 -/
@[legal_auxiliary "纯时序校验辅助：发生日与终了日均存在时检查终了日不早于发生日，不构成独立法律判断。"]
def endDateInverted (f : LimitationFacts) : Bool :=
  match f.occurrenceDate, f.endDate with
  | some occ, some fin => fin.toOrdinal < occ.toOrdinal
  | _, _ => false

/-- 第 36 条两年/五年档对应的公历年份数。 -/
@[legal_auxiliary "纯期间规格辅助：把两年/五年档映射为公历年份数。"]
def tierYears : LimitationTier → Nat
  | .twoYears => 2
  | .fiveYears => 5

/-- 第 36 条两年/五年档对应的 `PeriodSpec`。 -/
@[legal_auxiliary "纯期间规格辅助：把两年/五年档映射为 TimePeriod.PeriodSpec。"]
def tierPeriodSpec (tier : LimitationTier) : PeriodSpec :=
  .years (tierYears tier)

/-- 第 36 条精确届满日：使用 `TimePeriod.computePeriodEnd`，固定 `.noRollover`；
无效起算日或计算失败时返回 `none`，由调用方保持未知。 -/
@[legal_auxiliary "纯公历期限计算辅助：调用 TimePeriod 计算二年/五年档届满日，固定不顺延。"]
def limitationDeadline (sched : DaySchedule) (anchor : Ymd) (tier : LimitationTier)
    (startRule : StartRule) : Option Ymd :=
  match computePeriodEnd anchor (tierPeriodSpec tier) startRule .noRollover sched with
  | .determined d => some d
  | .unknown _ => none

/-! ## 2. 精确期限判定 -/

/-- 锚点确定后的期限判定：先检查二年与五年上限，若发现日已落入二年内或已越过五年上限，
则无需依赖特别档事实即可确定结论；只有落在两者之间时才依赖五年档特别要件。 -/
@[legal_auxiliary "纯判定辅助：在起算锚点确定后按二年/五年上限比较发现日，不独立构成法律模型。"]
def adjudicateFromAnchor (sched : DaySchedule) (startRule : StartRule)
    (f : LimitationFacts) (anchor discovery : Ymd) : LimitationDecision :=
  match limitationDeadline sched anchor .twoYears startRule,
      limitationDeadline sched anchor .fiveYears startRule with
  | some twoYearEnd, some fiveYearEnd =>
    if discovery.toOrdinal ≤ twoYearEnd.toOrdinal then
      .decided .withinPeriod
    else if fiveYearEnd.toOrdinal < discovery.toOrdinal then
      .decided .timeBarred
    else
      match specialFiveYearCondition f with
      | .established => .decided .withinPeriod
      | .negated => .decided .timeBarred
      | .undetermined => .unknown .unverifiedTierCondition
  | _, _ => .unknown .invalidDate

/-- 《行政处罚法》第 36 条精确入口。调用方必须显式提供 `StartRule`，不得默认套用民事
起算日排除规则，也不得默认节假日顺延。 -/
@[legal_model] def evaluateAdminPenaltyLimitationExact (sched : DaySchedule)
    (startRule : StartRule) (f : LimitationFacts) : LimitationDecision :=
  match f.otherLawProvides with
  | .established => .decided .notApplicableUnderArticle36
  | .undetermined => .unknown .unverifiedOtherLaw
  | .negated =>
    if !factsDatesValid f then
      .unknown .invalidDate
    else
      match f.conductStatus with
      | .ordinary =>
        match f.occurrenceDate, f.discoveryDate with
        | none, _ => .unknown .missingOccurrenceDate
        | some _, none => .unknown .missingDiscoveryDate
        | some occ, some disc =>
          if endDateInverted f then
            .unknown .chronologyViolation
          else if disc.toOrdinal < occ.toOrdinal then
            .unknown .chronologyViolation
          else
            adjudicateFromAnchor sched startRule f occ disc
      | .continuous =>
        match f.discoveryDate with
        | none => .unknown .missingDiscoveryDate
        | some disc =>
          match f.occurrenceDate with
          | some occ =>
            if disc.toOrdinal < occ.toOrdinal then
              .unknown .chronologyViolation
            else
              match f.endDate with
              | some fin =>
                if fin.toOrdinal < occ.toOrdinal then
                  .unknown .chronologyViolation
                else if disc.toOrdinal ≤ fin.toOrdinal then
                  .decided .withinPeriod
                else
                  adjudicateFromAnchor sched startRule f fin disc
              | none =>
                if f.ongoingAtDiscovery = .established then
                  .decided .withinPeriod
                else
                  .unknown .missingEndDate
          | none =>
            match f.endDate with
            | some fin =>
              if disc.toOrdinal ≤ fin.toOrdinal then
                .decided .withinPeriod
              else
                adjudicateFromAnchor sched startRule f fin disc
            | none =>
              if f.ongoingAtDiscovery = .established then
                .decided .withinPeriod
              else
                .unknown .missingEndDate
      | .undetermined =>
        match f.discoveryDate with
        | none => .unknown .missingDiscoveryDate
        | some disc =>
          match f.occurrenceDate with
          | none => .unknown .missingOccurrenceDate
          | some occ =>
            if endDateInverted f then
              .unknown .chronologyViolation
            else if disc.toOrdinal < occ.toOrdinal then
              .unknown .chronologyViolation
            else if disc.toOrdinal = occ.toOrdinal then
              .decided .withinPeriod
            else
              .unknown .unverifiedConductStatus

/-! ## 3. 法源绑定与起算日解释分歧 -/

/-- 第 36 条法源。版本键使用修订通过日 2021-01-22；施行日为 2021-07-15。 -/
@[legal_source] def administrativePenaltyArt36Source : SourceText where
  provision := ⟨.registered "cn_04_026", "2021-01-22", ArticleId.ordinary 36, "1-2"⟩
  quotation := "违法行为在二年内未被发现的，不再给予行政处罚；涉及公民生命健康安全、金融安全且有危害后果的，上述期限延长至五年。法律另有规定的除外。前款规定的期限，从违法行为发生之日起计算；违法行为有连续或者继续状态的，从行为终了之日起计算。"

/-- 第 36 条原文词语的类型化范围：覆盖全国 Norm 快照第 36 条全部实质文字，包括
已抽取的两条记录以及快照未抽取的五年档要件、法律另有规定但书和连续/继续状态限定。 -/
@[legal_model, legal_non_action] inductive Art36ClauseTerm where
  | twoYearUndiscovered
  | noPenaltyAfterTwoYears
  | lifeHealthSafety
  | financialSafety
  | harmfulConsequence
  | fiveYearExtension
  | otherLawException
  | priorParagraphPeriod
  | occurrenceStart
  | continuousOrContinuingState
  | endStart
  deriving DecidableEq, Repr

/-- 快照第 36 条第 1 款第一句的显式词语模型。 -/
@[legal_model] def art36Record1Model : LegalModel (List Art36ClauseTerm) :=
  LegalModel.literal
    ({ provision := ⟨.registered "cn_04_026", "2021-01-22", ArticleId.ordinary 36, "1"⟩
       quotation := "违法行为在二年内未被发现的，不再给予行政处罚；" } : SourceText)
    "快照第一款第一句：二年内未被发现的法律效果是不再给予行政处罚。"
    "登记快照已抽取的二年档免除句原文词语；五年档要件与但书另由同款其余词语模型登记。"
    [.twoYearUndiscovered, .noPenaltyAfterTwoYears]

@[legal_model] def art36Record1Mapping : EnumerationMapping art36Record1Model :=
  { entries := [
      ("违法行为在二年内未被发现的", [.twoYearUndiscovered]),
      ("不再给予行政处罚", [.noPenaltyAfterTwoYears]) ] }

/-- 快照第 36 条第 1 款其余文字的显式词语模型：五年档适用情形、延长效果与法定例外。 -/
@[legal_model] def art36Paragraph1RemainderModel : LegalModel (List Art36ClauseTerm) :=
  LegalModel.literal
    ({ provision := ⟨.registered "cn_04_026", "2021-01-22", ArticleId.ordinary 36, "1"⟩
       quotation := "涉及公民生命健康安全、金融安全且有危害后果的，上述期限延长至五年。法律另有规定的除外。" } : SourceText)
    "第一款五年档：涉及公民生命健康安全、金融安全且有危害后果的，追责期限延长至五年；法律另有规定的除外。"
    "仅登记快照未抽取而原文明确出现的五年档要件、延长效果与但书词语，不替代结构化要件判断模型。"
    [.lifeHealthSafety, .financialSafety, .harmfulConsequence, .fiveYearExtension, .otherLawException]

@[legal_model] def art36Paragraph1RemainderMapping : EnumerationMapping art36Paragraph1RemainderModel :=
  { entries := [
      ("涉及公民生命健康安全", [.lifeHealthSafety]),
      ("金融安全", [.financialSafety]),
      ("且有危害后果的", [.harmfulConsequence]),
      ("上述期限延长至五年", [.fiveYearExtension]),
      ("法律另有规定的除外", [.otherLawException]) ] }

/-- 快照第 36 条第 2 款的显式词语模型。 -/
@[legal_model] def art36Record2Model : LegalModel (List Art36ClauseTerm) :=
  LegalModel.literal
    ({ provision := ⟨.registered "cn_04_026", "2021-01-22", ArticleId.ordinary 36, "2"⟩
       quotation := "前款规定的期限，从违法行为发生之日起计算；违法行为有连续或者继续状态的，从行为终了之日起计算。" } : SourceText)
    "第二款：前款期限一般从违法行为发生日起算，连续或继续状态从行为终了日起算。"
    "登记第二款全部原文词语，包括前款期限指代与连续/继续状态限定。"
    [.priorParagraphPeriod, .occurrenceStart, .continuousOrContinuingState, .endStart]

@[legal_model] def art36Record2Mapping : EnumerationMapping art36Record2Model :=
  { entries := [
      ("前款规定的期限", [.priorParagraphPeriod]),
      ("从违法行为发生之日起计算", [.occurrenceStart]),
      ("违法行为有连续或者继续状态的", [.continuousOrContinuingState]),
      ("从行为终了之日起计算", [.endStart]) ] }

/-- 第 36 条第一款已抽取记录的类型化投影：豁免规范，前提为“二年内未被发现”，
例外为“法律另有规定的除外”；与快照记录的主体、前提、例外、期间字段逐项比对。
若模型引句的年限被改成“三年”，快照引句比对即失败。 -/
@[norm_projection] def nvArt36p1Proj : EnumerationProjection art36Record1Model :=
  art36Record1Mapping.statement .exemption "行政机关"
    (decode := fun text =>
      if text == "不再给予行政处罚" then
        some [.twoYearUndiscovered, .noPenaltyAfterTwoYears]
      else none)
    (prerequisites := ["违法行为在二年内未被发现"])
    (exceptions := ["法律另有规定的除外"])
    (proceduralTiming := some "二年内")

/-- 第 36 条第二款已抽取记录的类型化投影：程序/期限规范，前提为连续或者继续状态，
起算期间取自快照记录；与快照记录的主体、前提、期间字段逐项比对。 -/
@[norm_projection] def nvArt36p2Proj : EnumerationProjection art36Record2Model :=
  art36Record2Mapping.statement .procedure "行政机关"
    (decode := fun text =>
      if text == "追究行政处罚期限从违法行为发生之日起计算；违法行为有连续或者继续状态的，从行为终了之日起计算" then
        some [.priorParagraphPeriod, .occurrenceStart, .continuousOrContinuingState, .endStart]
      else none)
    (prerequisites := ["违法行为有连续或者继续状态"])
    (proceduralTiming := some "从违法行为发生之日起；有连续或者继续状态的，从行为终了之日起")

/-- 第 36 条二年/五年期限档次到公历期间规格的独立映射。 -/
@[legal_model] def limitationTierSpecModel : LegalModel (LimitationTier → PeriodSpec) :=
  LegalModel.literal
    administrativePenaltyArt36Source
    "第 36 条追责期限分为二年档与五年档，分别对应公历二年与公历五年期间规格。"
    "仅映射期限档次到 `PeriodSpec`，不含五年档事实要件、起算日与发现日判断。"
    tierPeriodSpec

/-- 第 36 条精确模型：不隐藏起算日分歧，`StartRule` 必须由调用方显式给出。 -/
@[legal_model] def administrativePenaltyLimitationExactModel :
    LegalModel (DaySchedule → StartRule → LimitationFacts → LimitationDecision) :=
  LegalModel.literal
    administrativePenaltyArt36Source
    "在已核实的二年/五年档事实、违法行为状态、发生/终了/发现日期下，按公历二年或五年核算追责期限；法律另有规定时本条不适用；事实缺失、非法时序或待核事实未足以决定结论时保持未知。"
    "本入口不设默认起算日规则：第 36 条未明文排除起算日，民法典期间规则能否类推存在学理分歧，调用方须显式选择 `includeStartDay` 或 `excludeStartDay`。固定不顺延，不把第 85 条仅适用于二日/三日/五日/七日的工作日规则套用于二年/五年追责期限。"
    (fun sched startRule f => evaluateAdminPenaltyLimitationExact sched startRule f)
    (methods := [.literal, .systematic])
    (assumptions := [
      "起算日是否计入未由有权解释明确；本模型并列保留两种选择，不默认适用《民法典》第 201 条。",
      "第 85 条工作日规则仅列举二日、三日、五日、七日，不适用于第 36 条二年/五年期间。"])
    (externalFacts := [
      "是否存在法律另有规定；是否涉及公民生命健康安全、金融安全；是否有危害后果；",
      "违法行为状态（普通、连续/继续或未核实）；违法行为发生日、终了日、发现日及发现时是否仍在继续。"])

/-- 纯起算日比较辅助：按指定起算规则计算若干整年后的届满日，并判断发现日是否不晚于
届满日。仅用于起算日解释分歧见证，不独立作出法律判断。 -/
@[legal_auxiliary "纯起算日比较辅助：按显式起算规则比较发现日与届满日，用于候选解释分歧见证。"]
def withinYearsByRule (rule : StartRule) (years : Nat) (p : Ymd × Ymd) : Bool :=
  match rule with
  | .excludeStartDay =>
    match p.1.addYearsClamped? years with
    | some expiry => p.1.valid && p.2.valid &&
        decide (p.2.toOrdinal ≤ expiry.toOrdinal)
    | none => false
  | .includeStartDay =>
    match p.1.addYearsInclusive? years with
    | some expiry => p.1.valid && p.2.valid &&
        decide (p.2.toOrdinal ≤ expiry.toOrdinal)
    | none => false

/-- 起算日排除候选解释（对应民事期间首日不计入的类推口径）。 -/
@[legal_model] def art36StartDayExcludedCandidate : Candidate (Ymd × Ymd) where
  id := "admin_penalty_art36_2y_start_excluded"
  provisionId := "cn_04_026#art36"
  methods := [.systematic]
  basis := { kind := .statutoryText, sourceTitle := "行政处罚法第36条参照期间首日不计入口径", effectiveDate := some 20210715 }
  status := .unverified
  applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.2.toOrdinal ≥ p.1.toOrdinal
  holds := fun p => withinYearsByRule .excludeStartDay 2 p = true

/-- 起算日计入候选解释（对应“从发生之日起计算”的字面口径）。 -/
@[legal_model] def art36StartDayIncludedCandidate : Candidate (Ymd × Ymd) where
  id := "admin_penalty_art36_2y_start_included"
  provisionId := "cn_04_026#art36"
  methods := [.literal]
  basis := { kind := .statutoryText, sourceTitle := "行政处罚法第36条“从违法行为发生之日起计算”含首日字面口径", effectiveDate := some 20210715 }
  status := .unverified
  applies := fun p => p.1.valid = true ∧ p.2.valid = true ∧ p.2.toOrdinal ≥ p.1.toOrdinal
  holds := fun p => withinYearsByRule .includeStartDay 2 p = true

@[legal_model] def art36StartDayCandidatesModel :
    LegalModel (Candidate (Ymd × Ymd) × Candidate (Ymd × Ymd)) :=
  administrativePenaltyLimitationExactModel.withExpected
    (art36StartDayExcludedCandidate, art36StartDayIncludedCandidate)
    "第 36 条二年档起算日是否计入的两条候选解释并列登记；未获有权解释排除前不作默认选择。"

/-- 起算日两条候选解释的分歧见证：`2024-01-31` 发生，`2026-01-31` 发现。
排除起算日口径的届满日为 `2026-01-31`，发现及时；计入起算日口径的届满日为 `2026-01-30`，
发现已逾期。 -/
theorem art36_start_day_disagreeOn :
    DisagreeOn (fun p : Ymd × Ymd =>
        p.1.valid = true ∧ p.2.valid = true ∧ p.2.toOrdinal ≥ p.1.toOrdinal)
      art36StartDayExcludedCandidate.holds art36StartDayIncludedCandidate.holds := by
  refine ⟨(⟨2024, 1, 31⟩, ⟨2026, 1, 31⟩), ?_, ?_⟩
  · decide
  · left
    simp only [art36StartDayExcludedCandidate, art36StartDayIncludedCandidate]
    decide

/-- 候选状态锁定：排除首日候选为未核实，不属于现行可接受规则集。 -/
theorem art36_excluded_candidate_unverified :
    art36StartDayExcludedCandidate.status = .unverified := by decide

theorem art36_excluded_candidate_not_current :
    art36StartDayExcludedCandidate.isCurrent = false :=
  unverified_not_in_current _ art36_excluded_candidate_unverified

/-- 候选状态锁定：计入首日候选为未核实，不属于现行可接受规则集。 -/
theorem art36_included_candidate_unverified :
    art36StartDayIncludedCandidate.status = .unverified := by decide

theorem art36_included_candidate_not_current :
    art36StartDayIncludedCandidate.isCurrent = false :=
  unverified_not_in_current _ art36_included_candidate_unverified

/-! ## 4. 关键边界与全称刻画 -/

/-- 合法起算日的二年/五年精确届满日分别等于 `addYearsInclusive?` 或 `addYearsClamped?`。 -/
@[legal_auxiliary "纯公历期限等式辅助：仅证明期限计算辅助函数与公历加年结果的关系，不独立作出法律判断。"]
theorem limitationDeadline_twoYears_include (sched : DaySchedule) (anchor : Ymd) :
    limitationDeadline sched anchor .twoYears .includeStartDay = anchor.addYearsInclusive? 2 := by
  unfold limitationDeadline tierPeriodSpec tierYears computePeriodEnd computeRawPeriodEnd
  by_cases hv : anchor.valid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h : anchor.addMonthsInclusive? 24 <;> simp [h, Ymd.addYearsInclusive?]
  · have hvf : anchor.valid = false := by cases h : anchor.valid <;> simp_all
    simp [hvf, Ymd.addYearsInclusive?, Ymd.addMonthsInclusive?]

@[legal_auxiliary "纯公历期限等式辅助：仅证明期限计算辅助函数与公历加年结果的关系，不独立作出法律判断。"]
theorem limitationDeadline_twoYears_exclude (sched : DaySchedule) (anchor : Ymd) :
    limitationDeadline sched anchor .twoYears .excludeStartDay = anchor.addYearsClamped? 2 := by
  unfold limitationDeadline tierPeriodSpec tierYears computePeriodEnd computeRawPeriodEnd
  by_cases hv : anchor.valid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h : anchor.addYearsClamped? 2 <;> simp
  · have hvf : anchor.valid = false := by cases h : anchor.valid <;> simp_all
    simp [hvf, Ymd.addYearsClamped?]

@[legal_auxiliary "纯公历期限等式辅助：仅证明期限计算辅助函数与公历加年结果的关系，不独立作出法律判断。"]
theorem limitationDeadline_fiveYears_include (sched : DaySchedule) (anchor : Ymd) :
    limitationDeadline sched anchor .fiveYears .includeStartDay = anchor.addYearsInclusive? 5 := by
  unfold limitationDeadline tierPeriodSpec tierYears computePeriodEnd computeRawPeriodEnd
  by_cases hv : anchor.valid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h : anchor.addMonthsInclusive? 60 <;> simp [h, Ymd.addYearsInclusive?]
  · have hvf : anchor.valid = false := by cases h : anchor.valid <;> simp_all
    simp [hvf, Ymd.addYearsInclusive?, Ymd.addMonthsInclusive?]

@[legal_auxiliary "纯公历期限等式辅助：仅证明期限计算辅助函数与公历加年结果的关系，不独立作出法律判断。"]
theorem limitationDeadline_fiveYears_exclude (sched : DaySchedule) (anchor : Ymd) :
    limitationDeadline sched anchor .fiveYears .excludeStartDay = anchor.addYearsClamped? 5 := by
  unfold limitationDeadline tierPeriodSpec tierYears computePeriodEnd computeRawPeriodEnd
  by_cases hv : anchor.valid = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h : anchor.addYearsClamped? 5 <;> simp
  · have hvf : anchor.valid = false := by cases h : anchor.valid <;> simp_all
    simp [hvf, Ymd.addYearsClamped?]

/-- 合法起算日下，精确期限计算必返回某个合法届满日（不会静默失败）。 -/
@[legal_auxiliary "纯公历期限等式辅助：仅证明期限计算辅助函数与公历加年结果的关系，不独立作出法律判断。"]
theorem limitationDeadline_some_of_valid {sched : DaySchedule} {anchor : Ymd}
    {tier : LimitationTier} {rule : StartRule} (h : anchor.valid = true) :
    ∃ d, limitationDeadline sched anchor tier rule = some d := by
  cases tier <;> cases rule
  · rw [limitationDeadline_twoYears_exclude]
    unfold Ymd.addYearsClamped?
    simp [h]
  · rw [limitationDeadline_twoYears_include]
    unfold Ymd.addYearsInclusive? Ymd.addMonthsInclusive?
    simp [h]
    split <;> simp
  · rw [limitationDeadline_fiveYears_exclude]
    unfold Ymd.addYearsClamped?
    simp [h]
  · rw [limitationDeadline_fiveYears_include]
    unfold Ymd.addYearsInclusive? Ymd.addMonthsInclusive?
    simp [h]
    split <;> simp

/-- 全称刻画：法律另有规定未核实时，不论其他事实如何均保持未知。 -/
theorem evaluate_otherLaw_undetermined (sched : DaySchedule) (rule : StartRule)
    (f : LimitationFacts) (h : f.otherLawProvides = .undetermined) :
    evaluateAdminPenaltyLimitationExact sched rule f = .unknown .unverifiedOtherLaw := by
  simp [evaluateAdminPenaltyLimitationExact, h]

/-- 全称刻画：法律另有规定成立时，本条期间不适用（即使日期缺失）。 -/
theorem evaluate_otherLaw_established (sched : DaySchedule) (rule : StartRule)
    (f : LimitationFacts) (h : f.otherLawProvides = .established) :
    evaluateAdminPenaltyLimitationExact sched rule f =
      .decided .notApplicableUnderArticle36 := by
  simp [evaluateAdminPenaltyLimitationExact, h]

/-- 全称刻画：已提供日期中有非法日历时保持未知，不进入期限比较。 -/
theorem evaluate_invalid_date (sched : DaySchedule) (rule : StartRule)
    (f : LimitationFacts) (h : f.otherLawProvides = .negated)
    (hinvalid : factsDatesValid f = false) :
    evaluateAdminPenaltyLimitationExact sched rule f = .unknown .invalidDate := by
  simp [evaluateAdminPenaltyLimitationExact, h, hinvalid]

/-- 全称刻画：普通违法行为发生日缺失时返回缺失发生日。 -/
theorem evaluate_ordinary_missing_occurrence (sched : DaySchedule) (rule : StartRule)
    (f : LimitationFacts) (h : f.otherLawProvides = .negated)
    (hvalid : factsDatesValid f = true) (hc : f.conductStatus = .ordinary)
    (hocc : f.occurrenceDate = none) :
    evaluateAdminPenaltyLimitationExact sched rule f = .unknown .missingOccurrenceDate := by
  simp [evaluateAdminPenaltyLimitationExact, h, hvalid, hc, hocc]

/-- 全称刻画：普通违法行为发现日缺失时返回缺失发现日。 -/
theorem evaluate_ordinary_missing_discovery (sched : DaySchedule) (rule : StartRule)
    (f : LimitationFacts) (h : f.otherLawProvides = .negated)
    (hvalid : factsDatesValid f = true) (hc : f.conductStatus = .ordinary)
    (hocc : f.occurrenceDate ≠ none) (hdisc : f.discoveryDate = none) :
    evaluateAdminPenaltyLimitationExact sched rule f = .unknown .missingDiscoveryDate := by
  cases ho : f.occurrenceDate with
  | none => exact absurd ho hocc
  | some occ =>
    simp [evaluateAdminPenaltyLimitationExact, h, hvalid, hc, ho, hdisc]

/-- 全称刻画：发现日早于发生日属于时序倒置，不返回“不适用”。 -/
theorem evaluate_ordinary_chronology_violation (sched : DaySchedule) (rule : StartRule)
    (f : LimitationFacts) (h : f.otherLawProvides = .negated)
    (hvalid : factsDatesValid f = true) (hc : f.conductStatus = .ordinary)
    {occ disc : Ymd} (hocc : f.occurrenceDate = some occ)
    (hdisc : f.discoveryDate = some disc) (hlt : disc.toOrdinal < occ.toOrdinal) :
    evaluateAdminPenaltyLimitationExact sched rule f = .unknown .chronologyViolation := by
  simp [evaluateAdminPenaltyLimitationExact, h, hvalid, hc, hocc, hdisc, hlt]

/-- 全称刻画：普通违法行为发生日与终了日均已提供、终了日早于发生日同样返回
时序倒置，不进入期限比较；与连续/继续及待核分支的倒置口径一致。 -/
theorem evaluate_ordinary_end_inversion (sched : DaySchedule) (rule : StartRule)
    (f : LimitationFacts) (h : f.otherLawProvides = .negated)
    (hvalid : factsDatesValid f = true) (hc : f.conductStatus = .ordinary)
    {occ fin disc : Ymd} (hocc : f.occurrenceDate = some occ)
    (hend : f.endDate = some fin) (hdisc : f.discoveryDate = some disc)
    (hfin : fin.toOrdinal < occ.toOrdinal) :
    evaluateAdminPenaltyLimitationExact sched rule f = .unknown .chronologyViolation := by
  have hinv : endDateInverted f = true := by
    simp [endDateInverted, hocc, hend, hfin]
  simp [evaluateAdminPenaltyLimitationExact, h, hvalid, hc, hocc, hdisc, hinv]

/-- 全称刻画：行为状态未核实时，终了日早于发生日同样返回时序倒置；终了日仅在
连续/继续（或证据冲突的待核）情形下有意义，倒置口径与连续/继续分支一致。 -/
theorem evaluate_undetermined_end_inversion (sched : DaySchedule) (rule : StartRule)
    (f : LimitationFacts) (h : f.otherLawProvides = .negated)
    (hvalid : factsDatesValid f = true) (hc : f.conductStatus = .undetermined)
    {occ fin disc : Ymd} (hocc : f.occurrenceDate = some occ)
    (hend : f.endDate = some fin) (hdisc : f.discoveryDate = some disc)
    (hfin : fin.toOrdinal < occ.toOrdinal) :
    evaluateAdminPenaltyLimitationExact sched rule f = .unknown .chronologyViolation := by
  have hinv : endDateInverted f = true := by
    simp [endDateInverted, hocc, hend, hfin]
  simp [evaluateAdminPenaltyLimitationExact, h, hvalid, hc, hocc, hdisc, hinv]

/-- 纯回归日历夹具：全工作日，仅用于无节假日顺延的算例。 -/
@[legal_auxiliary "纯回归日历夹具：全工作日，仅用于无节假日顺延算例。"]
def limitationReplaySchedule : DaySchedule :=
  fun _ => .workday

/-- 算例：同日发现属于“二年内发现”，精确入口返回在期限内，而非旧接口的 `none`。 -/
theorem evaluate_ordinary_same_day_within :
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated
        lifeHealthSafety := .negated
        financialSecurity := .negated
        harmfulConsequence := .negated
        conductStatus := .ordinary
        occurrenceDate := some ⟨2024, 2, 29⟩
        endDate := none
        discoveryDate := some ⟨2024, 2, 29⟩
        ongoingAtDiscovery := .negated } =
      .decided .withinPeriod := by
  decide

/-- 全称刻画：连续/继续状态终了日缺失、未确认发现时仍在继续且发现日不早于发生日时，
返回缺失终了日。 -/
theorem evaluate_continuous_missing_end (sched : DaySchedule) (rule : StartRule)
    (f : LimitationFacts) (h : f.otherLawProvides = .negated)
    (hvalid : factsDatesValid f = true) (hc : f.conductStatus = .continuous)
    (hend : f.endDate = none) {occ disc : Ymd}
    (hocc : f.occurrenceDate = some occ) (hdisc : f.discoveryDate = some disc)
    (hnotlt : ¬ disc.toOrdinal < occ.toOrdinal)
    (hongoing : f.ongoingAtDiscovery ≠ .established) :
    evaluateAdminPenaltyLimitationExact sched rule f = .unknown .missingEndDate := by
  simp [evaluateAdminPenaltyLimitationExact, h, hvalid, hc, hocc, hdisc, hend, hnotlt, hongoing]

/-- 全称刻画：五年档特别要件成立当且仅当“生命健康安全或金融安全”至少一项成立，
并且“有危害后果”成立。 -/
theorem specialFiveYearCondition_eq_established_iff (f : LimitationFacts) :
    specialFiveYearCondition f = .established ↔
      (f.lifeHealthSafety = .established ∨ f.financialSecurity = .established) ∧
        f.harmfulConsequence = .established := by
  cases hlife : f.lifeHealthSafety <;> cases hfin : f.financialSecurity <;>
    cases hharm : f.harmfulConsequence <;>
    simp [specialFiveYearCondition, FactStatus.and, FactStatus.or, hlife, hfin, hharm]

/-- 全称刻画：五年档特别要件确定否定，当且仅当“生命健康安全与金融安全均不成立”
或“有危害后果不成立”。 -/
theorem specialFiveYearCondition_eq_negated_iff (f : LimitationFacts) :
    specialFiveYearCondition f = .negated ↔
      (f.lifeHealthSafety = .negated ∧ f.financialSecurity = .negated) ∨
        f.harmfulConsequence = .negated := by
  cases hlife : f.lifeHealthSafety <;> cases hfin : f.financialSecurity <;>
    cases hharm : f.harmfulConsequence <;>
    simp [specialFiveYearCondition, FactStatus.and, FactStatus.or, hlife, hfin, hharm]

/-- 全称刻画：锚点确定后，发现日不晚于二年届满日时无需依赖特别档事实即判定在期限内。 -/
theorem adjudicate_twoYear_within {sched : DaySchedule} {rule : StartRule}
    {f : LimitationFacts} {anchor discovery d2 d5 : Ymd}
    (h2 : limitationDeadline sched anchor .twoYears rule = some d2)
    (h5 : limitationDeadline sched anchor .fiveYears rule = some d5)
    (hd : discovery.toOrdinal ≤ d2.toOrdinal) :
    adjudicateFromAnchor sched rule f anchor discovery = .decided .withinPeriod := by
  unfold adjudicateFromAnchor
  simp [h2, h5, hd]

/-- 全称刻画：锚点确定后，发现日越过五年届满日时无需依赖特别档事实即判定不再处罚。 -/
theorem adjudicate_fiveYear_timeBarred {sched : DaySchedule} {rule : StartRule}
    {f : LimitationFacts} {anchor discovery d2 d5 : Ymd}
    (h2 : limitationDeadline sched anchor .twoYears rule = some d2)
    (h5 : limitationDeadline sched anchor .fiveYears rule = some d5)
    (hgt2 : d2.toOrdinal < discovery.toOrdinal)
    (hgt5 : d5.toOrdinal < discovery.toOrdinal) :
    adjudicateFromAnchor sched rule f anchor discovery = .decided .timeBarred := by
  unfold adjudicateFromAnchor
  have hnot2 : ¬ discovery.toOrdinal ≤ d2.toOrdinal := Nat.not_le.mpr hgt2
  simp [h2, h5, hnot2, hgt5]

/-- 全称刻画：发现日落在二年届满日之后、五年届满日之内（含五年届满日）时，
特别档要件成立即在期限内、否定即不再处罚、未核实即保持未知。 -/
theorem adjudicate_between_tiers {sched : DaySchedule} {rule : StartRule}
    {f : LimitationFacts} {anchor discovery d2 d5 : Ymd}
    (h2 : limitationDeadline sched anchor .twoYears rule = some d2)
    (h5 : limitationDeadline sched anchor .fiveYears rule = some d5)
    (hafter2 : d2.toOrdinal < discovery.toOrdinal)
    (hwithin5 : discovery.toOrdinal ≤ d5.toOrdinal) :
    adjudicateFromAnchor sched rule f anchor discovery =
      (match specialFiveYearCondition f with
       | .established => .decided .withinPeriod
       | .negated => .decided .timeBarred
       | .undetermined => .unknown .unverifiedTierCondition) := by
  unfold adjudicateFromAnchor
  have hnot2 : ¬ discovery.toOrdinal ≤ d2.toOrdinal := Nat.not_le.mpr hafter2
  have hnot5 : ¬ d5.toOrdinal < discovery.toOrdinal := Nat.not_lt.mpr hwithin5
  simp [h2, h5, hnot2, hnot5]

/-- 全称刻画：普通违法行为、特别档事实否定且发现日超过二年届满日时，在五年届满日之前
或恰在五年届满日仍判定不再处罚（在期限内与否由二年上限决定）。 -/
theorem evaluate_twoYear_barred_when_tier_negated {sched : DaySchedule} {rule : StartRule}
    {f : LimitationFacts} {occ disc d2 d5 : Ymd}
    (hother : f.otherLawProvides = .negated) (hvalid : factsDatesValid f = true)
    (hc : f.conductStatus = .ordinary) (hocc : f.occurrenceDate = some occ)
    (hdisc : f.discoveryDate = some disc)
    (hnotinv : ¬ endDateInverted f = true)
    (hchron : ¬ disc.toOrdinal < occ.toOrdinal)
    (h2 : limitationDeadline sched occ .twoYears rule = some d2)
    (hgt2 : d2.toOrdinal < disc.toOrdinal)
    (h5 : limitationDeadline sched occ .fiveYears rule = some d5)
    (hwithin5 : disc.toOrdinal ≤ d5.toOrdinal)
    (htier : specialFiveYearCondition f = .negated) :
    evaluateAdminPenaltyLimitationExact sched rule f = .decided .timeBarred := by
  simp only [evaluateAdminPenaltyLimitationExact, hother, hvalid, hc, hocc, hdisc,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_eq_right hnotinv, ite_eq_right hchron]
  rw [adjudicate_between_tiers h2 h5 hgt2 hwithin5, htier]

/-- 全称刻画：连续/继续状态已有合法终了日、发现日不早于发生日且不晚于终了日时，
发现发生在行为终了之前或终了当日，直接判定在期限内。 -/
theorem evaluate_continuous_discovery_during_conduct (sched : DaySchedule) (rule : StartRule)
    (f : LimitationFacts) (hother : f.otherLawProvides = .negated)
    (hvalid : factsDatesValid f = true) (hc : f.conductStatus = .continuous)
    {occ fin disc : Ymd} (hocc : f.occurrenceDate = some occ) (hf : f.endDate = some fin)
    (hdisc : f.discoveryDate = some disc)
    (hnotlt : ¬ disc.toOrdinal < occ.toOrdinal)
    (hfinchron : ¬ fin.toOrdinal < occ.toOrdinal)
    (hle : disc.toOrdinal ≤ fin.toOrdinal) :
    evaluateAdminPenaltyLimitationExact sched rule f = .decided .withinPeriod := by
  simp only [evaluateAdminPenaltyLimitationExact, hother, hvalid, hc, hocc, hf, hdisc,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_eq_right hnotlt,
    ite_eq_right hfinchron, ite_eq_left hle]

/-- 全称刻画：连续/继续状态已有合法终了日且发现日晚于终了日时，从终了日起算并进入
与普通行为相同的二年/五年锚点判定。 -/
theorem evaluate_continuous_uses_end_anchor (sched : DaySchedule) (rule : StartRule)
    (f : LimitationFacts) (hother : f.otherLawProvides = .negated)
    (hvalid : factsDatesValid f = true) (hc : f.conductStatus = .continuous)
    {occ fin disc : Ymd} (hocc : f.occurrenceDate = some occ) (hf : f.endDate = some fin)
    (hdisc : f.discoveryDate = some disc)
    (hnotlt : ¬ disc.toOrdinal < occ.toOrdinal)
    (hfinchron : ¬ fin.toOrdinal < occ.toOrdinal)
    (hafter : ¬ disc.toOrdinal ≤ fin.toOrdinal) :
    evaluateAdminPenaltyLimitationExact sched rule f =
      adjudicateFromAnchor sched rule f fin disc := by
  simp only [evaluateAdminPenaltyLimitationExact, hother, hvalid, hc, hocc, hf, hdisc,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_eq_right hnotlt,
    ite_eq_right hfinchron, ite_eq_right hafter]

/-- 全称刻画：连续/继续状态缺少发生日但已有合法终了日，且发现日晚于终了日时，
仍以已知终了日为锚点进入二年/五年判定；发生日缺失不改变起算锚点，也不允许直接
判在期限内。 -/
theorem evaluate_continuous_missing_occurrence_uses_end_anchor (sched : DaySchedule)
    (rule : StartRule) (f : LimitationFacts) (hother : f.otherLawProvides = .negated)
    (hvalid : factsDatesValid f = true) (hc : f.conductStatus = .continuous)
    (hocc : f.occurrenceDate = none) {fin disc : Ymd}
    (hend : f.endDate = some fin) (hdisc : f.discoveryDate = some disc)
    (hafter : ¬ disc.toOrdinal ≤ fin.toOrdinal) :
    evaluateAdminPenaltyLimitationExact sched rule f =
      adjudicateFromAnchor sched rule f fin disc := by
  simp only [evaluateAdminPenaltyLimitationExact, hother, hvalid, hc, hocc, hend, hdisc,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_eq_right hafter]

/-- 全称刻画：连续/继续状态缺少发生日但已有合法终了日，发现日不晚于终了日时，
行为尚在继续，直接判定在期限内；发生日缺失不改变该臂的直接结论。 -/
theorem evaluate_continuous_missing_occurrence_within (sched : DaySchedule)
    (rule : StartRule) (f : LimitationFacts) (hother : f.otherLawProvides = .negated)
    (hvalid : factsDatesValid f = true) (hc : f.conductStatus = .continuous)
    (hocc : f.occurrenceDate = none) {fin disc : Ymd}
    (hend : f.endDate = some fin) (hdisc : f.discoveryDate = some disc)
    (hle : disc.toOrdinal ≤ fin.toOrdinal) :
    evaluateAdminPenaltyLimitationExact sched rule f = .decided .withinPeriod := by
  simp only [evaluateAdminPenaltyLimitationExact, hother, hvalid, hc, hocc, hend, hdisc,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_eq_left hle]

/-- 回归算例：连续/继续状态发生日不详、以已知终了日 `2022-03-01` 起算，排除首日，
`2025-03-02` 发现，五年档要件否定，已越过二年上限，判定不再处罚；该路径不得
被改成恒在期限内。 -/
theorem art36_continuous_missing_occurrence_timeBarred :
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .excludeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .continuous, occurrenceDate := none,
        endDate := some ⟨2022, 3, 1⟩, discoveryDate := some ⟨2025, 3, 2⟩,
        ongoingAtDiscovery := .negated } = .decided .timeBarred := by
  decide

/-- 回归算例：连续/继续状态发生日不详、终了日 `2022-03-01`，发现日 `2022-02-28`
（不晚于终了日）与当日 `2022-03-01` 发现均直接判在期限内，该臂不得被改成恒以
终了日为锚点归约。 -/
theorem art36_continuous_missing_occurrence_within :
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .excludeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .continuous, occurrenceDate := none,
        endDate := some ⟨2022, 3, 1⟩, discoveryDate := some ⟨2022, 2, 28⟩,
        ongoingAtDiscovery := .negated } = .decided .withinPeriod ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .excludeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .continuous, occurrenceDate := none,
        endDate := some ⟨2022, 3, 1⟩, discoveryDate := some ⟨2022, 3, 1⟩,
        ongoingAtDiscovery := .negated } = .decided .withinPeriod := by
  decide

/-- 全称刻画：缺少终了日但发现时仍在继续，且发现日不早于发生日时，
直接判定在期限内。 -/
theorem evaluate_continuous_ongoing_within (sched : DaySchedule) (rule : StartRule)
    (f : LimitationFacts) (hother : f.otherLawProvides = .negated)
    (hvalid : factsDatesValid f = true) (hc : f.conductStatus = .continuous)
    {occ disc : Ymd} (hocc : f.occurrenceDate = some occ) (hend : f.endDate = none)
    (hdisc : f.discoveryDate = some disc)
    (hnotlt : ¬ disc.toOrdinal < occ.toOrdinal)
    (hongoing : f.ongoingAtDiscovery = .established) :
    evaluateAdminPenaltyLimitationExact sched rule f = .decided .withinPeriod := by
  simp only [evaluateAdminPenaltyLimitationExact, hother, hvalid, hc, hocc, hend, hdisc,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_eq_right hnotlt, hongoing]

/-! ## 5. 可运行算例（法律边界与接口回归） -/

/-- 第 36 条二年档起算日计入边界：`2024-01-31` 发生，计入起算日时 `2026-01-30` 在期限内，
`2026-01-31` 已超过二年。 -/
theorem art36_two_year_include_boundary :
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2024, 1, 31⟩,
        endDate := none, discoveryDate := some ⟨2026, 1, 30⟩,
        ongoingAtDiscovery := .negated } = .decided .withinPeriod ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2024, 1, 31⟩,
        endDate := none, discoveryDate := some ⟨2026, 1, 31⟩,
        ongoingAtDiscovery := .negated } = .decided .timeBarred := by
  decide

/-- 第 36 条二年档起算日排除边界：`2024-01-31` 发生，排除起算日时 `2026-01-31` 在期限内，
`2026-02-01` 已超过二年。 -/
theorem art36_two_year_exclude_boundary :
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .excludeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2024, 1, 31⟩,
        endDate := none, discoveryDate := some ⟨2026, 1, 31⟩,
        ongoingAtDiscovery := .negated } = .decided .withinPeriod ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .excludeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2024, 1, 31⟩,
        endDate := none, discoveryDate := some ⟨2026, 2, 1⟩,
        ongoingAtDiscovery := .negated } = .decided .timeBarred := by
  decide

/-- 第 36 条二年档跨闰日算例：`2023-03-11` 发生，`2025-03-11` 发现。
固定 730 日与计入起算日口径均在 `2025-03-10` 届满，排除起算日口径则在 `2025-03-11` 届满；
`2025-03-11` 发现依起算规则不同分别为逾期与及时。 -/
theorem art36_two_year_leap_span_divergence :
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2023, 3, 11⟩,
        endDate := none, discoveryDate := some ⟨2025, 3, 11⟩,
        ongoingAtDiscovery := .negated } = .decided .timeBarred ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .excludeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2023, 3, 11⟩,
        endDate := none, discoveryDate := some ⟨2025, 3, 11⟩,
        ongoingAtDiscovery := .negated } = .decided .withinPeriod := by
  decide

/-- 闰日发生：`2020-02-29` 发生，两年届满日为 `2022-02-28`（两种起算规则相同），
当日发现均在期限内，次日发现均不再处罚。 -/
theorem art36_leap_day_boundaries :
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2020, 2, 29⟩,
        endDate := none, discoveryDate := some ⟨2022, 2, 28⟩,
        ongoingAtDiscovery := .negated } = .decided .withinPeriod ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .excludeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2020, 2, 29⟩,
        endDate := none, discoveryDate := some ⟨2022, 2, 28⟩,
        ongoingAtDiscovery := .negated } = .decided .withinPeriod ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2020, 2, 29⟩,
        endDate := none, discoveryDate := some ⟨2022, 3, 1⟩,
        ongoingAtDiscovery := .negated } = .decided .timeBarred ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .excludeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2020, 2, 29⟩,
        endDate := none, discoveryDate := some ⟨2022, 3, 1⟩,
        ongoingAtDiscovery := .negated } = .decided .timeBarred := by
  decide

/-- 第 36 条五年档全部适用条件组合：领域两项任一成立且危害后果成立即延长至五年；
领域均否定或危害后果否定则回到二年；领域待核而危害后果成立时，落在二年与五年之间
保持未知，仍在二年内或已越过五年上限时分别直接判及时或不再处罚。 -/
theorem art36_five_year_conditions :
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .established,
        financialSecurity := .undetermined, harmfulConsequence := .established,
        conductStatus := .ordinary, occurrenceDate := some ⟨2020, 1, 1⟩,
        endDate := none, discoveryDate := some ⟨2024, 1, 1⟩,
        ongoingAtDiscovery := .negated } = .decided .withinPeriod ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .established,
        financialSecurity := .undetermined, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2020, 1, 1⟩,
        endDate := none, discoveryDate := some ⟨2024, 1, 1⟩,
        ongoingAtDiscovery := .negated } = .decided .timeBarred ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .undetermined,
        financialSecurity := .negated, harmfulConsequence := .established,
        conductStatus := .ordinary, occurrenceDate := some ⟨2020, 1, 1⟩,
        endDate := none, discoveryDate := some ⟨2024, 1, 1⟩,
        ongoingAtDiscovery := .negated } = .unknown .unverifiedTierCondition ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .undetermined,
        financialSecurity := .negated, harmfulConsequence := .established,
        conductStatus := .ordinary, occurrenceDate := some ⟨2020, 1, 1⟩,
        endDate := none, discoveryDate := some ⟨2021, 12, 31⟩,
        ongoingAtDiscovery := .negated } = .decided .withinPeriod ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .undetermined,
        financialSecurity := .negated, harmfulConsequence := .established,
        conductStatus := .ordinary, occurrenceDate := some ⟨2020, 1, 1⟩,
        endDate := none, discoveryDate := some ⟨2025, 1, 1⟩,
        ongoingAtDiscovery := .negated } = .decided .timeBarred := by
  decide

/-- 连续/继续状态边界：从行为终了日 `2021-01-01` 起算，二年届满日为 `2022-12-31`；
`2022-12-31` 发现及时，`2023-01-01` 发现不再处罚；行为进行中发现（`2020-06-01`）及时；
终了日早于发生日属时序倒置。 -/
theorem art36_continuous_boundaries :
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .continuous, occurrenceDate := some ⟨2020, 1, 1⟩,
        endDate := some ⟨2021, 1, 1⟩, discoveryDate := some ⟨2022, 12, 31⟩,
        ongoingAtDiscovery := .negated } = .decided .withinPeriod ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .continuous, occurrenceDate := some ⟨2020, 1, 1⟩,
        endDate := some ⟨2021, 1, 1⟩, discoveryDate := some ⟨2023, 1, 1⟩,
        ongoingAtDiscovery := .negated } = .decided .timeBarred ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .continuous, occurrenceDate := some ⟨2020, 1, 1⟩,
        endDate := some ⟨2021, 1, 1⟩, discoveryDate := some ⟨2020, 6, 1⟩,
        ongoingAtDiscovery := .negated } = .decided .withinPeriod ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .continuous, occurrenceDate := some ⟨2020, 1, 1⟩,
        endDate := some ⟨2019, 12, 31⟩, discoveryDate := some ⟨2020, 6, 1⟩,
        ongoingAtDiscovery := .negated } = .unknown .chronologyViolation := by
  decide

/-- 缺失事实、非法日期、法律另有规定与未核实状态：均按三态原则返回未知或本条不适用，
不冒判不再处罚；未核实行为状态在发现日不早于发生日且不同日时保持未知。 -/
theorem art36_missing_facts_and_other_law :
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .established, lifeHealthSafety := .undetermined,
        financialSecurity := .undetermined, harmfulConsequence := .undetermined,
        conductStatus := .undetermined, occurrenceDate := none,
        endDate := none, discoveryDate := none,
        ongoingAtDiscovery := .undetermined } = .decided .notApplicableUnderArticle36 ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .undetermined, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2024, 1, 1⟩,
        endDate := none, discoveryDate := some ⟨2024, 1, 2⟩,
        ongoingAtDiscovery := .negated } = .unknown .unverifiedOtherLaw ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := none,
        endDate := none, discoveryDate := some ⟨2024, 1, 2⟩,
        ongoingAtDiscovery := .negated } = .unknown .missingOccurrenceDate ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2024, 1, 1⟩,
        endDate := none, discoveryDate := none,
        ongoingAtDiscovery := .negated } = .unknown .missingDiscoveryDate ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .continuous, occurrenceDate := some ⟨2024, 1, 1⟩,
        endDate := none, discoveryDate := some ⟨2024, 6, 1⟩,
        ongoingAtDiscovery := .negated } = .unknown .missingEndDate ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .continuous, occurrenceDate := some ⟨2024, 1, 1⟩,
        endDate := none, discoveryDate := some ⟨2024, 6, 1⟩,
        ongoingAtDiscovery := .established } = .decided .withinPeriod ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2024, 13, 1⟩,
        endDate := none, discoveryDate := some ⟨2024, 1, 2⟩,
        ongoingAtDiscovery := .negated } = .unknown .invalidDate ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2024, 1, 2⟩,
        endDate := none, discoveryDate := some ⟨2024, 1, 1⟩,
        ongoingAtDiscovery := .negated } = .unknown .chronologyViolation ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .undetermined, occurrenceDate := some ⟨2024, 1, 1⟩,
        endDate := none, discoveryDate := some ⟨2024, 1, 1⟩,
        ongoingAtDiscovery := .negated } = .decided .withinPeriod ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .undetermined, occurrenceDate := some ⟨2024, 1, 1⟩,
        endDate := none, discoveryDate := some ⟨2024, 6, 1⟩,
        ongoingAtDiscovery := .negated } = .unknown .unverifiedConductStatus := by
  decide

/-- 旧固定日数接口的同日发现分支保留为兼容对照：`limitationVerdict false false false 0 0 = none`，
而精确入口对同日发现返回在期限内；旧接口不应继续充当精确判定入口。 -/
theorem legacy_same_day_none_but_exact_timely :
    limitationVerdict false false false 0 0 = none ∧
    evaluateAdminPenaltyLimitationExact limitationReplaySchedule .includeStartDay
      { otherLawProvides := .negated, lifeHealthSafety := .negated,
        financialSecurity := .negated, harmfulConsequence := .negated,
        conductStatus := .ordinary, occurrenceDate := some ⟨2024, 2, 29⟩,
        endDate := none, discoveryDate := some ⟨2024, 2, 29⟩,
        ongoingAtDiscovery := .negated } = .decided .withinPeriod := by
  decide

end CnLaw.Semantics.AdministrativePenaltyLimitationExact