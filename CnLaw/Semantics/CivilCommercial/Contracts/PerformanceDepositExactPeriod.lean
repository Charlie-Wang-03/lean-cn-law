import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.CivilCommercial.Contracts.PerformanceDeposit

/-!
# 《民法典》第 574 条第 2 款提存物领取权五年期间的精确公历入口

旧模块 `CnLaw.Semantics.PerformanceDeposit` 以 1826 日平年整日加一闰日近似第 574 条第 2 款的
五年领取权期间，并保留第 574 条第 1 款拒绝领取情形与第 2 款但书债务人取回权等旧接口。
本模块不改动旧接口，新增不含固定日数默认值的精确入口：调用方提供已核实的提存日、领取行使日
及法定休假日历，由 `TimePeriod.computePeriodEnd` 按公历五年（自提存日次日起算、到期月对应日
或月末日届满）计算最后一日，并依《民法典》第二百零三条处理末日法定休假日顺延。日期非法或
休假日历缺失时保持 `.unknown`，不静默回落到 1826 日近似或推定领取权存续。

本模块只判定第 574 条第 2 款五年领取权期间是否存续；提存部门拒绝领取、债务人取回权与提存物
归国家所有后的移交程序仍由旧模块或外部程序处理。
-/

namespace CnLaw.Semantics.PerformanceDepositExactPeriod

open CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.TimePeriod

/-- 纯日期合法性辅助：检查可选公历日均为合法 `Ymd`。 -/
@[legal_auxiliary "纯日期合法性辅助：检查可选公历日均为合法 Ymd，不构成独立法律判断。"]
def depositExactOptionYmdValid : Option Ymd → Bool
  | none => true
  | some d => d.valid

/-- 第 574 条第 2 款五年领取权期间结论。 -/
@[legal_model, legal_non_action] inductive DepositClaimPeriodStatus where
  | excludedStartOrPrior
  | alive
  | extinguished
  deriving DecidableEq, Repr

/-- 第 574 条第 2 款五年领取权结论枚举的法源绑定。 -/
@[legal_model] def depositClaimStatusTerms : LegalModel (List DepositClaimPeriodStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 574) "2"
        "债权人领取提存物的权利，自提存之日起五年内不行使而消灭，提存物扣除提存费用后归国家所有。"
     supporting := [⟨.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 201) "1"
        "按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算。",
        .companionNorm, "期间开始的当日不计入，故提存日当日及以前提出不进入五年期间判断。"⟩]
     methods := [.literal, .systematic]
     conclusion := "五年期间内行使则领取权存续，五年内不行使则权利消灭；期间开始的当日不计入。"
     scopeNote := "枚举仅区分期间结论，不扩及第 574 条第 1 款拒绝领取及第 2 款但书取回权。" },
   [.excludedStartOrPrior, .alive, .extinguished]⟩

/-- 第 574 条第 2 款五年领取权结论枚举的原文词项映射。 -/
@[legal_model] def depositClaimStatusTermsMapping :
    LegalModel.EnumerationMapping depositClaimStatusTerms :=
  { entries := [
      ("自提存之日起五年内", [.alive]),
      ("不行使而消灭", [.extinguished]),
      ("开始的当日不计入", [.excludedStartOrPrior])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 574 条整条规范要素：用于逐句绑定整条原文，避免只引用第 2 款前句时遗漏同条其余句段。 -/
@[legal_model, legal_non_action] inductive Article574Clause where
  | p1ClaimAnytime
  | p1OfficeRefusal
  | p2FiveYearExtinction
  | p2DebtorRetrieval
  deriving DecidableEq, Repr

/-- 第 574 条第 1 款前句：债权人可以随时领取提存物。 -/
@[legal_model] def article574P1ClaimClauses : LegalModel (List Article574Clause) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 574) "1"
      "债权人可以随时领取提存物。")
    "第 574 条第 1 款前句确认债权人可以随时领取提存物。"
    "本模型只绑定前句的领取权原则；同款但书拒绝领取及第 2 款期间与取回另列。"
    [.p1ClaimAnytime]

@[legal_model] def article574P1ClaimMapping : EnumerationMapping article574P1ClaimClauses :=
  article574P1ClaimClauses.mapAtoms
    [("债权人可以随时领取提存物", .p1ClaimAnytime)]

@[norm_projection] def article574P1ClaimProjection :
    EnumerationProjection article574P1ClaimClauses :=
  article574P1ClaimMapping.statement .right "债权人"
    (decode := fun text =>
      article574P1ClaimMapping.decodeExact "可以随时领取提存物"
        "债权人可以随时领取提存物" text)
    (proceduralTiming := some "随时")
    (variants := [(fun text => text.replace "随时" "立即", none)])
    (wrongActors := ["债务人"])

/-- 第 574 条第 1 款但书：提存部门在特定程序与实体条件下应当拒绝债权人领取。 -/
@[legal_model] def article574P1RefusalClauses : LegalModel (List Article574Clause) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 574) "1"
      "但是，债权人对债务人负有到期债务的，在债权人未履行债务或者提供担保之前，提存部门根据债务人的要求应当拒绝其领取提存物。")
    "第 574 条第 1 款但书规定：债务人已提出要求、债权人负有到期债务且既未履行债务也未提供担保时，提存部门应当拒绝领取。"
    "程序前提（债务人提出要求）与实体条件（负有到期债务、既未履行债务也未提供担保）均为外部核实事实；本模型不扩张拒绝情形。"
    [.p1OfficeRefusal]

@[legal_model] def article574P1RefusalMapping : EnumerationMapping article574P1RefusalClauses :=
  article574P1RefusalClauses.mapAtoms
    [("但是，债权人对债务人负有到期债务的，在债权人未履行债务或者提供担保之前，提存部门根据债务人的要求应当拒绝其领取提存物", .p1OfficeRefusal)]

@[norm_projection] def article574P1RefusalProjection :
    EnumerationProjection article574P1RefusalClauses :=
  article574P1RefusalMapping.statement .duty "提存部门"
    (decode := fun text =>
      article574P1RefusalMapping.decodeExact "应当拒绝其领取提存物"
        "但是，债权人对债务人负有到期债务的，在债权人未履行债务或者提供担保之前，提存部门根据债务人的要求应当拒绝其领取提存物" text)
    (prerequisites := ["债权人对债务人负有到期债务", "债权人未履行债务或者提供担保", "根据债务人的要求"])
    (variants := [(fun text => text.replace "应当拒绝" "可以拒绝", none)])
    (wrongActors := ["债权人"])

/-- 第 574 条第 1 款但书拒绝领取条件的四象限对照：拒绝领取义务恰在债务人已提出要求、债权人对
债务人负有到期债务、且债权人既未履行债务也未提供担保时触发；“已提供担保未履行”
（`⟨true, false, true⟩`）与“已履行债务未提供担保”（`⟨true, true, false⟩`）均不触发拒绝领取义务。
判定与旧模块 `CnLaw.Semantics.PerformanceDeposit.depositOfficeMustRefuse` 保持一致。 -/
@[legal_auxiliary "纯对照辅助定理：逐象限复核第 574 条第 1 款但书拒绝领取条件与旧模块 PerformanceDeposit.depositOfficeMustRefuse / creditorMayClaim 的一致性，不构成独立法律模型断言。"]
theorem article574P1RefusalClauses_contrast
    (c : CnLaw.Semantics.PerformanceDeposit.CreditorClaimInput) :
    (CnLaw.Semantics.PerformanceDeposit.depositOfficeMustRefuse c = true ↔
      (c.hasDueDebtToDebtor = true ∧ c.dueDebtFulfilled = false ∧ c.dueDebtSecured = false)) ∧
    CnLaw.Semantics.PerformanceDeposit.depositOfficeMustRefuse ⟨true, false, true⟩ = false ∧
    CnLaw.Semantics.PerformanceDeposit.creditorMayClaim ⟨true, false, true⟩ = true ∧
    CnLaw.Semantics.PerformanceDeposit.depositOfficeMustRefuse ⟨true, true, false⟩ = false ∧
    CnLaw.Semantics.PerformanceDeposit.creditorMayClaim ⟨true, true, false⟩ = true ∧
    CnLaw.Semantics.PerformanceDeposit.depositOfficeMustRefuse ⟨true, false, false⟩ = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  cases c with
  | mk a b s => cases a <;> cases b <;> cases s <;> decide

/-- 第 574 条第 2 款前句：五年内不行使领取权消灭，提存物扣除费用后归国家所有。 -/
@[legal_model] def article574P2ExtinctionClauses : LegalModel (List Article574Clause) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 574) "2"
      "债权人领取提存物的权利，自提存之日起五年内不行使而消灭，提存物扣除提存费用后归国家所有。")
    "第 574 条第 2 款前句规定债权人领取提存物的权利自提存之日起五年内不行使而消灭，提存物扣除提存费用后归国家所有。"
    "本模型绑定该句全部规范要素；精确公历期间入口由本模块 `depositClaimExactModel` 计算。"
    [.p2FiveYearExtinction]

@[legal_model] def article574P2ExtinctionMapping : EnumerationMapping article574P2ExtinctionClauses :=
  article574P2ExtinctionClauses.mapAtoms
    [("债权人领取提存物的权利，自提存之日起五年内不行使而消灭，提存物扣除提存费用后归国家所有", .p2FiveYearExtinction)]

@[norm_projection] def article574P2ExtinctionProjection :
    EnumerationProjection article574P2ExtinctionClauses :=
  article574P2ExtinctionMapping.statement .effect "债权人领取提存物的权利"
    (decode := fun text =>
      article574P2ExtinctionMapping.decodeExact "消灭"
        "债权人领取提存物的权利，自提存之日起五年内不行使而消灭，提存物扣除提存费用后归国家所有" text)
    (prerequisites := ["自提存之日起五年内不行使"])
    (proceduralTiming := some "自提存之日起五年内")
    (quantityConstraint := some "五年")
    (wrongActors := ["债务人"])

/-- 第 574 条第 2 款但书：债务人负担提存费用后，在特定情形下有权取回提存物。 -/
@[legal_model] def article574P2RetrievalClauses : LegalModel (List Article574Clause) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 574) "2"
      "但是，债权人未履行对债务人的到期债务，或者债权人向提存部门书面表示放弃领取提存物权利的，债务人负担提存费用后有权取回提存物。")
    "第 574 条第 2 款但书规定债权人未履行到期债务或者书面放弃领取权利时，债务人负担提存费用后有权取回提存物。"
    "本模型仅绑定但书取回权；不改变前句五年期间的具体计算。"
    [.p2DebtorRetrieval]

@[legal_model] def article574P2RetrievalMapping : EnumerationMapping article574P2RetrievalClauses :=
  article574P2RetrievalClauses.mapAtoms
    [("但是，债权人未履行对债务人的到期债务，或者债权人向提存部门书面表示放弃领取提存物权利的，债务人负担提存费用后有权取回提存物", .p2DebtorRetrieval)]

@[norm_projection] def article574P2RetrievalProjection :
    EnumerationProjection article574P2RetrievalClauses :=
  article574P2RetrievalMapping.statement .right "债务人"
    (decode := fun text =>
      article574P2RetrievalMapping.decodeExact "有权取回提存物"
        "但是，债权人未履行对债务人的到期债务，或者债权人向提存部门书面表示放弃领取提存物权利的，债务人负担提存费用后有权取回提存物" text)
    (prerequisites := ["债权人未履行对债务人的到期债务，或者债权人向提存部门书面表示放弃领取提存物权利", "债务人负担提存费用后"])
    (variants := [(fun text => text.replace "有权取回" "有权占有", none)])
    (wrongActors := ["债权人"])

/-- 第 574 条第 2 款五年领取权精确事实：提存日与领取行使日均为可选公历日，缺失时保持未知。 -/
@[legal_model] structure DepositClaimExactFacts where
  depositDate : Option Ymd
  claimDate : Option Ymd
  holidayPolicy : HolidayPolicy := .rolloverToNextWorkday
  deriving DecidableEq, Repr

/-- 第 574 条第 2 款五年领取权精确模型：按公历五年跨度与第二百零三条末日顺延判定领取权是否存续。 -/
@[legal_model] def depositClaimExactModel :
    LegalModel (DaySchedule → DepositClaimExactFacts →
      TimeOutcome (Option DepositClaimPeriodStatus)) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 574) "2"
      "债权人领取提存物的权利，自提存之日起五年内不行使而消灭，提存物扣除提存费用后归国家所有。")
    "在已核实的提存日、领取行使日及法定休假日历下，按公历五年期间（自提存日次日起算、到期月对应日或月末日届满）与《民法典》第二百零三条末日法定休假日顺延规则，判定领取提存物的权利是否存续。"
    "本入口不使用固定 1826 日近似：五年公历跨度由 `TimePeriod.computePeriodEnd` 精确计算；休假日历缺失或日期非法时保持未知。第 574 条第 1 款拒绝领取情形与第 2 款但书债务人取回权仍由旧模块独立判定，本入口不扩张其范围。"
    (fun sched f =>
      if !depositExactOptionYmdValid f.depositDate ||
          !depositExactOptionYmdValid f.claimDate then
        .unknown .invalidDate
      else
        match f.depositDate, f.claimDate with
        | none, _ => .determined none
        | _, none => .determined none
        | some dep, some claim =>
          match computePeriodEnd dep (.years 5) .excludeStartDay f.holidayPolicy sched with
          | .unknown reason => .unknown reason
          | .determined deadline =>
            if claim.toOrdinal ≤ dep.toOrdinal then
              .determined (some .excludedStartOrPrior)
            else if claim.toOrdinal ≤ deadline.toOrdinal then
              .determined (some .alive)
            else
              .determined (some .extinguished))
    (methods := [.literal, .systematic])
    (externalFacts := ["提存日、债权人行使领取权的日期",
      "适用的法定休假日历（含调休工作日）"])

/-- 2000-01-01 至 2045-12-31 的纯工作日/周末分类夹具（无节假日覆盖，仅用于回归算例）。 -/
@[legal_auxiliary "纯回归计算夹具：2000-2045 工作日/周末分类，无节假日政策判断。"]
def depositWeekdayReplaySchedule : RangeSchedule where
  rangeStart := ⟨2000, 1, 1⟩
  rangeEnd := ⟨2045, 12, 31⟩
  statutoryHolidays := []
  workingWeekends := []
  weekendsAreHolidays := true

/-- 2029 年 5 月节假日回归夹具：`2029-05-01` 为法定休假日，`2029-05-02` 在夹具中为假设工作日，其余按周末规则。
注意：国务院第 795 号令自 2025 年 1 月 1 日起将 5 月 2 日也列为假日，本夹具仅为回归算例，不构成 2029 年实际放假安排。 -/
@[legal_auxiliary "纯回归计算夹具：2029 年 5 月 1 日为法定休假日、5 月 2 日为假设工作日，仅用于回归算例，不构成独立法律判断。"]
def depositMay2029ReplaySchedule : RangeSchedule where
  rangeStart := ⟨2029, 5, 1⟩
  rangeEnd := ⟨2029, 5, 31⟩
  statutoryHolidays := [⟨2029, 5, 1⟩]
  workingWeekends := []
  weekendsAreHolidays := true

/-- 2029 年 5 月缺 5 月 1 日的回归夹具：用于验证末日缺历保持未知。 -/
@[legal_auxiliary "纯回归计算夹具：2029 年 5 月 2 日起，不含 5 月 1 日，仅用于缺历未知算例。"]
def depositMay2029MissingMay1ReplaySchedule : RangeSchedule where
  rangeStart := ⟨2029, 5, 2⟩
  rangeEnd := ⟨2029, 5, 31⟩
  statutoryHolidays := [⟨2029, 5, 2⟩]
  workingWeekends := []
  weekendsAreHolidays := true

/-- 精确提存领取权入口与其定义的一致性。 -/
theorem depositClaimExactModel_adapter (sched : DaySchedule)
    (f : DepositClaimExactFacts) :
    depositClaimExactModel.expected sched f =
      (if !depositExactOptionYmdValid f.depositDate ||
          !depositExactOptionYmdValid f.claimDate then
        .unknown .invalidDate
      else
        match f.depositDate, f.claimDate with
        | none, _ => .determined none
        | _, none => .determined none
        | some dep, some claim =>
          match computePeriodEnd dep (.years 5) .excludeStartDay f.holidayPolicy sched with
          | .unknown reason => .unknown reason
          | .determined deadline =>
            if claim.toOrdinal ≤ dep.toOrdinal then
              .determined (some .excludedStartOrPrior)
            else if claim.toOrdinal ≤ deadline.toOrdinal then
              .determined (some .alive)
            else
              .determined (some .extinguished)) := by
  simp [depositClaimExactModel, LegalModel.literal]

/-- 非法公历日期证明：任一已提供日期无效时，提存领取权精确入口返回 `.unknown .invalidDate`。 -/
theorem depositClaimExactModel_invalid_date
    {sched : DaySchedule} {f : DepositClaimExactFacts} {d : Ymd}
    (h : f.depositDate = some d ∨ f.claimDate = some d)
    (hinvalid : d.valid = false) :
    depositClaimExactModel.expected sched f = .unknown .invalidDate := by
  rcases h with h | h <;>
    simp [depositClaimExactModel, LegalModel.literal, depositExactOptionYmdValid, h, hinvalid]

/-- 第 574 条第 2 款五年公历期间一致性全称定理：日期均合法且五年期间计算成功时，精确模型
按领取日与期末日的关系给出始日不计入、存续或消灭结论。 -/
theorem depositClaimExactModel_sound
    {sched : DaySchedule} {f : DepositClaimExactFacts}
    {dep claim deadline : Ymd}
    (hd : f.depositDate = some dep)
    (hc : f.claimDate = some claim)
    (hvDep : dep.valid = true)
    (hvClaim : claim.valid = true)
    (hfin : computePeriodEnd dep (.years 5) .excludeStartDay f.holidayPolicy sched =
      .determined deadline) :
    depositClaimExactModel.expected sched f =
      .determined
        (if claim.toOrdinal ≤ dep.toOrdinal then some .excludedStartOrPrior
         else if claim.toOrdinal ≤ deadline.toOrdinal then some .alive
         else some .extinguished) := by
  rw [depositClaimExactModel_adapter]
  by_cases h1 : claim.toOrdinal ≤ dep.toOrdinal
  · simp [depositExactOptionYmdValid, hd, hc, hvDep, hvClaim, hfin, h1]
  · by_cases h2 : claim.toOrdinal ≤ deadline.toOrdinal
    · simp [depositExactOptionYmdValid, hd, hc, hvDep, hvClaim, hfin, h1, h2]
    · simp [depositExactOptionYmdValid, hd, hc, hvDep, hvClaim, hfin, h1, h2]

/-- 第 574 条第 2 款缺历或计算未定传播证明：日期均合法、提存日与领取日均已知但五年期间计算
返回任意 `.unknown reason` 时，公开入口返回同一未知原因。 -/
theorem depositClaimExactModel_final_unknown
    {sched : DaySchedule} {f : DepositClaimExactFacts}
    {dep claim : Ymd} {reason : TimeUnknownReason}
    (hd : f.depositDate = some dep)
    (hc : f.claimDate = some claim)
    (hvDep : dep.valid = true)
    (hvClaim : claim.valid = true)
    (hfin : computePeriodEnd dep (.years 5) .excludeStartDay f.holidayPolicy sched =
      .unknown reason) :
    depositClaimExactModel.expected sched f = .unknown reason := by
  rw [depositClaimExactModel_adapter]
  simp [depositExactOptionYmdValid, hd, hc, hvDep, hvClaim, hfin]

/-- 五年公历跨度的闰年分歧见证：`2023-03-11` 提存、`2028-03-11` 行使，五年跨度为 1827 日，
当日仍在领取权存续期内；`2028-03-12` 已消灭。旧模块 1826 日近似会在 `2028-03-11` 提前认定消灭。
本见证传入 `.noRollover`，仅比较未顺延的公历跨度，不适用第二百零三条末日顺延
（若按默认 `.rolloverToNextWorkday`，`2028-03-11` 星期六顺延至 `2028-03-13`，两日均存续）。 -/
theorem depositClaimExactModel_leap_year_divergence :
    let sched := depositWeekdayReplaySchedule.classify
    let result (f : DepositClaimExactFacts) : Option DepositClaimPeriodStatus :=
      match depositClaimExactModel.expected sched f with
      | .determined status => status
      | .unknown _ => none
    result
      { depositDate := some ⟨2023, 3, 11⟩
      , claimDate := some ⟨2028, 3, 11⟩
      , holidayPolicy := .noRollover } = some .alive ∧
    result
      { depositDate := some ⟨2023, 3, 11⟩
      , claimDate := some ⟨2028, 3, 12⟩
      , holidayPolicy := .noRollover } = some .extinguished := by
  simp only [depositClaimExactModel_adapter]
  decide

/-- 五年公历跨度的非闰世纪反向分歧见证：`2097-01-01` 提存，跨 2100 年非闰年，
五年期间末日为 `2102-01-01`（共 1825 日）；`2102-01-02` 精确入口已认定消灭，
但旧 1826 日近似仍认为存续（起算日 + 1826 日正好为 `2102-01-02`）。
本见证传入 `.noRollover`，仅比较未顺延的公历跨度，不适用第二百零三条末日顺延
（若按默认 `.rolloverToNextWorkday`，`2102-01-01` 为星期日需核对后续工作日，且该日期超出
回归夹具 2000–2045 年范围，将返回 `.unknown .missingHolidayData`）。 -/
theorem depositClaimExactModel_nonleap_century_divergence :
    let sched := depositWeekdayReplaySchedule.classify
    let result (f : DepositClaimExactFacts) : Option DepositClaimPeriodStatus :=
      match depositClaimExactModel.expected sched f with
      | .determined status => status
      | .unknown _ => none
    result
      { depositDate := some ⟨2097, 1, 1⟩
      , claimDate := some ⟨2102, 1, 1⟩
      , holidayPolicy := .noRollover } = some .alive ∧
    result
      { depositDate := some ⟨2097, 1, 1⟩
      , claimDate := some ⟨2102, 1, 2⟩
      , holidayPolicy := .noRollover } = some .extinguished ∧
    (⟨2097, 1, 1⟩ : Ymd).toOrdinal + 1826 = (⟨2102, 1, 2⟩ : Ymd).toOrdinal := by
  simp only [depositClaimExactModel_adapter]
  decide

/-- 第 574 条第 2 款 + 第二百零三条 2029 年五一假期顺延见证：`2024-05-01` 提存，
五年期间届满日 `2029-05-01` 逢回归夹具中的法定休假日顺延至 `2029-05-02`；当日行使领取权仍存续，
次日已消灭。本见证的 `2029-05-02` 为回归夹具中的假设工作日（国务院第 795 号令自 2025 年 1 月 1 日起将
5 月 2 日也列为假日，实际适用应以当年官方放假安排为准）。 -/
theorem depositClaimExactModel_may2029_rollover :
    let sched := depositMay2029ReplaySchedule.classify
    let result (f : DepositClaimExactFacts) : Option DepositClaimPeriodStatus :=
      match depositClaimExactModel.expected sched f with
      | .determined status => status
      | .unknown _ => none
    result
      { depositDate := some ⟨2024, 5, 1⟩
      , claimDate := some ⟨2029, 5, 2⟩
      , holidayPolicy := .rolloverToNextWorkday } = some .alive ∧
    result
      { depositDate := some ⟨2024, 5, 1⟩
      , claimDate := some ⟨2029, 5, 3⟩
      , holidayPolicy := .rolloverToNextWorkday } = some .extinguished := by
  simp only [depositClaimExactModel_adapter]
  decide

/-- 缺历回归见证：上述 2029 年五一算例在日历缺少 `2029-05-01` 时返回 `.unknown .missingHolidayData`。 -/
theorem depositClaimExactModel_missing_calendar :
    let sched := depositMay2029MissingMay1ReplaySchedule.classify
    depositClaimExactModel.expected sched
      { depositDate := some ⟨2024, 5, 1⟩
      , claimDate := some ⟨2029, 5, 2⟩
      , holidayPolicy := .rolloverToNextWorkday } =
      .unknown .missingHolidayData := by
  simp only [depositClaimExactModel_adapter]
  decide

end CnLaw.Semantics.PerformanceDepositExactPeriod
