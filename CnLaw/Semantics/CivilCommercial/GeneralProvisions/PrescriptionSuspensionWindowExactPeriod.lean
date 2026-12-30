import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.PrescriptionSuspensionWindow
import CnLaw.Semantics.Shared.StatutoryTimePeriodBridge

/-!
# 民法典第 194 条诉讼时效中止「最后六个月窗口 + 满六个月宽限」精确公历入口

本模块处理 `#2260` 第 16 项（`CnLaw/Semantics/CivilCommercial/GeneralProvisions/
PrescriptionSuspensionWindow.lean`）：旧模块以 `sixMonthsDays = 180` 的固定日数近似《民法典》
第 194 条的「最后六个月」与「自中止时效的原因消除之日起满六个月」。本模块不改动旧模块的公开
签名，新增以多年度法定节假日历 `CnLaw.TimePeriod.StatutoryHolidayCalendar`（`#2003`）为输入
的精确公历入口 `evaluateArt194ExactPeriod`：

1. **最后六个月窗口**：以未顺延的原始届满日为锚，`suspensionTailStart? rawUnadjustedExpiry 6`
   给出最后六个自然月的第一日（`subMonthsClamped? 6` 的次日）——节假日顺延不压缩该窗口；
2. **障碍延续进入窗口**：第 194 条第 1 款只要求障碍存在于「诉讼时效期间的最后六个月内」。
   窗口起算日取期间起算日与尾窗第一日的较晚者 `winStart := maxYmd periodStart tailStart`，
   消除日 `c < winStart` 的（含起算日之前已完全消除的障碍）不成立中止；起算日之前已经发生、
   但仍未消除并延续进入窗口的障碍同样成立中止。该口径与 `TimePeriod.applyObstacleToState`
   的 `winStart := maxYmd currentStart tailStart` 一致；本口径同时修正了
   `StatutoryTimePeriodBridge.evaluateArt194Exact` 把「障碍早于期间起算日」误判为
   `.chronologyViolation` 的输入域收窄；
3. **满六个月宽限**：中止成立且原因于第 `c` 日消除的，届满日为 `c` 加六个公历月（起算日不计入，
   `excludeStartDay`），末日固定按第 203 条顺延至下一工作日（本入口不采用调用方指定的
   `.noRollover`；第 204 条「法律另有规定或当事人另有约定」的例外情形不在本入口建模范围内）；
   缺日历数据或通知冲突按 `.missingHolidayData` / `.scheduleConflict` 失效关闭；
4. **不缩短**：任何 `.extended eff` 结果都满足 `originalEffectiveExpiry ≤ eff`；
   第（五）项兜底未作个案认定时保持 `.undeterminedObstacle`，原因尚未消除时保持 `.pending`。

本模块不建模障碍事实认定、第 188 条三年普通期间与第 195 条中断，这些仍由既有模块承载。
-/

namespace CnLaw.Semantics.PrescriptionSuspensionWindowExactPeriod

open CnLaw CnLaw.LawSource CnLaw.LegalModel
open CnLaw.TimePeriod
open CnLaw.Semantics.PrescriptionSuspensionWindow
open CnLaw.Semantics.StatutoryTimePeriodBridge

/-- 第 194 条精确公历入口（多年度法定节假日历版）：输入同 `Art194ExactInput`，日历取
`StatutoryHolidayCalendar`。非法日期返回 `.invalidDate`；期间起止日与障碍发生日逆序返回
`.chronologyViolation`；满六个月末日固定按第 203 条顺延（不采用调用方指定的 `.noRollover`）；
障碍不早于期间起算日且输入为默认顺延策略时，与 `evaluateArt194Exact cal.classify` 逐点一致。 -/
@[legal_model] def evaluateArt194ExactPeriod
    (cal : StatutoryHolidayCalendar) (inp : Art194ExactInput) :
    TimeOutcome Art194ExactOutcome :=
  if !inp.periodStart.valid || !inp.rawUnadjustedExpiry.valid ||
     !inp.originalEffectiveExpiry.valid || !inp.obstacleStart.valid then
    .unknown .invalidDate
  else if inp.rawUnadjustedExpiry.lt inp.periodStart ||
          inp.originalEffectiveExpiry.lt inp.rawUnadjustedExpiry ||
          inp.originalEffectiveExpiry.lt inp.obstacleStart then
    .unknown .chronologyViolation
  else
    match suspensionTailStart? inp.rawUnadjustedExpiry 6 with
    | none => .unknown .invalidDate
    | some tailStart =>
      match inp.causeCleared with
      | some c =>
        if !c.valid then .unknown .invalidDate
        else if c.lt inp.obstacleStart then .unknown .chronologyViolation
        else if c.lt (maxYmd inp.periodStart tailStart) then
          .determined (.normal inp.originalEffectiveExpiry)
        else
          match assessArt194Obstacle inp.listedObstacle inp.otherResidual with
          | .negated => .determined (.normal inp.originalEffectiveExpiry)
          | .undetermined => .determined .undeterminedObstacle
          | .established =>
            match cal.computePeriodEnd c (.months 6) .excludeStartDay .rolloverToNextWorkday with
            | .unknown r => .unknown r
            | .determined graceEnd =>
              .determined (.extended (maxYmd inp.originalEffectiveExpiry graceEnd))
      | none =>
        if inp.originalEffectiveExpiry.lt tailStart then
          .determined (.normal inp.originalEffectiveExpiry)
        else
          match assessArt194Obstacle inp.listedObstacle inp.otherResidual with
          | .negated => .determined (.normal inp.originalEffectiveExpiry)
          | .undetermined => .determined .undeterminedObstacle
          | .established => .determined .pending

@[legal_source] def civilCodeArt194ExactPeriodSource : SourceText :=
  SourceText.inEdition ⟨"cn_03_001", "2021-01-01"⟩ (.ordinary 194) "1-2"
    "在诉讼时效期间的最后六个月内，因下列障碍，不能行使请求权的，诉讼时效中止：（一）不可抗力；（二）无民事行为能力人或者限制民事行为能力人没有法定代理人，或者法定代理人死亡、丧失民事行为能力、丧失代理权；（三）继承开始后未确定继承人或者遗产管理人；（四）权利人被义务人或者其他人控制；（五）其他导致权利人不能行使请求权的障碍。自中止时效的原因消除之日起满六个月，诉讼时效期间届满。"

@[legal_model] def art194ExactPeriodModel :
    LegalModel (StatutoryHolidayCalendar → Art194ExactInput → TimeOutcome Art194ExactOutcome) :=
  ⟨{ source := civilCodeArt194ExactPeriodSource, methods := [.literal, .systematic]
     conclusion := "诉讼时效最后六个自然月内的中止障碍与原因消除后满六个自然月宽限期按多年度法定节假日历精确公历核算，并保留第（五）项兜底未决态；起算前已发生但延续进入最后六个月的障碍同样成立中止。"
     scopeNote := "仅核算第 194 条中止窗口、满六个月宽限及第 200–203 条公历期间与节假日顺延，不含障碍事实认定、三年普通期间与中断。"
     externalFacts := ["经核验的多年度法定节假日日历表、时效起止日、障碍发生与消除日、前四项及第（五）项兜底障碍认定。"] },
    evaluateArt194ExactPeriod⟩

/-- 一致性定理：障碍不早于期间起算日、期间不短于六个月（`periodStart ≤ tailStart`，桥接入口
与内核 `maxYmd` 窗口起算日重合）、且输入策略为第 203 条默认顺延时，本模块的多年度日历入口与
`StatutoryTimePeriodBridge.evaluateArt194Exact`（`cal.classify` 日历）逐点一致。短于六个月的
期间保留桥接入口的既有尾窗口径，与本入口内核口径的差异属桥侧后续整改范围。 -/
theorem art194_exact_period_agrees_with_bridge
    (cal : StatutoryHolidayCalendar) (inp : Art194ExactInput) {tailStart : Ymd}
    (hnoPre : inp.obstacleStart.lt inp.periodStart = false)
    (hpolicy : inp.holidayPolicy = .rolloverToNextWorkday)
    (htail : suspensionTailStart? inp.rawUnadjustedExpiry 6 = some tailStart)
    (htailStart : inp.periodStart.le tailStart = true) :
    evaluateArt194ExactPeriod cal inp = evaluateArt194Exact cal.classify inp := by
  unfold evaluateArt194ExactPeriod evaluateArt194Exact
  simp only [StatutoryHolidayCalendar.computePeriodEnd, maxYmd, hnoPre, hpolicy, htail, htailStart,
    Bool.or_false]
  rfl

/-- 全称边界定理（第 194 条第 1 款）：原因在窗口起算日（`maxYmd periodStart tailStart`）之前
已消除的（`c < winStart`），中止不成立，届满日仍为原有效届满日（与障碍认定无关）。 -/
theorem art194_exact_period_cleared_before_window_normal
    {cal : StatutoryHolidayCalendar} {inp : Art194ExactInput} {tailStart c : Ymd}
    (hvalid : inp.periodStart.valid = true ∧ inp.rawUnadjustedExpiry.valid = true ∧
              inp.originalEffectiveExpiry.valid = true ∧ inp.obstacleStart.valid = true)
    (hchron : inp.rawUnadjustedExpiry.lt inp.periodStart = false ∧
              inp.originalEffectiveExpiry.lt inp.rawUnadjustedExpiry = false ∧
              inp.originalEffectiveExpiry.lt inp.obstacleStart = false)
    (htail : suspensionTailStart? inp.rawUnadjustedExpiry 6 = some tailStart)
    (hc : inp.causeCleared = some c) (hcv : c.valid = true)
    (hco : c.lt inp.obstacleStart = false)
    (hbefore : c.lt (maxYmd inp.periodStart tailStart) = true) :
    evaluateArt194ExactPeriod cal inp = .determined (.normal inp.originalEffectiveExpiry) := by
  unfold evaluateArt194ExactPeriod
  rcases hvalid with ⟨hv1, hv2, hv3, hv4⟩
  rcases hchron with ⟨hc0, hc0', hc2⟩
  simp only [hv1, hv2, hv3, hv4, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hc0, hc0', hc2, htail, hc, hcv, hco, hbefore]

/-- 全称边界定理（第 194 条第 1 款，起算前已消除子域）：障碍先于期间起算日发生
（`obstacleStart < periodStart`）、且在期间起算日之前已消除（`c < periodStart`，故亦有
`c < maxYmd periodStart tailStart`）的，期间尚未开始即不存在可中止的时效，中止不成立，
届满日仍为原有效届满日；与内核 `applyObstacleToState` 的
`winStart := maxYmd currentStart tailStart` 口径一致。 -/
theorem art194_exact_period_cleared_before_period_start_normal
    {cal : StatutoryHolidayCalendar} {inp : Art194ExactInput} {tailStart c : Ymd}
    (hvalid : inp.periodStart.valid = true ∧ inp.rawUnadjustedExpiry.valid = true ∧
              inp.originalEffectiveExpiry.valid = true ∧ inp.obstacleStart.valid = true)
    (hchron : inp.rawUnadjustedExpiry.lt inp.periodStart = false ∧
              inp.originalEffectiveExpiry.lt inp.rawUnadjustedExpiry = false ∧
              inp.originalEffectiveExpiry.lt inp.obstacleStart = false)
    (htail : suspensionTailStart? inp.rawUnadjustedExpiry 6 = some tailStart)
    (hc : inp.causeCleared = some c) (hcv : c.valid = true)
    (hco : c.lt inp.obstacleStart = false)
    (_hpre : inp.obstacleStart.lt inp.periodStart = true)
    (_hbefore : c.lt inp.periodStart = true)
    (hwin : c.lt (maxYmd inp.periodStart tailStart) = true) :
    evaluateArt194ExactPeriod cal inp = .determined (.normal inp.originalEffectiveExpiry) := by
  unfold evaluateArt194ExactPeriod
  rcases hvalid with ⟨hv1, hv2, hv3, hv4⟩
  rcases hchron with ⟨hc0, hc0', hc2⟩
  simp only [hv1, hv2, hv3, hv4, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hc0, hc0', hc2, htail, hc, hcv, hco, hwin]

@[legal_auxiliary "纯公历序数比较辅助：Ymd.le 蕴含 toOrdinal 不大于"]
private theorem ymd_ordinal_le_of_le {a b : Ymd} (ha : a.valid = true) (hb : b.valid = true)
    (h : a.le b = true) : a.toOrdinal ≤ b.toOrdinal := by
  unfold Ymd.le at h
  have h' : (a == b) = true ∨ a.lt b = true := by simpa using h
  rcases h' with heq | hlt
  · have : a = b := beq_iff_eq.mp heq
    subst this
    exact Nat.le_refl _
  · exact Nat.le_of_lt ((toOrdinal_lt_iff ha hb).mpr hlt)

@[legal_auxiliary "纯公历序数辅助：maxYmd 的序数不小于其左参数"]
private theorem maxYmd_ordinal_ge_left {a b : Ymd} (ha : a.valid = true) (hb : b.valid = true) :
    a.toOrdinal ≤ (maxYmd a b).toOrdinal := by
  unfold maxYmd
  by_cases h : a.le b = true
  · simp only [h, ↓reduceIte]
    exact ymd_ordinal_le_of_le ha hb h
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_refl _

/-- 全称安全定理（第 194 条第 2 款）：中止不缩短期间——凡返回 `.extended eff` 的，
结果届满日不早于原有效届满日。 -/
theorem art194_exact_period_extended_not_before_original
    {cal : StatutoryHolidayCalendar} {inp : Art194ExactInput} {eff : Ymd}
    (heval : evaluateArt194ExactPeriod cal inp = .determined (.extended eff)) :
    inp.originalEffectiveExpiry.toOrdinal ≤ eff.toOrdinal := by
  unfold evaluateArt194ExactPeriod at heval
  split at heval
  · cases heval
  · split at heval
    · cases heval
    · cases htail : suspensionTailStart? inp.rawUnadjustedExpiry 6 with
      | none => simp [htail] at heval
      | some tailStart =>
        cases hc : inp.causeCleared with
        | none =>
          simp only [htail, hc] at heval
          split at heval
          · cases heval
          · cases hobs : assessArt194Obstacle inp.listedObstacle inp.otherResidual with
            | negated => simp [hobs] at heval
            | undetermined => simp [hobs] at heval
            | established => simp [hobs] at heval
        | some c =>
          simp only [htail, hc] at heval
          split at heval
          · cases heval
          · split at heval
            · cases heval
            · split at heval
              · cases heval
              · cases hobs : assessArt194Obstacle inp.listedObstacle inp.otherResidual with
                | negated => simp [hobs] at heval
                | undetermined => simp [hobs] at heval
                | established =>
                  simp only [hobs] at heval
                  cases hcomp : cal.computePeriodEnd c (.months 6) .excludeStartDay .rolloverToNextWorkday with
                  | unknown _ => simp [hcomp] at heval
                  | determined graceEnd =>
                    simp only [hcomp, TimeOutcome.determined.injEq, Art194ExactOutcome.extended.injEq] at heval
                    subst heval
                    have hgraceValid : graceEnd.valid = true := computePeriodEnd_valid hcomp
                    have hOrigValid : inp.originalEffectiveExpiry.valid = true := by
                      cases h1 : inp.periodStart.valid <;> cases h2 : inp.rawUnadjustedExpiry.valid <;>
                      cases h3 : inp.originalEffectiveExpiry.valid <;> cases h4 : inp.obstacleStart.valid <;>
                      simp_all
                    exact maxYmd_ordinal_ge_left hOrigValid hgraceValid

/-- 合成见证日历条目：2000-01-01..2045-12-31 全部按工作日处理（`weekendsAreHolidays := false`，
无法定休假日）。仅用于隔离节假日顺延的纯公历边界见证，非真实法定节假日数据。 -/
@[legal_auxiliary "见证用合成全工作日日历条目：非真实法定节假日数据，仅用于边界测试"]
def allWorkdayWitnessEntry : AnnualHolidayEntry := {
  targetYear := 2000
  rangeStart := ⟨2000, 1, 1⟩
  rangeEnd := ⟨2045, 12, 31⟩
  statutoryHolidays := []
  workingWeekends := []
  weekendsAreHolidays := false
  provenance := { documentNumber := "synthetic-witness-fixture"
                  officialUrl := "https://example.invalid/synthetic-witness"
                  publicDomainOfficialNotice := false }
}

/-- 合成见证日历：区间内恒为工作日（非真实法定节假日数据）。 -/
@[legal_auxiliary "见证用合成全工作日日历：非真实法定节假日数据，仅用于边界测试"]
def allWorkdayWitnessCalendar : StatutoryHolidayCalendar :=
  { calendarId := "synthetic-all-workday-2000-2045"
    entries := [allWorkdayWitnessEntry] }

/-- 合成见证日历条目：2024 年 10 月 1 日至 7 日按休假日、其余按工作日处理（合成数据，仅用于
验证第 203 条末日顺延与缺历失效关闭边界，非官方放假通知）。 -/
@[legal_auxiliary "见证用合成 2024 国庆休假日历条目：合成数据，非官方放假通知"]
def nationalDay2024WitnessEntry : AnnualHolidayEntry := {
  targetYear := 2024
  rangeStart := ⟨2024, 1, 1⟩
  rangeEnd := ⟨2024, 12, 31⟩
  statutoryHolidays := [⟨2024, 10, 1⟩, ⟨2024, 10, 2⟩, ⟨2024, 10, 3⟩, ⟨2024, 10, 4⟩,
    ⟨2024, 10, 5⟩, ⟨2024, 10, 6⟩, ⟨2024, 10, 7⟩]
  workingWeekends := []
  weekendsAreHolidays := false
  provenance := { documentNumber := "synthetic-witness-fixture"
                  officialUrl := "https://example.invalid/synthetic-witness"
                  publicDomainOfficialNotice := false }
}

/-- 合成见证日历：2024 年国庆休假日历（合成数据）。 -/
@[legal_auxiliary "见证用合成 2024 国庆休假日历：合成数据，非官方放假通知"]
def nationalDay2024WitnessCalendar : StatutoryHolidayCalendar :=
  { calendarId := "synthetic-2024-national-day-witness"
    entries := [nationalDay2024WitnessEntry] }

/-- 合成见证日历条目：2025-01-02 同时记载为法定休假日与调休工作日（合成冲突数据，仅用于
通知冲突失效关闭边界，非官方放假通知）。 -/
@[legal_auxiliary "见证用合成冲突日历条目：合成数据，非官方放假通知"]
def conflict2025WitnessEntry : AnnualHolidayEntry := {
  targetYear := 2025
  rangeStart := ⟨2025, 1, 1⟩
  rangeEnd := ⟨2025, 1, 2⟩
  statutoryHolidays := [⟨2025, 1, 2⟩]
  workingWeekends := [⟨2025, 1, 2⟩]
  weekendsAreHolidays := false
  provenance := { documentNumber := "synthetic-witness-fixture"
                  officialUrl := "https://example.invalid/synthetic-witness"
                  publicDomainOfficialNotice := false }
}

/-- 合成见证日历：同一末日同时被列为法定休假日与调休工作日（合成冲突数据）。 -/
@[legal_auxiliary "见证用合成冲突日历：合成数据，非官方放假通知"]
def conflict2025WitnessCalendar : StatutoryHolidayCalendar :=
  { calendarId := "synthetic-2025-conflict-witness"
    entries := [conflict2025WitnessEntry] }

/-- 见证（第 194 条第 1 款延续障碍）：障碍早于期间起算日（`2021-01-01 < 2021-03-12`）发生但
延续进入最后六个月（消除日 `2023-10-01`，不早于尾窗第一日 `2023-09-12`），中止成立并延长至
六公历月后的 `2024-04-01`。 -/
theorem art194_exact_period_preperiod_obstacle_still_suspends :
    evaluateArt194ExactPeriod allWorkdayWitnessCalendar
      ⟨⟨2021, 3, 12⟩, ⟨2024, 3, 11⟩, ⟨2024, 3, 11⟩, ⟨2021, 1, 1⟩, some ⟨2023, 10, 1⟩,
        .established, none, .noRollover⟩ = .determined (.extended ⟨2024, 4, 1⟩) := by
  decide

/-- 见证（第 194 条第 2 款）：障碍持续超过原届满日（`2024-03-11`）至 `2025-01-15` 才消除的，
届满日延至 `2025-07-15`（消除日起六个公历月）。 -/
theorem art194_exact_period_obstacle_persists_past_expiry :
    evaluateArt194ExactPeriod allWorkdayWitnessCalendar
      ⟨⟨2021, 3, 12⟩, ⟨2024, 3, 11⟩, ⟨2024, 3, 11⟩, ⟨2023, 10, 1⟩, some ⟨2025, 1, 15⟩,
        .established, none, .noRollover⟩ = .determined (.extended ⟨2025, 7, 15⟩) := by
  decide

/-- 见证（第 194 条第 1 款，起算前已消除 · 对照一）：期间起算日 `2024-05-01`、原始及有效届满日
`2024-08-01`（期间仅三个月，尾窗第一日 `2024-02-02`），障碍自 `2024-03-01` 起、于
`2024-04-30`（起算日之前）消除；障碍与时效期间无一日重合，中止不成立，届满日仍为
`2024-08-01`。 -/
theorem art194_exact_period_preperiod_cleared_before_start_normal :
    evaluateArt194ExactPeriod allWorkdayWitnessCalendar
      ⟨⟨2024, 5, 1⟩, ⟨2024, 8, 1⟩, ⟨2024, 8, 1⟩, ⟨2024, 3, 1⟩, some ⟨2024, 4, 30⟩,
        .established, none, .rolloverToNextWorkday⟩ = .determined (.normal ⟨2024, 8, 1⟩) := by
  decide

/-- 见证（第 194 条第 1 款，起算日消除 · 对照二）：同一三个月期间，障碍于起算日当日
`2024-05-01` 消除；消除日不早于 `winStart = maxYmd 2024-05-01 2024-02-02 = 2024-05-01`，
中止成立，届满日延至消除日起六个公历月后的 `2024-11-01`。 -/
theorem art194_exact_period_cleared_on_start_day_suspends :
    evaluateArt194ExactPeriod allWorkdayWitnessCalendar
      ⟨⟨2024, 5, 1⟩, ⟨2024, 8, 1⟩, ⟨2024, 8, 1⟩, ⟨2024, 3, 1⟩, some ⟨2024, 5, 1⟩,
        .established, none, .rolloverToNextWorkday⟩ = .determined (.extended ⟨2024, 11, 1⟩) := by
  decide

/-- 见证（第 194 条第 1 款，延续进入窗口 · 对照三）：同一三个月期间，障碍于 `2024-05-02`
（起算日次日）消除；中止成立，届满日延至 `2024-11-02`。 -/
theorem art194_exact_period_cleared_after_start_suspends :
    evaluateArt194ExactPeriod allWorkdayWitnessCalendar
      ⟨⟨2024, 5, 1⟩, ⟨2024, 8, 1⟩, ⟨2024, 8, 1⟩, ⟨2024, 3, 1⟩, some ⟨2024, 5, 2⟩,
        .established, none, .rolloverToNextWorkday⟩ = .determined (.extended ⟨2024, 11, 2⟩) := by
  decide

/-- 见证（第 194 条第 1 款 + 第 202 条月末无对应日钳制）：`2023-08-31` 倒推六个月钳制为
`2023-02-28`，再加六个月得 `2023-08-28`（早于原届满日 3 日）；故最后六个月窗口自次日
`2023-03-01` 起算（`suspensionTailStart?`）。闰年 `2024-08-31` 倒推得 `2024-02-29`、窗口自
`2024-03-01` 起，而 `2024-02-29` 加六个月得 `2024-08-29`（仍早于 `2024-08-31` 两日）。 -/
@[legal_auxiliary "第 202 条月末无对应日钳制下倒推/后推六个月不对称的纯日期见证，支撑第 194 条窗口边界解释"]
theorem art194_six_month_backward_forward_asymmetry :
    (⟨2023, 8, 31⟩ : Ymd).subMonthsClamped? 6 = some ⟨2023, 2, 28⟩ ∧
    (⟨2023, 2, 28⟩ : Ymd).addMonthsClamped? 6 = some ⟨2023, 8, 28⟩ ∧
    (⟨2023, 8, 28⟩ : Ymd).toOrdinal < (⟨2023, 8, 31⟩ : Ymd).toOrdinal ∧
    suspensionTailStart? ⟨2023, 8, 31⟩ 6 = some ⟨2023, 3, 1⟩ ∧
    (⟨2024, 8, 31⟩ : Ymd).subMonthsClamped? 6 = some ⟨2024, 2, 29⟩ ∧
    suspensionTailStart? ⟨2024, 8, 31⟩ 6 = some ⟨2024, 3, 1⟩ ∧
    (⟨2024, 2, 29⟩ : Ymd).addMonthsClamped? 6 = some ⟨2024, 8, 29⟩ ∧
    (⟨2024, 8, 29⟩ : Ymd).toOrdinal < (⟨2024, 8, 31⟩ : Ymd).toOrdinal := by
  decide

/-- 见证（第 194 条第 2 款 + 第 203 条末日顺延）：原届满日 `2024-09-30`，原因 `2024-04-01`
消除，满六个月末日 `2024-10-01` 落入 10 月 1–7 日休假日块，顺延至 `2024-10-08`。 -/
theorem art194_exact_period_grace_holiday_rollover_witness :
    evaluateArt194ExactPeriod nationalDay2024WitnessCalendar
      ⟨⟨2021, 9, 30⟩, ⟨2024, 9, 30⟩, ⟨2024, 9, 30⟩, ⟨2024, 3, 31⟩, some ⟨2024, 4, 1⟩,
        .established, none, .rolloverToNextWorkday⟩ = .determined (.extended ⟨2024, 10, 8⟩) := by
  decide

/-- 见证（第 203 条顺延固定适用 · 策略对照）：与上一见证同一合成国庆日历与输入，仅将调用方
`holidayPolicy` 改为 `.noRollover`；本入口对满六个月末日固定适用第 203 条顺延，不采用调用方
指定的 `.noRollover`，末日 `2024-10-01` 仍顺延至 `2024-10-08`。 -/
theorem art194_exact_period_rollover_fixed_despite_no_rollover_input :
    evaluateArt194ExactPeriod nationalDay2024WitnessCalendar
      ⟨⟨2021, 9, 30⟩, ⟨2024, 9, 30⟩, ⟨2024, 9, 30⟩, ⟨2024, 3, 31⟩, some ⟨2024, 4, 1⟩,
        .established, none, .noRollover⟩ = .determined (.extended ⟨2024, 10, 8⟩) := by
  decide

/-- 见证（缺日历数据失效关闭）：原届满日 `2025-01-01`，原因 `2024-07-02` 消除，满六个月末日
`2025-01-02` 不在所给 2024 年日历覆盖范围内，返回 `.unknown .missingHolidayData` 而非静默
回落到 180 日近似。 -/
theorem art194_exact_period_missing_holiday_data_fails_closed :
    evaluateArt194ExactPeriod nationalDay2024WitnessCalendar
      ⟨⟨2022, 1, 1⟩, ⟨2025, 1, 1⟩, ⟨2025, 1, 1⟩, ⟨2024, 7, 2⟩, some ⟨2024, 7, 2⟩,
        .established, none, .rolloverToNextWorkday⟩ = .unknown .missingHolidayData := by
  decide

/-- 见证（缺历失效关闭 · 策略对照）：与上一见证同一缺历场景，调用方 `holidayPolicy` 改为
`.noRollover`；本入口的缺日历数据失效关闭不随调用方策略旁路，仍返回
`.unknown .missingHolidayData`。 -/
theorem art194_exact_period_missing_data_fails_closed_despite_no_rollover_input :
    evaluateArt194ExactPeriod nationalDay2024WitnessCalendar
      ⟨⟨2022, 1, 1⟩, ⟨2025, 1, 1⟩, ⟨2025, 1, 1⟩, ⟨2024, 7, 2⟩, some ⟨2024, 7, 2⟩,
        .established, none, .noRollover⟩ = .unknown .missingHolidayData := by
  decide

/-- 见证（通知冲突失效关闭 · 策略对照）：与缺历见证同一期间与消除日，合成日历在满六个月
末日 `2025-01-02` 同时记载为法定休假日与调休工作日，内核 `RangeSchedule.classify` 分类为
`.conflict`；调用方 `holidayPolicy` 改为 `.noRollover`，本入口的通知冲突失效关闭不随调用方
策略旁路，仍返回 `.unknown .scheduleConflict`，不擅自择一。 -/
theorem art194_exact_period_schedule_conflict_fails_closed_despite_no_rollover_input :
    evaluateArt194ExactPeriod conflict2025WitnessCalendar
      ⟨⟨2022, 1, 1⟩, ⟨2025, 1, 1⟩, ⟨2025, 1, 1⟩, ⟨2024, 7, 2⟩, some ⟨2024, 7, 2⟩,
        .established, none, .noRollover⟩ = .unknown .scheduleConflict := by
  decide

end CnLaw.Semantics.PrescriptionSuspensionWindowExactPeriod