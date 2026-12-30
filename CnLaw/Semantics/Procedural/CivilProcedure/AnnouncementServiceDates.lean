import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Procedural.CivilProcedure.ServiceOfProcessPeriods

/-!
最高人民法院关于适用《中华人民共和国民事诉讼法》的解释，第138条，法释〔2015〕5号，
2022年第二次修正，自2022-04-10起施行。
https://www.court.gov.cn/fabu/xiangqing/353651.html
自然日序号仅用于计算；事件完整性、日期和其他法律前提须独立核定。
-/
namespace CnLaw.Semantics.CivilProcedure.AnnouncementServiceDates
open CnLaw CnLaw.Organization

@[legal_model] structure NoticeFacts where
  dates : List Nat
  complete : FactStatus
  datesVerified : FactStatus
  specialRequirement : FactStatus
  specialSatisfied : FactStatus
  residencePosting : FactStatus
  recording : FactStatus

/-- 独立输出发出日、特别方式遵循、住所张贴记录义务与记录情况。
    记录缺失的法律后果不由本模型判定。 -/
@[legal_model] def notice : LegalModel (NoticeFacts → Option Nat × FactStatus × FactStatus × FactStatus) :=
  ⟨.literal ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
      "2022-04-10", .ordinary 138, "1"⟩,
      "公告送达可以在法院的公告栏和受送达人住所地张贴公告，也可以在报纸、信息网络等媒体上刊登公告，发出公告日期以最后张贴或者刊登的日期为准。对公告送达方式有特殊要求的，应当按要求的方式进行。公告期满，即视为送达。"⟩
    "以全部已核实事件的最后日期作为发出日；特别要求须另行核对。"
    "不以日期、留痕或特殊方式单独推定送达有效；公告期限和其他前提另核。"
    (supporting := [.related ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
      "2022-04-10", .ordinary 138, "2"⟩,
      "人民法院在受送达人住所地张贴公告的，应当采取拍照、录像等方式记录张贴过程。"⟩ "住所张贴时记录过程。"])
    (externalFacts := ["事件穷尽、日期核实、特殊方式要求及履行、住所张贴和记录。"]),
   fun f =>
    (if f.complete = .established ∧ f.datesVerified = .established
       then f.dates.max? else none,
     f.specialRequirement.not.or f.specialSatisfied,
     f.residencePosting,
     f.recording)⟩

/-- 发出日恰是穷尽且已核实的非空事件集的最大日。 -/
theorem issue_iff (f : NoticeFacts) (d : Nat) :
    (notice.expected f).1 = some d ↔
      f.complete = .established ∧ f.datesVerified = .established ∧
        d ∈ f.dates ∧ ∀ x ∈ f.dates, x ≤ d := by
  simp [notice, List.max?_eq_some_iff, and_assoc]

theorem components (f : NoticeFacts) :
    (notice.expected f).2.1 = f.specialRequirement.not.or f.specialSatisfied ∧
    (notice.expected f).2.2.1 = f.residencePosting ∧
    (notice.expected f).2.2.2 = f.recording := by
  simp [notice]

@[legal_model] def candidateEnd : NoticeFacts → Option Nat := fun f =>
  (notice.expected f).1.map CnLaw.Semantics.ServiceOfProcessPeriods.publicNoticeDeemedDay

/-- 三十日为国内公告的候选期限，适用前提须另核。 -/
@[legal_model] def candidateEndModel : LegalModel (NoticeFacts → Option Nat) :=
  ⟨{ notice.reading with
      conclusion := "以最后发出日试算国内公告三十日，开始日不计入。"
      scopeNote := "不判断国内公告前提、具体起算争议或送达效力。"
      supporting := notice.reading.supporting ++
        [.related (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 95) "1"
          "受送达人下落不明，或者用本节规定的其他方式无法送达的，公告送达。自发出公告之日起，经过三十日，即视为送达。")
          "国内公告的法定前提和三十日；是否适用须另核。",
         .related (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 85) "2"
          "期间以时、日、月、年计算。期间开始的时和日，不计算在期间内。")
          "一般期间起算规则及其对公告期间的适用须另核。"] }, candidateEnd⟩

theorem end_iff (f : NoticeFacts) (d : Nat) :
    candidateEnd f = some (d + 30) ↔
      f.complete = .established ∧ f.datesVerified = .established ∧
        d ∈ f.dates ∧ ∀ x ∈ f.dates, x ≤ d := by
  simp [candidateEnd, CnLaw.Semantics.ServiceOfProcessPeriods.publicNoticeDeemedDay,
    CnLaw.Semantics.ServiceOfProcessPeriods.publicNoticePeriodDays, notice, List.max?_eq_some_iff, and_assoc]

theorem special_iff (f : NoticeFacts) :
    ((notice.expected f).2.1 = .established ↔
      f.specialRequirement = .negated ∨ f.specialSatisfied = .established) ∧
    ((notice.expected f).2.1 = .negated ↔
      f.specialRequirement = .established ∧ f.specialSatisfied = .negated) := by
  cases f with
  | mk ds c v r s p rec =>
    cases r <;> cases s <;> simp [notice, FactStatus.not, FactStatus.or]

@[legal_auxiliary "三态逻辑的计算性质，不引入独立法律判断。"] theorem special_unknown : (FactStatus.not .established).or .undetermined = .undetermined := by rfl

theorem issue_unknown (f : NoticeFacts) (h : f.complete = .undetermined) :
    (notice.expected f).1 = none := by simp [notice, h]

theorem example_dates :
    let f : NoticeFacts := ⟨[1, 3], .established, .established, .negated,
      .undetermined, .established, .undetermined⟩
    (notice.expected f).1 = some 3 ∧ candidateEnd f = some 33 ∧
    (notice.expected f).2.2.1 = .established ∧
    (notice.expected f).2.2.2 = .undetermined := by decide

theorem single_date :
    let f : NoticeFacts := ⟨[1], .established, .established, .negated,
      .undetermined, .negated, .undetermined⟩
    (notice.expected f).1 = some 1 ∧ candidateEnd f = some 31 := by decide

theorem source_positions :
    notice.provision = ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 138, "1"⟩ ∧
    notice.provision.law ≠ .registered "cn_09_003" ∧
    notice.provision.article ≠ .ordinary 139 ∧
    notice.provision.article ≠ .ordinary 140 ∧
    (notice.supporting.map (·.provision.paragraph)) = ["2"] := by decide

theorem supporting_source_exact :
    (notice.supporting.map (·.provision)) =
      [⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
        "2022-04-10", .ordinary 138, "2"⟩] := by decide

theorem unverified_dates (f : NoticeFacts) (h : f.datesVerified = .undetermined) :
    (notice.expected f).1 = none := by simp [notice, h]

/-- The two assessments are separate: no finding of invalid service follows. -/
@[legal_model] structure CombinedResult where
  issueDay : Option Nat
  specialCompliance : FactStatus
  recordingDuty : FactStatus
  recordingCompliance : FactStatus
  deriving DecidableEq, Repr

/-- A conditional duty is undetermined when residence posting is undetermined. -/
@[legal_model] def combined (f : NoticeFacts) : CombinedResult :=
  ⟨(notice.expected f).1, f.specialRequirement.not.or f.specialSatisfied,
    f.residencePosting, f.residencePosting.not.or f.recording⟩

/-- 同一解释同时绑定条件性记录判断与组合结果。 -/
@[legal_model] def combinedModel : LegalModel (NoticeFacts → CombinedResult) :=
  ⟨{ notice.reading with
      conclusion := "最后日期、特别方式及住所张贴记录分别判断；记录履行取决于是否张贴。"
      scopeNote := "不以记录欠缺单独判定送达效力。" }, combined⟩

/-- Exact public result: every field has its own legal and factual inputs. -/
theorem combined_iff (f : NoticeFacts) (d : Nat) (s duty compliance : FactStatus) :
    combined f = ⟨some d, s, duty, compliance⟩ ↔
      (f.complete = .established ∧ f.datesVerified = .established ∧
        d ∈ f.dates ∧ ∀ x ∈ f.dates, x ≤ d) ∧
      s = f.specialRequirement.not.or f.specialSatisfied ∧
      duty = f.residencePosting ∧
      compliance = f.residencePosting.not.or f.recording := by
  simp only [combined, CombinedResult.mk.injEq, issue_iff]
  simp only [eq_comm]

/-- Affirmed and negated conditional compliance are fully characterized. -/
theorem recording_iff (f : NoticeFacts) :
    ((combined f).recordingCompliance = .established ↔
      f.residencePosting = .negated ∨ f.recording = .established) ∧
    ((combined f).recordingCompliance = .negated ↔
      f.residencePosting = .established ∧ f.recording = .negated) := by
  cases f with
  | mk ds c v r s p rec =>
    cases p <;> cases rec <;> simp [combined, FactStatus.not, FactStatus.or]

/-- Calendar bridge requires the selected ordinal to equal the verified issue day.
    The start rule and holiday policy are candidate interpretations, not findings of service. -/
@[legal_model] def calendarEnd (f : NoticeFacts) (date : CnLaw.TimePeriod.Ymd)
    (start : CnLaw.TimePeriod.StartRule) (holiday : CnLaw.TimePeriod.HolidayPolicy)
    (schedule : CnLaw.TimePeriod.DaySchedule) : Option (CnLaw.TimePeriod.TimeOutcome CnLaw.TimePeriod.Ymd) :=
  if (notice.expected f).1 = some date.toOrdinal then
    some (CnLaw.TimePeriod.computePeriodEnd date (.days 30) start holiday schedule)
  else none

/-- 日历运算是可选口径的试算，不认定何种起算或休假政策适用。 -/
@[legal_model] def calendarEndModel : LegalModel
    (NoticeFacts → CnLaw.TimePeriod.Ymd → CnLaw.TimePeriod.StartRule →
      CnLaw.TimePeriod.HolidayPolicy → CnLaw.TimePeriod.DaySchedule →
      Option (CnLaw.TimePeriod.TimeOutcome CnLaw.TimePeriod.Ymd)) :=
  ⟨{ candidateEndModel.reading with
      supporting := candidateEndModel.reading.supporting ++
        [.related (.inEdition ⟨"cn_09_003", "2024-01-01"⟩ (.ordinary 85) "3"
          "期间届满的最后一日是法定休假日的，以法定休假日后的第一日为期间届满的日期。")
          "一般期间末日顺延规则及其对公告期间的适用须另核。"]
      conclusion := "由最后发出日连接三十日试算，起算与休假政策由外部提供。"
      scopeNote := "国内公告期间及其与一般期间规则的关系须另核，不判断送达效力。"
      assumptions := ["使用与期间内核一致的公历序数；两种起算及休假政策为待审口径。"] }, calendarEnd⟩

/-- 固定解释与法律的完整来源及条款组合。 -/
theorem candidateEnd_sources_exact :
    candidateEndModel.provision =
      ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
        "2022-04-10", .ordinary 138, "1"⟩ ∧
    (candidateEndModel.supporting.map (·.provision)) =
      [⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
          "2022-04-10", .ordinary 138, "2"⟩,
       ⟨.registered "cn_09_003", "2024-01-01", .ordinary 95, "1"⟩,
       ⟨.registered "cn_09_003", "2024-01-01", .ordinary 85, "2"⟩] := by decide

/-- 日历试算增加一般期间末日顺延的来源。 -/
theorem calendarEnd_sources_exact :
    calendarEndModel.provision =
      ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
        "2022-04-10", .ordinary 138, "1"⟩ ∧
    (calendarEndModel.supporting.map (·.provision)) =
      [⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
          "2022-04-10", .ordinary 138, "2"⟩,
       ⟨.registered "cn_09_003", "2024-01-01", .ordinary 95, "1"⟩,
       ⟨.registered "cn_09_003", "2024-01-01", .ordinary 85, "2"⟩,
       ⟨.registered "cn_09_003", "2024-01-01", .ordinary 85, "3"⟩] := by decide

/-- 绑定的实际输出与公开函数逐输入一致，不附加事实前提。 -/
theorem candidateEndModel_expected (f : NoticeFacts) :
    candidateEndModel.expected f = candidateEnd f := by rfl

theorem calendarEndModel_expected (f : NoticeFacts) (date : CnLaw.TimePeriod.Ymd)
    (start : CnLaw.TimePeriod.StartRule) (holiday : CnLaw.TimePeriod.HolidayPolicy)
    (schedule : CnLaw.TimePeriod.DaySchedule) :
    calendarEndModel.expected f date start holiday schedule =
      calendarEnd f date start holiday schedule := by rfl

theorem calendarEnd_iff (f : NoticeFacts) (date : CnLaw.TimePeriod.Ymd)
    (start : CnLaw.TimePeriod.StartRule) (holiday : CnLaw.TimePeriod.HolidayPolicy)
    (schedule : CnLaw.TimePeriod.DaySchedule) (out : CnLaw.TimePeriod.TimeOutcome CnLaw.TimePeriod.Ymd) :
    calendarEnd f date start holiday schedule = some out ↔
      (f.complete = .established ∧ f.datesVerified = .established ∧
        date.toOrdinal ∈ f.dates ∧ ∀ x ∈ f.dates, x ≤ date.toOrdinal) ∧
      out = CnLaw.TimePeriod.computePeriodEnd date (.days 30) start holiday schedule := by
  rw [← issue_iff f date.toOrdinal]
  by_cases h : (notice.expected f).1 = some date.toOrdinal <;> simp [calendarEnd, h, eq_comm]

theorem combined_unknowns :
    let f : NoticeFacts := ⟨[1, 3], .established, .established, .established,
      .undetermined, .established, .undetermined⟩
    combined f = ⟨some 3, .undetermined, .established, .undetermined⟩ ∧
    combined {f with residencePosting := .undetermined, recording := .negated} =
      ⟨some 3, .undetermined, .undetermined, .undetermined⟩ ∧
    combined {f with residencePosting := .negated, recording := .negated} =
      ⟨some 3, .undetermined, .negated, .established⟩ := by decide

/-- The combined result includes an unavailable issue day. -/
theorem combined_all (f : NoticeFacts) :
    combined f = ⟨(notice.expected f).1, f.specialRequirement.not.or f.specialSatisfied,
      f.residencePosting, f.residencePosting.not.or f.recording⟩ := by rfl

theorem recording_undetermined_iff (f : NoticeFacts) :
    (combined f).recordingCompliance = .undetermined ↔
      (f.residencePosting = .established ∧ f.recording = .undetermined) ∨
      (f.residencePosting = .undetermined ∧ f.recording ≠ .established) := by
  cases f with
  | mk ds c v r s p rec =>
    cases p <;> cases rec <;> simp [combined, FactStatus.not, FactStatus.or]

theorem calendarEnd_none_iff (f : NoticeFacts) (date : CnLaw.TimePeriod.Ymd)
    (start : CnLaw.TimePeriod.StartRule) (holiday : CnLaw.TimePeriod.HolidayPolicy)
    (schedule : CnLaw.TimePeriod.DaySchedule) :
    calendarEnd f date start holiday schedule = none ↔
      (notice.expected f).1 ≠ some date.toOrdinal := by
  simp [calendarEnd]

theorem calendarEnd_noRollover_schedule_independent (f : NoticeFacts)
    (date : CnLaw.TimePeriod.Ymd) (start : CnLaw.TimePeriod.StartRule)
    (a b : CnLaw.TimePeriod.DaySchedule) :
    calendarEnd f date start .noRollover a = calendarEnd f date start .noRollover b := by
  simp only [calendarEnd]
  split
  · simp [CnLaw.TimePeriod.computePeriodEnd, CnLaw.TimePeriod.computeRawPeriodEnd]
  · rfl

theorem calendarEnd_rollover_raw (f : NoticeFacts) (date raw : CnLaw.TimePeriod.Ymd)
    (start : CnLaw.TimePeriod.StartRule) (schedule : CnLaw.TimePeriod.DaySchedule)
    (hissue : (notice.expected f).1 = some date.toOrdinal)
    (hraw : CnLaw.TimePeriod.computeRawPeriodEnd date (.days 30) start schedule = .determined raw) :
    calendarEnd f date start .rolloverToNextWorkday schedule =
      some (CnLaw.TimePeriod.adjustForHoliday schedule raw) := by
  simp [calendarEnd, hissue, CnLaw.TimePeriod.computePeriodEnd, hraw]

theorem calendarEnd_rollover_first_day (f : NoticeFacts) (date raw : CnLaw.TimePeriod.Ymd)
    (start : CnLaw.TimePeriod.StartRule) (schedule : CnLaw.TimePeriod.DaySchedule)
    (hissue : (notice.expected f).1 = some date.toOrdinal)
    (hraw : CnLaw.TimePeriod.computeRawPeriodEnd date (.days 30) start schedule = .determined raw)
    (hvalid : raw.valid = true) :
    (schedule raw = .workday → calendarEnd f date start .rolloverToNextWorkday schedule = some (.determined raw)) ∧
    (schedule raw = .unknown → calendarEnd f date start .rolloverToNextWorkday schedule = some (.unknown .missingHolidayData)) ∧
    (schedule raw = .conflict → calendarEnd f date start .rolloverToNextWorkday schedule = some (.unknown .scheduleConflict)) := by
  rw [calendarEnd_rollover_raw f date raw start schedule hissue hraw]
  constructor
  · intro h
    simp only [CnLaw.TimePeriod.adjustForHoliday, hvalid, Bool.not_true, Bool.false_eq_true, ite_false, CnLaw.TimePeriod.adjustForHoliday.go, h]
  · constructor <;> intro h <;> simp only [CnLaw.TimePeriod.adjustForHoliday, hvalid, Bool.not_true, Bool.false_eq_true, ite_false, CnLaw.TimePeriod.adjustForHoliday.go, h]

end CnLaw.Semantics.CivilProcedure.AnnouncementServiceDates
