import CnLaw.Semantics.CivilCommercial.Company.GeneralProvisions
import CnLaw.Semantics.CivilCommercial.Company.ResolutionRemedies
import CnLaw.Kernel.StatutoryHolidayCalendar

/-! 公司法第 26 条第 2 款。限已确认未被通知参加股东会的股东，仅核验请求期限。 -/
namespace CnLaw.Semantics.CompanyLaw.ResolutionRemedies

open CnLaw CnLaw.TimePeriod
open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.GeneralProvisions

/-- 只为比较 filed 提供上界。未过原末日时无需查日历，此时返回值不代表最终顺延日。 -/
@[legal_auxiliary "纯日期比较，给定跨度、顺延策略与日历，不判定请求效力"]
def comparisonEnd (s : DaySchedule) (policy : HolidayPolicy) (start filed : Ymd)
    (span : PeriodSpec) : TimeOutcome Ymd :=
  match computePeriodEnd start span .excludeStartDay .noRollover s with
  | .unknown why => .unknown why
  | .determined raw =>
    if filed.toOrdinal ≤ raw.toOrdinal then .determined raw
    else computePeriodEnd start span .excludeStartDay policy s

/-- 可传入 StatutoryHolidayCalendar.classify。两处末日是否顺延分别由调用方指定。 -/
@[legal_model] def omittedCalendarTiming :
    LegalModel (DaySchedule → HolidayPolicy → HolidayPolicy →
      Ymd → Option Ymd → Ymd → TimeOutcome Timing) :=
  art26ResolutionRevocable.withExpected
    (fun s annual discovery r known f =>
      if !r.valid || !f.valid || !(known.all Ymd.valid) then .unknown .invalidDate
      else if f.toOrdinal < r.toOrdinal then .determined .inconsistent
      else
        let year := comparisonEnd s annual r f (.years 1)
        match known with
        | none => year.map fun y => timing (.omitted none) r.toOrdinal f.toOrdinal y.toOrdinal 0
        | some k =>
          if k.toOrdinal < r.toOrdinal ∨ f.toOrdinal < k.toOrdinal then .determined .inconsistent
          else
            match year, comparisonEnd s discovery k f (.days 60) with
            | .determined y, .determined d =>
              .determined (timing (.omitted (some k.toOrdinal)) r.toOrdinal f.toOrdinal
                y.toOrdinal (d.toOrdinal - (k.toOrdinal + 60)))
            | .determined y, .unknown why =>
              if y.toOrdinal < f.toOrdinal then .determined .expired else .unknown why
            | .unknown why, .determined d =>
              if d.toOrdinal < f.toOrdinal then .determined .expired else .unknown why
            | .unknown why, .unknown _ => .unknown why)
    (conclusion := "未被通知参加股东会的股东，自知道或应当知道决议作出之日起六十日内请求撤销，且受决议作出之日起一年的限制。")
    (scopeNote := "仅核对日期。知悉日待证时仍检查一年上限。两项顺延口径与假期安排由外部提供，不判定撤销事由或日内截止时刻。")

variable {s : DaySchedule} {a b : HolidayPolicy} {r k f y d : Ymd}

@[legal_auxiliary "原末日以内的日期比较无需查历"]
theorem comparisonEnd_raw {span : PeriodSpec}
    (h : computePeriodEnd r span .excludeStartDay .noRollover s = .determined y)
    (hf : f.toOrdinal ≤ y.toOrdinal) :
    comparisonEnd s a r f span = .determined y := by
  simp [comparisonEnd, h, hf]

@[legal_auxiliary "超过原末日时按给定策略计算日期"]
theorem comparisonEnd_late {span : PeriodSpec}
    (h : computePeriodEnd r span .excludeStartDay .noRollover s = .determined y)
    (hf : y.toOrdinal < f.toOrdinal) :
    comparisonEnd s a r f span = computePeriodEnd r span .excludeStartDay a s := by
  simp [comparisonEnd, h, Nat.not_le.mpr hf]

theorem omittedCalendar_invalid {known : Option Ymd}
    (h : r.valid = false ∨ f.valid = false ∨ known.all Ymd.valid = false) :
    omittedCalendarTiming.expected s a b r known f = .unknown .invalidDate := by
  rcases h with h | h | h <;> simp [omittedCalendarTiming, LegalModel.withExpected, h]

theorem omittedCalendar_order (hr : r.valid) (hk : k.valid) (hf : f.valid)
    (h : k.toOrdinal < r.toOrdinal ∨ f.toOrdinal < k.toOrdinal) :
    omittedCalendarTiming.expected s a b r (some k) f = .determined .inconsistent := by
  simp [omittedCalendarTiming, LegalModel.withExpected, hr, hk, hf, h]

@[legal_auxiliary "比较日期来自期间计算函数的某一策略"]
private theorem comparisonEnd_policy {span : PeriodSpec}
    (h : comparisonEnd s a r f span = .determined y) :
    ∃ p, computePeriodEnd r span .excludeStartDay p s = .determined y := by
  unfold comparisonEnd at h
  split at h
  · contradiction
  · rename_i raw he
    split at h
    · exact ⟨.noRollover, he.trans h⟩
    · exact ⟨a, h⟩

@[legal_auxiliary "顺延后的日期不早于起点加六十天"]
private theorem sixtyDays_lower (hk : k.valid)
    (hd : comparisonEnd s b k f (.days 60) = .determined d) :
    k.toOrdinal + 60 ≤ d.toOrdinal := by
  obtain ⟨p, h⟩ := comparisonEnd_policy hd
  unfold computePeriodEnd at h
  cases he : computeRawPeriodEnd k (.days 60) .excludeStartDay s with
  | unknown why => simp [he] at h
  | determined raw =>
    rw [he] at h
    have eq : raw.toOrdinal = k.toOrdinal + 60 := by
      simp [computeRawPeriodEnd, hk] at he
      split at he
      · rename_i date hd'
        cases he
        exact (addDays?_spec hd').2.2
      · contradiction
    rw [← eq]
    cases p with
    | noRollover => cases h; exact Nat.le_refl _
    | rolloverToNextWorkday => exact (adjustForHoliday_sound h).2.2.2.1

theorem omittedCalendar_missing (hr : r.valid) (hf : f.valid) (h : r.toOrdinal ≤ f.toOrdinal)
    (hy : comparisonEnd s a r f (.years 1) = .determined y) :
    omittedCalendarTiming.expected s a b r none f =
      .determined (if y.toOrdinal < f.toOrdinal then .expired else .needsEvidence) := by
  obtain ⟨_, hyear⟩ := comparisonEnd_policy hy
  have hp := computePeriodEnd_excludeStart_gt hyear
  simp [omittedCalendarTiming, LegalModel.withExpected, hr, hf, Nat.not_lt.mpr h, hy,
    TimeOutcome.map, missing_knowledge _ _ _ _ h hp]

theorem omittedCalendar_known (hr : r.valid) (hk : k.valid) (hf : f.valid)
    (h : r.toOrdinal ≤ k.toOrdinal) (h' : k.toOrdinal ≤ f.toOrdinal)
    (hy : comparisonEnd s a r f (.years 1) = .determined y)
    (hd : comparisonEnd s b k f (.days 60) = .determined d) :
    omittedCalendarTiming.expected s a b r (some k) f =
      .determined (if f.toOrdinal ≤ y.toOrdinal ∧ f.toOrdinal ≤ d.toOrdinal
        then .timely else .expired) := by
  obtain ⟨_, hyear⟩ := comparisonEnd_policy hy
  have hp := computePeriodEnd_excludeStart_gt hyear
  have hs := sixtyDays_lower hk hd
  simp [omittedCalendarTiming, LegalModel.withExpected, hr, hk, hf, hy, hd, timing,
    Nat.not_lt.mpr h, Nat.not_lt.mpr h', Nat.not_lt.mpr (Nat.le_trans h h'),
    Nat.not_le.mpr hp, Nat.add_sub_of_le hs, Nat.le_min, and_comm]

theorem omittedCalendar_premature {known : Option Ymd}
    (hr : r.valid) (hk : known.all Ymd.valid) (hf : f.valid) (h : f.toOrdinal < r.toOrdinal) :
    omittedCalendarTiming.expected s a b r known f = .determined .inconsistent := by
  simp [omittedCalendarTiming, LegalModel.withExpected, hr, hk, hf, h]

theorem omittedCalendar_unknown_year {why : TimeUnknownReason}
    (hr : r.valid) (hf : f.valid) (h : r.toOrdinal ≤ f.toOrdinal)
    (hy : comparisonEnd s a r f (.years 1) = .unknown why) :
    omittedCalendarTiming.expected s a b r none f = .unknown why := by
  simp [omittedCalendarTiming, LegalModel.withExpected, hr, hf, Nat.not_lt.mpr h, hy,
    TimeOutcome.map]

/-- 缺一份日历时另一期间仍可独立排除请求。两份均缺时保留一年上限的原因。 -/
theorem omittedCalendar_partial {why : TimeUnknownReason}
    (hr : r.valid) (hk : k.valid) (hf : f.valid)
    (h : r.toOrdinal ≤ k.toOrdinal) (h' : k.toOrdinal ≤ f.toOrdinal) :
    let result := omittedCalendarTiming.expected s a b r (some k) f
    (comparisonEnd s a r f (.years 1) = .unknown why →
      result = match comparisonEnd s b k f (.days 60) with
        | .determined last => if last.toOrdinal < f.toOrdinal then .determined .expired else .unknown why
        | .unknown _ => .unknown why) ∧
    (comparisonEnd s a r f (.years 1) = .determined y →
      comparisonEnd s b k f (.days 60) = .unknown why →
      result = if y.toOrdinal < f.toOrdinal then .determined .expired else .unknown why) := by
  dsimp only
  constructor
  · intro hy
    cases hd : comparisonEnd s b k f (.days 60) <;>
      simp [omittedCalendarTiming, LegalModel.withExpected, hr, hk, hf, hy, hd,
        Nat.not_lt.mpr h, Nat.not_lt.mpr h', Nat.not_lt.mpr (Nat.le_trans h h')]
  · intro hy hd
    simp [omittedCalendarTiming, LegalModel.withExpected, hr, hk, hf, hy, hd,
      Nat.not_lt.mpr h, Nat.not_lt.mpr h', Nat.not_lt.mpr (Nat.le_trans h h')]

/-- 不顺延时，第 305 天和第 306 天知悉的差异，以及未查明知悉日的分支。 -/
theorem omittedCalendar_leap_crossing :
    let check := fun k => omittedCalendarTiming.expected (StatutoryHolidayCalendar.empty).classify
      .noRollover .noRollover ⟨2027,3,1⟩ k ⟨2028,3,1⟩
    check (some ⟨2027,12,31⟩) = .determined .expired ∧
    check (some ⟨2028,1,1⟩) = .determined .timely ∧
    check none = .determined .needsEvidence ∧
    timing (.omitted (some 306)) 0 366 365 0 = .expired := by decide +kernel

/-- 模拟两项末日同为休假日，任一项不顺延均会改变结果。 -/
theorem omittedCalendar_rollover :
    let s : DaySchedule := fun date =>
      if date = ⟨2028,3,1⟩ then .statutoryHoliday else .workday
    let check := fun p q => omittedCalendarTiming.expected s p q
      ⟨2027,3,1⟩ (some ⟨2028,1,1⟩) ⟨2028,3,2⟩
    check .rolloverToNextWorkday .rolloverToNextWorkday = .determined .timely ∧
    check .noRollover .rolloverToNextWorkday = .determined .expired ∧
    check .rolloverToNextWorkday .noRollover = .determined .expired := by decide +kernel

/-- 一项已过期时，另一项缺历不能掩盖逾期。未过期时保留日历错误。 -/
theorem omittedCalendar_missing_schedule :
    let check := fun s p q => omittedCalendarTiming.expected s p q
      ⟨2027,3,1⟩ (some ⟨2028,1,1⟩) ⟨2028,3,2⟩
    let empty := StatutoryHolidayCalendar.empty.classify
    check empty .noRollover .rolloverToNextWorkday = .determined .expired ∧
    check empty .rolloverToNextWorkday .noRollover = .determined .expired ∧
    check empty .rolloverToNextWorkday .rolloverToNextWorkday = .unknown .missingHolidayData ∧
    check (fun _ => .conflict) .rolloverToNextWorkday .rolloverToNextWorkday =
      .unknown .scheduleConflict := by decide +kernel

theorem omittedCalendar_february :
    let check := omittedCalendarTiming.expected StatutoryHolidayCalendar.empty.classify
      .noRollover .noRollover ⟨2028,2,29⟩ none
    check ⟨2029,2,28⟩ = .determined .needsEvidence ∧
    check ⟨2029,3,1⟩ = .determined .expired ∧
    check ⟨2029,2,29⟩ = .unknown .invalidDate := by decide +kernel

/-! 第 26 条有三条抽取记录。第 1 款只核对既有规则的文字，不进入上述日期函数。 -/
open CnLaw.LegalModel

@[legal_model, legal_non_action]
inductive ResolutionLimit where
  | proceduralOrCharterGround
  | ordinaryDays (days : Nat)
  | minorProceduralException
  | discoveryDays (days : Nat)
  | extinguishedAfterYears (years : Nat)
  deriving DecidableEq, Repr

@[legal_model] def ordinaryFull : LegalModel (List ResolutionLimit) :=
  art26ResolutionRevocable.withExpected
    [.proceduralOrCharterGround, .ordinaryDays 60, .minorProceduralException]
    (scopeNote := "第一款完整事由和但书，轻微瑕疵例外只针对召集程序或表决方式。")

@[legal_model] def ordinaryFullTerms : EnumerationMapping ordinaryFull :=
  ordinaryFull.mapAtoms
    [("公司股东会、董事会的会议召集程序、表决方式违反法律、行政法规或者公司章程，或者决议内容违反公司章程的", .proceduralOrCharterGround),
     ("股东自决议作出之日起六十日内，可以请求人民法院撤销", .ordinaryDays 60),
     ("但是，股东会、董事会的会议召集程序或者表决方式仅有轻微瑕疵，对决议未产生实质影响的除外", .minorProceduralException)]

@[legal_model] def ordinaryRule : LegalModel (List ResolutionLimit) :=
  art26ResolutionRevocable.atSource
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 26) "1"
      "股东自决议作出之日起六十日内，可以请求人民法院撤销。")
    [.ordinaryDays 60] (conclusion := "普通期限自决议作出起六十日。")
    (scopeNote := "第一款抽取引文只含请求期限，事由与但书另核对结构化字段。")

@[legal_model] def ordinaryTerms : EnumerationMapping ordinaryRule :=
  ordinaryRule.mapSingleExplicit "股东自决议作出之日起六十日内，可以请求人民法院撤销" [.ordinaryDays 60]

@[norm_projection] def ordinaryProjection : EnumerationProjection ordinaryRule :=
  ordinaryTerms.statement .right "股东"
    (prerequisites := ["会议召集程序、表决方式违反法律、行政法规或者公司章程，或者决议内容违反公司章程"])
    (exceptions := ["会议召集程序或者表决方式仅有轻微瑕疵，对决议未产生实质影响"])
    (proceduralTiming := some "自决议作出之日起六十日内")
    (quantityConstraint := some "六十日")
    (decode := ordinaryTerms.decodeExact "请求人民法院撤销决议" "股东自决议作出之日起六十日内，可以请求人民法院撤销")
    (wrongActors := ["董事"]) (variants := [(fun _ => "确认决议无效", none)])

@[legal_model] def discoveryRule : LegalModel (List ResolutionLimit) :=
  art26ResolutionRevocable.atSource
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 26) "2"
      "未被通知参加股东会会议的股东自知道或者应当知道股东会决议作出之日起六十日内，可以请求人民法院撤销")
    [.discoveryDays 60] (conclusion := "未获通知股东的六十日从知道或应当知道决议作出之日起算。")
    (scopeNote := "第二款前段，仍受后段一年上限约束。")

@[legal_model] def discoveryTerms : EnumerationMapping discoveryRule :=
  discoveryRule.mapSingleExplicit
    "未被通知参加股东会会议的股东自知道或者应当知道股东会决议作出之日起六十日内，可以请求人民法院撤销" [.discoveryDays 60]

@[norm_projection] def discoveryProjection : EnumerationProjection discoveryRule :=
  discoveryTerms.statement .right "未被通知参加股东会会议的股东"
    (prerequisites := ["未被通知参加股东会会议"])
    (proceduralTiming := some "自知道或者应当知道股东会决议作出之日起六十日内")
    (quantityConstraint := some "六十日")
    (decode := discoveryTerms.decodeExact "请求人民法院撤销决议"
      "未被通知参加股东会会议的股东自知道或者应当知道股东会决议作出之日起六十日内，可以请求人民法院撤销")
    (wrongActors := ["股东"]) (variants := [(fun _ => "确认决议无效", none)])

@[legal_model] def extinctionRule : LegalModel (List ResolutionLimit) :=
  art26ResolutionRevocable.atSource
    (LawSource.SourceText.inEdition ⟨"cn_03_007", "2023-12-29"⟩ (.ordinary 26) "2"
      "自决议作出之日起一年内没有行使撤销权的，撤销权消灭。")
    [.extinguishedAfterYears 1] (conclusion := "自决议作出之日起一年内不行使则撤销权消灭。")
    (scopeNote := "第二款后段，以决议作出日为起点。")

@[legal_model] def extinctionTerms : EnumerationMapping extinctionRule :=
  extinctionRule.mapSingleExplicit "自决议作出之日起一年内没有行使撤销权的，撤销权消灭" [.extinguishedAfterYears 1]

@[norm_projection] def extinctionProjection : EnumerationProjection extinctionRule :=
  extinctionTerms.statement .effect "股东"
    (prerequisites := ["自决议作出之日起一年内没有行使撤销权"])
    (proceduralTiming := some "自决议作出之日起一年内")
    (quantityConstraint := some "一年")
    (decode := extinctionTerms.decodeExact "撤销权消灭" "自决议作出之日起一年内没有行使撤销权的，撤销权消灭")
    (wrongActors := ["公司"]) (variants := [(fun _ => "撤销权中止", none)])

/-- 三条记录与日期入口同法同版，第二款两段恰好拼回原有依据。 -/
theorem resolutionLimit_sources :
    ordinaryRule.provision = omittedCalendarTiming.provision ∧
    discoveryRule.provision = { ordinaryRule.provision with paragraph := "2" } ∧
    extinctionRule.provision = discoveryRule.provision ∧
    omittedCalendarTiming.reading.supporting.map (fun x => x.source) =
      [⟨discoveryRule.provision, discoveryRule.quotation ++ "；" ++ extinctionRule.quotation⟩] := by
  decide +kernel

end CnLaw.Semantics.CompanyLaw.ResolutionRemedies
