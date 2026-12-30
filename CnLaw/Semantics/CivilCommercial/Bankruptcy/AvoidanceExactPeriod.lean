import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic
import CnLaw.Semantics.CivilCommercial.Bankruptcy.AdministratorAndEstate

/-! 企业破产法第 31、32 条。只比较普通直接受理的日期窗口，保留既有正推模型。 -/
namespace CnLaw.Semantics.Bankruptcy

open CnLaw CnLaw.TimePeriod
open CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.AdministratorAndEstate
open CnLaw.Semantics.CivilCommercial.EnterpriseBankruptcyDisjoint.GeneralAndAcceptance

/-- 从受理日回溯，无对应日取月末。沿用原函数的闭区间，不推断同日先后。 -/
@[legal_auxiliary "把回溯月数换算为两个公历日期之间的日序差，供日数窗口核对"]
def calendarWindow (months : Nat) (act accepted : Ymd) : Option Bool := do
  guard act.valid
  let first ← accepted.subMonthsClamped? months
  return withinAvoidanceWindow (accepted.toOrdinal - first.toOrdinal) act.toOrdinal accepted.toOrdinal

@[legal_model] def art31Lookback : LegalModel (Ymd → Ymd → Option Bool) :=
  art31Model.withExpected (calendarWindow 12)
    (conclusion := "按受理日向前回溯一年核对行为日期。")
    (scopeNote := "仅普通直接受理，双端含当日，不顺延。日期非法或回溯越界返回未知，不判定撤销权。")

@[legal_model] def art32Lookback : LegalModel (Ymd → Ymd → Option Bool) :=
  art32Model.withExpected (calendarWindow 6)
    (conclusion := "按受理日向前回溯六个月核对清偿日期。")
    (scopeNote := "仅普通直接受理，双端含当日，不顺延。日期非法或回溯越界返回未知，不判定清偿可否撤销。")

@[legal_auxiliary "公历日期校验或减月失败的充要条件"]
theorem calendarWindow_none (n : Nat) (a t : Ymd) :
    calendarWindow n a t = none ↔ a.valid = false ∨ t.subMonthsClamped? n = none := by
  cases h : a.valid <;> cases e : t.subMonthsClamped? n <;> simp [calendarWindow, h, e, guard]

@[legal_auxiliary "有序日序差与闭区间成员关系等价"]
theorem calendarWindow_bounds (n : Nat) (a t b : Ymd) (ha : a.valid = true)
    (hb : t.subMonthsClamped? n = some b) (hle : b.toOrdinal ≤ t.toOrdinal) :
    calendarWindow n a t = some (decide (b.toOrdinal ≤ a.toOrdinal ∧ a.toOrdinal ≤ t.toOrdinal)) := by
  simp [calendarWindow, ha, hb, guard, withinAvoidanceWindow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- 同一行为日和受理日，固定全工作日日历，单独比较方向差异。 -/
theorem art31_leap_lookback_divergence :
    let a : Ymd := ⟨2023,2,28⟩
    let t : Ymd := ⟨2024,2,29⟩
    art31Lookback.expected a t = some true ∧
    art31Lookback.expected ⟨2023,2,27⟩ t = some false ∧
    (art31Model.expected ⟨a, .directBankruptcyAcceptance t, calendarOnlySchedule,
      .established, .established, .negated, .negated, .negated, .negated⟩).withinOneYearBeforeAnchor =
      .negated := by decide

theorem art32_month_end_lookback_divergence :
    let a : Ymd := ⟨2023,2,28⟩
    let t : Ymd := ⟨2023,8,31⟩
    art32Lookback.expected a t = some true ∧
    art32Lookback.expected ⟨2023,2,27⟩ t = some false ∧
    (art32Model.expected ⟨a, .directBankruptcyAcceptance t, calendarOnlySchedule,
      .established, .established, .negated⟩).withinSixMonthsBeforeAnchor = .negated := by decide

end CnLaw.Semantics.Bankruptcy
