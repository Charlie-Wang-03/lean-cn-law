import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Generated.CivilCommercial.PrivateFundRegulation

/-!
# 私募基金管理人登记、名称使用与私募基金备案期限

《私募投资基金监督管理条例》（国务院令第 762 号，2023-07-03 公布，2023-09-01 施行）
第 10 条第 4 款、第 14 条第 1 款第（四）（五）项、第 22 条第 1 款。
条例文本：国家法律法规数据库 https://flk.npc.gov.cn/detail?id=ff80818188c8b06b01898afbf07b6a96

是否已经登记、是否属于“法律、行政法规和国家另有规定”的除外情形、
是否使用“基金”或者“基金管理”字样或者近似名称、是否进行投资活动、
是否全部清算完毕以及 12 个月内是否已备案首只或新的私募基金，均以 `FactStatus`
输入。未核定的事实填 `undetermined`，其他事实仍可排除该项禁止或注销事由。
第 22 条第 1 款的募集完毕和备案状态须已查明，以 `Bool` 输入。
工作日数和第 14 条的月份均为外部核定的 `Nat`，不计算起算日或节假日顺延。
第 14 条以 12 表示期间末，13 表示已过期的一个样例。不得把不足整月的部分
向下取整后判断是否超期。
第 10 条第 1 款所列登记材料、第 22 条第 1 款所列备案材料是否齐备，本模块不判断。
-/
namespace CnLaw.Semantics.CivilCommercial.PrivateFunds.RegistrationFiling

open CnLaw CnLaw.Organization

/-- 相关条文在骨架中均为现行有效，生效日为 2023-09-01。 -/
@[legal_auxiliary "核对生成骨架中的生效日与条文效力状态，不是法律判断。"]
theorem sources_live :
    CnLaw.Generated.PrivateFundRegulation.statute.effectiveDate = "2023-09-01" ∧
    [CnLaw.Generated.PrivateFundRegulation.sec_10,
     CnLaw.Generated.PrivateFundRegulation.sec_14,
     CnLaw.Generated.PrivateFundRegulation.sec_22].all (fun s => s.status == .inForce) = true := by
  decide

/-! ## 第 10 条第 4 款 -/

/-- 第 10 条第 4 款：未经登记，不得使用“基金”或者“基金管理”字样或者近似名称
进行投资活动，但法律、行政法规和国家另有规定的除外。 -/
@[legal_model] def nameUseProhibited
    (registered exceptionApplies usesFundName conductingInvestmentActivities : FactStatus) :
    FactStatus :=
  usesFundName.and conductingInvestmentActivities |>.and registered.not |>.and exceptionApplies.not

@[legal_model] def nameUseBinding :=
  LegalModel.mk
    { source :=
        { provision := ⟨.registered "private_fund_regulation", "2023-07-03", 10, "4"⟩,
          quotation := "未经登记，任何单位或者个人不得使用“基金”或者“基金管理”字样或者近似名称进行投资活动，但法律、行政法规和国家另有规定的除外。" }
      methods := [.literal]
      conclusion := "未经登记且无除外规定，使用相关字样或近似名称进行投资活动的，为该款所禁止。"
      externalFacts := ["同一单位或个人的登记状态、法律、行政法规和国家另有规定的除外情形是否适用、用名及投资活动事实。"]
      scopeNote := "只核同一主体在该投资活动中使用相关字样或近似名称的情形。名称是否近似由外部认定。不判断第 44 条的处罚。" }
    nameUseProhibited

theorem name_use_prohibited_iff (r e u inv : FactStatus) :
    nameUseProhibited r e u inv = .established ↔
      u = .established ∧ inv = .established ∧ r = .negated ∧ e = .negated := by
  cases r <;> cases e <;> cases u <;> cases inv <;> decide

/-- 任一排除事由足以否定本款禁止。不能据此认定投资活动全面合法。 -/
theorem name_use_negated_iff (r e u inv : FactStatus) :
    nameUseProhibited r e u inv = .negated ↔
      u = .negated ∨ inv = .negated ∨ r = .established ∨ e = .established := by
  simp only [nameUseProhibited, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, or_assoc]

/-- 只有尚无排除事由且至少一项事实未定时，才须继续核实。 -/
theorem name_use_undetermined_iff (r e u inv : FactStatus) :
    nameUseProhibited r e u inv = .undetermined ↔
      u ≠ .negated ∧ inv ≠ .negated ∧ r ≠ .established ∧ e ≠ .established ∧
        (u = .undetermined ∨ inv = .undetermined ∨ r = .undetermined ∨ e = .undetermined) := by
  cases r <;> cases e <;> cases u <;> cases inv <;> decide

/-- 按登记、除外规定、用名、投资活动的顺序核对实际传入的四项事实。 -/
theorem name_use_binding_result (r e u inv : FactStatus) :
    nameUseBinding.expected r e u inv =
      if u = .negated ∨ inv = .negated ∨ r = .established ∨ e = .established then .negated
      else if u = .established ∧ inv = .established ∧ r = .negated ∧ e = .negated
        then .established else .undetermined := by
  change nameUseProhibited r e u inv = _
  split
  · exact (name_use_negated_iff r e u inv).mpr ‹_›
  split
  · exact (name_use_prohibited_iff r e u inv).mpr ‹_›
  · exact (FactStatus.eq_undetermined_iff_of_established_negated
      (name_use_prohibited_iff r e u inv) (name_use_negated_iff r e u inv)).mpr ⟨‹_›, ‹_›⟩

-- 前两例分别缺少登记与除外事实。第三例只改变是否进行投资，已足以排除本款禁止。
example :
    nameUseBinding.expected .undetermined .negated .established .established = .undetermined ∧
    nameUseBinding.expected .negated .undetermined .established .established = .undetermined ∧
    nameUseBinding.expected .negated .undetermined .established .negated = .negated := by
  decide

/-- 已登记的，使用上述名称不因第 10 条第 4 款被禁止。 -/
theorem registered_name_allowed (e u inv : FactStatus) :
    nameUseProhibited .established e u inv = .negated := by
  cases e <;> cases u <;> cases inv <;> decide

/-- 未进行投资活动的，即使使用相关字样，也不受第 10 条第 4 款禁止。 -/
theorem non_investment_name_allowed (r e u : FactStatus) :
    nameUseProhibited r e u .negated = .negated := by
  cases r <;> cases e <;> cases u <;> decide

/-- 反例见证：未登记且使用“基金”字样，但未进行投资活动时，不触发第 10 条第 4 款禁止。 -/
theorem name_without_investment_not_prohibited :
    nameUseProhibited .negated .negated .established .negated = .negated := by
  decide

/-- 属于法律、行政法规和国家另有规定除外情形的，不受第 10 条第 4 款禁止。 -/
theorem exception_name_allowed (r u inv : FactStatus) :
    nameUseProhibited r .established u inv = .negated := by
  cases r <;> cases u <;> cases inv <;> decide

/-! ## 第 22 条第 1 款 -/

/-- 备案期限状态。这是对期限事实的技术分类，不是法条列举的类型。
区分“已备案但逾期”与“逾期仍未备案”，以保留第 50 条“未……办理备案”的适用边界。 -/
@[legal_auxiliary "对备案期限事实的技术分类，分别表述尚未起算、按期已备案、期内未备案、逾期已备案与逾期未备案。"]
inductive FilingStatus where
  /-- 募集尚未完毕，备案期限尚未起算。 -/
  | notStarted
  /-- 已在 20 个工作日内办理备案。 -/
  | filedInTime
  /-- 募集完毕后尚未备案，仍在 20 个工作日内。 -/
  | withinPeriod
  /-- 募集完毕后已办理备案，但办理时已超过 20 个工作日。 -/
  | overdueFiled
  /-- 募集完毕后超过 20 个工作日仍未办理备案。 -/
  | overdueUnfiled
  deriving DecidableEq, Repr

/-- 第 22 条第 1 款。`elapsed` 为自募集完毕之日起经过的工作日数。
已备案的计至办理时，尚未备案的计至核查时。
若输入存在矛盾（募集尚未完毕却已备案或 `elapsed > 0`），fail-closed 返回 `none`。 -/
@[legal_model] def filingStatus (completed filed : Bool) (elapsed : Nat) :
    Option FilingStatus :=
  if !completed then
    if filed || 0 < elapsed then none else some .notStarted
  else if filed then
    if elapsed ≤ 20 then some .filedInTime else some .overdueFiled
  else
    if elapsed ≤ 20 then some .withinPeriod else some .overdueUnfiled

@[legal_model] def filingBinding :=
  LegalModel.mk
    { source :=
        { provision := ⟨.registered "private_fund_regulation", "2023-07-03", 22, "1"⟩,
          quotation := "私募基金管理人应当自私募基金募集完毕之日起20个工作日内，向登记备案机构报送下列材料，办理备案：" }
      methods := [.literal]
      conclusion := "私募基金管理人应自募集完毕之日起 20 个工作日内向登记备案机构报送材料，办理备案。第 21 个工作日起区分逾期已备案与仍未备案。"
      assumptions := ["“内”含第 20 个工作日。已备案计至办理时，未备案计至核查时。"]
      externalFacts := ["募集是否完毕、是否已备案、经过的工作日数。"]
      scopeNote := "引第 1 款引领句，只查期限。募集尚未完毕却已备案或经过正数工作日时返回 none。不核材料是否齐备，也不判断第 50 条的责任。" }
    filingStatus

/-- 第 20 个工作日与第 21 个工作日的精确边界：按期备案与逾期已备案、期内未备案与逾期未备案分别切换。 -/
theorem filing_boundary :
    filingStatus true true 20 = some .filedInTime ∧
    filingStatus true true 21 = some .overdueFiled ∧
    filingStatus true false 20 = some .withinPeriod ∧
    filingStatus true false 21 = some .overdueUnfiled := by
  decide

theorem filing_none_iff (completed filed : Bool) (elapsed : Nat) :
    filingStatus completed filed elapsed = none ↔
      completed = false ∧ (filed = true ∨ 0 < elapsed) := by
  cases completed <;> cases filed <;> by_cases h0 : 0 < elapsed <;> by_cases h20 : elapsed ≤ 20 <;>
    simp [filingStatus, h0, h20]

theorem not_started_iff (completed filed : Bool) (elapsed : Nat) :
    filingStatus completed filed elapsed = some .notStarted ↔
      completed = false ∧ filed = false ∧ elapsed = 0 := by
  cases completed <;> cases filed <;> by_cases h0 : 0 < elapsed <;> by_cases h20 : elapsed ≤ 20 <;>
    simp [filingStatus, h0, h20] <;> omega

theorem filed_in_time_iff (completed filed : Bool) (elapsed : Nat) :
    filingStatus completed filed elapsed = some .filedInTime ↔
      completed = true ∧ filed = true ∧ elapsed ≤ 20 := by
  cases completed <;> cases filed <;> by_cases h0 : 0 < elapsed <;> by_cases h20 : elapsed ≤ 20 <;>
    simp [filingStatus, h0, h20]

theorem within_period_iff (completed filed : Bool) (elapsed : Nat) :
    filingStatus completed filed elapsed = some .withinPeriod ↔
      completed = true ∧ filed = false ∧ elapsed ≤ 20 := by
  cases completed <;> cases filed <;> by_cases h0 : 0 < elapsed <;> by_cases h20 : elapsed ≤ 20 <;>
    simp [filingStatus, h0, h20]

theorem overdue_filed_iff (completed filed : Bool) (elapsed : Nat) :
    filingStatus completed filed elapsed = some .overdueFiled ↔
      completed = true ∧ filed = true ∧ 20 < elapsed := by
  cases completed <;> cases filed <;> by_cases h0 : 0 < elapsed <;> by_cases h20 : elapsed ≤ 20 <;>
    simp [filingStatus, h0, h20] <;> omega

theorem overdue_unfiled_iff (completed filed : Bool) (elapsed : Nat) :
    filingStatus completed filed elapsed = some .overdueUnfiled ↔
      completed = true ∧ filed = false ∧ 20 < elapsed := by
  cases completed <;> cases filed <;> by_cases h0 : 0 < elapsed <;> by_cases h20 : elapsed ≤ 20 <;>
    simp [filingStatus, h0, h20] <;> omega

/-- 实际绑定先区分募集和备案事实。两者都未发生时，只有零工作日才与尚未起算相容。 -/
theorem filing_binding_result (completed filed : Bool) (days : Nat) :
    filingBinding.expected completed filed days =
      match completed, filed with
      | false, false => if days = 0 then some .notStarted else none
      | false, true => none
      | true, true => some (if days ≤ 20 then .filedInTime else .overdueFiled)
      | true, false => some (if days ≤ 20 then .withinPeriod else .overdueUnfiled) := by
  change filingStatus completed filed days = _
  cases completed <;> cases filed <;> by_cases h : days ≤ 20 <;>
    simp [filingStatus, h] <;> split <;> split <;> simp_all <;> omega

/-- 矛盾输入见证：募集尚未完毕却传入已备案与正工作日数时，fail-closed 返回 `none`。 -/
theorem contradictory_not_completed_filed :
    filingStatus false true 25 = none := by
  decide

/-! ## 第 14 条第 1 款第（四）、（五）项 -/

/-- 第 14 条第 1 款第（四）项：登记之日起 12 个月内未备案首只私募基金的，应注销登记。
`firstFundFiledWithin12Months` 表示是否在登记之日起 12 个月内完成首只私募基金备案。 -/
@[legal_model] def noFirstFundWithinYear (monthsSinceRegistration : Nat)
    (firstFundFiledWithin12Months : FactStatus) : FactStatus :=
  firstFundFiledWithin12Months.not.and (.ofBool (decide (12 < monthsSinceRegistration)))

/-- 第 14 条第 1 款第（五）项：所管理的私募基金全部清算后，自清算完毕之日起
12 个月内未备案新的私募基金的，应注销登记。
`newFundFiledWithin12Months` 表示是否在清算完毕之日起 12 个月内完成新私募基金备案；
当 `allLiquidated = .undetermined` 时，清算起始事实尚未核定，整体结果保留 `.undetermined`。 -/
@[legal_model] def noNewFundAfterLiquidation (allLiquidated : FactStatus)
    (monthsSinceLiquidation : Nat) (newFundFiledWithin12Months : FactStatus) : FactStatus :=
  match allLiquidated with
  | .negated => .negated
  | .undetermined => .undetermined
  | .established => newFundFiledWithin12Months.not.and (.ofBool (decide (12 < monthsSinceLiquidation)))

@[legal_model] def deregistrationBinding :=
  LegalModel.mk
    { source :=
        { provision := ⟨.registered "private_fund_regulation", "2023-07-03", 14, "1"⟩,
          quotation := "私募基金管理人有下列情形之一的，登记备案机构应当及时注销私募基金管理人登记并予以公示：" }
      methods := [.literal, .systematic]
      supporting := [
        ⟨{ provision := ⟨.registered "private_fund_regulation", "2023-07-03", 14, "1.4"⟩,
           quotation := "（四）登记之日起12个月内未备案首只私募基金；" },
          .relatedProvision, "第（四）项：登记之日起 12 个月内未备案首只私募基金。"⟩,
        ⟨{ provision := ⟨.registered "private_fund_regulation", "2023-07-03", 14, "1.5"⟩,
           quotation := "（五）所管理的私募基金全部清算后，自清算完毕之日起12个月内未备案新的私募基金；" },
          .relatedProvision, "第（五）项：全部清算后 12 个月内未备案新的私募基金。"⟩]
      conclusion := "登记后未按期备案首只基金，或全部清算后未按期备案新基金，任一事由成立，登记备案机构应当及时注销管理人登记并予以公示。"
      assumptions := ["两项分别起算，12 个月内含期间末。外部须先核定是否超期，不能截去不足整月的部分。"]
      externalFacts := ["自登记或全部清算完毕起算的月份、各自期限内是否备案首只或新基金、是否全部清算。"]
      scopeNote := "引第 1 款引领句和第（四）、（五）项，只查这两项。清算事实待核只影响第（五）项。其他注销事由和注销前程序另核。" }
    (noFirstFundWithinYear, noNewFundAfterLiquidation)

theorem noFirstFundWithinYear_iff (m : Nat) (f : FactStatus) :
    noFirstFundWithinYear m f = .established ↔ 12 < m ∧ f = .negated := by
  unfold noFirstFundWithinYear
  cases f <;> by_cases h : 12 < m <;>
    simp [h, FactStatus.not, FactStatus.and, FactStatus.ofBool]

theorem first_fund_negated_iff (m : Nat) (f : FactStatus) :
    noFirstFundWithinYear m f = .negated ↔ m ≤ 12 ∨ f = .established := by
  simp [noFirstFundWithinYear, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.ofBool_eq_negated_iff, or_comm]

theorem first_fund_undetermined_iff (m : Nat) (f : FactStatus) :
    noFirstFundWithinYear m f = .undetermined ↔ 12 < m ∧ f = .undetermined := by
  cases f <;> by_cases h : 12 < m <;>
    simp [noFirstFundWithinYear, h, FactStatus.not, FactStatus.and, FactStatus.ofBool]

/-- 满 12 个月时仍在期间之内，超过 12 个月才触发第（四）项。 -/
theorem twelve_month_boundary :
    noFirstFundWithinYear 12 .negated = .negated ∧ noFirstFundWithinYear 13 .negated = .established ∧
    noFirstFundWithinYear 13 .established = .negated := by
  decide

theorem first_fund_unknown (m : Nat) (h : 12 < m) :
    noFirstFundWithinYear m .undetermined = .undetermined := by
  simp [noFirstFundWithinYear, FactStatus.not, FactStatus.and, FactStatus.ofBool, h]

theorem noNewFundAfterLiquidation_iff (allLiq : FactStatus) (m : Nat) (f : FactStatus) :
    noNewFundAfterLiquidation allLiq m f = .established ↔
      allLiq = .established ∧ 12 < m ∧ f = .negated := by
  unfold noNewFundAfterLiquidation
  cases allLiq <;> cases f <;> by_cases h : 12 < m <;>
    simp [h, FactStatus.not, FactStatus.and, FactStatus.ofBool]

/-- 未全部清算即排除第（五）项。只有确认全部清算后，才核对该项的独立期间。 -/
theorem new_fund_negated_iff (allLiq : FactStatus) (m : Nat) (f : FactStatus) :
    noNewFundAfterLiquidation allLiq m f = .negated ↔
      allLiq = .negated ∨ (allLiq = .established ∧ (m ≤ 12 ∨ f = .established)) := by
  cases allLiq
  · exact (first_fund_negated_iff m f).trans (by simp)
  · simp [noNewFundAfterLiquidation]
  · simp [noNewFundAfterLiquidation]

theorem new_fund_undetermined_iff (allLiq : FactStatus) (m : Nat) (f : FactStatus) :
    noNewFundAfterLiquidation allLiq m f = .undetermined ↔
      allLiq = .undetermined ∨ (allLiq = .established ∧ 12 < m ∧ f = .undetermined) := by
  cases allLiq
  · exact (first_fund_undetermined_iff m f).trans (by simp)
  · simp [noNewFundAfterLiquidation]
  · simp [noNewFundAfterLiquidation]

/-- 两项事由接受的参数不同。用异质等式同时核对输出函数的类型、顺序和全部取值。
第一项从登记起算。第二项先查全部清算，再从清算完毕起另算。 -/
theorem deregistration_binding_results :
    HEq deregistrationBinding.expected
      ((fun (sinceRegistration : Nat) (first : FactStatus) =>
          if 12 < sinceRegistration then first.not else .negated),
       (fun (allLiq : FactStatus) (sinceLiquidation : Nat) (nextFund : FactStatus) =>
          match allLiq with
          | .negated => FactStatus.negated
          | .undetermined => FactStatus.undetermined
          | .established => if 12 < sinceLiquidation then nextFund.not else .negated)) := by
  apply heq_of_eq
  apply Prod.ext
  · funext sinceRegistration first
    change noFirstFundWithinYear sinceRegistration first = _
    cases first <;> by_cases h : 12 < sinceRegistration <;>
      simp [noFirstFundWithinYear, h, FactStatus.not, FactStatus.and, FactStatus.ofBool]
  · funext allLiq sinceLiquidation nextFund
    change noNewFundAfterLiquidation allLiq sinceLiquidation nextFund = _
    cases allLiq <;> cases nextFund <;> by_cases h : 12 < sinceLiquidation <;>
      simp [noNewFundAfterLiquidation, h, FactStatus.not, FactStatus.and, FactStatus.ofBool]

-- 备案记录同样待核，期间未过与期间已过的结果不同。清算起点待核时不能套用第二个期间。
example :
    noFirstFundWithinYear 12 .undetermined = .negated ∧
    noFirstFundWithinYear 13 .undetermined = .undetermined ∧
    noNewFundAfterLiquidation .established 12 .undetermined = .negated ∧
    noNewFundAfterLiquidation .established 13 .undetermined = .undetermined ∧
    noNewFundAfterLiquidation .undetermined 12 .undetermined = .undetermined := by
  decide

/-- 核对三处主法源和两项注销事由的辅助法源所指的条例版本和条款项。 -/
theorem registration_sources :
    nameUseBinding.provision = ⟨.registered "private_fund_regulation", "2023-07-03", 10, "4"⟩ ∧
    filingBinding.provision = ⟨.registered "private_fund_regulation", "2023-07-03", 22, "1"⟩ ∧
    deregistrationBinding.provision = ⟨.registered "private_fund_regulation", "2023-07-03", 14, "1"⟩ ∧
    deregistrationBinding.supporting.map (·.provision) =
      [⟨.registered "private_fund_regulation", "2023-07-03", 14, "1.4"⟩,
       ⟨.registered "private_fund_regulation", "2023-07-03", 14, "1.5"⟩] := by
  decide

/-- 满 12 个月时仍在期间之内，全部清算且超过 12 个月未备案新基金才触发第（五）项。 -/
theorem liquidation_twelve_month_boundary :
    noNewFundAfterLiquidation .established 12 .negated = .negated ∧
    noNewFundAfterLiquidation .established 13 .negated = .established ∧
    noNewFundAfterLiquidation .established 13 .established = .negated := by
  decide

theorem liquidation_requires_all (n : Nat) (b : FactStatus) :
    noNewFundAfterLiquidation .negated n b = .negated := by
  rfl

/-- 全部清算事实未定时，无论经过月数和备案状态如何，整体判断保留未定。 -/
theorem liquidation_unknown_preserved (m : Nat) (b : FactStatus) :
    noNewFundAfterLiquidation .undetermined m b = .undetermined := by
  rfl

/-- 全部清算且超过 12 个月时，若 12 个月内是否备案新基金未定，判断保留未定。 -/
theorem new_fund_unknown_after_liquidation (m : Nat) (h : 12 < m) :
    noNewFundAfterLiquidation .established m .undetermined = .undetermined := by
  simp [noNewFundAfterLiquidation, FactStatus.not, FactStatus.and, FactStatus.ofBool, h]

end CnLaw.Semantics.CivilCommercial.PrivateFunds.RegistrationFiling
