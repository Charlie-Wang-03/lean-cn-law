import CnLaw.Kernel.Organization
import CnLaw.Semantics.Social.LaborContract.Editions

/-!
# 《中华人民共和国劳动合同法》单方解除的事由与程序
2012年修正，2013-07-01施行。第37、38条看劳动者，第39、40、42条看用人单位，
第43条单查工会程序。限同一已核实的全日制劳动关系，双方身份固定。
各项只判所列路径，不判整个解除是否合法。冲突证据归未定，日数由外部依法核计。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html-1
-/

namespace CnLaw.Semantics.Social.LaborContract.TerminationConditions
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Social.LaborContract.Editions

@[legal_auxiliary "对可缺失的自然数作通用下界比较"]
private def reaches (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => if limit ≤ n then .established else .negated

@[legal_auxiliary "对可缺失的自然数作严格上界比较"]
private def within (limit : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some n => if n < limit then .established else .negated

/-- 同一次通知分别检验一般途径和试用期途径。 -/
@[legal_model] def resignation :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 37 "1"
       "劳动者提前三十日以书面形式通知用人单位，可以解除劳动合同。劳动者在试用期内提前三日通知用人单位，可以解除劳动合同。"
     methods := [.literal]
     conclusion := "提前日数按最低提前量核算。一般途径须书面，试用期三日途径未明列书面要求。"
     scopeNote := "只检验劳动者预告，不推定跨试用期的通知适用短期规则。"
     externalFacts := ["是否通知本单位、通知材料是否书面、试用期规则适用事实、候选通知日至解除的日数。"] },
   fun sent written probation days =>
     sent.and ((written.and (reaches 30 days)).or (probation.and (reaches 3 days)))⟩

/-- 分段刻画全部日数。即使试用期事实未定，足期书面通知仍可独立成立。 -/
theorem resignation_day_bands (s w p : FactStatus) (n : Nat) :
    resignation.expected s w p (some n) =
      if n < 3 then .negated else if n < 30 then s.and p else s.and (w.or p) := by
  by_cases h : n < 3
  · have a : ¬ 30 ≤ n := by omega
    simp only [resignation, reaches, ite_eq_left h, ite_eq_right a, ite_eq_right (Nat.not_le.mpr h)]
    cases s <;> cases w <;> cases p <;> rfl
  · by_cases k : n < 30
    · simp only [resignation, reaches, ite_eq_right h, ite_eq_left k, ite_eq_left (Nat.le_of_not_lt h),
        ite_eq_right (Nat.not_le.mpr k)]
      cases w <;> cases p <;> rfl
    · simp only [resignation, reaches, ite_eq_right h, ite_eq_right k, ite_eq_left (Nat.le_of_not_lt h),
        ite_eq_left (Nat.le_of_not_lt k), FactStatus.and_established]

theorem resignation_missing_days (s w p : FactStatus) :
    resignation.expected s w p none =
      if s = .negated ∨ (w = .negated ∧ p = .negated) then .negated else .undetermined := by
  cases s <;> cases w <;> cases p <;> decide

@[legal_model] def harmfulRules : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 38 "1.4"
       "（四）用人单位的规章制度违反法律、法规的规定，损害劳动者权益的；"
     methods := [.literal]
     conclusion := "以规章制度为由须同时查明违法和由此造成的权益损害。"
     scopeNote := "只判该项事由，不由此认定免于事先告知。"
     supporting := [
       ⟨laborContractFamily.source .amended2012 38 "1"
         "用人单位有下列情形之一的，劳动者可以解除劳动合同", .relatedProvision, "劳动者解除的依据。"⟩]
     externalFacts := ["制度违法、该制度损害该劳动者权益。"] },
   fun illegal harm => illegal.and harm⟩

theorem resignation_rules_harm (i h : FactStatus) :
    (harmfulRules.expected i h = .established ↔ i = .established ∧ h = .established) ∧
    (harmfulRules.expected i h = .negated ↔ i = .negated ∨ h = .negated) :=
  ⟨FactStatus.and_eq_established_iff i h, FactStatus.and_eq_negated_iff i h⟩

@[legal_model] def concurrentWork :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 39 "1.4"
       "（四）劳动者同时与其他用人单位建立劳动关系，对完成本单位的工作任务造成严重影响，或者经用人单位提出，拒不改正的；"
     methods := [.literal]
     conclusion := "双重劳动关系是共同前提。严重影响与单位提出后拒不改正择一。"
     scopeNote := "仅核此项用人单位解除事由，不以一般兼职替代劳动关系。"
     supporting := [
       ⟨laborContractFamily.source .amended2012 39 "1"
         "劳动者有下列情形之一的，用人单位可以解除劳动合同", .relatedProvision, "用人单位解除的依据。"⟩]
     externalFacts := ["同时存在另一劳动关系、严重影响本单位任务、前一阶段单位提出改正、后一阶段拒不改正行为。"] },
   fun dual impact asked refusal => dual.and (impact.or (asked.and refusal))⟩

theorem dismissal_dual_alternatives (d i a r : FactStatus) :
    (concurrentWork.expected d i a r = .established ↔
      d = .established ∧ (i = .established ∨ a = .established ∧ r = .established)) ∧
    (concurrentWork.expected d i a r = .negated ↔
      d = .negated ∨ i = .negated ∧ (a = .negated ∨ r = .negated)) := by
  simp only [concurrentWork, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, and_self]

@[legal_model] def capability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 40 "1.2"
       "（二）劳动者不能胜任工作，经过培训或者调整工作岗位，仍不能胜任工作的；"
     methods := [.literal]
     conclusion := "初次不能胜任后须经过培训或调岗，且措施后仍不能胜任。"
     scopeNote := "只判断实体事由，预告或额外支付另查。"
     externalFacts := ["初评不胜任、两次评价间的培训、其间调岗、复评不胜任。"] },
   fun initial trained moved still => (initial.and (trained.or moved)).and still⟩

theorem dismissal_capability_sequence (i t m s : FactStatus) :
    (capability.expected i t m s = .established ↔
      (i = .established ∧ (t = .established ∨ m = .established)) ∧ s = .established) ∧
    (capability.expected i t m s = .negated ↔
      (i = .negated ∨ t = .negated ∧ m = .negated) ∨ s = .negated) := by
  simp only [capability, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, and_self]

@[legal_model] def employerNotice :
    LegalModel (FactStatus → Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 40 "1"
       "有下列情形之一的，用人单位提前三十日以书面形式通知劳动者本人或者额外支付劳动者一个月工资后，可以解除劳动合同"
     methods := [.literal]
     conclusion := "书面通知本人至少提前三十日，或在解除前已经额外支付一个月工资。"
     scopeNote := "只核两种替代手续，不计算工资基数，不把承诺视为支付。"
     externalFacts := ["书面通知本人、提前日数、解除前额外支付一个月工资的事实。"] },
   fun personal days paid => (personal.and (reaches 30 days)).or paid⟩

theorem dismissal_notice_bands (w p : FactStatus) (n : Nat) :
    employerNotice.expected w (some n) p = if n < 30 then p else w.or p := by
  by_cases h : n < 30
  · simp only [employerNotice, reaches, ite_eq_left h, ite_eq_right (Nat.not_le.mpr h)]
    cases w <;> cases p <;> rfl
  · simp only [employerNotice, reaches, ite_eq_right h, ite_eq_left (Nat.le_of_not_lt h),
      FactStatus.and_established]

theorem dismissal_notice_missing (w p : FactStatus) :
    employerNotice.expected w none p =
      if p = .established then .established else
        if w = .negated then p else .undetermined := by
  cases w <;> cases p <;> decide

@[legal_model] def medicalBar :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 42 "1.3"
       "（三）患病或者非因工负伤，在规定的医疗期内的；"
     methods := [.literal]
     conclusion := "患病或非因工负伤，还须处于相应医疗期内。"
     scopeNote := "只判本项保护事实，不计算医疗期长度。"
     externalFacts := ["患病、非因工负伤、就相关病伤尚在规定医疗期内。"] },
   fun sick injured within => (sick.or injured).and within⟩

theorem dismissal_medical_scope (s i w : FactStatus) :
    (medicalBar.expected s i w = .established ↔
      (s = .established ∨ i = .established) ∧ w = .established) ∧
    (medicalBar.expected s i w = .negated ↔
      (s = .negated ∧ i = .negated) ∨ w = .negated) := by
  simp only [medicalBar, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, and_self]

/-- 第40条第2项路径在第42条保护审查后的结果，供解除与补偿共同使用。 -/
@[legal_model] def capabilityAfterProtection (unable procedure medical other : FactStatus) :
    FactStatus :=
  (unable.and procedure).and (medical.or other).not

/-- 输入前述各步的三值结果。分别输出第39条第4项事由和第40条第2项经保护审查的结果。 -/
@[legal_model] def protectedExit :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 42 "1"
       "劳动者有下列情形之一的，用人单位不得依照本法第四十条、第四十一条的规定解除劳动合同"
     methods := [.literal, .systematic]
     conclusion := "禁令列明的依据不含第三十九条。第四十条的事由和手续齐备也不能排除禁令。"
     scopeNote := "只比较所选两项。其余保护情形合并为单独的外部事实，工会程序另查。"
     supporting := [
       ⟨medicalBar.reading.source, .relatedProvision, "本项医疗期保护。"⟩,
       ⟨concurrentWork.reading.source, .relatedProvision, "双重劳动关系事由。"⟩,
       ⟨capability.reading.source, .relatedProvision, "不能胜任事由。"⟩,
       ⟨employerNotice.reading.source, .relatedProvision, "预告或额外支付。"⟩]
     externalFacts := ["双重劳动关系事由、不能胜任事由、预告或额外支付、医疗期保护、其余任一保护情形。"] },
   fun dual unable procedure medical other =>
     (dual, capabilityAfterProtection unable procedure medical other)⟩

theorem dismissal_protection_test (d u p m o : FactStatus) :
    ((protectedExit.expected d u p m o).2 = .established ↔
      (u = .established ∧ p = .established) ∧ m = .negated ∧ o = .negated) ∧
    ((protectedExit.expected d u p m o).2 = .negated ↔
      (u = .negated ∨ p = .negated) ∨ m = .established ∨ o = .established) := by
  simp only [protectedExit, capabilityAfterProtection, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, and_self]

/-- 两项分别核验。已经付款可补足预告，但其他保护仍会影响结果。 -/
theorem dismissal_paid_route (d w o : FactStatus) :
    protectedExit.expected d (capability.expected .established .negated .established .established)
      (employerNotice.expected w none .established)
      (medicalBar.expected .negated .negated .undetermined) o = (d, o.not) := by
  cases w <;> cases o <;> rfl

/-- 同一劳动者在医疗期内，不能把第42条的禁令扩张到第39条。 -/
theorem dismissal_medical_contrast (a r i u p o : FactStatus) :
    protectedExit.expected (concurrentWork.expected .established .established a r) u p
      (medicalBar.expected .established i .established) o = (.established, .negated) := by
  cases i <;> cases o <;> cases u <;> cases p <;> rfl

/-- 第42条保护及第40条的事由、手续均不改变第39条第4项事由的三态判断。 -/
theorem dismissal_preserves_concurrent_work (d u p m o : FactStatus) :
    (protectedExit.expected d u p m o).1 = d := by rfl

-- 无另一劳动关系时，医疗期保护成立也不能把第39条第4项事由改判为成立。
example :
    (protectedExit.expected
      (concurrentWork.expected .negated .negated .negated .negated)
      .negated .negated .established .negated).1 = .negated := by rfl

/-- 第42条第5项：在本单位连续工作满十五年，且距法定退休年龄不足五年。 -/
@[legal_model] def seniorEmployeeBar :
    LegalModel (Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 42 "1.5"
       "（五）在本单位连续工作满十五年，且距法定退休年龄不足五年的；"
     methods := [.literal]
     conclusion := "在本单位连续工作满十五年与距法定退休年龄不足五年须同时成立。"
     scopeNote := "只判本项保护事实；连续工作月数与距法定退休年龄月数由外部依法核计，不内置法定退休年龄或提前退休工种。第42条其余保护情形仍合并为单独的外部事实。"
     supporting := [
       ⟨laborContractFamily.source .amended2012 42 "1"
         "劳动者有下列情形之一的，用人单位不得依照本法第四十条、第四十一条的规定解除劳动合同", .relatedProvision, "本项保护所属的免解除条款。"⟩]
     externalFacts := ["在本单位连续工作的月数（满十五年即不少于180个月）、距法定退休年龄的月数（不足五年即少于60个月）。"] },
   fun months toRetirement => (reaches 180 months).and (within 60 toRetirement)⟩

/-- 两项门槛均为月数比较：满十五年为不少于180个月，不足五年为少于60个月。 -/
theorem dismissal_senior_scope (m r : Option Nat) :
    (seniorEmployeeBar.expected m r = .established ↔
      (∃ a, m = some a ∧ 180 ≤ a) ∧ (∃ b, r = some b ∧ b < 60)) ∧
    (seniorEmployeeBar.expected m r = .negated ↔
      (∃ a, m = some a ∧ a < 180) ∨ (∃ b, r = some b ∧ 60 ≤ b)) := by
  have hRe : ∀ x : Option Nat, reaches 180 x = .established ↔ ∃ a, x = some a ∧ 180 ≤ a := by
    intro x; cases x with
    | none => simp [reaches]
    | some a => by_cases h : 180 ≤ a <;> simp [reaches, h]
  have hRn : ∀ x : Option Nat, reaches 180 x = .negated ↔ ∃ a, x = some a ∧ a < 180 := by
    intro x; cases x with
    | none => simp [reaches]
    | some a =>
      by_cases h : 180 ≤ a
      · have hn : ¬ a < 180 := by omega
        simp [reaches, h, hn]
      · have hn : a < 180 := by omega
        simp [reaches, h, hn]
  have hWe : ∀ x : Option Nat, within 60 x = .established ↔ ∃ a, x = some a ∧ a < 60 := by
    intro x; cases x with
    | none => simp [within]
    | some a => by_cases h : a < 60 <;> simp [within, h]
  have hWn : ∀ x : Option Nat, within 60 x = .negated ↔ ∃ a, x = some a ∧ 60 ≤ a := by
    intro x; cases x with
    | none => simp [within]
    | some a =>
      by_cases h : a < 60
      · have hn : ¬ 60 ≤ a := by omega
        simp [within, h, hn]
      · have hn : 60 ≤ a := by omega
        simp [within, h, hn]
  constructor
  · simp only [seniorEmployeeBar, FactStatus.and_eq_established_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hRe m).1 h1, (hWe r).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hRe m).2 h1, (hWe r).2 h2⟩
  · simp only [seniorEmployeeBar, FactStatus.and_eq_negated_iff]
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inl ((hRn m).1 h)
      · exact Or.inr ((hWn r).1 h)
    · intro h
      rcases h with h | h
      · exact Or.inl ((hRn m).2 h)
      · exact Or.inr ((hWn r).2 h)

/-- 连续工龄门槛：179、180、181 个月依次为不成立、成立、成立。 -/
theorem dismissal_senior_tenure_bands :
    [some 179, some 180, some 181].map (fun m =>
      seniorEmployeeBar.expected m (some 24)) =
    [.negated, .established, .established] := by decide

/-- 距退休门槛：59、60、61 个月依次为成立、不成立、不成立。 -/
theorem dismissal_senior_retirement_bands :
    [some 59, some 60, some 61].map (fun r =>
      seniorEmployeeBar.expected (some 200) r) =
    [.established, .negated, .negated] := by decide

/-- 连续工龄未明且距退休已确定满五年：直接否定；距退休不足五年：仍待核。 -/
theorem dismissal_senior_unknown_tenure (b : Nat) :
    seniorEmployeeBar.expected none (some b) =
      if b < 60 then .undetermined else .negated := by
  by_cases h : b < 60
  · simp [seniorEmployeeBar, reaches, within, h, FactStatus.and_established]
  · simp [seniorEmployeeBar, reaches, within, h, FactStatus.and_negated]

/-- 距退休月数未明且连续工龄已定：工龄不足十五年直接否定，满十五年仍待核。 -/
theorem dismissal_senior_unknown_retirement (a : Nat) :
    seniorEmployeeBar.expected (some a) none =
      if 180 ≤ a then .undetermined else .negated := by
  by_cases h : 180 ≤ a
  · simp [seniorEmployeeBar, reaches, within, h, FactStatus.established_and]
  · simp [seniorEmployeeBar, reaches, within, h, FactStatus.negated_and]

/-- 两项均未查明时保持待核，不静默当作不落入保护。 -/
theorem dismissal_senior_unknown_both :
    seniorEmployeeBar.expected none none = .undetermined := by decide

/-- 落入第42条第5项保护时，即使另有第42条其他保护情形并入 `other`，第40条第2项路径仍被阻断。 -/
theorem dismissal_senior_blocks_capability_path (d u p m other : FactStatus) :
    (protectedExit.expected d u p m
      ((seniorEmployeeBar.expected (some 200) (some 24)).or other)).2 = .negated := by
  have hs : seniorEmployeeBar.expected (some 200) (some 24) = .established := by decide
  rw [hs]
  cases u <;> cases p <;> cases m <;> rfl

/-- 边界反例：满十五年但距退休恰五年整，不落入本项保护（本项不增加阻断）；本项结果与 `other` 合并后，
    其余第42条保护情形原样保留：第40条第2项路径为 `(不能胜任∧手续)∧(医疗期∨other).not`。 -/
theorem dismissal_senior_out_of_scope_keeps_route
    (unable procedure medical other : FactStatus) :
    capabilityAfterProtection unable procedure medical
      ((seniorEmployeeBar.expected (some 180) (some 60)).or other) =
    (unable.and procedure).and (medical.or other).not := by
  have hs : seniorEmployeeBar.expected (some 180) (some 60) = .negated := by decide
  rw [hs, FactStatus.negated_or]
  cases unable <;> cases procedure <;> cases medical <;> cases other <;> rfl

/-- 医疗期已排除且本项不落入保护时，其余保护 `other` 仍独立阻断：仅当 `other` 亦被排除，
    第40条第2项路径才等于事由与手续的合取。 -/
theorem dismissal_senior_boundary_keeps_other_protection (unable procedure other : FactStatus) :
    capabilityAfterProtection unable procedure .negated
      ((seniorEmployeeBar.expected (some 180) (some 60)).or other) =
    (unable.and procedure).and other.not := by
  have hs : seniorEmployeeBar.expected (some 180) (some 60) = .negated := by decide
  rw [hs, FactStatus.negated_or]
  cases unable <;> cases procedure <;> cases other <;> rfl

/-- 第42条第5项保护（与其他保护 `other` 合并）不改变第39条第4项事由的独立判断。 -/
theorem dismissal_senior_preserves_concurrent_work (d other : FactStatus) :
    (protectedExit.expected d .established .established .negated
      ((seniorEmployeeBar.expected (some 200) (some 24)).or other)).1 = d := by rfl

/-- 第42条第5项保护成立时（含 `other` 合并），第二分量阻断而第39条第4项事由仍保留原判断。 -/
theorem dismissal_senior_contrast (d other : FactStatus) :
    (protectedExit.expected d .established .established .negated
        ((seniorEmployeeBar.expected (some 200) (some 24)).or other)).1 = d ∧
    (protectedExit.expected d .established .established .negated
        ((seniorEmployeeBar.expected (some 200) (some 24)).or other)).2 = .negated := by
  exact ⟨by rfl, dismissal_senior_blocks_capability_path d .established .established .negated other⟩

/-- 已经落入保护后，工龄更长或距退休更近不会脱离保护。 -/
theorem dismissal_senior_monotone (a b a' b' : Nat)
    (h : seniorEmployeeBar.expected (some a) (some b) = .established)
    (ha : a ≤ a') (hb : b' ≤ b) :
    seniorEmployeeBar.expected (some a') (some b') = .established := by
  have h1 := (dismissal_senior_scope (some a) (some b)).1.mp h
  rcases h1 with ⟨⟨x, hx, hx180⟩, ⟨y, hy, hy60⟩⟩
  simp only [Option.some.injEq] at hx hy
  subst hx; subst hy
  rw [(dismissal_senior_scope (some a') (some b')).1]
  exact ⟨⟨a', rfl, by omega⟩, ⟨b', rfl, by omega⟩⟩

/-- 已建工会的用人单位。分别判断通知义务、事先通知缺失、工会纠正请求权。 -/
@[legal_model] def unionReview :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 43 "1"
       "用人单位单方解除劳动合同，应当事先将理由通知工会。用人单位违反法律、行政法规规定或者劳动合同约定的，工会有权要求用人单位纠正。"
     methods := [.literal]
     conclusion := "单方解除即须事先通知理由，欠缺该通知本身违反本条，其他违法或违约也可触发工会纠正请求权。"
     scopeNote := "限已建工会单位的单方解除审查，不判事后补正效力。"
     externalFacts := ["单位单方解除、已事先向工会通知理由、除本次事先通知缺失以外违反法律或行政法规、违反劳动合同约定。"] },
   fun unilateral before illegal breach =>
     (unilateral, unilateral.and before.not, unilateral.and (before.not.or (illegal.or breach)))⟩

theorem dismissal_union_review (u b i c : FactStatus) :
    (unionReview.expected u b i c).1 = u ∧
    ((unionReview.expected u b i c).2.1 = .established ↔
      u = .established ∧ b = .negated) ∧
    ((unionReview.expected u b i c).2.1 = .negated ↔
      u = .negated ∨ b = .established) ∧
    ((unionReview.expected u b i c).2.2 = .established ↔
      u = .established ∧ (b = .negated ∨ i = .established ∨ c = .established)) ∧
    ((unionReview.expected u b i c).2.2 = .negated ↔
      u = .negated ∨ b = .established ∧ i = .negated ∧ c = .negated) := by
  simp only [unionReview, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, true_and]

@[legal_model] def unionReply :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := laborContractFamily.source .amended2012 43 "1"
       "用人单位应当研究工会的意见，并将处理结果书面通知工会。"
     methods := [.literal]
     conclusion := "对工会提出的意见分别核查未研究和未书面通知处理结果。"
     scopeNote := "限单位单方解除程序，书面回复不能证明实际研究。"
     assumptions := ["否认有意见却确认已研究或答复同一意见时，两项缺失均待核。"]
     externalFacts := ["工会提出意见、单位已研究、已将处理结果书面通知工会。"] },
   fun opinion studied replied =>
     if opinion = .negated ∧ (studied.or replied) = .established then
       (.undetermined, .undetermined)
     else (opinion.and studied.not, opinion.and replied.not)⟩

theorem dismissal_union_response (o s r : FactStatus) :
    unionReply.expected o s r =
      if o = .negated ∧ (s = .established ∨ r = .established) then
        (.undetermined, .undetermined)
      else (if s = .established then .negated else if s = .negated then o else FactStatus.undetermined.and o,
       if r = .established then .negated else if r = .negated then o else FactStatus.undetermined.and o) := by
  cases o <;> cases s <;> cases r <;> decide

-- 两种通知期限各取门槛前、当日、后一日。
example : [2, 3, 4].map (fun n =>
    resignation.expected .established .negated .established (some n)) =
    [.negated, .established, .established] := rfl

example : [29, 30, 31].map (fun n =>
    resignation.expected .established .established .negated (some n)) =
    [.negated, .established, .established] := rfl

example : [29, 30, 31].map (fun n =>
    employerNotice.expected .established (some n) .negated) =
    [.negated, .established, .established] := rfl

example : unionReview.expected .established .established .undetermined .negated =
    (.established, .negated, .undetermined) := rfl

example : unionReply.expected .established .negated .established =
    (.established, .negated) := rfl

example : unionReply.expected .negated .negated .established =
    (.undetermined, .undetermined) := rfl

-- 锁定主引及依次列出的辅引位置。
example :
    [resignation.reading, harmfulRules.reading, concurrentWork.reading,
     employerNotice.reading, capability.reading, protectedExit.reading, medicalBar.reading,
     unionReview.reading, unionReply.reading].map (fun r =>
       (r.source :: r.supporting.map (·.source)).map (fun s =>
         (s.provision.article, s.provision.paragraph))) =
    [[(37,"1")], [(38,"1.4"), (38,"1")], [(39,"1.4"), (39,"1")],
     [(40,"1")], [(40,"1.2")], [(42,"1"), (42,"1.3"), (39,"1.4"), (40,"1.2"), (40,"1")],
     [(42,"1.3")], [(43,"1")], [(43,"1")]] := by rfl

end CnLaw.Semantics.Social.LaborContract.TerminationConditions
