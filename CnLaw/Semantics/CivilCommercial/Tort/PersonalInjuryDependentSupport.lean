import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Tort.PersonalInjuryDamages

/-! 2022年修正的人身损害赔偿司法解释第16、17条；金额以分计。 -/
namespace CnLaw.Semantics.Tort.PersonalInjuryDependentSupport
open CnLaw CnLaw.Organization

@[legal_model] structure AnnualFacts where
  eligible : FactStatus
  active : FactStatus
  otherSupporters : FactStatus
  victimShareKnown : FactStatus
  degreeKnown : FactStatus
  standardKnown : FactStatus
  amountKnown : FactStatus
  multiple : FactStatus
  totalWithinLimit : FactStatus

@[legal_model] def calculationBasis : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 17, "1"⟩
                 quotation := "被扶养人生活费根据扶养人丧失劳动能力程度，按照受诉法院所在地上一年度城镇居民人均消费支出标准计算。被扶养人为未成年人的，计算至十八周岁；被扶养人无劳动能力又无其他生活来源的，计算二十年。但六十周岁以上的，年龄每增加一岁减少一年；七十五周岁以上的，按五年计算。" }
     methods := [.literal]
     conclusion := "程度和消费标准确定后，计算依据已具备。"
     scopeNote := "期间及其他要件另行认定；不确定比例计算顺序。"
     externalFacts := ["丧失劳动能力程度和适用统计标准。"] },
   fun degree standard => degree.and standard⟩

/-- 整周岁对应的生日间隔数，不将不足一年的实际时长取整为整年。 -/
@[legal_model] def minorBirthdayIntervals : LegalModel (Nat → Option Nat) :=
  ⟨{ calculationBasis.reading with
     source := calculationBasis.reading.source
     conclusion := "未成年人的终点为十八周岁生日。"
     scopeNote := "输入为已核定整周岁；结果是生日间隔数，非精确剩余期间，不认定资格或起算日。" },
   fun age => CnLaw.Semantics.PersonalInjuryDamages.dependentSupportYears false age⟩

/-- 仅计算已确认符合无劳动能力且无其他生活来源条件者的法定年数。 -/
@[legal_model] def adultSupportYears : LegalModel (Nat → Nat) :=
  ⟨{ calculationBasis.reading with
     source := calculationBasis.reading.source
     conclusion := "符合条件者按二十年，六十周岁以上递减，七十五周岁以上按五年。"
     scopeNote := "外部须先认定适用条件和计算时点的整周岁；不认定资格或起算日。" },
   fun age => CnLaw.Semantics.PersonalInjuryDamages.compensationYears age⟩

@[legal_model] def annualRule : LegalModel (AnnualFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 17, "2"⟩
                 quotation := "被扶养人是指受害人依法应当承担扶养义务的未成年人或者丧失劳动能力又无其他生活来源的成年近亲属。被扶养人还有其他扶养人的，赔偿义务人只赔偿受害人依法应当负担的部分。被扶养人有数人的，年赔偿总额累计不超过上一年度城镇居民人均消费支出额。" }
     methods := [.literal]
     conclusion := "判断年度计算条件和多人上限核对。"
     scopeNote := "未知不等于零；具体金额与上限由外部认定。"
     externalFacts := ["资格、年度活动状态、份额、程度、统计标准和年度金额。"] },
   fun f => (f.eligible.and (f.active.and (f.degreeKnown.and (f.standardKnown.and
       (f.amountKnown.and (f.otherSupporters.not.or f.victimShareKnown))))),
     f.multiple.not.or f.totalWithinLimit)⟩

@[legal_model] def inclusionRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 16, "1"⟩
                 quotation := "被扶养人生活费计入残疾赔偿金或者死亡赔偿金。" }
     methods := [.literal]
     conclusion := "对应赔偿项目及生活费确定后可计入。"
     scopeNote := "对应赔偿项目及数额由外部认定。"
     externalFacts := ["赔偿项目、生活费及责任范围。"] },
   fun category amount => category.and amount⟩

@[legal_model] def annualCap : LegalModel (Nat → Nat → Nat → Bool) :=
  ⟨annualRule.reading, fun count total standard => count < 2 || total ≤ standard⟩

@[legal_model] def includeOnce : LegalModel (Nat → Nat → Nat) :=
  ⟨inclusionRule.reading, fun base support => base + support⟩

/-- Source identity is part of the public contract, including inherited readings. -/
theorem source_positions :
    calculationBasis.reading.source.provision = ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 17, "1"⟩ ∧
    minorBirthdayIntervals.reading.source.provision = ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 17, "1"⟩ ∧
    adultSupportYears.reading.source.provision = ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 17, "1"⟩ ∧
    annualRule.reading.source.provision = ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 17, "2"⟩ ∧
    annualCap.reading.source.provision = ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 17, "2"⟩ ∧
    inclusionRule.reading.source.provision = ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 16, "1"⟩ ∧
    includeOnce.reading.source.provision = ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 16, "1"⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All nine input pairs retain their three-valued result. -/
theorem calculation_basis_status (degree standard : FactStatus) :
    calculationBasis.expected degree standard =
      (match degree, standard with
       | .negated, _ => .negated
       | _, .negated => .negated
       | .established, .established => .established
       | _, _ => .undetermined) := by
  cases degree <;> cases standard <;> rfl

theorem minor_intervals_spec (age years : Nat) :
    minorBirthdayIntervals.expected age = some years ↔ age < 18 ∧ years = 18 - age := by
  simp [minorBirthdayIntervals, CnLaw.Semantics.PersonalInjuryDamages.dependentSupportYears, eq_comm]

theorem adult_years_spec (age : Nat) :
    (age ≤ 60 → adultSupportYears.expected age = 20) ∧
    (60 < age → age < 75 → adultSupportYears.expected age = 20 - (age - 60)) ∧
    (75 ≤ age → adultSupportYears.expected age = 5) := by
  simp only [adultSupportYears, CnLaw.Semantics.PersonalInjuryDamages.compensationYears]
  split <;> (try split) <;> omega

example : minorBirthdayIntervals.expected 17 = some 1 := by decide
example : minorBirthdayIntervals.expected 18 = none := by decide
example : adultSupportYears.expected 60 = 20 := by decide
example : adultSupportYears.expected 61 = 19 := by decide
example : adultSupportYears.expected 74 = 6 := by decide
example : adultSupportYears.expected 75 = 5 := by decide
example : adultSupportYears.expected 76 = 5 := by decide

theorem annual_rule_spec (f : AnnualFacts) :
    (annualRule.expected f).1 = f.eligible.and (f.active.and (f.degreeKnown.and
      (f.standardKnown.and (f.amountKnown.and (f.otherSupporters.not.or f.victimShareKnown))))) ∧
    (annualRule.expected f).2 = f.multiple.not.or f.totalWithinLimit := by exact ⟨rfl, rfl⟩


@[legal_auxiliary "三值逻辑真值表的证明辅助引理"]
private theorem and_neg (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide
@[legal_auxiliary "三值逻辑真值表的证明辅助引理"]
private theorem or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide
@[legal_auxiliary "三值逻辑真值表的证明辅助引理"]
private theorem or_neg (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide
@[legal_auxiliary "三值逻辑真值表的证明辅助引理"]
private theorem not_est (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide
@[legal_auxiliary "三值逻辑真值表的证明辅助引理"]
private theorem not_neg (a : FactStatus) : a.not = .negated ↔ a = .established := by
  cases a <;> decide

theorem annual_rule_complete (f : AnnualFacts) :
    ((annualRule.expected f).1 = .established ↔
      f.eligible = .established ∧ f.active = .established ∧
      f.degreeKnown = .established ∧ f.standardKnown = .established ∧
      f.amountKnown = .established ∧
      (f.otherSupporters = .negated ∨ f.victimShareKnown = .established)) ∧
    ((annualRule.expected f).1 = .negated ↔
      f.eligible = .negated ∨ f.active = .negated ∨
      f.degreeKnown = .negated ∨ f.standardKnown = .negated ∨
      f.amountKnown = .negated ∨
      (f.otherSupporters = .established ∧ f.victimShareKnown = .negated)) ∧
    ((annualRule.expected f).1 = .undetermined ↔
      ¬ ((annualRule.expected f).1 = .established) ∧
      ¬ ((annualRule.expected f).1 = .negated)) ∧
    ((annualRule.expected f).2 = .established ↔
      f.multiple = .negated ∨ f.totalWithinLimit = .established) ∧
    ((annualRule.expected f).2 = .negated ↔
      f.multiple = .established ∧ f.totalWithinLimit = .negated) ∧
    ((annualRule.expected f).2 = .undetermined ↔
      (f.multiple = .undetermined ∧ f.totalWithinLimit ≠ .established) ∨
      (f.multiple = .established ∧ f.totalWithinLimit = .undetermined)) := by
  constructor
  · simp [annualRule, FactStatus.and_eq_established_iff, or_est, not_est]
  constructor
  · simp [annualRule, and_neg, or_neg, not_neg]
  constructor
  · generalize (annualRule.expected f).1 = x
    cases x <;> decide
  constructor
  · simp [annualRule, or_est, not_est]
  constructor
  · simp [annualRule, or_neg, not_neg]
  · cases hm : f.multiple <;> cases ht : f.totalWithinLimit <;>
      simp [annualRule, hm, ht, FactStatus.or, FactStatus.not]


theorem cap_spec (n total standard : Nat) :
    annualCap.expected n total standard = true ↔ n < 2 ∨ total ≤ standard := by
  simp [annualCap]

theorem multiple_cap (n total standard : Nat) (h : 2 ≤ n)
    (ok : annualCap.expected n total standard = true) : total ≤ standard := by
  have x := (cap_spec n total standard).mp ok
  omega

theorem inclusion_spec (base support : Nat) : includeOnce.expected base support = base + support := by rfl

theorem inclusion_status (category amount : FactStatus) :
    inclusionRule.expected category amount = .established ↔
      category = .established ∧ amount = .established := by
  simp [inclusionRule, FactStatus.and_eq_established_iff]

example : annualCap.expected 2 20000 10000 = false := by decide
example : annualCap.expected 1 5000 10000 = true := by decide
example : inclusionRule.expected .established .undetermined = .undetermined := by decide
example : includeOnce.expected 100000 30000 = 130000 := by decide
example : annualRule.reading.source.provision.law ≠ .registered "cn_03_001" := by decide
example : annualRule.reading.source.provision.article ≠ .ordinary 16 := by decide
/-- Rows are identified dependents in one externally determined year. -/
@[legal_auxiliary "年度输入行；资格、年度起止与金额由外部认定"]
structure YearRow where
  person : Nat
  amount : Option Nat

@[legal_auxiliary "计算已知金额的下界"]
def knownTotal (rows : List YearRow) : Nat :=
  rows.foldr (fun r acc => r.amount.getD 0 + acc) 0

@[legal_auxiliary "检测年度金额是否齐备"]
def allKnown (rows : List YearRow) : Bool :=
  rows.all (fun r => r.amount.isSome)

@[legal_auxiliary "检测年度身份是否重复"]
def uniquePeople (rows : List YearRow) : Bool :=
  (rows.map YearRow.person).Nodup

/-- Checks a proposed allocation, without prescribing allocation or rounding. -/
@[legal_model] def yearlyAssessment : LegalModel (List YearRow → Nat → FactStatus) :=
  ⟨{ annualRule.reading with
     conclusion := "对给定年度名单和候选金额核对数人限额。"
     scopeNote := "名单完整性、资格、年度及分配由外部认定；未判定实际赔偿数额。" }, fun rows standard =>
    if !uniquePeople rows then .undetermined
    else if rows.length < 2 then .established
    else if standard < knownTotal rows then .negated
    else if allKnown rows then .established else .undetermined⟩

theorem yearly_assessment_source :
    yearlyAssessment.reading.source.provision =
      ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 17, "2"⟩ := by rfl

theorem inclusion_all_status (category amount : FactStatus) :
    inclusionRule.expected category amount =
      (match category, amount with
       | .negated, _ => .negated
       | _, .negated => .negated
       | .established, .established => .established
       | _, _ => .undetermined) := by
  cases category <;> cases amount <;> rfl

theorem yearly_assessment_spec (rows : List YearRow) (standard : Nat) :
    (yearlyAssessment.expected rows standard = .established ↔
      uniquePeople rows = true ∧ (rows.length < 2 ∨
        (knownTotal rows ≤ standard ∧ allKnown rows = true))) ∧
    (yearlyAssessment.expected rows standard = .negated ↔
      uniquePeople rows = true ∧ 2 ≤ rows.length ∧ standard < knownTotal rows) ∧
    (yearlyAssessment.expected rows standard = .undetermined ↔
      uniquePeople rows = false ∨ (uniquePeople rows = true ∧ 2 ≤ rows.length ∧
        knownTotal rows ≤ standard ∧ allKnown rows = false)) := by
  simp only [yearlyAssessment]
  cases hu : uniquePeople rows <;> cases hk : allKnown rows <;>
    simp_all <;> split <;> simp_all <;> (try omega) <;>
    split <;> simp_all <;> omega

/-- Derived statuses assume a complete, same-year list and an applicable known standard. -/
@[legal_model] def listMultiple : LegalModel (List YearRow → FactStatus) :=
  ⟨{ annualRule.reading with
     conclusion := "根据名单判断数人条件；重复身份时人数待核。"
     scopeNote := "名单完整性、资格与年度由外部认定；身份重复不等于只有一人。" }, fun rows =>
    if !uniquePeople rows then .undetermined
    else if rows.length < 2 then .negated else .established⟩

@[legal_model] def listWithin : LegalModel (List YearRow → Nat → FactStatus) :=
  ⟨{ annualRule.reading with
     conclusion := "根据已知金额下界及金额完整性判断年度总额是否不超过标准。"
     scopeNote := "名单完整性、年度及标准的适用性由外部认定；未知金额不视为零。" }, fun rows standard =>
    if standard < knownTotal rows then .negated
    else if allKnown rows then .established else .undetermined⟩

theorem list_status_sources :
    listMultiple.reading.source.provision =
      ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 17, "2"⟩ ∧
    listWithin.reading.source.provision =
      ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 17, "2"⟩ := by
  exact ⟨rfl, rfl⟩

/-- Duplicate identities are unresolved, irrespective of list length or amounts. -/
theorem list_multiple_complete (rows : List YearRow) :
    (listMultiple.expected rows = .undetermined ↔ uniquePeople rows = false) ∧
    (listMultiple.expected rows = .negated ↔ uniquePeople rows = true ∧ rows.length < 2) ∧
    (listMultiple.expected rows = .established ↔ uniquePeople rows = true ∧ 2 ≤ rows.length) := by
  cases h : uniquePeople rows <;> by_cases hl : rows.length < 2 <;> simp [listMultiple, h, hl] <;> omega

/-- An unknown remainder stays unresolved unless the known subtotal exceeds the limit. -/
theorem list_within_complete (rows : List YearRow) (standard : Nat) :
    (listWithin.expected rows standard = .negated ↔ standard < knownTotal rows) ∧
    (listWithin.expected rows standard = .established ↔ knownTotal rows ≤ standard ∧ allKnown rows = true) ∧
    (listWithin.expected rows standard = .undetermined ↔ knownTotal rows ≤ standard ∧ allKnown rows = false) := by
  cases h : allKnown rows <;> by_cases hl : standard < knownTotal rows <;> simp [listWithin, h, hl] <;> omega

example : listMultiple.expected [⟨1, some 20⟩, ⟨1, none⟩] = .undetermined := by decide

/-- The numerical entry and the abstract entry agree for distinct identities. -/
theorem list_abstract_bridge (rows : List YearRow) (standard : Nat) (f : AnnualFacts)
    (h : uniquePeople rows = true) :
    (annualRule.expected { { f with multiple := listMultiple.expected rows } with totalWithinLimit := listWithin.expected rows standard }).2 = yearlyAssessment.expected rows standard := by
  simp only [annualRule, yearlyAssessment, listMultiple, listWithin, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> split <;> (try split) <;> rfl

example : yearlyAssessment.expected [⟨1, some 101⟩, ⟨2, none⟩] 100 = .negated := by decide
example : yearlyAssessment.expected [⟨1, some 20⟩, ⟨2, none⟩] 100 = .undetermined := by decide
example : yearlyAssessment.expected [⟨1, some 20⟩, ⟨1, some 20⟩] 100 = .undetermined := by decide

end CnLaw.Semantics.Tort.PersonalInjuryDependentSupport
