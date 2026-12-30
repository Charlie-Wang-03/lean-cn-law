import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 教育法第61、71条 教育经费的用途、核拨与归还
2021-04-29 第三次修正，2021-04-30 施行。2026-12-29 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

以同一笔资金为线索。第61条核用途和禁止行为，第71条的两款各有自己的要件。
本模块不按账面差额推定挪用或克扣，也不认定犯罪。例子中的期限及金额均为假设。
-/

namespace CnLaw.Semantics.Administrative.Education.EducationFunds
open CnLaw CnLaw.Organization

@[legal_source] def earmarkText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 61) "1"
    "国家财政性教育经费、社会组织和个人对教育的捐赠，必须用于教育，不得挪用、克扣。"

@[legal_source] def budgetText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 71) "1"
    "违反国家有关规定，不按照预算核拨教育经费的，由同级人民政府限期核拨；情节严重的，对直接负责的主管人员和其他直接责任人员，依法给予处分。"

@[legal_source] def returnText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 71) "2"
    "违反国家财政制度、财务制度，挪用、克扣教育经费的，由上级机关责令限期归还被挪用、克扣的经费，并对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。"

@[legal_model] structure Funds where
  fiscalEducationFunds : FactStatus
  organizationGiftForEducation : FactStatus
  personalGiftForEducation : FactStatus
  usedOutsideEducation : FactStatus
  diverted : FactStatus
  withheld : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def earmarkBreach : LegalModel (Funds → FactStatus) :=
  ⟨{ source := earmarkText, methods := [.literal]
     conclusion := "国家财政性教育经费及社会组织或个人对教育的捐赠，用于教育以外的目的、挪用或克扣任一成立，即违反本条要求。"
     scopeNote := "核定资金类别后区分用途和两项禁止行为。用途符合教育目的不足以排除挪用或克扣。"
     assumptions := ["去向未明、仅暂未支出不直接填为用于教育以外。否定只排除所查违反情形。"]
     externalFacts := ["三类资金来源、使用目的和两种禁止行为分别核定。"] },
    fun f => (f.fiscalEducationFunds.or (f.organizationGiftForEducation.or f.personalGiftForEducation)).and
      (f.usedOutsideEducation.or (f.diverted.or f.withheld))⟩

theorem earmark_iff (f : Funds) :
    (earmarkBreach.expected f = .established ↔
      (f.fiscalEducationFunds = .established ∨ f.organizationGiftForEducation = .established ∨
        f.personalGiftForEducation = .established) ∧
      (f.usedOutsideEducation = .established ∨ f.diverted = .established ∨ f.withheld = .established)) ∧
    (earmarkBreach.expected f = .negated ↔
      (f.fiscalEducationFunds = .negated ∧ f.organizationGiftForEducation = .negated ∧
        f.personalGiftForEducation = .negated) ∨
      f.usedOutsideEducation = .negated ∧ f.diverted = .negated ∧ f.withheld = .negated) := by
  simp only [earmarkBreach, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-! ## 两种纠正措施 -/

@[legal_model] structure Budget where
  educationFunds : FactStatus
  contraryToNationalRules : FactStatus
  notAllocatedAsBudgeted : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def allocateByDeadline : LegalModel (Budget → FactStatus) :=
  ⟨{ source := budgetText, methods := [.literal]
     conclusion := "违反国家有关规定且不按照预算核拨教育经费，由同级人民政府限期核拨。"
     scopeNote := "限期核拨不要求情节严重。预算范围、调整程序与是否违反国家有关规定另核。"
     assumptions := ["同一预算项目与核拨期间，单看到账金额的差异不能认定违法。"]
     externalFacts := ["教育经费属性、违反国家有关规定和未按预算核拨。"] },
    fun b => b.educationFunds.and (b.contraryToNationalRules.and b.notAllocatedAsBudgeted)⟩

theorem allocation_iff (b : Budget) :
    (allocateByDeadline.expected b = .established ↔ b.educationFunds = .established ∧
      b.contraryToNationalRules = .established ∧ b.notAllocatedAsBudgeted = .established) ∧
    (allocateByDeadline.expected b = .negated ↔ b.educationFunds = .negated ∨
      b.contraryToNationalRules = .negated ∨ b.notAllocatedAsBudgeted = .negated) := by
  simp only [allocateByDeadline, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def orderReturn : LegalModel (Funds → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := returnText, methods := [.literal]
     conclusion := "违反国家财政制度、财务制度，挪用或克扣教育经费，由上级机关责令限期归还相应经费。"
     scopeNote := "本款核查对象为教育经费，独立判断制度违反。不得仅凭第61条用途不符推出本款的返还命令。"
     assumptions := ["沿用同一笔资金的挪用、克扣事实。未对财政制度、财务制度设定额外并列门槛。"]
     externalFacts := ["本款教育经费属性、本款关于国家财政制度、财务制度的违反认定、挪用和克扣事实。"] },
    fun f education breach => education.and (breach.and (f.diverted.or f.withheld))⟩

theorem return_iff (f : Funds) (e v : FactStatus) :
    (orderReturn.expected f e v = .established ↔ e = .established ∧ v = .established ∧
      (f.diverted = .established ∨ f.withheld = .established)) ∧
    (orderReturn.expected f e v = .negated ↔ e = .negated ∨ v = .negated ∨
      f.diverted = .negated ∧ f.withheld = .negated) := by
  simp only [orderReturn, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 捐赠被挪用，第61条可以确定。即使教育经费属性成立，第71条第二款仍取决于制度违反。 -/
theorem gift_needs_separate_finding (v : FactStatus) :
    let f : Funds := ⟨.negated, .negated, .established, .undetermined, .established, .negated⟩
    earmarkBreach.expected f = .established ∧ orderReturn.expected f .established v = v := by
  cases v <;> exact ⟨rfl, rfl⟩

/-! ## 分人分事核对直接责任 -/

@[legal_model] structure Responsibility where
  directlyResponsibleSupervisor : FactStatus
  otherDirectlyLiablePerson : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def allocationDiscipline :
    LegalModel (Budget → FactStatus → Responsibility → FactStatus) :=
  ⟨{ source := budgetText, methods := [.literal]
     conclusion := "未按预算核拨的第一款事由成立且情节严重，依法处分直接负责的主管人员和其他直接责任人员。"
     scopeNote := "情节严重限制本款的处分，不限制同级人民政府限期核拨。"
     assumptions := ["逐人核对此人对预算核拨违法行为的直接责任。"]
     externalFacts := ["严重情节及两类人员的具体责任。"] },
    fun b serious p => (allocateByDeadline.expected b).and
      (serious.and (p.directlyResponsibleSupervisor.or p.otherDirectlyLiablePerson))⟩

theorem allocation_discipline_iff (b : Budget) (s : FactStatus) (p : Responsibility) :
    (allocationDiscipline.expected b s p = .established ↔
      allocateByDeadline.expected b = .established ∧ s = .established ∧
        (p.directlyResponsibleSupervisor = .established ∨ p.otherDirectlyLiablePerson = .established)) ∧
    (allocationDiscipline.expected b s p = .negated ↔
      allocateByDeadline.expected b = .negated ∨ s = .negated ∨
        p.directlyResponsibleSupervisor = .negated ∧ p.otherDirectlyLiablePerson = .negated) := by
  simp only [allocationDiscipline, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def diversionConsequences :
    LegalModel (Funds → FactStatus → FactStatus → Responsibility → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := returnText, methods := [.literal]
     conclusion := "第二款事由成立，对直接负责的主管人员和其他直接责任人员依法给予处分。构成犯罪的依法追究刑事责任。"
     scopeNote := "本款处分无第一款的严重情节门槛。刑事责任另依犯罪构成认定，不由处分或归还命令推定。"
     assumptions := ["前项核该人的处分条件，后项以该人对同一行为构成犯罪的认定为输入。"]
     externalFacts := ["直接责任人员身份，刑事构成及归属。"] },
    fun f e v p crime =>
      ((orderReturn.expected f e v).and (p.directlyResponsibleSupervisor.or p.otherDirectlyLiablePerson),
       (orderReturn.expected f e v).and crime)⟩

theorem diversion_consequences_iff (f : Funds) (e v : FactStatus) (p : Responsibility) (c : FactStatus) :
    ((diversionConsequences.expected f e v p c).1 = .established ↔
      orderReturn.expected f e v = .established ∧
        (p.directlyResponsibleSupervisor = .established ∨ p.otherDirectlyLiablePerson = .established)) ∧
    ((diversionConsequences.expected f e v p c).1 = .negated ↔
      orderReturn.expected f e v = .negated ∨
        p.directlyResponsibleSupervisor = .negated ∧ p.otherDirectlyLiablePerson = .negated) ∧
    ((diversionConsequences.expected f e v p c).2 = .established ↔
      orderReturn.expected f e v = .established ∧ c = .established) ∧
    ((diversionConsequences.expected f e v p c).2 = .negated ↔
      orderReturn.expected f e v = .negated ∨ c = .negated) := by
  simp only [diversionConsequences, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem severity_is_not_shared (s c : FactStatus) :
    let b : Budget := ⟨.established, .established, .established⟩
    let f : Funds := ⟨.established, .negated, .negated, .undetermined, .negated, .established⟩
    let p : Responsibility := ⟨.negated, .established⟩
    allocationDiscipline.expected b s p = s ∧
      diversionConsequences.expected f .established .established p c = (.established, c) := by
  cases s <;> cases c <;> exact ⟨rfl, rfl⟩

/-! ## 已经确定限期和应履行金额时，检查按期核拨或归还的数额 -/

/-- 每笔只计经核实可抵充本项义务的金额，单位为分。日序为外部核定的履行日。 -/
@[legal_model] structure Entry where
  day : Nat
  amount : Nat
  deriving Repr, DecidableEq

@[legal_model] def credited : LegalModel (Nat → Nat → List Entry → Nat) :=
  ⟨{ source := budgetText, methods := [.literal]
     supporting := [⟨returnText, .relatedProvision, "第二款另核限期归还的经费。"⟩]
     conclusion := "核算限期内已履行的金额，按核拨和归还分账，分别累计截至核查日且不晚于各自期限的有效记录。"
     scopeNote := "这是核实限期履行的记账方法。本条未规定统一天数。迟延履行的其他效果另核。"
     assumptions := ["同一笔义务的有效记录已去重，核查和期限均按所列日期结束时比较。"]
     externalFacts := ["适用的最后履行日、核查日、各笔核定履行日和可计金额。"] },
    fun due today entries =>
      entries.foldr (fun x rest =>
        if x.day ≤ due ∧ x.day ≤ today then x.amount + rest else rest) 0⟩

theorem credit_entry (d t : Nat) (x : Entry) (xs : List Entry) :
    credited.expected d t (x :: xs) =
      if x.day ≤ d ∧ x.day ≤ t then x.amount + credited.expected d t xs
      else credited.expected d t xs := by rfl

theorem credit_empty (d t : Nat) : credited.expected d t [] = 0 := by rfl

theorem closing_day_counts (d t a : Nat) (xs : List Entry) (h : d ≤ t) :
    credited.expected d t (⟨d, a⟩ :: xs) = a + credited.expected d t xs := by
  rw [credit_entry]
  simp [h]

theorem credit_excluded (d t : Nat) (x : Entry) (xs : List Entry) (h : d < x.day ∨ t < x.day) :
    credited.expected d t (x :: xs) = credited.expected d t xs := by
  have excluded : ¬ (x.day ≤ d ∧ x.day ≤ t) := by omega
  rw [credit_entry, ite_eq_right excluded]

/-- 在逐笔记账的基础上，过期或尚未到来的记录插在账本任何位置都不改变已计金额。 -/
theorem excluded_anywhere (d t : Nat) (x : Entry) (pre post : List Entry)
    (h : d < x.day ∨ t < x.day) :
    credited.expected d t (pre ++ x :: post) = credited.expected d t (pre ++ post) := by
  induction pre with
  | nil => exact credit_excluded d t x post h
  | cons e tail ih =>
    rw [List.cons_append, List.cons_append, credit_entry, credit_entry d t e (tail ++ post), ih]

@[legal_model] structure Account where
  due : Nat
  today : Nat
  requiredAmount : Nat
  recordsComplete : FactStatus
  entries : List Entry
  deriving Repr, DecidableEq

@[legal_model] def deadlineShortfall : LegalModel (Account → FactStatus) :=
  ⟨{ source := budgetText, methods := [.literal]
     supporting := [⟨returnText, .relatedProvision, "归还经费同样只核在案确定的期限和金额。"⟩]
     conclusion := "按期履行的金额已足则排除金额缺口。期限已届、记录完整且金额不足才确认缺口，其余待核。"
     scopeNote := "只对已确定履行要求的事项核算，不能凭缺口认定第71条的初始违法、处分或犯罪。"
     assumptions := ["已核金额即使账本不完整也可计入。记录不完整时尚有未列款项的可能。"]
     externalFacts := ["逐案核定应核拨或应归还的金额、期限、核查日、账目及其完整性。"] },
    fun a =>
      if a.requiredAmount ≤ credited.expected a.due a.today a.entries then .negated
      else if a.due ≤ a.today ∧ a.recordsComplete = .established then .established
      else .undetermined⟩

theorem shortfall_iff (a : Account) :
    let total := credited.expected a.due a.today a.entries
    (deadlineShortfall.expected a = .established ↔
      total < a.requiredAmount ∧ a.due ≤ a.today ∧ a.recordsComplete = .established) ∧
    (deadlineShortfall.expected a = .negated ↔ a.requiredAmount ≤ total) ∧
    (deadlineShortfall.expected a = .undetermined ↔
      total < a.requiredAmount ∧ ¬ (a.due ≤ a.today ∧ a.recordsComplete = .established)) := by
  by_cases h : a.requiredAmount ≤ credited.expected a.due a.today a.entries
  · simp [deadlineShortfall, h, Nat.not_lt.mpr h]
  · by_cases done : a.due ≤ a.today ∧ a.recordsComplete = .established <;>
      simp [deadlineShortfall, h, Nat.lt_of_not_ge h, done]

theorem late_payment_preserves_shortfall (a : Account) (x : Entry) (pre post : List Entry)
    (h : a.due < x.day) :
    deadlineShortfall.expected {a with entries := pre ++ x :: post} =
      deadlineShortfall.expected {a with entries := pre ++ post} := by
  simp only [deadlineShortfall, excluded_anywhere a.due a.today x pre post (Or.inl h)]

theorem funding_sources :
    let item (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [earmarkBreach.reading.source.provision, allocateByDeadline.reading.source.provision,
     orderReturn.reading.source.provision, allocationDiscipline.reading.source.provision,
     diversionConsequences.reading.source.provision, credited.reading.source.provision,
     deadlineShortfall.reading.source.provision] ++
      credited.reading.supporting.map (·.source.provision) ++
      deadlineShortfall.reading.supporting.map (·.source.provision) =
    [item 61 "1", item 71 "1", item 71 "2", item 71 "1", item 71 "2", item 71 "1",
     item 71 "1", item 71 "2", item 71 "2"] := by rfl

example :
    deadlineShortfall.expected ⟨8, 9, 100, .established, [⟨4, 60⟩, ⟨9, 40⟩]⟩ = .established ∧
    deadlineShortfall.expected ⟨8, 9, 100, .undetermined, [⟨4, 60⟩, ⟨9, 40⟩]⟩ = .undetermined ∧
    deadlineShortfall.expected ⟨8, 9, 100, .undetermined, [⟨4, 60⟩, ⟨8, 40⟩]⟩ = .negated := by
  decide

end CnLaw.Semantics.Administrative.Education.EducationFunds
