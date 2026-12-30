import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 职业学校的拨款、筹资和捐赠用途
《中华人民共和国职业教育法》第55、60条，2022-04-20 修订，2022-05-01 施行。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202304/t20230428_3083946.html
-/

namespace CnLaw.Semantics.Administrative.VocationalEducation.Funding
open CnLaw CnLaw.Organization

/-- 已核定适用标准下的拨付。金额缺证与零元分别表示。 -/
@[legal_model] structure Payment where
  dueFen : Option Nat
  paidFen : Option Nat
  timely : FactStatus
  improving : FactStatus

@[legal_model] def fullAmount : Option Nat → Option Nat → FactStatus
  | some due, some paid => if due ≤ paid then .established else .negated
  | some 0, none => .established
  | _, _ => .undetermined

/-- 同一笔资金的两个独立审查维度。指定用途、实际用途及行为由外部核实。 -/
@[legal_model] structure Funds where
  fiscalEarmark : FactStatus
  designatedGift : FactStatus
  diverted : FactStatus
  withheld : FactStatus
  aidProvided : FactStatus
  giftProvided : FactStatus
  vocationalUse : FactStatus

/-- 第55条第1款。落实经费须兼顾事权支出责任、规模成本质量，并加强预算绩效管理和提高资金使用效益。 -/
@[legal_model] def budget : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 55) "1"
    "各级人民政府应当按照事权和支出责任相适应的原则，根据职业教育办学规模、培养成本和办学质量等落实职业教育经费，并加强预算绩效管理，提高资金使用效益。").literalModel
    "落实经费须兼顾事权支出责任、规模成本质量，并加强预算绩效管理和提高资金使用效益。"
    "分别核定经费落实依据、绩效管理和效益改善。"
    (fun aligned managed efficient => aligned.and (managed.and efficient))

/-- 第55条第2款。本地区两类标准至少制定一种即可满足本句的选择要求。 -/
@[legal_model] def standards : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 55) "2"
    "省、自治区、直辖市人民政府应当制定本地区职业学校生均经费标准或者公用经费标准。").literalModel
    "本地区两类标准至少制定一种即可满足本句的选择要求。"
    "不排除两者并存，不决定个案采用哪一标准。"
    (fun perStudent operating => perStudent.or operating)

/-- 第55条第2款。按适用标准按时足额拨付，并不断改善办学条件。 -/
@[legal_model] def allocation : LegalModel (Payment → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 55) "2"
    "职业学校举办者应当按照生均经费标准或者公用经费标准按时、足额拨付经费，不断改善办学条件。").literalModel
    "按适用标准按时足额拨付，并不断改善办学条件。"
    "以分计，应拨额由适用标准外部核定，实拨不含账面冲抵。"
    (fun p => (fullAmount p.dueFen p.paidFen).and (p.timely.and p.improving))

/-- 第55条第2款。禁止以学费或社会服务收入冲抵生均拨款。 -/
@[legal_model] def offset : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 55) "2"
    "不得以学费、社会服务收入冲抵生均拨款。").literalModel
    "禁止以学费或社会服务收入冲抵生均拨款。"
    "仅检查生均拨款，冲抵事实须单独查明。"
    (fun perStudent tuition services => perStudent.and (tuition.or services))

/-- 第55条第3款。同层次生均标准参照与多渠道筹资均须核实。 -/
@[legal_model] def privateFunding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 55) "3"
    "民办职业学校举办者应当参照同层次职业学校生均经费标准，通过多种渠道筹措经费。").literalModel
    "同层次生均标准参照与多渠道筹资均须核实。"
    "分别核实本地及其他适格标准的实际参照情况，其他来源是否适格须另核。"
    (fun localReference otherReference multiple => (localReference.or otherReference).and multiple)

/-- 第55条第4款。专项或指定经费均不得挪用或克扣。 -/
@[legal_model] def protection : LegalModel (Funds → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 55) "4"
    "财政专项安排、社会捐赠指定用于职业教育的经费，任何组织和个人不得挪用、克扣。").literalModel
    "专项或指定经费均不得挪用或克扣。"
    "分别核定经费来源和两类行为，不以用途已经查清为前提。"
    (fun f => (f.fiscalEarmark.or f.designatedGift).and (f.diverted.or f.withheld))

/-- 第60条第1款。国家鼓励所列主体捐资助学及境外组织和个人资助捐赠。 -/
@[legal_model] def encouragement : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 60) "1"
    "国家鼓励企业、事业单位、社会组织及公民个人对职业教育捐资助学，鼓励境外的组织和个人对职业教育提供资助和捐赠。").literalModel
    "国家鼓励所列主体捐资助学及境外组织和个人资助捐赠。"
    "只识别鼓励类别，不据此产生强制捐资义务。"
    (fun listedSchoolGift overseasSupport => listedSchoolGift.or overseasSupport)

/-- 第60条第1款。已提供的本条资助和捐赠必须用于职业教育。 -/
@[legal_model] def useGap : LegalModel (Funds → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_029", "2022-04-20"⟩ (.ordinary 60) "1"
    "提供的资助和捐赠，必须用于职业教育。").literalModel
    "已提供的本条资助和捐赠必须用于职业教育。"
    "以相关资助或捐赠已提供及其实际用途为判断对象。"
    (fun f => (f.aidProvided.or f.giftProvided).and f.vocationalUse.not)

theorem budget_met_iff (a m e : FactStatus) :
    budget.expected a m e = .established ↔
      a = .established ∧ m = .established ∧ e = .established := by
  simp only [budget, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff]

theorem budget_fails_iff (a m e : FactStatus) :
    budget.expected a m e = .negated ↔
      a = .negated ∨ m = .negated ∨ e = .negated := by
  simp only [budget, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_negated_iff]

theorem standards_met_iff (s o : FactStatus) :
    standards.expected s o = .established ↔ s = .established ∨ o = .established :=
  FactStatus.or_eq_established_iff s o

theorem standards_fail_iff (s o : FactStatus) :
    standards.expected s o = .negated ↔ s = .negated ∧ o = .negated :=
  FactStatus.or_eq_negated_iff s o

theorem allocation_met_iff (d p : Nat) (t i : FactStatus) :
    allocation.expected ⟨some d, some p, t, i⟩ = .established ↔
      d ≤ p ∧ t = .established ∧ i = .established := by
  by_cases h : d ≤ p <;> simp [allocation, LawSource.SourceText.literalModel, LegalModel.literal,
    fullAmount, h, FactStatus.and_eq_established_iff]

theorem allocation_fails_iff (d p : Nat) (t i : FactStatus) :
    allocation.expected ⟨some d, some p, t, i⟩ = .negated ↔
      p < d ∨ t = .negated ∨ i = .negated := by
  by_cases h : d ≤ p
  · simp [allocation, LawSource.SourceText.literalModel, LegalModel.literal,
    fullAmount, h, Nat.not_lt.mpr h, FactStatus.and_eq_negated_iff]
  · simp [allocation, LawSource.SourceText.literalModel, LegalModel.literal,
    fullAmount, h, Nat.lt_of_not_ge h, FactStatus.and_eq_negated_iff]

theorem missing_payment (d : Nat) (t i : FactStatus) :
    allocation.expected ⟨some d, none, t, i⟩ =
      (if d = 0 then t.and i
       else if t = .negated ∨ i = .negated then .negated else .undetermined) := by
  cases d <;> cases t <;> cases i <;> simp [allocation, LawSource.SourceText.literalModel, LegalModel.literal,
    fullAmount, FactStatus.and]

theorem missing_standard (p : Option Nat) (t i : FactStatus) :
    allocation.expected ⟨none, p, t, i⟩ =
      (if t = .negated ∨ i = .negated then .negated else .undetermined) := by
  cases t <;> cases i <;> simp [allocation, LawSource.SourceText.literalModel, LegalModel.literal,
    fullAmount, FactStatus.and]

theorem offset_banned_iff (s t r : FactStatus) :
    offset.expected s t r = .established ↔
      s = .established ∧ (t = .established ∨ r = .established) := by
  simp only [offset, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem offset_excluded_iff (s t r : FactStatus) :
    offset.expected s t r = .negated ↔
      s = .negated ∨ t = .negated ∧ r = .negated := by
  simp only [offset, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 一分差额不能由账面学费冲抵填平。足额本身也不排除另有冲抵行为。 -/
theorem one_fen_short (paid : Nat) (services : FactStatus) :
    allocation.expected ⟨some (paid + 1), some paid, .established, .established⟩ = .negated ∧
    allocation.expected ⟨some paid, some paid, .established, .established⟩ = .established ∧
    offset.expected .established .established services = .established := by
  exact ⟨(allocation_fails_iff ..).2 (.inl (Nat.lt_succ_self _)),
    (allocation_met_iff ..).2 ⟨Nat.le_refl _, rfl, rfl⟩,
    (offset_banned_iff ..).2 ⟨rfl, .inl rfl⟩⟩

theorem private_met_iff (l o m : FactStatus) :
    privateFunding.expected l o m = .established ↔
      (l = .established ∨ o = .established) ∧ m = .established := by
  simp only [privateFunding, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem private_fails_iff (l o m : FactStatus) :
    privateFunding.expected l o m = .negated ↔
      l = .negated ∧ o = .negated ∨ m = .negated := by
  simp only [privateFunding, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 省级仅有公用经费标准时，另有适格参照的证据可以改变民办筹资核验结果。 -/
theorem operating_only (other : FactStatus) :
    standards.expected .negated .established = .established ∧
    privateFunding.expected .negated other .established = other ∧
    privateFunding.expected .negated other .negated = .negated := by
  cases other <;> decide

theorem protection_breached_iff (f : Funds) :
    protection.expected f = .established ↔
      (f.fiscalEarmark = .established ∨ f.designatedGift = .established) ∧
      (f.diverted = .established ∨ f.withheld = .established) := by
  simp only [protection, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem protection_excluded_iff (f : Funds) :
    protection.expected f = .negated ↔
      f.fiscalEarmark = .negated ∧ f.designatedGift = .negated ∨
      f.diverted = .negated ∧ f.withheld = .negated := by
  simp only [protection, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem encouragement_in_iff (school abroad : FactStatus) :
    encouragement.expected school abroad = .established ↔
      school = .established ∨ abroad = .established :=
  FactStatus.or_eq_established_iff school abroad

theorem encouragement_out_iff (school abroad : FactStatus) :
    encouragement.expected school abroad = .negated ↔
      school = .negated ∧ abroad = .negated :=
  FactStatus.or_eq_negated_iff school abroad

theorem use_gap_iff (f : Funds) :
    useGap.expected f = .established ↔
      (f.aidProvided = .established ∨ f.giftProvided = .established) ∧
      f.vocationalUse = .negated := by
  simp only [useGap, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem use_gap_excluded_iff (f : Funds) :
    useGap.expected f = .negated ↔
      f.aidProvided = .negated ∧ f.giftProvided = .negated ∨ f.vocationalUse = .established := by
  simp only [useGap, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

/-- 指定捐赠已被克扣，即便实际用途仍待查，也能独立核出第55条的禁止行为。 -/
theorem withheld_gift (diversion aid : FactStatus) :
    let f : Funds := ⟨.negated, .established, diversion, .established,
      aid, .established, .undetermined⟩
    protection.expected f = .established ∧ useGap.expected f = .undetermined := by
  cases diversion <;> cases aid <;> decide

/-- 对第60条已提供的资助，即使不能归入第55条第4款的两类资金，仍须核用途。 -/
theorem aid_outside_earmarks (d w : FactStatus) :
    let f : Funds := ⟨.negated, .negated, d, w, .established, .negated, .negated⟩
    protection.expected f = .negated ∧ useGap.expected f = .established := by
  cases d <;> cases w <;> decide

/-- 同笔资金只要任一独立问题已实，另一项待核不阻断提示。 -/
theorem either_gap_iff (f : Funds) :
    (protection.expected f).or (useGap.expected f) = .established ↔
      ((f.fiscalEarmark = .established ∨ f.designatedGift = .established) ∧
        (f.diverted = .established ∨ f.withheld = .established)) ∨
      ((f.aidProvided = .established ∨ f.giftProvided = .established) ∧
        f.vocationalUse = .negated) := by
  rw [FactStatus.or_eq_established_iff, protection_breached_iff, use_gap_iff]

theorem both_excluded_iff (f : Funds) :
    (protection.expected f).or (useGap.expected f) = .negated ↔
      (f.fiscalEarmark = .negated ∧ f.designatedGift = .negated ∨
        f.diverted = .negated ∧ f.withheld = .negated) ∧
      (f.aidProvided = .negated ∧ f.giftProvided = .negated ∨
        f.vocationalUse = .established) := by
  rw [FactStatus.or_eq_negated_iff, protection_excluded_iff, use_gap_excluded_iff]

/-! ## 逐句对照，区分同款内的义务、禁止及鼓励。 -/

@[legal_model, legal_non_action] inductive FundingRule where
  | alignFunding
  | managePerformance
  | improveEfficiency
  | setPerStudentOrOperating
  | payOnTime
  | payInFull
  | improveConditions
  | banTuitionOffset
  | banServiceOffset
  | referToSameLevel
  | raiseThroughMultipleChannels
  | banDiversion
  | banWithholding
  | encourageSchoolDonations
  | encourageOverseasSupport
  | requireVocationalUse
  deriving DecidableEq, Repr

@[legal_model] def budgetScope : LegalModel (List FundingRule) :=
  ⟨budget.reading, [.alignFunding, .managePerformance, .improveEfficiency]⟩

@[legal_model] def budgetMapping : LegalModel.EnumerationMapping budgetScope :=
  budgetScope.mapSingle "各级人民政府应当按照事权和支出责任相适应的原则，根据职业教育办学规模、培养成本和办学质量等落实职业教育经费，并加强预算绩效管理，提高资金使用效益"

@[norm_projection] def budgetProjection : LegalModel.EnumerationProjection budgetScope :=
  budgetMapping.statement .duty "各级人民政府"
    (decode := budgetMapping.decodeWrapped "各级人民政府应当")

@[legal_model] def standardsScope : LegalModel (List FundingRule) :=
  ⟨standards.reading, [.setPerStudentOrOperating]⟩

@[legal_model] def standardsMapping : LegalModel.EnumerationMapping standardsScope :=
  standardsScope.mapSingle "省、自治区、直辖市人民政府应当制定本地区职业学校生均经费标准或者公用经费标准"

@[norm_projection] def standardsProjection : LegalModel.EnumerationProjection standardsScope :=
  standardsMapping.statement .duty "省、自治区、直辖市人民政府"
    (decode := standardsMapping.decodeWrapped "省、自治区、直辖市人民政府应当")

@[legal_model] def allocationScope : LegalModel (List FundingRule) :=
  ⟨allocation.reading, [.payOnTime, .payInFull, .improveConditions]⟩

@[legal_model] def allocationMapping : LegalModel.EnumerationMapping allocationScope :=
  allocationScope.mapSingle "职业学校举办者应当按照生均经费标准或者公用经费标准按时、足额拨付经费，不断改善办学条件"

@[norm_projection] def allocationProjection : LegalModel.EnumerationProjection allocationScope :=
  allocationMapping.statement .duty "职业学校举办者"
    (decode := allocationMapping.decodeWrapped "职业学校举办者应当")

@[legal_model] def offsetScope : LegalModel (List FundingRule) :=
  ⟨offset.reading, [.banTuitionOffset, .banServiceOffset]⟩

@[legal_model] def offsetMapping : LegalModel.EnumerationMapping offsetScope :=
  offsetScope.mapSingle "不得以学费、社会服务收入冲抵生均拨款"

@[norm_projection] def offsetProjection : LegalModel.EnumerationProjection offsetScope :=
  offsetMapping.statement .prohibition "职业学校举办者"

@[legal_model] def privateFundingScope : LegalModel (List FundingRule) :=
  ⟨privateFunding.reading, [.referToSameLevel, .raiseThroughMultipleChannels]⟩

@[legal_model] def privateFundingMapping : LegalModel.EnumerationMapping privateFundingScope :=
  privateFundingScope.mapSingle "民办职业学校举办者应当参照同层次职业学校生均经费标准，通过多种渠道筹措经费"

@[norm_projection] def privateFundingProjection : LegalModel.EnumerationProjection privateFundingScope :=
  privateFundingMapping.statement .duty "民办职业学校举办者"
    (decode := privateFundingMapping.decodeWrapped "民办职业学校举办者应当")

@[legal_model] def protectionScope : LegalModel (List FundingRule) :=
  ⟨protection.reading, [.banDiversion, .banWithholding]⟩

@[legal_model] def protectionMapping : LegalModel.EnumerationMapping protectionScope :=
  protectionScope.mapSingle "财政专项安排、社会捐赠指定用于职业教育的经费，任何组织和个人不得挪用、克扣"

@[norm_projection] def protectionProjection : LegalModel.EnumerationProjection protectionScope :=
  protectionMapping.statement .prohibition "任何组织和个人"
    (decode := protectionMapping.decodeExact "不得挪用、克扣财政专项安排、社会捐赠指定用于职业教育的经费"
      "财政专项安排、社会捐赠指定用于职业教育的经费，任何组织和个人不得挪用、克扣")

@[legal_model] def encouragementScope : LegalModel (List FundingRule) :=
  ⟨encouragement.reading, [.encourageSchoolDonations, .encourageOverseasSupport]⟩

@[legal_model] def encouragementMapping : LegalModel.EnumerationMapping encouragementScope :=
  encouragementScope.mapSingle "国家鼓励企业、事业单位、社会组织及公民个人对职业教育捐资助学，鼓励境外的组织和个人对职业教育提供资助和捐赠"

@[norm_projection] def encouragementProjection : LegalModel.EnumerationProjection encouragementScope :=
  encouragementMapping.statement .purpose "国家"
    (decode := encouragementMapping.decodeWrapped "国家")

@[legal_model] def useGapScope : LegalModel (List FundingRule) :=
  ⟨useGap.reading, [.requireVocationalUse]⟩

@[legal_model] def useGapMapping : LegalModel.EnumerationMapping useGapScope :=
  useGapScope.mapSingle "提供的资助和捐赠，必须用于职业教育"

@[norm_projection] def useGapProjection : LegalModel.EnumerationProjection useGapScope :=
  useGapMapping.statement .duty "接受资助和捐赠的主体"

end CnLaw.Semantics.Administrative.VocationalEducation.Funding
