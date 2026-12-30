import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 教育法第54、55、57条 资金来源、两种投入比例和专项资金
2021-04-29 第三次修正，2021-04-30 施行，2026-12-29 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

把国家财政性教育经费支出与全国各级财政支出中的教育经费分开。下文只就可比期间计算方向，
没有把“逐步提高”换成逐年严格递增的合规门槛。具体比例和实施步骤不在此另定。
-/

namespace CnLaw.Semantics.Administrative.Education.EducationInvestment
open CnLaw CnLaw.Organization

/-! ## 第54条 财政拨款、其他筹资渠道和举办者 -/

@[legal_model] structure PublicFinance where
  appropriationsPrimary : FactStatus
  otherChannelsSupplement : FactStatus
  investmentIncreases : FactStatus
  stableStateSchoolFunding : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def fundingFramework : LegalModel (PublicFinance → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 54) "1"
       "国家建立以财政拨款为主、其他多种渠道筹措教育经费为辅的体制，逐步增加对教育的投入，保证国家举办的学校教育经费的稳定来源。"
     methods := [.literal]
     conclusion := "以财政拨款为主、多种渠道筹资为辅，逐步增加教育投入，保证国家举办的学校有稳定的教育经费来源。"
     scopeNote := "仅汇总已核实的制度和趋势事实，稳定来源限国家举办的学校。"
     assumptions := ["同一审查范围，主辅关系与逐步增加的认定均不自设数值线。"]
     externalFacts := ["财政拨款主导、多渠道补充、投入趋势及国家举办学校经费来源的稳定性。"] },
    fun f =>
      f.appropriationsPrimary.and (f.otherChannelsSupplement.and
        (f.investmentIncreases.and f.stableStateSchoolFunding))⟩

theorem framework_iff (f : PublicFinance) :
    (fundingFramework.expected f = .established ↔
      f.appropriationsPrimary = .established ∧ f.otherChannelsSupplement = .established ∧
      f.investmentIncreases = .established ∧ f.stableStateSchoolFunding = .established) ∧
    (fundingFramework.expected f = .negated ↔
      f.appropriationsPrimary = .negated ∨ f.otherChannelsSupplement = .negated ∨
      f.investmentIncreases = .negated ∨ f.stableStateSchoolFunding = .negated) := by
  simp only [fundingFramework, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_source] def sponsorText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 54) "2"
    "企业事业组织、社会团体及其他社会组织和个人依法举办的学校及其他教育机构，办学经费由举办者负责筹措，各级人民政府可以给予适当支持。"

@[legal_model] structure Sponsor where
  enterpriseOrInstitution : FactStatus
  socialOrganization : FactStatus
  individual : FactStatus
  lawfullyOperatesSchoolOrInstitution : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def sponsorDuty : LegalModel (Sponsor → FactStatus) :=
  ⟨{ source := sponsorText, methods := [.literal]
     conclusion := "企业事业组织、社会团体及其他社会组织和个人依法举办学校或其他教育机构，由举办者负责筹措办学经费。"
     scopeNote := "不推定举办者必须自行负担全部费用。"
     assumptions := ["社会组织含社会团体，举办关系指向同一机构。"]
     externalFacts := ["举办者类别、学校或其他教育机构身份及依法举办事实。"] },
    fun s =>
      (s.enterpriseOrInstitution.or (s.socialOrganization.or s.individual)).and
        s.lawfullyOperatesSchoolOrInstitution⟩

theorem sponsor_iff (s : Sponsor) :
    (sponsorDuty.expected s = .established ↔
      (s.enterpriseOrInstitution = .established ∨ s.socialOrganization = .established ∨
        s.individual = .established) ∧
      s.lawfullyOperatesSchoolOrInstitution = .established) ∧
    (sponsorDuty.expected s = .negated ↔
      (s.enterpriseOrInstitution = .negated ∧ s.socialOrganization = .negated ∧
        s.individual = .negated) ∨ s.lawfullyOperatesSchoolOrInstitution = .negated) := by
  simp only [sponsorDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def supportPermitted :
    LegalModel (Sponsor → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := sponsorText, methods := [.literal]
     conclusion := "各级人民政府对本款所涉机构可以给予适当支持。"
     scopeNote := "许可不等于必须拨付，也不消灭举办者的筹资责任。"
     assumptions := ["仅问本款支持范围，不评价是否已经支付。"]
     externalFacts := ["符合本款的举办情形、政府身份和支持措施适当性。"] },
    fun s government appropriate =>
      (sponsorDuty.expected s).and (government.and appropriate)⟩

theorem support_iff (s : Sponsor) (government appropriate : FactStatus) :
    (supportPermitted.expected s government appropriate = .established ↔
      sponsorDuty.expected s = .established ∧ government = .established ∧
      appropriate = .established) ∧
    (supportPermitted.expected s government appropriate = .negated ↔
      sponsorDuty.expected s = .negated ∨ government = .negated ∨ appropriate = .negated) := by
  simp only [supportPermitted, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

/-! ## 第55条 只在可比且法定背景已核实时判断两期方向 -/

@[legal_source] def productText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 55) "1"
    "国家财政性教育经费支出占国民生产总值的比例应当随着国民经济的发展和财政收入的增长逐步提高。具体比例和实施步骤由国务院规定。"

@[legal_source] def spendingText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 55) "2"
    "全国各级财政支出总额中教育经费所占比例应当随着国民经济的发展逐步提高。"

/-- 两份数据各自的分子分母同量纲。只比较比例，不作整数除法。 -/
@[legal_model] def shareRises : LegalModel
    (FactStatus → Nat → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := productText, methods := [.literal]
     supporting := [⟨spendingText, .relatedProvision, "第二款的比例也用同一精确比较方法。"⟩]
     conclusion := "给定相应条款的核查前提，后期占比是否严格高于前期。"
     scopeNote := "仅为方向证据。相等表示本次未上升，不推定不符合逐步提高的要求。"
     assumptions := ["按期初分子、分母和期末分子、分母顺序传入。各期内部单位一致，期间先后已核。"]
     externalFacts := ["数据完整可比、背景适用及按相应条款核定的两期金额。缺数不用零冒充实数。"] },
    fun ready a b c d =>
      if ready = .established ∧ 0 < b ∧ 0 < d then
        if a * d < c * b then .established else .negated
      else .undetermined⟩

theorem share_iff (ready : FactStatus) (a b c d : Nat) :
    (shareRises.expected ready a b c d = .established ↔
      (ready = .established ∧ 0 < b ∧ 0 < d) ∧ a * d < c * b) ∧
    (shareRises.expected ready a b c d = .negated ↔
      (ready = .established ∧ 0 < b ∧ 0 < d) ∧ c * b ≤ a * d) ∧
    (shareRises.expected ready a b c d = .undetermined ↔
      ¬ (ready = .established ∧ 0 < b ∧ 0 < d)) := by
  by_cases h : ready = .established ∧ 0 < b ∧ 0 < d
  · by_cases hr : a * d < c * b
    · simp [shareRises, h, hr, Nat.not_le.mpr hr]
    · simp [shareRises, h, hr, Nat.le_of_not_gt hr]
  · simp [shareRises, h]

/-- 仅变更前期的金额单位，比例方向不变。 -/
theorem rescale_prior (ready : FactStatus) (a b c d k : Nat) (hk : 0 < k) :
    shareRises.expected ready (a * k) (b * k) c d =
      shareRises.expected ready a b c d := by
  have pos : 0 < b * k ↔ 0 < b := by
    constructor
    · intro h
      cases b with
      | zero => simp at h
      | succ b => exact Nat.succ_pos b
    · exact fun hb => Nat.mul_pos hb hk
  have compare : a * k * d < c * (b * k) ↔ a * d < c * b := by
    rw [Nat.mul_right_comm a k d, ← Nat.mul_assoc, Nat.mul_lt_mul_right hk]
  simp only [shareRises, pos, compare]

@[legal_model] structure NationalData where
  fiscalEducation : Nat
  grossNationalProduct : Nat
  deriving Repr, DecidableEq

@[legal_model] def nationalDirection : LegalModel
    (FactStatus → FactStatus → FactStatus → NationalData → NationalData → FactStatus) :=
  ⟨{ source := productText, methods := [.literal]
     conclusion := "在国民经济发展和财政收入增长背景下，核对国家财政性教育经费支出占国民生产总值的比例方向。"
     scopeNote := "具体比例和实施步骤由国务院规定，不以国内生产总值或单一固定占比替代条文口径。"
     assumptions := ["以相同统计范围的前后两期为观察点，数据缺失或不可比时不得确认可比。"]
     externalFacts := ["国民经济发展、财政收入增长、两期数据完整可比性和各期对应的两项金额。"] },
    fun economy revenue comparable x y =>
      shareRises.expected (economy.and (revenue.and comparable))
        x.fiscalEducation x.grossNationalProduct y.fiscalEducation y.grossNationalProduct⟩

theorem national_iff (e r ok : FactStatus) (x y : NationalData) :
    (nationalDirection.expected e r ok x y = .established ↔
      ((e = .established ∧ r = .established ∧ ok = .established) ∧
        0 < x.grossNationalProduct ∧ 0 < y.grossNationalProduct) ∧
      x.fiscalEducation * y.grossNationalProduct < y.fiscalEducation * x.grossNationalProduct) ∧
    (nationalDirection.expected e r ok x y = .negated ↔
      ((e = .established ∧ r = .established ∧ ok = .established) ∧
        0 < x.grossNationalProduct ∧ 0 < y.grossNationalProduct) ∧
      y.fiscalEducation * x.grossNationalProduct ≤ x.fiscalEducation * y.grossNationalProduct) := by
  simp only [nationalDirection, (share_iff _ _ _ _ _).1, (share_iff _ _ _ _ _).2.1,
    FactStatus.and_eq_established_iff, iff_self, and_self]

@[legal_model] structure SpendingData where
  education : Nat
  allLevelsTotal : Nat
  deriving Repr, DecidableEq

@[legal_model] def spendingDirection : LegalModel
    (FactStatus → FactStatus → SpendingData → SpendingData → FactStatus) :=
  ⟨{ source := spendingText, methods := [.literal]
     conclusion := "在国民经济发展背景下核对全国各级财政支出总额中教育经费的占比方向。"
     scopeNote := "不附加第一款的财政收入增长条件，不以单个地方或单一预算科目代替全国各级总额。"
     assumptions := ["同一财政统计范围。金额不完整、口径不一致或分项与总额冲突时不确认可比。"]
     externalFacts := ["国民经济发展、前后两期数据完整可比性、全国各级财政支出总额和其中的教育经费。"] },
    fun economy comparable x y =>
      shareRises.expected (economy.and comparable)
        x.education x.allLevelsTotal y.education y.allLevelsTotal⟩

theorem spending_iff (e ok : FactStatus) (x y : SpendingData) :
    (spendingDirection.expected e ok x y = .established ↔
      ((e = .established ∧ ok = .established) ∧ 0 < x.allLevelsTotal ∧ 0 < y.allLevelsTotal) ∧
      x.education * y.allLevelsTotal < y.education * x.allLevelsTotal) ∧
    (spendingDirection.expected e ok x y = .negated ↔
      ((e = .established ∧ ok = .established) ∧ 0 < x.allLevelsTotal ∧ 0 < y.allLevelsTotal) ∧
      y.education * x.allLevelsTotal ≤ x.education * y.allLevelsTotal) := by
  simp only [spendingDirection, (share_iff _ _ _ _ _).1, (share_iff _ _ _ _ _).2.1,
    FactStatus.and_eq_established_iff, iff_self, and_self]

/-- 两期的支出都上升，两种比例却可反向变化。数字为合成数据。 -/
theorem different_directions :
    nationalDirection.expected .established .established .established
      ⟨40, 1000⟩ ⟨45, 1200⟩ = .negated ∧
    spendingDirection.expected .established .established
      ⟨30, 200⟩ ⟨36, 225⟩ = .established := by decide

theorem unknown_revenue (x y : NationalData) (ok : FactStatus) :
    nationalDirection.expected .established .undetermined ok x y = .undetermined := by
  cases ok <;> simp [nationalDirection, shareRises, FactStatus.and]

/-! ## 第57条 设立义务和重点扶持范围 -/

@[legal_source] def specialText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 57) "1"
    "国务院及县级以上地方各级人民政府应当设立教育专项资金，重点扶持边远贫困地区、少数民族地区实施义务教育。"

@[legal_model] def fundDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := specialText, methods := [.literal]
     conclusion := "国务院及县级以上地方各级人民政府应当设立教育专项资金。"
     scopeNote := "此处只识别明列的设立主体，不依据当前项目是否重点扶持倒推设立义务。"
     assumptions := ["地方人民政府的层级包括县级本级。"]
     externalFacts := ["国务院身份、地方人民政府身份和行政层级。"] },
    fun stateCouncil localCountyOrAbove => stateCouncil.or localCountyOrAbove⟩

theorem fund_duty_iff (stateCouncil localCountyOrAbove : FactStatus) :
    (fundDuty.expected stateCouncil localCountyOrAbove = .established ↔
      stateCouncil = .established ∨ localCountyOrAbove = .established) ∧
    (fundDuty.expected stateCouncil localCountyOrAbove = .negated ↔
      stateCouncil = .negated ∧ localCountyOrAbove = .negated) := by
  simp only [fundDuty, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self,
    and_self]

@[legal_model] def priorityUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := specialText, methods := [.literal]
     conclusion := "重点扶持边远贫困地区或少数民族地区实施义务教育。"
     scopeNote := "核对明列的重点扶持范围，不把重点扶持解释为资金仅可用于此范围。"
     assumptions := ["针对同一项目，边远贫困地区按完整类别核实。"]
     externalFacts := ["实施义务教育的用途、边远贫困地区及少数民族地区的认定。"] },
    fun compulsory remotePoor minorityArea =>
      compulsory.and (remotePoor.or minorityArea)⟩

theorem priority_iff (compulsory remotePoor minorityArea : FactStatus) :
    (priorityUse.expected compulsory remotePoor minorityArea = .established ↔
      compulsory = .established ∧ (remotePoor = .established ∨ minorityArea = .established)) ∧
    (priorityUse.expected compulsory remotePoor minorityArea = .negated ↔
      compulsory = .negated ∨ (remotePoor = .negated ∧ minorityArea = .negated)) := by
  simp only [priorityUse, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem fund_not_project_dependent (area : FactStatus) :
    fundDuty.expected .negated .established = .established ∧
    priorityUse.expected .negated area area = .negated := by
  cases area <;> exact ⟨rfl, rfl⟩

theorem investment_sources :
    let item (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [fundingFramework.reading.source.provision, sponsorDuty.reading.source.provision,
     supportPermitted.reading.source.provision, shareRises.reading.source.provision,
     nationalDirection.reading.source.provision, spendingDirection.reading.source.provision,
     fundDuty.reading.source.provision, priorityUse.reading.source.provision] ++
      shareRises.reading.supporting.map (·.source.provision) =
    [item 54 "1", item 54 "2", item 54 "2", item 55 "1", item 55 "1", item 55 "2", item 57 "1",
     item 57 "1", item 55 "2"] := by rfl

example :
    shareRises.expected .established 1 3 2 6 = .negated ∧
    shareRises.expected .established 0 5 1 5 = .established ∧
    shareRises.expected .established 1 0 1 5 = .undetermined := by decide

end CnLaw.Semantics.Administrative.Education.EducationInvestment
