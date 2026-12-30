import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 教育法第58至60、62、63条 附加费的征用与其他筹资渠道
2021-04-29 第三次修正，2021-04-30 施行，2026-12-29 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

教育费附加按同一征收对象、费目和期间的净额逐笔核对。教育费附加的主要用途与地方附加费
专款专用分开判断。鼓励措施不直接生成缴费、接受捐赠或放贷义务。
-/

namespace CnLaw.Semantics.Administrative.Education.EducationFundingChannels
open CnLaw CnLaw.Organization

/-! ## 第58条第一款 足额、依法征收及统筹管理 -/

@[legal_source] def levyText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 58) "1"
    "税务机关依法足额征收教育费附加，由教育行政部门统筹管理，主要用于实施义务教育。"

/-- 一对已确认可比的同口径非负金额。 -/
@[legal_model] structure Account where
  due : Nat
  collected : Nat
  deriving Repr, DecidableEq

/-- 两个方向分别列示，避免把短收与超出相抵。 -/
@[legal_model] structure Balance where
  shortfall : Nat
  excess : Nat
  deriving Repr, DecidableEq

@[legal_model] def differences : LegalModel (Account → Balance) :=
  ⟨{ source := levyText, methods := [.literal]
     conclusion := "按核定应征额与实际征收额分别识别短收和超出部分。"
     scopeNote := "差额仅供足额核对，不从本条直接算税基、费率、退费或追缴。"
     assumptions := ["同一笔教育费附加，金额同单位，应征额已计适用减免，实征额已核对更正和退回。"]
     externalFacts := ["依法核定的应征额和对应实征额。"] },
    fun x => { shortfall := x.due - x.collected, excess := x.collected - x.due }⟩

theorem difference_iff (x : Account) :
    ((differences.expected x).shortfall > 0 ↔ x.collected < x.due) ∧
    ((differences.expected x).excess > 0 ↔ x.due < x.collected) ∧
    ((differences.expected x).shortfall = 0 ∧ (differences.expected x).excess = 0 ↔
      x.due = x.collected) := by
  simp only [differences]
  omega

theorem reconcile (x : Account) :
    x.collected + (differences.expected x).shortfall =
      x.due + (differences.expected x).excess ∧
    ((differences.expected x).shortfall = 0 ∨ (differences.expected x).excess = 0) ∧
    (x.due = x.collected + (differences.expected x).shortfall ∨
      x.collected = x.due + (differences.expected x).excess) := by
  simp only [differences]
  omega

@[legal_model] def collectionTest :
    LegalModel (FactStatus → FactStatus → Option Account → FactStatus) :=
  ⟨{ source := levyText, methods := [.literal]
     conclusion := "税务机关依法足额征收教育费附加，核对征收主体、其他合法性条件及金额相符。"
     scopeNote := "多收也不记为依法足额。缺少可比金额时不以零补足。"
     assumptions := ["依法征收的其他条件须独立核实，不能仅凭金额相等推断。"]
     externalFacts := ["税务机关身份、除金额外的征收合法性、同一笔的应征和实征金额。"] },
    fun taxAuthority lawful account =>
      (taxAuthority.and lawful).and (match account with
        | none => .undetermined
        | some x =>
          if (differences.expected x).shortfall = 0 ∧ (differences.expected x).excess = 0
            then .established else .negated)⟩

theorem collection_iff (tax lawful : FactStatus) (x : Account) :
    (collectionTest.expected tax lawful (some x) = .established ↔
      (tax = .established ∧ lawful = .established) ∧ x.due = x.collected) ∧
    (collectionTest.expected tax lawful (some x) = .negated ↔
      (tax = .negated ∨ lawful = .negated) ∨ x.due ≠ x.collected) := by
  by_cases h : x.due = x.collected <;>
    simp [collectionTest, (difference_iff x).2.2, h, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff]

theorem missing_account (tax lawful : FactStatus) :
    (collectionTest.expected tax lawful none = .undetermined ↔
      tax ≠ .negated ∧ lawful ≠ .negated) ∧
    (collectionTest.expected tax lawful none = .negated ↔
      tax = .negated ∨ lawful = .negated) := by
  cases tax <;> cases lawful <;> decide

/-- 总额相等时，一笔短收和另一笔多收仍分别存在。 -/
theorem opposite_balances (n k : Nat) (hk : 0 < k) :
    let x : Account := ⟨n + k, n⟩
    let y : Account := ⟨n, n + k⟩
    x.due + y.due = x.collected + y.collected ∧
    collectionTest.expected .established .established (some x) = .negated ∧
    collectionTest.expected .established .established (some y) = .negated := by
  dsimp only
  refine ⟨by omega, (collection_iff _ _ _).2.mpr (Or.inr ?_),
    (collection_iff _ _ _).2.mpr (Or.inr ?_)⟩ <;> dsimp <;> omega

@[legal_model] def coordinatedUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := levyText, methods := [.literal]
     conclusion := "教育行政部门统筹管理，主要用于实施义务教育。"
     scopeNote := "不把主要用途写成全部用途，也不自拟比例。"
     assumptions := ["只问本款教育费附加，对统筹和主要用途分别查证。"]
     externalFacts := ["管理主体、统筹管理事实与主要用于实施义务教育的认定。"] },
    fun educationDepartment coordinated mainlyCompulsory =>
      educationDepartment.and (coordinated.and mainlyCompulsory)⟩

theorem management_iff (educationDepartment coordinated mainlyCompulsory : FactStatus) :
    (coordinatedUse.expected educationDepartment coordinated mainlyCompulsory = .established ↔
      educationDepartment = .established ∧ coordinated = .established ∧
      mainlyCompulsory = .established) ∧
    (coordinatedUse.expected educationDepartment coordinated mainlyCompulsory = .negated ↔
      educationDepartment = .negated ∨ coordinated = .negated ∨ mainlyCompulsory = .negated) := by
  simp only [coordinatedUse, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

/-! ## 第58条第二款 地方附加费 -/

@[legal_source] def localText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 58) "2"
    "省、自治区、直辖市人民政府根据国务院的有关规定，可以决定开征用于教育的地方附加费，专款专用。"

@[legal_model] structure LocalDecision where
  province : FactStatus
  autonomousRegion : FactStatus
  municipality : FactStatus
  councilRules : FactStatus
  forEducation : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def localPermission : LegalModel (LocalDecision → FactStatus) :=
  ⟨{ source := localText, methods := [.literal]
     conclusion := "省、自治区、直辖市人民政府根据国务院有关规定，可以决定开征用于教育的地方附加费。"
     scopeNote := "只判定本款授予的决定范围，不推定已作决定或具体缴费义务。"
     assumptions := ["三项主体均指相应人民政府，直辖市不含一般设区的市。"]
     externalFacts := ["决定主体、符合国务院有关规定与用于教育的目的。"] },
    fun x =>
      (x.province.or (x.autonomousRegion.or x.municipality)).and
        (x.councilRules.and x.forEducation)⟩

theorem local_iff (x : LocalDecision) :
    (localPermission.expected x = .established ↔
      (x.province = .established ∨ x.autonomousRegion = .established ∨
        x.municipality = .established) ∧ x.councilRules = .established ∧
      x.forEducation = .established) ∧
    (localPermission.expected x = .negated ↔
      (x.province = .negated ∧ x.autonomousRegion = .negated ∧ x.municipality = .negated) ∨
      x.councilRules = .negated ∨ x.forEducation = .negated) := by
  simp only [localPermission, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def localUseGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := localText, methods := [.literal]
     conclusion := "支出使用本款地方附加费，且未按核定的教育专项用途使用。"
     scopeNote := "不以整体主要投向教育排除单笔违规，不因已经发生支出倒推开征合法。"
     assumptions := ["逐笔核对资金来源和经核定的专项用途。"]
     externalFacts := ["地方附加费属性、实际支出、符合专项用途的认定。"] },
    fun localFunds spending earmarked => localFunds.and (spending.and earmarked.not)⟩

theorem earmark_iff (localFunds spending earmarked : FactStatus) :
    (localUseGap.expected localFunds spending earmarked = .established ↔
      localFunds = .established ∧ spending = .established ∧ earmarked = .negated) ∧
    (localUseGap.expected localFunds spending earmarked = .negated ↔
      localFunds = .negated ∨ spending = .negated ∨ earmarked = .established) := by
  simp only [localUseGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 第59、60、62条 鼓励和扶持 -/

@[legal_model] structure SchoolActivity where
  school : FactStatus
  workStudy : FactStatus
  communityService : FactStatus
  schoolRunIndustry : FactStatus
  interruptsTeaching : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def schoolSupport : LegalModel (SchoolActivity → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 59) "1"
       "国家采取优惠措施，鼓励和扶持学校在不影响正常教育教学的前提下开展勤工俭学和社会服务，兴办校办产业。"
     methods := [.literal]
     conclusion := "国家采取优惠措施，鼓励和扶持学校在不影响正常教育教学的前提下开展勤工俭学和社会服务、兴办校办产业。"
     scopeNote := "分别核对所问活动，不推出具体优惠数额或经营许可。"
     assumptions := ["不影响正常教育教学这一前提对各列举活动分别适用。"]
     externalFacts := ["学校身份、活动类型及其对正常教育教学的影响。"] },
    fun x =>
      x.school.and
        ((x.workStudy.or (x.communityService.or x.schoolRunIndustry)).and
          x.interruptsTeaching.not)⟩

theorem activity_iff (x : SchoolActivity) :
    (schoolSupport.expected x = .established ↔
      x.school = .established ∧
      (x.workStudy = .established ∨ x.communityService = .established ∨
        x.schoolRunIndustry = .established) ∧ x.interruptsTeaching = .negated) ∧
    (schoolSupport.expected x = .negated ↔
      x.school = .negated ∨
      (x.workStudy = .negated ∧ x.communityService = .negated ∧ x.schoolRunIndustry = .negated) ∨
      x.interruptsTeaching = .established) := by
  simp only [schoolSupport, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def donationEncouraged :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 60) "1"
       "国家鼓励境内、境外社会组织和个人捐资助学。"
     methods := [.literal]
     conclusion := "国家鼓励境内、境外社会组织和个人捐资助学。"
     scopeNote := "本条不直接决定具体捐赠的接收、用途变更或税收待遇。"
     assumptions := ["所问是同一主体的捐资行为，组织限社会组织。"]
     externalFacts := ["主体地域、身份和助学用途。"] },
    fun domestic overseas organization individual forStudy =>
      (domestic.or overseas).and ((organization.or individual).and forStudy)⟩

theorem donation_iff (domestic overseas organization individual forStudy : FactStatus) :
    (donationEncouraged.expected domestic overseas organization individual forStudy = .established ↔
      (domestic = .established ∨ overseas = .established) ∧
      (organization = .established ∨ individual = .established) ∧
      forStudy = .established) ∧
    (donationEncouraged.expected domestic overseas organization individual forStudy = .negated ↔
      (domestic = .negated ∧ overseas = .negated) ∨
      (organization = .negated ∧ individual = .negated) ∨ forStudy = .negated) := by
  simp only [donationEncouraged, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def financeEncouraged :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 62) "1"
       "国家鼓励运用金融、信贷手段，支持教育事业的发展。"
     methods := [.literal]
     conclusion := "国家鼓励运用金融、信贷手段支持教育事业的发展。"
     scopeNote := "不设特定机构的强制放款义务或个人贷款请求权。"
     assumptions := ["只核本条鼓励的手段和方向。"]
     externalFacts := ["金融或信贷手段以及支持教育事业发展的用途。"] },
    fun financial credit supportsEducation =>
      (financial.or credit).and supportsEducation⟩

theorem finance_iff (financial credit supportsEducation : FactStatus) :
    (financeEncouraged.expected financial credit supportsEducation = .established ↔
      (financial = .established ∨ credit = .established) ∧ supportsEducation = .established) ∧
    (financeEncouraged.expected financial credit supportsEducation = .negated ↔
      (financial = .negated ∧ credit = .negated) ∨ supportsEducation = .negated) := by
  simp only [financeEncouraged, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-! ## 第63条 教育经费监督 -/

@[legal_model] structure Oversight where
  government : FactStatus
  itsEducationDepartment : FactStatus
  school : FactStatus
  otherInstitution : FactStatus
  educationFunds : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def supervisionDuty : LegalModel (Oversight → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 63) "1"
       "各级人民政府及其教育行政部门应当加强对学校及其他教育机构教育经费的监督管理，提高教育投资效益。"
     methods := [.literal]
     conclusion := "各级人民政府及其教育行政部门应加强教育经费监督管理，提高教育投资效益。"
     scopeNote := "核对监督范围，不用单笔征收或资金效益的结果代替履职审查。"
     assumptions := ["按所问政府或其教育行政部门核定职责，其他机构限其他教育机构。"]
     externalFacts := ["监督主体、学校或其他教育机构身份及教育经费属性。"] },
    fun x =>
      (x.government.or x.itsEducationDepartment).and
        ((x.school.or x.otherInstitution).and x.educationFunds)⟩

theorem supervision_iff (x : Oversight) :
    (supervisionDuty.expected x = .established ↔
      (x.government = .established ∨ x.itsEducationDepartment = .established) ∧
      (x.school = .established ∨ x.otherInstitution = .established) ∧
      x.educationFunds = .established) ∧
    (supervisionDuty.expected x = .negated ↔
      (x.government = .negated ∧ x.itsEducationDepartment = .negated) ∨
      (x.school = .negated ∧ x.otherInstitution = .negated) ∨
      x.educationFunds = .negated) := by
  simp only [supervisionDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem use_rules_separate (dedicated : FactStatus) :
    coordinatedUse.expected .established .established .established = .established ∧
    localUseGap.expected .established .established dedicated = dedicated.not := by
  cases dedicated <;> exact ⟨rfl, rfl⟩

theorem local_authority (rules : FactStatus) :
    localPermission.expected ⟨.negated, .negated, .established, rules, .established⟩ = rules ∧
    localPermission.expected ⟨.negated, .negated, .negated, rules, .established⟩ = .negated := by
  cases rules <;> exact ⟨rfl, rfl⟩

theorem overseas_gift (purpose : FactStatus) :
    donationEncouraged.expected .negated .established .negated .established purpose = purpose := by
  cases purpose <;> rfl

theorem funding_sources :
    let item (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [differences.reading.source.provision, collectionTest.reading.source.provision,
     coordinatedUse.reading.source.provision, localPermission.reading.source.provision,
     localUseGap.reading.source.provision, schoolSupport.reading.source.provision,
     donationEncouraged.reading.source.provision,
     financeEncouraged.reading.source.provision, supervisionDuty.reading.source.provision] =
    [item 58 "1", item 58 "1", item 58 "1", item 58 "2", item 58 "2", item 59 "1", item 60 "1",
     item 62 "1", item 63 "1"] := by rfl

example :
    collectionTest.expected .established .established (some ⟨0, 0⟩) = .established ∧
    collectionTest.expected .established .established none = .undetermined ∧
    schoolSupport.expected ⟨.established, .negated, .negated, .established, .established⟩ =
      .negated := by decide

end CnLaw.Semantics.Administrative.Education.EducationFundingChannels
