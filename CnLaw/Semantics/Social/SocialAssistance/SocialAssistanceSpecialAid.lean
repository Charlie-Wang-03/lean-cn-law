import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社会救助法》专项与急难救助

2026-04-30 第十四届全国人民代表大会常务委员会第二十二次会议通过，2026-07-01 施行。
覆盖第二十四条（医疗救助）、第二十五条（教育救助）、第二十六条（住房救助）、
第二十七条（就业救助）、第二十八条（受灾人员救助）、第二十九条（临时救助）、
第三十条（疾病应急救助）、第三十一条（生活无着的流散人员救助）、第三十六条（司法救助后纳入）。
第二十条（特殊困难人员必要生活保障）、第三十二条（价格临时补贴）、
第五十一条（疾病应急救助基金）属于外部事实或者专业判断条款，本模块只登记不建判定规则。
各救助标准、目录和具体措施以有权机关规定为准。
-/
namespace CnLaw.Semantics.Social.SocialAssistance.SocialAssistanceSpecialAid
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的充要条件"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "Bool 状态判定与命题的对应"]
private theorem ofBool_decide_iff (P : Prop) [Decidable P] :
    FactStatus.ofBool (decide P) = .established ↔ P := by
  by_cases h : P
  · simp [FactStatus.ofBool, h]
  · simp [FactStatus.ofBool, h]

/-! ## 第二十四条：医疗救助 -/

@[legal_source] def art24p1 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 24, "1"⟩
  quotation := "对特困人员、最低生活保障家庭、最低生活保障边缘家庭、刚性支出困难家庭，由社会救助管理部门给予相应的医疗救助。"

@[legal_source] def art24p2 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 24, "2"⟩
  quotation := "对特困人员、最低生活保障家庭成员等参加城乡居民基本医疗保险的个人缴费部分给予资助。"

@[legal_source] def art24p3 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 24, "3"⟩
  quotation := "对特困人员，最低生活保障家庭、最低生活保障边缘家庭、刚性支出困难家庭中的大病患者等，经基本医疗保险、大病保险和其他补充医疗保险支付后，个人及其家庭难以承担的符合规定的基本医疗自负费用，按照规定给予补助。"

@[legal_model, legal_non_action] inductive AidClass where
  | destitute
  | basic
  | marginal
  | rigid
  deriving DecidableEq

@[legal_model] def aidClasses : LegalModel (List AidClass) :=
  ⟨{ source := art24p1
     methods := [.literal]
     conclusion := "特困人员、最低生活保障家庭、最低生活保障边缘家庭、刚性支出困难家庭均属于相应医疗救助对象。"
     scopeNote := "只列第24条第1款四类对象，其他人员依其他规定。" },
   [.destitute, .basic, .marginal, .rigid]⟩

@[legal_model] def aidClassesMapping : LegalModel.EnumerationMapping aidClasses where
  entries := [("特困人员", [.destitute]), ("最低生活保障家庭", [.basic]),
    ("最低生活保障边缘家庭", [.marginal]), ("刚性支出困难家庭", [.rigid])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def medicalAidEntitlement : LegalModel (AidClass → FactStatus) :=
  ⟨{ source := art24p1
     methods := [.literal]
     conclusion := "四类对象均可获得相应医疗救助。"
     scopeNote := "只判断对象类别落入医疗救助范围，具体待遇内容另依规定。" },
   fun _ => .established⟩

theorem medicalAidEntitlement_iff (c : AidClass) :
    medicalAidEntitlement.expected c = .established := by
  cases c <;> rfl

@[legal_model] structure ContributionFacts where
  destitute : FactStatus
  basicMember : FactStatus
  otherCovered : FactStatus

@[legal_model] def contributionSubsidy (f : ContributionFacts) : FactStatus :=
  f.destitute.or (f.basicMember.or f.otherCovered)

@[legal_model] def insuranceContribution : LegalModel (ContributionFacts → FactStatus) :=
  ⟨{ source := art24p2
     methods := [.literal, .systematic]
     conclusion := "特困人员、最低生活保障家庭成员等参加城乡居民基本医疗保险的个人缴费部分给予资助；条文列举两类并保留“等”的开放范围。"
     scopeNote := "otherCovered 表示其他依照规定纳入资助范围的人员；具体资助标准不在本模型内。"
     externalFacts := ["特困人员身份、最低生活保障家庭成员身份、其他依规定应资助人员身份。"] },
   contributionSubsidy⟩

theorem contributionSubsidy_iff (f : ContributionFacts) :
    contributionSubsidy f = .established ↔
      f.destitute = .established ∨ f.basicMember = .established ∨
        f.otherCovered = .established := by
  simp [contributionSubsidy, or_established_iff]

@[legal_model] structure MajorIllnessFacts where
  listedPerson : FactStatus
  majorIllness : FactStatus
  afterInsurancePaid : FactStatus
  difficultToBear : FactStatus
  coveredBasicSelfPay : FactStatus

@[legal_model] def majorIllnessSubsidy (f : MajorIllnessFacts) : FactStatus :=
  f.listedPerson.and (f.majorIllness.and (f.afterInsurancePaid.and
    (f.difficultToBear.and f.coveredBasicSelfPay)))

@[legal_model] def majorIllnessAssistance : LegalModel (MajorIllnessFacts → FactStatus) :=
  ⟨{ source := art24p3
     supporting := [⟨art24p1, .relatedProvision, "第1款确立四类医疗救助对象，第3款再列大病补助条件。"⟩]
     methods := [.literal, .systematic]
     conclusion := "特困人员及三类家庭中的大病患者等，经基本医疗保险、大病保险和其他补充医疗保险支付后，个人及家庭难以承担的符合规定基本医疗自负费用，按规定给予补助。"
     scopeNote := "仅判断补助条件，不计算补助比例与金额；“等”由认定输入。"
     externalFacts := ["四类对象及大病患者身份、保险支付情况、费用难以承担程度、符合规定的基本医疗自负费用。"] },
   majorIllnessSubsidy⟩

theorem majorIllnessSubsidy_iff (f : MajorIllnessFacts) :
    majorIllnessSubsidy f = .established ↔
      f.listedPerson = .established ∧ f.majorIllness = .established ∧
        f.afterInsurancePaid = .established ∧ f.difficultToBear = .established ∧
        f.coveredBasicSelfPay = .established := by
  simp [majorIllnessSubsidy, FactStatus.and_eq_established_iff]

/-! ## 第二十五条：教育救助 -/

@[legal_source] def art25 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 25, "1"⟩
  quotation := "对特困人员，最低生活保障家庭、最低生活保障边缘家庭、刚性支出困难家庭成员，由社会救助管理部门在学前教育、义务教育、高中阶段教育（含中等职业教育）、普通高等教育阶段，按照规定采取减免相关费用，发放助学金、生活补助，提供勤工助学岗位、助学贷款等方式，给予教育救助。"

@[legal_model, legal_non_action] inductive EducationStage where
  | preschool
  | compulsory
  | highSchool
  | higher
  deriving DecidableEq

@[legal_model] def educationStages : LegalModel (List EducationStage) :=
  ⟨{ source := art25
     methods := [.literal]
     conclusion := "教育救助覆盖学前教育、义务教育、高中阶段教育（含中等职业教育）和普通高等教育阶段。"
     scopeNote := "只列条文明示的四个学段。" },
   [.preschool, .compulsory, .highSchool, .higher]⟩

@[legal_model] def educationStagesMapping : LegalModel.EnumerationMapping educationStages where
  entries := [("学前教育", [.preschool]), ("义务教育", [.compulsory]),
    ("高中阶段教育", [.highSchool]), ("普通高等教育", [.higher])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model, legal_non_action] inductive EducationMeasure where
  | feeReduction
  | scholarship
  | livingAllowance
  | workStudy
  | studentLoan
  deriving DecidableEq

@[legal_model] def educationMeasures : LegalModel (List EducationMeasure) :=
  ⟨{ source := art25
     methods := [.literal]
     conclusion := "教育救助方式包括减免相关费用、发放助学金、生活补助、提供勤工助学岗位、助学贷款等。"
     scopeNote := "列举五种方式，末字“等”保留其他法定方式。" },
   [.feeReduction, .scholarship, .livingAllowance, .workStudy, .studentLoan]⟩

@[legal_model] def educationMeasuresMapping : LegalModel.EnumerationMapping educationMeasures where
  entries := [("减免相关费用", [.feeReduction]), ("助学金", [.scholarship]),
    ("生活补助", [.livingAllowance]), ("勤工助学", [.workStudy]),
    ("助学贷款", [.studentLoan])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 四类对象与四个学段均为教育救助覆盖范围；具体方式依照规定选择。 -/
@[legal_model] def educationAidScope : LegalModel (AidClass → EducationStage → FactStatus) :=
  ⟨{ source := art25
     supporting := [⟨art24p1, .relatedProvision, "第24条与第25条并列列举同一四类家庭。"⟩]
     methods := [.literal, .systematic]
     conclusion := "特困人员、最低生活保障家庭、最低生活保障边缘家庭、刚性支出困难家庭成员在四个学段内，由社会救助管理部门按规定方式给予教育救助。"
     scopeNote := "只判断对象类别与学段是否落入法定范围；具体减免、补助标准和方式依照规定确定。" },
   fun _ _ => .established⟩

theorem educationAidScope_iff (c : AidClass) (s : EducationStage) :
    educationAidScope.expected c s = .established := by
  cases c <;> cases s <;> rfl

/-! ## 第二十六条：住房救助 -/

@[legal_source] def art26 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 26, "1"⟩
  quotation := "对符合规定标准的住房困难的分散供养特困人员、最低生活保障家庭、最低生活保障边缘家庭、刚性支出困难家庭，由社会救助管理部门给予住房救助。属于城镇住房救助对象的，优先配租公租房或者发放公租房租赁补贴；属于农村住房救助对象的，通过农村危房改造等方式优先给予住房救助。"

@[legal_model, legal_non_action] inductive HousingRecipient where
  | dispersedDestitute
  | basic
  | marginal
  | rigid
  deriving DecidableEq

@[legal_model] def housingRecipients : LegalModel (List HousingRecipient) :=
  ⟨{ source := art26
     methods := [.literal]
     conclusion := "符合规定标准的住房困难分散供养特困人员、最低生活保障家庭、最低生活保障边缘家庭、刚性支出困难家庭为住房救助对象。"
     scopeNote := "“符合规定标准”及住房困难程度为外部认定条件。" },
   [.dispersedDestitute, .basic, .marginal, .rigid]⟩

@[legal_model] def housingRecipientsMapping : LegalModel.EnumerationMapping housingRecipients where
  entries := [("分散供养特困人员", [.dispersedDestitute]), ("最低生活保障家庭", [.basic]),
    ("最低生活保障边缘家庭", [.marginal]), ("刚性支出困难家庭", [.rigid])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure HousingFacts where
  listedRecipient : FactStatus
  housingDifficultyStandardMet : FactStatus

@[legal_model] def housingEligible (f : HousingFacts) : FactStatus :=
  f.listedRecipient.and f.housingDifficultyStandardMet

@[legal_model] def housingAssistance : LegalModel (HousingFacts → FactStatus) :=
  ⟨{ source := art26
     methods := [.literal]
     conclusion := "符合规定标准的住房困难的四类对象，由社会救助管理部门给予住房救助。"
     scopeNote := "只判断住房救助资格；城镇、农村具体方式分别见下文枚举。" },
   housingEligible⟩

theorem housingEligible_iff (f : HousingFacts) :
    housingEligible f = .established ↔
      f.listedRecipient = .established ∧ f.housingDifficultyStandardMet = .established := by
  simp [housingEligible, FactStatus.and_eq_established_iff]

@[legal_model, legal_non_action] inductive HousingArea where
  | urban
  | rural
  deriving DecidableEq

@[legal_model] def housingAreas : LegalModel (List HousingArea) :=
  ⟨{ source := art26
     methods := [.literal]
     conclusion := "住房救助对象分为城镇住房救助对象和农村住房救助对象。"
     scopeNote := "按城乡两类分别列示，不推定其他类别。" },
   [.urban, .rural]⟩

@[legal_model] def housingAreasMapping : LegalModel.EnumerationMapping housingAreas where
  entries := [("城镇", [.urban]), ("农村", [.rural])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model, legal_non_action] inductive UrbanHousingMeasure where
  | priorityPublicRental
  | rentalSubsidy
  deriving DecidableEq

@[legal_model] def urbanHousingMeasures : LegalModel (List UrbanHousingMeasure) :=
  ⟨{ source := art26
     methods := [.literal]
     conclusion := "城镇住房救助对象优先配租公租房或者发放公租房租赁补贴。"
     scopeNote := "两种方式并列，不决定具体优先排序。" },
   [.priorityPublicRental, .rentalSubsidy]⟩

@[legal_model] def urbanHousingMeasuresMapping :
    LegalModel.EnumerationMapping urbanHousingMeasures where
  entries := [("优先配租公租房", [.priorityPublicRental]),
    ("公租房租赁补贴", [.rentalSubsidy])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model, legal_non_action] inductive RuralHousingMeasure where
  | dilapidatedHousingRenovation
  deriving DecidableEq

@[legal_model] def ruralHousingMeasures : LegalModel (List RuralHousingMeasure) :=
  ⟨{ source := art26
     methods := [.literal]
     conclusion := "农村住房救助对象通过农村危房改造等方式优先给予住房救助。"
     scopeNote := "只列条文明示的农村危房改造方式，末字“等”不另行列举。" },
   [.dilapidatedHousingRenovation]⟩

@[legal_model] def ruralHousingMeasuresMapping :
    LegalModel.EnumerationMapping ruralHousingMeasures where
  entries := [("农村危房改造", [.dilapidatedHousingRenovation])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def housingAssistanceByArea :
    LegalModel (HousingArea → HousingFacts → FactStatus) :=
  ⟨{ source := art26
     methods := [.literal]
     conclusion := "属于城镇住房救助对象的优先配租公租房或者发放租赁补贴；属于农村住房救助对象的通过危房改造等方式优先救助。"
     scopeNote := "两类对象适用不同优先方式，均以第1款资格成立为前提。" },
   fun _area f => housingEligible f⟩

theorem housingAssistanceByArea_iff (area : HousingArea) (f : HousingFacts) :
    housingAssistanceByArea.expected area f = .established ↔
      f.listedRecipient = .established ∧ f.housingDifficultyStandardMet = .established := by
  simp [housingAssistanceByArea, housingEligible, FactStatus.and_eq_established_iff]

/-! ## 第二十七条：就业救助 -/

@[legal_source] def art27p1 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 27, "1"⟩
  quotation := "对最低生活保障家庭、最低生活保障边缘家庭、刚性支出困难家庭中有劳动能力且处于失业状态的成员，由社会救助管理部门通过鼓励企业吸纳就业等途径，给予就业救助。对通过上述途径仍然无法就业且符合就业困难人员条件的，按照规定通过公益性岗位安置等方式，给予就业救助。"

@[legal_source] def art27p2 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 27, "2"⟩
  quotation := "社会救助对象中有劳动能力和就业条件的，应当积极就业。就业救助应当与最低生活保障、失业保险等制度衔接，鼓励和引导就业救助对象主动就业创业。"

@[legal_model, legal_non_action] inductive EmploymentFamily where
  | basic
  | marginal
  | rigid
  deriving DecidableEq

@[legal_model] def employmentFamilies : LegalModel (List EmploymentFamily) :=
  ⟨{ source := art27p1
     methods := [.literal]
     conclusion := "就业救助针对最低生活保障家庭、最低生活保障边缘家庭、刚性支出困难家庭中有劳动能力且失业的成员。"
     scopeNote := "仅列第27条第1款三类家庭。" },
   [.basic, .marginal, .rigid]⟩

@[legal_model] def employmentFamiliesMapping : LegalModel.EnumerationMapping employmentFamilies where
  entries := [("最低生活保障家庭", [.basic]), ("最低生活保障边缘家庭", [.marginal]),
    ("刚性支出困难家庭", [.rigid])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure EmploymentFacts where
  listedFamily : FactStatus
  laborCapacity : FactStatus
  unemployed : FactStatus

@[legal_model] def employmentEligible (f : EmploymentFacts) : FactStatus :=
  f.listedFamily.and (f.laborCapacity.and f.unemployed)

@[legal_model] def employmentAssistance : LegalModel (EmploymentFacts → FactStatus) :=
  ⟨{ source := art27p1
     methods := [.literal]
     conclusion := "三类家庭中有劳动能力且处于失业状态的成员，由社会救助管理部门通过鼓励企业吸纳就业等途径给予就业救助。"
     scopeNote := "只判断一般就业救助资格；具体途径依照规定。" },
   employmentEligible⟩

theorem employmentEligible_iff (f : EmploymentFacts) :
    employmentEligible f = .established ↔
      f.listedFamily = .established ∧ f.laborCapacity = .established ∧
        f.unemployed = .established := by
  simp [employmentEligible, FactStatus.and_eq_established_iff]

@[legal_model] structure PublicPostFacts where
  unableAfterChannels : FactStatus
  difficultEmployment : FactStatus

@[legal_model] def publicPostEligible (f : PublicPostFacts) : FactStatus :=
  f.unableAfterChannels.and f.difficultEmployment

@[legal_model] def publicPostAssistance : LegalModel (PublicPostFacts → FactStatus) :=
  ⟨{ source := art27p1
     methods := [.literal]
     conclusion := "通过前述途径仍无法就业且符合就业困难人员条件的，按规定通过公益性岗位安置等方式给予就业救助。"
     scopeNote := "“前述途径”以第27条第1款前段为限；“符合条件”和安置方式依规定认定。" },
   publicPostEligible⟩

theorem publicPostEligible_iff (f : PublicPostFacts) :
    publicPostEligible f = .established ↔
      f.unableAfterChannels = .established ∧ f.difficultEmployment = .established := by
  simp [publicPostEligible, FactStatus.and_eq_established_iff]

@[legal_model] structure ActiveEmploymentFacts where
  laborCapacity : FactStatus
  employmentConditions : FactStatus

@[legal_model] def activeEmploymentDuty (f : ActiveEmploymentFacts) : FactStatus :=
  f.laborCapacity.and f.employmentConditions

@[legal_model] def activeEmployment : LegalModel (ActiveEmploymentFacts → FactStatus) :=
  ⟨{ source := art27p2
     methods := [.literal, .systematic]
     conclusion := "社会救助对象中有劳动能力和就业条件的，应当积极就业；就业救助与最低生活保障、失业保险等制度衔接。"
     scopeNote := "只判断积极就业义务的事实前提，不规定违反后果；制度衔接不另设可判定后果。" },
   activeEmploymentDuty⟩

theorem activeEmployment_iff (f : ActiveEmploymentFacts) :
    activeEmploymentDuty f = .established ↔
      f.laborCapacity = .established ∧ f.employmentConditions = .established := by
  simp [activeEmploymentDuty, FactStatus.and_eq_established_iff]

/-! ## 第二十八条：受灾人员救助与突发事件救助 -/

@[legal_source] def art28p1 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 28, "1"⟩
  quotation := "对基本生活受到自然灾害严重影响的人员，由社会救助管理部门给予必要的应急救助、生活救助和因灾倒损住房恢复重建救助等。"

@[legal_source] def art28p2 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 28, "2"⟩
  quotation := "各级人民政府应当做好突发事件社会救助工作，保障遇困人员基本生活。"

@[legal_model, legal_non_action] inductive DisasterAidType where
  | emergency
  | living
  | housingReconstruction
  deriving DecidableEq

@[legal_model] def disasterAidTypes : LegalModel (List DisasterAidType) :=
  ⟨{ source := art28p1
     methods := [.literal]
     conclusion := "受灾人员救助包括必要的应急救助、生活救助和因灾倒损住房恢复重建救助等。"
     scopeNote := "只列条文明示三类，末字“等”保留其他救助。" },
   [.emergency, .living, .housingReconstruction]⟩

@[legal_model] def disasterAidTypesMapping : LegalModel.EnumerationMapping disasterAidTypes where
  entries := [("应急救助", [.emergency]), ("生活救助", [.living]),
    ("因灾倒损住房恢复重建救助", [.housingReconstruction])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure DisasterFacts where
  seriouslyAffected : FactStatus
  necessary : FactStatus

@[legal_model] def disasterAidEligible (f : DisasterFacts) : FactStatus :=
  f.seriouslyAffected.and f.necessary

@[legal_model] def disasterAssistance : LegalModel (DisasterFacts → FactStatus) :=
  ⟨{ source := art28p1
     methods := [.literal]
     conclusion := "基本生活受到自然灾害严重影响的人员，由社会救助管理部门给予必要的应急救助、生活救助和因灾倒损住房恢复重建救助等。"
     scopeNote := "“严重影响”与“必要”为事实判断输入，不计算损失。"
     externalFacts := ["自然灾害影响程度、基本生活受影响情况、所需救助必要性。"] },
   disasterAidEligible⟩

theorem disasterAidEligible_iff (f : DisasterFacts) :
    disasterAidEligible f = .established ↔
      f.seriouslyAffected = .established ∧ f.necessary = .established := by
  simp [disasterAidEligible, FactStatus.and_eq_established_iff]

@[legal_model] structure EmergencyFacts where
  emergencyEvent : FactStatus
  personInDifficulty : FactStatus

@[legal_model] def emergencyAssistanceEligible (f : EmergencyFacts) : FactStatus :=
  f.emergencyEvent.and f.personInDifficulty

@[legal_model] def emergencyAssistance : LegalModel (EmergencyFacts → FactStatus) :=
  ⟨{ source := art28p2
     methods := [.literal]
     conclusion := "各级人民政府应当做好突发事件社会救助工作，保障遇困人员基本生活。"
     scopeNote := "只判断突发事件与遇困人员两个前提；具体措施另依规定。" },
   emergencyAssistanceEligible⟩

theorem emergencyAssistanceEligible_iff (f : EmergencyFacts) :
    emergencyAssistanceEligible f = .established ↔
      f.emergencyEvent = .established ∧ f.personInDifficulty = .established := by
  simp [emergencyAssistanceEligible, FactStatus.and_eq_established_iff]

/-! ## 第二十九条：临时救助 -/

@[legal_source] def art29 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 29, "1"⟩
  quotation := "对遭遇突发性、紧迫性、灾难性等困难导致基本生活暂时出现严重困难的人员，由社会救助管理部门采取发放救助金或者配发实物等方式给予临时救助。"

@[legal_model, legal_non_action] inductive TemporaryDifficulty where
  | sudden
  | urgent
  | catastrophic
  deriving DecidableEq

@[legal_model] def temporaryDifficulties : LegalModel (List TemporaryDifficulty) :=
  ⟨{ source := art29
     methods := [.literal]
     conclusion := "临时救助针对突发性、紧迫性、灾难性等困难导致基本生活暂时严重困难的人员。"
     scopeNote := "只列三类困难性质，末字“等”保留其他情形。" },
   [.sudden, .urgent, .catastrophic]⟩

@[legal_model] def temporaryDifficultiesMapping : LegalModel.EnumerationMapping temporaryDifficulties where
  entries := [("突发性", [.sudden]), ("紧迫性", [.urgent]), ("灾难性", [.catastrophic])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model, legal_non_action] inductive TemporaryAidForm where
  | cash
  | inKind
  deriving DecidableEq

@[legal_model] def temporaryAidForms : LegalModel (List TemporaryAidForm) :=
  ⟨{ source := art29
     methods := [.literal]
     conclusion := "临时救助采取发放救助金或者配发实物等方式。"
     scopeNote := "只列两种发放方式，末字“等”保留其他方式。" },
   [.cash, .inKind]⟩

@[legal_model] def temporaryAidFormsMapping : LegalModel.EnumerationMapping temporaryAidForms where
  entries := [("发放救助金", [.cash]), ("配发实物", [.inKind])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure TemporaryFacts where
  listedDifficulty : FactStatus
  severeTemporaryHardship : FactStatus

@[legal_model] def temporaryAidEligible (f : TemporaryFacts) : FactStatus :=
  f.listedDifficulty.and f.severeTemporaryHardship

@[legal_model] def temporaryAssistance :
    LegalModel (TemporaryFacts → TemporaryAidForm → FactStatus) :=
  ⟨{ source := art29
     methods := [.literal]
     conclusion := "遭遇突发性、紧迫性、灾难性等困难导致基本生活暂时出现严重困难的人员，由社会救助管理部门采取发放救助金或者配发实物等方式给予临时救助。"
     scopeNote := "只判断临时救助资格与法定方式范围；救助金额、实物种类依规定确定。" },
   fun f _form => temporaryAidEligible f⟩

theorem temporaryAidEligible_iff (f : TemporaryFacts) :
    temporaryAidEligible f = .established ↔
      f.listedDifficulty = .established ∧ f.severeTemporaryHardship = .established := by
  simp [temporaryAidEligible, FactStatus.and_eq_established_iff]

theorem temporaryAssistance_iff (f : TemporaryFacts) (form : TemporaryAidForm) :
    temporaryAssistance.expected f form = .established ↔
      f.listedDifficulty = .established ∧ f.severeTemporaryHardship = .established := by
  simp [temporaryAssistance, temporaryAidEligible, FactStatus.and_eq_established_iff]

/-! ## 第三十条：疾病应急救助 -/

@[legal_source] def art30 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 30, "1"⟩
  quotation := "对需要急救但身份不明或者无力支付急救费用且符合规定的急危重伤病患者，由社会救助管理部门给予疾病应急救助。"

@[legal_model] structure DiseaseEmergencyFacts where
  needsEmergencyCare : FactStatus
  criticalIllness : FactStatus
  identityUnknown : FactStatus
  unableToPay : FactStatus
  meetsRegulations : FactStatus

@[legal_model] def diseaseEmergencyEligible (f : DiseaseEmergencyFacts) : FactStatus :=
  f.needsEmergencyCare.and (f.criticalIllness.and
    ((f.identityUnknown.or f.unableToPay).and f.meetsRegulations))

@[legal_model] def diseaseEmergencyAssistance : LegalModel (DiseaseEmergencyFacts → FactStatus) :=
  ⟨{ source := art30
     methods := [.literal]
     conclusion := "需要急救但身份不明或者无力支付急救费用，且符合规定的急危重伤病患者，由社会救助管理部门给予疾病应急救助。"
     scopeNote := "身份不明与无力支付择一成立；“急危重伤病”与“符合规定”为专业判断输入。" },
   diseaseEmergencyEligible⟩

theorem diseaseEmergencyEligible_iff (f : DiseaseEmergencyFacts) :
    diseaseEmergencyEligible f = .established ↔
      f.needsEmergencyCare = .established ∧ f.criticalIllness = .established ∧
        (f.identityUnknown = .established ∨ f.unableToPay = .established) ∧
        f.meetsRegulations = .established := by
  simp [diseaseEmergencyEligible, FactStatus.and_eq_established_iff, or_established_iff]

/-- 身份查明且不属于无力支付时，即使属于急危重伤病，也不触发第30条疾病应急救助。 -/
theorem diseaseEmergency_boundary (n k r : FactStatus) :
    diseaseEmergencyEligible
      ⟨n, k, .negated, .negated, r⟩ = .negated := by
  cases n <;> cases k <;> cases r <;> decide

/-! ## 第三十一条：生活无着的流散人员救助 -/

@[legal_source] def art31 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 31, "1"⟩
  quotation := "对生活无着的流散人员，由社会救助管理部门给予照料服务、急病救治、身份查询、协助返回、寻亲安置等救助。"

@[legal_model, legal_non_action] inductive VagrantAidType where
  | care
  | emergencyMedical
  | identityInquiry
  | assistedReturn
  | familyReunion
  deriving DecidableEq

@[legal_model] def vagrantAidTypes : LegalModel (List VagrantAidType) :=
  ⟨{ source := art31
     methods := [.literal]
     conclusion := "生活无着的流散人员可获得照料服务、急病救治、身份查询、协助返回、寻亲安置等救助。"
     scopeNote := "只列条文明示五类救助，末字“等”保留其他救助。" },
   [.care, .emergencyMedical, .identityInquiry, .assistedReturn, .familyReunion]⟩

@[legal_model] def vagrantAidTypesMapping : LegalModel.EnumerationMapping vagrantAidTypes where
  entries := [("照料服务", [.care]), ("急病救治", [.emergencyMedical]),
    ("身份查询", [.identityInquiry]), ("协助返回", [.assistedReturn]),
    ("寻亲安置", [.familyReunion])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] structure VagrantFacts where
  noLivingMeans : FactStatus

@[legal_model] def vagrantAidEligible (f : VagrantFacts) : FactStatus :=
  f.noLivingMeans

@[legal_model] def vagrantAssistance :
    LegalModel (VagrantFacts → VagrantAidType → FactStatus) :=
  ⟨{ source := art31
     methods := [.literal]
     conclusion := "生活无着的流散人员由社会救助管理部门给予照料服务、急病救治、身份查询、协助返回、寻亲安置等救助。"
     scopeNote := "“生活无着”为事实前提；各项具体救助按实际需要实施。" },
   fun f _aid => vagrantAidEligible f⟩

theorem vagrantAid_iff (f : VagrantFacts) (aid : VagrantAidType) :
    vagrantAssistance.expected f aid = .established ↔
      f.noLivingMeans = .established := by
  simp [vagrantAssistance, vagrantAidEligible]

/-! ## 第三十六条：司法救助后仍生活困难当事人的纳入 -/

@[legal_source] def art36 : LawSource.SourceText where
  provision := ⟨.registered "social_assistance_law", "2026-04-30", 36, "1"⟩
  quotation := "对遭受犯罪侵害或者民事侵权，获得司法救助仍然面临生活困难的当事人，符合社会救助条件的，纳入社会救助对象范围。"

@[legal_model] structure JudicialVictimFacts where
  crimeVictim : FactStatus
  civilTort : FactStatus
  receivedJudicialAid : FactStatus
  stillLivingDifficulty : FactStatus
  meetsAssistanceConditions : FactStatus

@[legal_model] def judicialToAssistanceEligible (f : JudicialVictimFacts) : FactStatus :=
  (f.crimeVictim.or f.civilTort).and
    (f.receivedJudicialAid.and (f.stillLivingDifficulty.and f.meetsAssistanceConditions))

@[legal_model] def judicialAssistanceInclusion :
    LegalModel (JudicialVictimFacts → FactStatus) :=
  ⟨{ source := art36
     methods := [.literal]
     conclusion := "遭受犯罪侵害或者民事侵权并获得司法救助后仍面临生活困难、符合社会救助条件的当事人，纳入社会救助对象范围。"
     scopeNote := "犯罪侵害与民事侵权择一成立；仍需具备司法救助、生活困难和社会救助条件。" },
   judicialToAssistanceEligible⟩

theorem judicialToAssistance_iff (f : JudicialVictimFacts) :
    judicialToAssistanceEligible f = .established ↔
      (f.crimeVictim = .established ∨ f.civilTort = .established) ∧
        f.receivedJudicialAid = .established ∧
        f.stillLivingDifficulty = .established ∧
        f.meetsAssistanceConditions = .established := by
  simp [judicialToAssistanceEligible, FactStatus.and_eq_established_iff, or_established_iff]

end CnLaw.Semantics.Social.SocialAssistance.SocialAssistanceSpecialAid
