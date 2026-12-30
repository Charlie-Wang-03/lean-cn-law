import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 教育法第49至53条 家庭、公共场馆与校外教育
2021-04-29 第三次修正，2021-04-30 施行，2026-12-29 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

每次仅核实一个行为人、一个对象和一次活动的证据。优待和教育便利可能由同一措施实现，
其对象和履行情况要分别查明。只处理各条明列规则，许可、鼓励与强制性义务分开。
-/

namespace CnLaw.Semantics.Administrative.Education.CommunityLearning
open CnLaw CnLaw.Organization

/-! ## 第49条 当地社会公益活动 -/

@[legal_model] structure PublicService where
  schoolOrInstitution : FactStatus
  localActivity : FactStatus
  publicBenefit : FactStatus
  disruptsTeaching : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def publicDuty : LegalModel (PublicService → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 49) "1"
       "学校及其他教育机构在不影响正常教育教学活动的前提下，应当积极参加当地的社会公益活动。"
     methods := [.literal]
     conclusion := "不影响正常教育教学活动时，学校及其他教育机构应积极参加当地社会公益活动。"
     scopeNote := "本条前提未满足时不据此要求参加，也不据此断言禁止参加。"
     assumptions := ["同一机构与所问活动，未查明影响不按无影响处理。"]
     externalFacts := ["机构身份、当地性、公益性质及对正常教育教学的影响。"] },
    fun x =>
      x.schoolOrInstitution.and
        (x.localActivity.and (x.publicBenefit.and x.disruptsTeaching.not))⟩

theorem public_duty_iff (x : PublicService) :
    (publicDuty.expected x = .established ↔
      x.schoolOrInstitution = .established ∧ x.localActivity = .established ∧
      x.publicBenefit = .established ∧ x.disruptsTeaching = .negated) ∧
    (publicDuty.expected x = .negated ↔
      x.schoolOrInstitution = .negated ∨ x.localActivity = .negated ∨
      x.publicBenefit = .negated ∨ x.disruptsTeaching = .established) := by
  simp only [publicDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 第50条 家庭的两项义务与学校、教师的指导权限 -/

@[legal_model] structure Family where
  minor : FactStatus
  parentOfChild : FactStatus
  otherGuardianOfWard : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def conditionsGap : LegalModel (Family → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 50) "1"
       "未成年人的父母或者其他监护人应当为其未成年子女或者其他被监护人受教育提供必要条件。"
     methods := [.literal]
     conclusion := "父母或其他监护人未为其未成年子女或其他被监护人受教育提供必要条件。"
     scopeNote := "只核必要条件缺口，不以成绩或出勤直接认定。"
     assumptions := ["本人和该未成年人之间的身份关系须查实。"]
     externalFacts := ["未成年人及亲子或其他监护关系、必要条件是否具备。"] },
    fun f provided =>
      f.minor.and ((f.parentOfChild.or f.otherGuardianOfWard).and provided.not)⟩

theorem conditions_gap_iff (f : Family) (provided : FactStatus) :
    (conditionsGap.expected f provided = .established ↔
      f.minor = .established ∧
      (f.parentOfChild = .established ∨ f.otherGuardianOfWard = .established) ∧
      provided = .negated) ∧
    (conditionsGap.expected f provided = .negated ↔
      f.minor = .negated ∨ (f.parentOfChild = .negated ∧ f.otherGuardianOfWard = .negated) ∨
      provided = .established) := by
  simp only [conditionsGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def cooperationGap : LegalModel (Family → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 50) "2"
       "未成年人的父母或者其他监护人应当配合学校及其他教育机构，对其未成年子女或者其他被监护人进行教育。"
     methods := [.literal]
     conclusion := "父母或其他监护人未配合学校或其他教育机构对该未成年人进行教育。"
     scopeNote := "已提供受教育的必要条件不能替代配合教育。"
     assumptions := ["依对应机构对同一未成年人的教育事项核定。"]
     externalFacts := ["未成年人及关系、学校或其他教育机构身份、配合情况。"] },
    fun f educator cooperated =>
      f.minor.and
        ((f.parentOfChild.or f.otherGuardianOfWard).and (educator.and cooperated.not))⟩

theorem cooperation_gap_iff (f : Family) (educator cooperated : FactStatus) :
    (cooperationGap.expected f educator cooperated = .established ↔
      f.minor = .established ∧
      (f.parentOfChild = .established ∨ f.otherGuardianOfWard = .established) ∧
      educator = .established ∧ cooperated = .negated) ∧
    (cooperationGap.expected f educator cooperated = .negated ↔
      f.minor = .negated ∨ (f.parentOfChild = .negated ∧ f.otherGuardianOfWard = .negated) ∨
      educator = .negated ∨ cooperated = .established) := by
  simp only [cooperationGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def guidancePermitted :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 50) "3"
       "学校、教师可以对学生家长提供家庭教育指导。"
     methods := [.literal]
     conclusion := "学校或教师可以对学生家长提供家庭教育指导。"
     scopeNote := "仅表明本款许可，不排除特别法规定的指导服务义务。"
     assumptions := ["所问为家庭教育指导，家长指该学生的家长。"]
     externalFacts := ["学校、教师和接受指导的学生家长身份。"] },
    fun school teacher parent => (school.or teacher).and parent⟩

theorem guidance_iff (school teacher parent : FactStatus) :
    (guidancePermitted.expected school teacher parent = .established ↔
      (school = .established ∨ teacher = .established) ∧ parent = .established) ∧
    (guidancePermitted.expected school teacher parent = .negated ↔
      (school = .negated ∧ teacher = .negated) ∨ parent = .negated) := by
  simp only [guidancePermitted, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-! ## 第51条 优待、便利与广播电视教育节目 -/

@[legal_source] def venueText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 51) "1"
    "图书馆、博物馆、科技馆、文化馆、美术馆、体育馆（场）等社会公共文化体育设施，以及历史文化古迹和革命纪念馆（地），应当对教师、学生实行优待，为受教育者接受教育提供便利。"

/-- 第一项包含图书馆、博物馆、科技馆、文化馆、美术馆、体育馆（场）等。 -/
@[legal_model] structure Venue where
  publicCultureOrSport : FactStatus
  historicSite : FactStatus
  revolutionaryMemorial : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def coveredVenue : LegalModel (Venue → FactStatus) :=
  ⟨{ source := venueText, methods := [.literal]
     conclusion := "社会公共文化体育设施、历史文化古迹、革命纪念馆（地）属于本款所涉场所。"
     scopeNote := "公共文化体育设施为开放列举，不由名称推定场馆性质。"
     assumptions := ["同一场馆或地点，三个范围分别查明。"]
     externalFacts := ["公共设施属性、历史文化古迹及革命纪念馆（地）身份。"] },
    fun v => v.publicCultureOrSport.or (v.historicSite.or v.revolutionaryMemorial)⟩

theorem venue_iff (v : Venue) :
    (coveredVenue.expected v = .established ↔
      v.publicCultureOrSport = .established ∨ v.historicSite = .established ∨
      v.revolutionaryMemorial = .established) ∧
    (coveredVenue.expected v = .negated ↔
      v.publicCultureOrSport = .negated ∧ v.historicSite = .negated ∧
      v.revolutionaryMemorial = .negated) := by
  simp only [coveredVenue, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def preferenceDuty : LegalModel (Venue → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := venueText, methods := [.literal]
     conclusion := "本款场所应当对教师、学生实行优待。"
     scopeNote := "本条没有统一规定免票、具体折扣或年龄门槛。"
     assumptions := ["教师和学生身份可重合，核查同一人。"]
     externalFacts := ["场所属性以及教师或学生身份。"] },
    fun v teacher student => (coveredVenue.expected v).and (teacher.or student)⟩

theorem preference_iff (v : Venue) (teacher student : FactStatus) :
    (preferenceDuty.expected v teacher student = .established ↔
      coveredVenue.expected v = .established ∧ (teacher = .established ∨ student = .established)) ∧
    (preferenceDuty.expected v teacher student = .negated ↔
      coveredVenue.expected v = .negated ∨ (teacher = .negated ∧ student = .negated)) := by
  simp only [preferenceDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure LearningVisit where
  learner : FactStatus
  inEducation : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def convenienceDuty : LegalModel (Venue → LearningVisit → FactStatus) :=
  ⟨{ source := venueText, methods := [.literal]
     conclusion := "本款场所应为受教育者接受教育提供便利。"
     scopeNote := "不额外要求教师或在校学生身份，不把单纯到访推定为接受教育。"
     assumptions := ["按本次接受教育的具体情形核定。"]
     externalFacts := ["所涉场所、受教育者身份及其接受教育的事实。"] },
    fun v x => (coveredVenue.expected v).and (x.learner.and x.inEducation)⟩

theorem convenience_iff (v : Venue) (x : LearningVisit) :
    (convenienceDuty.expected v x = .established ↔
      coveredVenue.expected v = .established ∧ x.learner = .established ∧
      x.inEducation = .established) ∧
    (convenienceDuty.expected v x = .negated ↔
      coveredVenue.expected v = .negated ∨ x.learner = .negated ∨ x.inEducation = .negated) := by
  simp only [convenienceDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] structure Visit where
  teacher : FactStatus
  student : FactStatus
  study : LearningVisit
  preference : FactStatus
  convenience : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def venueGap : LegalModel (Venue → Visit → FactStatus) :=
  ⟨{ source := venueText, methods := [.literal]
     conclusion := "适用的优待或教育便利至少一项未落实。"
     scopeNote := "便利不当然替代优待，反之亦然。不由票价直接判定履行。"
     assumptions := ["措施的实际效果逐项核定，同一措施可以兼有两种效果。"]
     externalFacts := ["场所、人员、受教育情形及两种待遇是否分别落实。"] },
    fun v x =>
      ((preferenceDuty.expected v x.teacher x.student).and x.preference.not).or
        ((convenienceDuty.expected v x.study).and x.convenience.not)⟩

theorem venue_gap_iff (v : Venue) (x : Visit) :
    (venueGap.expected v x = .established ↔
      (preferenceDuty.expected v x.teacher x.student = .established ∧ x.preference = .negated) ∨
      (convenienceDuty.expected v x.study = .established ∧ x.convenience = .negated)) ∧
    (venueGap.expected v x = .negated ↔
      (preferenceDuty.expected v x.teacher x.student = .negated ∨ x.preference = .established) ∧
      (convenienceDuty.expected v x.study = .negated ∨ x.convenience = .established)) := by
  simp only [venueGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def programmeGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 51) "2"
       "广播、电视台（站）应当开设教育节目，促进受教育者思想品德、文化和科学技术素质的提高。"
     methods := [.literal]
     conclusion := "广播、电视台（站）未按本款开设教育节目。"
     scopeNote := "只核开设义务，不量化受教育者思想品德、文化和科学技术素质的提高。"
     assumptions := ["按所问台站核查，开设指开设本款目的所涉教育节目。"]
     externalFacts := ["广播或电视台站的身份和教育节目开设情况。"] },
    fun radio television opened => (radio.or television).and opened.not⟩

theorem programme_iff (radio television opened : FactStatus) :
    (programmeGap.expected radio television opened = .established ↔
      (radio = .established ∨ television = .established) ∧ opened = .negated) ∧
    (programmeGap.expected radio television opened = .negated ↔
      (radio = .negated ∧ television = .negated) ∨ opened = .established) := by
  simp only [programmeGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 第52、53条 校外设施、相互配合与社会文化教育 -/

@[legal_model] def facilityScope :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 52) "1"
       "国家、社会建立和发展对未成年人进行校外教育的设施。"
     methods := [.literal]
     conclusion := "国家、社会建立和发展对未成年人进行校外教育的设施。"
     scopeNote := "核对主体、服务对象与设施用途，不推算新建设施的数目。"
     assumptions := ["所问为建立或发展教育设施。"]
     externalFacts := ["主体角色、未成年人服务对象与校外教育用途。"] },
    fun state society forMinors outOfSchool =>
      (state.or society).and (forMinors.and outOfSchool)⟩

theorem facility_iff (state society forMinors outOfSchool : FactStatus) :
    (facilityScope.expected state society forMinors outOfSchool = .established ↔
      (state = .established ∨ society = .established) ∧ forMinors = .established ∧
      outOfSchool = .established) ∧
    (facilityScope.expected state society forMinors outOfSchool = .negated ↔
      (state = .negated ∧ society = .negated) ∨ forMinors = .negated ∨ outOfSchool = .negated) := by
  simp only [facilityScope, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure JointEducation where
  schoolOrInstitution : FactStatus
  grassroots : FactStatus
  enterpriseOrInstitution : FactStatus
  association : FactStatus
  minors : FactStatus
  outsideSchool : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def jointDuty : LegalModel (JointEducation → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 52) "2"
       "学校及其他教育机构应当同基层群众性自治组织、企业事业组织、社会团体相互配合，加强对未成年人的校外教育工作。"
     methods := [.literal]
     conclusion := "学校及其他教育机构应当同明列组织相互配合，加强对未成年人的校外教育。"
     scopeNote := "按单个合作对象核查，不要求三类组织同时参与。"
     assumptions := ["基层组织指基层群众性自治组织，社会团体身份须查明。"]
     externalFacts := ["教育机构与合作对象身份、未成年人校外教育事项。"] },
    fun j =>
      j.schoolOrInstitution.and
        ((j.grassroots.or (j.enterpriseOrInstitution.or j.association)).and
          (j.minors.and j.outsideSchool))⟩

theorem joint_iff (j : JointEducation) :
    (jointDuty.expected j = .established ↔
      j.schoolOrInstitution = .established ∧
      (j.grassroots = .established ∨ j.enterpriseOrInstitution = .established ∨
        j.association = .established) ∧ j.minors = .established ∧
      j.outsideSchool = .established) ∧
    (jointDuty.expected j = .negated ↔
      j.schoolOrInstitution = .negated ∨
      (j.grassroots = .negated ∧ j.enterpriseOrInstitution = .negated ∧ j.association = .negated) ∨
      j.minors = .negated ∨ j.outsideSchool = .negated) := by
  simp only [jointDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure CulturalWork where
  association : FactStatus
  culturalInstitution : FactStatus
  otherSocialOrganization : FactStatus
  individual : FactStatus
  educational : FactStatus
  benefitsHealth : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def culturalEncouragement : LegalModel (CulturalWork → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 53) "1"
       "国家鼓励社会团体、社会文化机构及其他社会组织和个人开展有益于受教育者身心健康的社会文化教育活动。"
     methods := [.literal]
     conclusion := "国家鼓励所列组织和个人开展有益于受教育者身心健康的社会文化教育活动。"
     scopeNote := "不从鼓励推定强制参加，也不把对象限于未成年人。"
     assumptions := ["社会文化机构与其他社会组织分别输入。"]
     externalFacts := ["举办主体、社会文化教育活动性质、对受教育者身心健康的益处。"] },
    fun x =>
      (x.association.or
        (x.culturalInstitution.or (x.otherSocialOrganization.or x.individual))).and
          (x.educational.and x.benefitsHealth)⟩

theorem culture_iff (x : CulturalWork) :
    (culturalEncouragement.expected x = .established ↔
      (x.association = .established ∨ x.culturalInstitution = .established ∨
        x.otherSocialOrganization = .established ∨ x.individual = .established) ∧
      x.educational = .established ∧ x.benefitsHealth = .established) ∧
    (culturalEncouragement.expected x = .negated ↔
      (x.association = .negated ∧ x.culturalInstitution = .negated ∧
        x.otherSocialOrganization = .negated ∧ x.individual = .negated) ∨
      x.educational = .negated ∨ x.benefitsHealth = .negated) := by
  simp only [culturalEncouragement, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

/-! ## 合成边界案例 -/

theorem disruption_matters (impact : FactStatus) :
    publicDuty.expected ⟨.established, .established, .established, impact⟩ = impact.not := by
  cases impact <;> rfl

theorem conditions_do_not_settle_cooperation (worksWithSchool : FactStatus) :
    let f : Family := ⟨.established, .negated, .established⟩
    conditionsGap.expected f .established = .negated ∧
    cooperationGap.expected f .established worksWithSchool = worksWithSchool.not := by
  cases worksWithSchool <;> exact ⟨rfl, rfl⟩

theorem preference_is_not_enough (provided : FactStatus) :
    let site : Venue := ⟨.negated, .established, .negated⟩
    let visitor : Visit :=
      ⟨.negated, .established, ⟨.established, .established⟩, .established, provided⟩
    venueGap.expected site visitor = provided.not := by
  cases provided <;> rfl

theorem teacher_without_study (provided : FactStatus) :
    let site : Venue := ⟨.negated, .negated, .established⟩
    let visitor : Visit :=
      ⟨.established, .negated, ⟨.undetermined, .negated⟩, provided, .negated⟩
    venueGap.expected site visitor = provided.not := by
  cases provided <;> rfl

theorem gap_decisive (v : Venue) (x : Visit)
    (hd : convenienceDuty.expected v x.study = .established)
    (hn : x.convenience = .negated) :
    venueGap.expected v x = .established := by
  exact (venue_gap_iff v x).1.mpr (Or.inr ⟨hd, hn⟩)

/-- 个人单独举办活动可受鼓励，但个人身份本身不在第52条第二款所列合作对象之内。 -/
theorem individual_organizer (beneficial : FactStatus) :
    jointDuty.expected ⟨.established, .negated, .negated,
      .negated, .established, .established⟩ = .negated ∧
    culturalEncouragement.expected ⟨.negated, .negated, .negated,
      .established, .established, beneficial⟩ = beneficial := by
  cases beneficial <;> exact ⟨rfl, rfl⟩

theorem community_sources :
    let item (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [publicDuty.reading.source.provision, conditionsGap.reading.source.provision,
     cooperationGap.reading.source.provision, guidancePermitted.reading.source.provision,
     coveredVenue.reading.source.provision, preferenceDuty.reading.source.provision,
     convenienceDuty.reading.source.provision, venueGap.reading.source.provision,
     programmeGap.reading.source.provision, facilityScope.reading.source.provision,
     jointDuty.reading.source.provision, culturalEncouragement.reading.source.provision] =
    [item 49 "1", item 50 "1", item 50 "2", item 50 "3", item 51 "1", item 51 "1", item 51 "1",
     item 51 "1", item 51 "2", item 52 "1", item 52 "2", item 53 "1"] := by rfl

example :
    programmeGap.expected .established .negated .undetermined = .undetermined ∧
    guidancePermitted.expected .negated .established .established = .established := by decide

end CnLaw.Semantics.Administrative.Education.CommunityLearning
