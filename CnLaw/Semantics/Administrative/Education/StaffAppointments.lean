import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 教育法第33至36条 教师及其他教育工作者
2021-04-29 第三次修正，2021-04-30 施行，2026-12-29 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

区分个人的权利义务、待遇处理依据、国家推行的制度以及具体岗位适用的制度。
兼岗按同一机构内核实的角色分列，教师身份、资格认定、实际聘任和工资数额不相互推定。
-/

namespace CnLaw.Semantics.Administrative.Education.StaffAppointments
open CnLaw CnLaw.Organization

/-! ## 教师个人的权利和义务 -/

@[legal_source] def teacherText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 33) "1"
    "教师享有法律规定的权利，履行法律规定的义务，忠诚于人民的教育事业。"

@[legal_model] def teacherRight : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := teacherText, methods := [.literal]
     conclusion := "教师享有法律规定的权利。"
     scopeNote := "判断具体权利是否属于本条保护的范围，不推定请求已满足。"
     assumptions := ["逐项核实法律规定的权利及适用对象。"]
     externalFacts := ["教师身份与法律是否赋予该项权利。"] },
    fun teacher rightProvidedByLaw => teacher.and rightProvidedByLaw⟩

theorem teacher_right (teacher rightProvidedByLaw : FactStatus) :
    (teacherRight.expected teacher rightProvidedByLaw = .established ↔
      teacher = .established ∧ rightProvidedByLaw = .established) ∧
    (teacherRight.expected teacher rightProvidedByLaw = .negated ↔
      teacher = .negated ∨ rightProvidedByLaw = .negated) := by
  simp only [teacherRight, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def teacherDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := teacherText, methods := [.literal]
     conclusion := "教师须履行法律规定的义务，忠诚于人民的教育事业。"
     scopeNote := "忠诚要求本条明列，判断义务范围不评价履行或处分。"
     assumptions := ["按所问义务分别识别其他法律规定和本条明列要求。"]
     externalFacts := ["教师身份、是否属于法定义务或所列忠诚要求。"] },
    fun teacher dutyUnderLaw loyaltyToEducation =>
      teacher.and (dutyUnderLaw.or loyaltyToEducation)⟩

theorem teacher_duty (teacher dutyUnderLaw loyaltyToEducation : FactStatus) :
    (teacherDuty.expected teacher dutyUnderLaw loyaltyToEducation = .established ↔
      teacher = .established ∧ (dutyUnderLaw = .established ∨ loyaltyToEducation = .established)) ∧
    (teacherDuty.expected teacher dutyUnderLaw loyaltyToEducation = .negated ↔
      teacher = .negated ∨ (dutyUnderLaw = .negated ∧ loyaltyToEducation = .negated)) := by
  simp only [teacherDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-! ## 国家保障和待遇处理 -/

@[legal_source] def guaranteeText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 34) "1"
    "国家保护教师的合法权益，改善教师的工作条件和生活条件，提高教师的社会地位。"

@[legal_model] def interestProtection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := guaranteeText, methods := [.literal]
     conclusion := "国家保护教师的合法权益。"
     scopeNote := "不将所有待遇主张直接视为合法权益。"
     assumptions := ["按特定权益的法律依据核对合法性。"]
     externalFacts := ["国家主体、教师身份及该项权益的合法性。"] },
    fun state teacher lawfulInterest => state.and (teacher.and lawfulInterest)⟩

theorem interest_protection (state teacher lawfulInterest : FactStatus) :
    (interestProtection.expected state teacher lawfulInterest = .established ↔
      state = .established ∧ teacher = .established ∧ lawfulInterest = .established) ∧
    (interestProtection.expected state teacher lawfulInterest = .negated ↔
      state = .negated ∨ teacher = .negated ∨ lawfulInterest = .negated) := by
  simp only [interestProtection, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Improvements where
  workingConditions : FactStatus
  livingConditions : FactStatus
  socialStanding : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def stateImprovement :
    LegalModel (FactStatus → FactStatus → Improvements → FactStatus) :=
  ⟨{ source := guaranteeText, methods := [.literal]
     conclusion := "国家改善教师工作、生活条件，提高教师社会地位。"
     scopeNote := "只定位所问的国家任务，不认定目标实际达到。"
     assumptions := ["逐项识别改善工作条件、改善生活条件或提高社会地位。"]
     externalFacts := ["国家主体、所涉群体和具体工作方向。"] },
    fun state concernsTeachers x =>
      state.and (concernsTeachers.and
        (x.workingConditions.or (x.livingConditions.or x.socialStanding)))⟩

theorem improvement_scope (state concernsTeachers : FactStatus) (x : Improvements) :
    (stateImprovement.expected state concernsTeachers x = .established ↔
      state = .established ∧ concernsTeachers = .established ∧
      (x.workingConditions = .established ∨ x.livingConditions = .established ∨
        x.socialStanding = .established)) ∧
    (stateImprovement.expected state concernsTeachers x = .negated ↔
      state = .negated ∨ concernsTeachers = .negated ∨
      (x.workingConditions = .negated ∧ x.livingConditions = .negated ∧
        x.socialStanding = .negated)) := by
  simp only [stateImprovement, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_source] def remunerationText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 34) "2"
    "教师的工资报酬、福利待遇，依照法律、法规的规定办理。"

@[legal_model] def payProcedure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := remunerationText, methods := [.literal]
     conclusion := "教师工资报酬、福利待遇应依照法律、法规的规定办理。"
     scopeNote := "只确定处理依据，不据此产生固定金额。"
     assumptions := ["按同一教师的单项待遇判断。"]
     externalFacts := ["教师身份，是否属于工资报酬或福利待遇。"] },
    fun teacher remuneration benefits => teacher.and (remuneration.or benefits)⟩

theorem pay_scope (teacher remuneration benefits : FactStatus) :
    (payProcedure.expected teacher remuneration benefits = .established ↔
      teacher = .established ∧ (remuneration = .established ∨ benefits = .established)) ∧
    (payProcedure.expected teacher remuneration benefits = .negated ↔
      teacher = .negated ∨ (remuneration = .negated ∧ benefits = .negated)) := by
  simp only [payProcedure, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def payGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := remunerationText, methods := [.literal]
     conclusion := "一项教师待遇存在已适用而未遵循的法律或法规规定。"
     scopeNote := "只核给定依据和处理情况，不判断欠付数额或责任。"
     assumptions := ["适用依据及遵循状态对应同一待遇项目，未知不按未遵循处理。"]
     externalFacts := ["待遇类别和具体法律、法规规定的适用及遵循事实。"] },
    fun teacher remuneration benefits applicableRule followed =>
      (payProcedure.expected teacher remuneration benefits).and
        (applicableRule.and followed.not)⟩

theorem pay_gap (teacher remuneration benefits : FactStatus) (applicableRule followed : FactStatus) :
    (payGap.expected teacher remuneration benefits applicableRule followed = .established ↔
      payProcedure.expected teacher remuneration benefits = .established ∧
      applicableRule = .established ∧ followed = .negated) ∧
    (payGap.expected teacher remuneration benefits applicableRule followed = .negated ↔
      payProcedure.expected teacher remuneration benefits = .negated ∨
      applicableRule = .negated ∨ followed = .established) := by
  simp only [payGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 教师队伍建设 -/

@[legal_source] def facultyText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 35) "1"
    "国家实行教师资格、职务、聘任制度，通过考核、奖励、培养和培训，提高教师素质，加强教师队伍建设。"

@[legal_model] def teacherSystem :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := facultyText, methods := [.literal]
     conclusion := "国家实行教师资格、职务、聘任制度。"
     scopeNote := "问题是某事项是否属于所列制度之一，未判断个人获资格、取得职务或受聘。"
     assumptions := ["三类制度分别实施，命中一类不替代其他制度。"]
     externalFacts := ["国家层面教师制度事项、资格或职务或聘任事项的性质。"] },
    fun state forTeachers qualification position appointment =>
      state.and (forTeachers.and (qualification.or (position.or appointment)))⟩

theorem systems_scope (state forTeachers qualification position appointment : FactStatus) :
    (teacherSystem.expected state forTeachers qualification position appointment = .established ↔
      state = .established ∧ forTeachers = .established ∧
      (qualification = .established ∨ position = .established ∨ appointment = .established)) ∧
    (teacherSystem.expected state forTeachers qualification position appointment = .negated ↔
      state = .negated ∨ forTeachers = .negated ∨
      (qualification = .negated ∧ position = .negated ∧ appointment = .negated)) := by
  simp only [teacherSystem, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Development where
  assessment : FactStatus
  rewards : FactStatus
  cultivation : FactStatus
  training : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def facultyDevelopment :
    LegalModel (FactStatus → FactStatus → Development → FactStatus) :=
  ⟨{ source := facultyText, methods := [.literal]
     conclusion := "国家通过考核、奖励、培养和培训，提高教师素质，加强教师队伍建设。"
     scopeNote := "核对列举措施，不能用某项考核或奖励直接推出受聘。"
     assumptions := ["只在提高教师素质和加强队伍建设的目的下核对具体手段。"]
     externalFacts := ["国家主体、教师队伍建设事项、措施类别。"] },
    fun state forTeachers x =>
      state.and (forTeachers.and
        (x.assessment.or (x.rewards.or (x.cultivation.or x.training))))⟩

theorem development_measures (state forTeachers : FactStatus) (x : Development) :
    (facultyDevelopment.expected state forTeachers x = .established ↔
      state = .established ∧ forTeachers = .established ∧
      (x.assessment = .established ∨ x.rewards = .established ∨ x.cultivation = .established ∨
        x.training = .established)) ∧
    (facultyDevelopment.expected state forTeachers x = .negated ↔
      state = .negated ∨ forTeachers = .negated ∨
      (x.assessment = .negated ∧ x.rewards = .negated ∧ x.cultivation = .negated ∧
        x.training = .negated)) := by
  simp only [facultyDevelopment, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

/-! ## 分岗位核对学校及其他教育机构的制度适用 -/

@[legal_model] structure Post where
  school : FactStatus
  otherEducationInstitution : FactStatus
  management : FactStatus
  teachingSupport : FactStatus
  otherTechnical : FactStatus
  deriving Repr, DecidableEq

@[legal_source] def managementText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 36) "1"
    "学校及其他教育机构中的管理人员，实行教育职员制度。"

@[legal_model] def staffRegime : LegalModel (Post → FactStatus) :=
  ⟨{ source := managementText, methods := [.literal]
     conclusion := "学校及其他教育机构的管理人员实行教育职员制度。"
     scopeNote := "不推定公务员身份、事业编制或教师身份。"
     assumptions := ["限本机构内的管理人员身份。"]
     externalFacts := ["机构性质及本人的管理角色。"] },
    fun p => (p.school.or p.otherEducationInstitution).and p.management⟩

theorem staff_regime (p : Post) :
    (staffRegime.expected p = .established ↔
      (p.school = .established ∨ p.otherEducationInstitution = .established) ∧
      p.management = .established) ∧
    (staffRegime.expected p = .negated ↔
      (p.school = .negated ∧ p.otherEducationInstitution = .negated) ∨ p.management = .negated) := by
  simp only [staffRegime, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def managementGap : LegalModel (Post → FactStatus → FactStatus) :=
  ⟨{ source := managementText, methods := [.literal]
     conclusion := "适用教育职员制度而该项制度未实行。"
     scopeNote := "只判断该项制度的落实缺口，不推定责任。"
     assumptions := ["核对同一任职关系，不能以其他制度已实行代替。"]
     externalFacts := ["机构和管理人员身份、教育职员制度落实事实。"] },
    fun p staffSystemApplied => (staffRegime.expected p).and staffSystemApplied.not⟩

theorem management_gap (p : Post) (staffSystemApplied : FactStatus) :
    (managementGap.expected p staffSystemApplied = .established ↔
      staffRegime.expected p = .established ∧ staffSystemApplied = .negated) ∧
    (managementGap.expected p staffSystemApplied = .negated ↔
      staffRegime.expected p = .negated ∨ staffSystemApplied = .established) := by
  simp only [managementGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_source] def technicalText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 36) "2"
    "学校及其他教育机构中的教学辅助人员和其他专业技术人员，实行专业技术职务聘任制度。"

@[legal_model] def technicalRegime : LegalModel (Post → FactStatus) :=
  ⟨{ source := technicalText, methods := [.literal]
     conclusion := "学校及其他教育机构的教学辅助人员和其他专业技术人员实行专业技术职务聘任制度。"
     scopeNote := "不决定具体职级或个人已经被聘任。"
     assumptions := ["教学辅助人员和其他专业技术人员分别核对，不要求兼具。"]
     externalFacts := ["机构性质、教学辅助人员或其他专业技术人员身份。"] },
    fun p =>
      (p.school.or p.otherEducationInstitution).and
        (p.teachingSupport.or p.otherTechnical)⟩

theorem technical_regime (p : Post) :
    (technicalRegime.expected p = .established ↔
      (p.school = .established ∨ p.otherEducationInstitution = .established) ∧
      (p.teachingSupport = .established ∨ p.otherTechnical = .established)) ∧
    (technicalRegime.expected p = .negated ↔
      (p.school = .negated ∧ p.otherEducationInstitution = .negated) ∨
      (p.teachingSupport = .negated ∧ p.otherTechnical = .negated)) := by
  simp only [technicalRegime, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def technicalGap : LegalModel (Post → FactStatus → FactStatus) :=
  ⟨{ source := technicalText, methods := [.literal]
     conclusion := "适用专业技术职务聘任制度而该项制度未实行。"
     scopeNote := "只判断制度是否落实，不将个人未获聘等同于未实行制度。"
     assumptions := ["核对本机构内的同一岗位事实。"]
     externalFacts := ["机构、岗位和专业技术职务聘任制度落实情况。"] },
    fun p technicalSystemApplied =>
      (technicalRegime.expected p).and technicalSystemApplied.not⟩

theorem technical_gap (p : Post) (technicalSystemApplied : FactStatus) :
    (technicalGap.expected p technicalSystemApplied = .established ↔
      technicalRegime.expected p = .established ∧ technicalSystemApplied = .negated) ∧
    (technicalGap.expected p technicalSystemApplied = .negated ↔
      technicalRegime.expected p = .negated ∨ technicalSystemApplied = .established) := by
  simp only [technicalGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 一项福利待遇须依法办理。具体依据是否得到遵循还需单独核查。 -/
theorem welfare_evidence (followed : FactStatus) :
    payProcedure.expected .established .negated .established = .established ∧
    payGap.expected .established .negated .established .established followed = followed.not := by
  cases followed <;> exact ⟨rfl, rfl⟩

theorem dual_role (p : Post) :
    staffRegime.expected p = .established ∧ technicalRegime.expected p = .established ↔
      (p.school = .established ∨ p.otherEducationInstitution = .established) ∧
      p.management = .established ∧
      (p.teachingSupport = .established ∨ p.otherTechnical = .established) := by
  rw [(staff_regime p).1, (technical_regime p).1]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩⟩

/-- 对兼具管理与教辅角色的人，逐项检查制度落实，任何一方的记录都不能填补另一方。 -/
theorem independent_records (staff technical : FactStatus) :
    let p : Post := ⟨.negated, .established, .established, .established, .negated⟩
    managementGap.expected p staff = staff.not ∧
    technicalGap.expected p technical = technical.not := by
  cases staff <;> cases technical <;> exact ⟨rfl, rfl⟩

theorem support_role_alone (isTeacher : FactStatus) :
    let p : Post := ⟨.established, .negated, .negated, .established, .negated⟩
    staffRegime.expected p = .negated ∧
    technicalRegime.expected p = .established ∧
    teacherRight.expected isTeacher .established = isTeacher := by
  cases isTeacher <;> exact ⟨rfl, rfl, rfl⟩

theorem no_role_transfer (role : FactStatus) :
    let first : Post := ⟨.established, .negated, role, .negated, .negated⟩
    let second : Post := ⟨.negated, .negated, .established, .negated, .negated⟩
    staffRegime.expected first = role ∧ staffRegime.expected second = .negated := by
  cases role <;> exact ⟨rfl, rfl⟩

theorem staff_sources :
    let item (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [teacherRight.reading.source.provision, teacherDuty.reading.source.provision,
     interestProtection.reading.source.provision, stateImprovement.reading.source.provision,
     payProcedure.reading.source.provision, payGap.reading.source.provision,
     teacherSystem.reading.source.provision, facultyDevelopment.reading.source.provision,
     staffRegime.reading.source.provision, managementGap.reading.source.provision,
     technicalRegime.reading.source.provision, technicalGap.reading.source.provision] =
    [item 33 "1", item 33 "1", item 34 "1", item 34 "1", item 34 "2", item 34 "2", item 35 "1",
     item 35 "1", item 36 "1", item 36 "1", item 36 "2", item 36 "2"] := by rfl

example :
    let p : Post := ⟨.established, .negated, .negated, .negated, .established⟩
    technicalRegime.expected p = .established ∧
    managementGap.expected p .negated = .negated ∧
    teacherSystem.expected .established .established .negated .negated .established =
      .established := by decide

end CnLaw.Semantics.Administrative.Education.StaffAppointments
