import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 教育法第41、42、47、48条 职工学习与学生实习
2021-04-29 第三次修正，2021-04-30 施行，2026-12-29 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

一个企业可以同时是用人单位、学校的合作方和实习活动的协助者。按同一事项逐一核对所问角色。
职工关系和学校组织活动分别核实。鼓励、许可只说明相应措施的适用范围，不能代替应履行的义务。
-/

namespace CnLaw.Semantics.Administrative.Education.WorkAndPractice
open CnLaw CnLaw.Organization

/-- 社会组织含社会团体。身份可重合，须依各条列举分别核实。 -/
@[legal_model] structure Provider where
  stateOrgan : FactStatus
  military : FactStatus
  enterpriseOrInstitution : FactStatus
  socialOrganization : FactStatus
  individual : FactStatus
  deriving Repr, DecidableEq

/-! ## 第41条 从业人员与本单位职工 -/

@[legal_model] def workerLearning :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 41) "1"
       "从业人员有依法接受职业培训和继续教育的权利和义务。"
     methods := [.literal]
     conclusion := "从业人员依法接受职业培训和继续教育，兼有权利与义务。"
     scopeNote := "核查单项学习是否在本款范围内，不推断具体课程、费用或处罚。"
     assumptions := ["按同一从业人员接受的一次职业培训或继续教育核对。"]
     externalFacts := ["从业身份、学习种类、依法适用的范围。"] },
    fun worker vocational continuing lawfulScope =>
      worker.and ((vocational.or continuing).and lawfulScope)⟩

theorem worker_learning_iff (worker vocational continuing lawfulScope : FactStatus) :
    (workerLearning.expected worker vocational continuing lawfulScope = .established ↔
      worker = .established ∧ (vocational = .established ∨ continuing = .established) ∧
      lawfulScope = .established) ∧
    (workerLearning.expected worker vocational continuing lawfulScope = .negated ↔
      worker = .negated ∨ (vocational = .negated ∧ continuing = .negated) ∨
      lawfulScope = .negated) := by
  simp only [workerLearning, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_source] def unitText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 41) "2"
    "国家机关、企业事业组织和其他社会组织，应当为本单位职工的学习和培训提供条件和便利。"

@[legal_model] structure StaffActivity where
  ownStaff : FactStatus
  study : FactStatus
  training : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def staffDuty : LegalModel (Provider → StaffActivity → FactStatus) :=
  ⟨{ source := unitText, methods := [.literal]
     conclusion := "国家机关、企业事业组织和其他社会组织应为本单位职工的学习、培训提供条件和便利。"
     scopeNote := "不从从业人员身份、培训地点或学生实习直接推定为本单位职工。"
     assumptions := ["仅核所问单位与本次学习、培训的关系。"]
     externalFacts := ["单位类别、本单位职工身份、学习或培训活动。"] },
    fun a x =>
      (a.stateOrgan.or (a.enterpriseOrInstitution.or a.socialOrganization)).and
        (x.ownStaff.and (x.study.or x.training))⟩

theorem staff_duty_iff (a : Provider) (x : StaffActivity) :
    (staffDuty.expected a x = .established ↔
      (a.stateOrgan = .established ∨ a.enterpriseOrInstitution = .established ∨
        a.socialOrganization = .established) ∧ x.ownStaff = .established ∧
      (x.study = .established ∨ x.training = .established)) ∧
    (staffDuty.expected a x = .negated ↔
      (a.stateOrgan = .negated ∧ a.enterpriseOrInstitution = .negated ∧
        a.socialOrganization = .negated) ∨ x.ownStaff = .negated ∨
      (x.study = .negated ∧ x.training = .negated)) := by
  simp only [staffDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def staffGap :
    LegalModel (Provider → StaffActivity → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := unitText, methods := [.literal]
     conclusion := "本款适用而所需条件、便利至少一项未提供。"
     scopeNote := "条件和便利可以通过同一措施一并落实。"
     assumptions := ["按该单位对本次活动的具体分工核查。"]
     externalFacts := ["本款适用事实以及条件与便利的实际提供情况。"] },
    fun a x conditions convenience =>
      (staffDuty.expected a x).and (conditions.not.or convenience.not)⟩

theorem staff_gap_iff (a : Provider) (x : StaffActivity) (conditions convenience : FactStatus) :
    (staffGap.expected a x conditions convenience = .established ↔
      staffDuty.expected a x = .established ∧ (conditions = .negated ∨ convenience = .negated)) ∧
    (staffGap.expected a x conditions convenience = .negated ↔
      staffDuty.expected a x = .negated ∨
      (conditions = .established ∧ convenience = .established)) := by
  simp only [staffGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 第42、47条 鼓励和许可 -/

@[legal_model] def lifelongEncouragement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 42) "1"
       "国家鼓励学校及其他教育机构、社会组织采取措施，为公民接受终身教育创造条件。"
     methods := [.literal]
     conclusion := "国家鼓励学校及其他教育机构、社会组织采取措施为公民接受终身教育创造条件。"
     scopeNote := "只判定国家鼓励的对象和措施，不据此判定未采取措施违法。"
     assumptions := ["仅问同一主体为公民接受终身教育采取的措施。"]
     externalFacts := ["机构或社会组织身份、公民身份、措施是否为接受终身教育创造条件。"] },
    fun educator socialOrganization citizen enablesLearning =>
      (educator.or socialOrganization).and
        (citizen.and enablesLearning)⟩

theorem lifelong_iff (educator socialOrganization citizen enablesLearning : FactStatus) :
    (lifelongEncouragement.expected educator socialOrganization citizen enablesLearning = .established ↔
      (educator = .established ∨ socialOrganization = .established) ∧
      citizen = .established ∧ enablesLearning = .established) ∧
    (lifelongEncouragement.expected educator socialOrganization citizen enablesLearning = .negated ↔
      (educator = .negated ∧ socialOrganization = .negated) ∨ citizen = .negated ∨
      enablesLearning = .negated) := by
  simp only [lifelongEncouragement, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Cooperation where
  higherSchool : FactStatus
  secondaryVocationalSchool : FactStatus
  teaching : FactStatus
  research : FactStatus
  developmentOrPromotion : FactStatus
  otherField : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def cooperationEncouraged : LegalModel (Provider → Cooperation → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 47) "1"
       "国家鼓励企业事业组织、社会团体及其他社会组织同高等学校、中等职业学校在教学、科研、技术开发和推广等方面进行多种形式的合作。"
     methods := [.literal]
     conclusion := "国家鼓励企业事业组织、社会团体及其他社会组织同高等学校、中等职业学校开展所列及其他适用领域的合作。"
     scopeNote := "不封闭合作领域，不从本款推定必须合作或其他合作一律禁止。"
     assumptions := ["同一合作关系。社会组织包括社会团体，技术开发和推广按同一领域核定。"]
     externalFacts := ["合作方身份、学校类别、教学科研等领域及其他适用领域。"] },
    fun a x =>
      (a.enterpriseOrInstitution.or a.socialOrganization).and
        ((x.higherSchool.or x.secondaryVocationalSchool).and
          (x.teaching.or (x.research.or (x.developmentOrPromotion.or x.otherField))))⟩

theorem cooperation_iff (a : Provider) (x : Cooperation) :
    (cooperationEncouraged.expected a x = .established ↔
      (a.enterpriseOrInstitution = .established ∨ a.socialOrganization = .established) ∧
      (x.higherSchool = .established ∨ x.secondaryVocationalSchool = .established) ∧
      (x.teaching = .established ∨ x.research = .established ∨
        x.developmentOrPromotion = .established ∨ x.otherField = .established)) ∧
    (cooperationEncouraged.expected a x = .negated ↔
      (a.enterpriseOrInstitution = .negated ∧ a.socialOrganization = .negated) ∨
      (x.higherSchool = .negated ∧ x.secondaryVocationalSchool = .negated) ∨
      (x.teaching = .negated ∧ x.research = .negated ∧ x.developmentOrPromotion = .negated ∧
        x.otherField = .negated)) := by
  simp only [cooperationEncouraged, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Participation where
  appropriateForm : FactStatus
  supportsSchoolConstruction : FactStatus
  schoolManagement : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def participationPermitted : LegalModel (Provider → Participation → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 47) "2"
       "企业事业组织、社会团体及其他社会组织和个人，可以通过适当形式，支持学校的建设，参与学校管理。"
     methods := [.literal]
     conclusion := "企业事业组织、社会团体及其他社会组织和个人可以适当形式支持学校建设、参与学校管理。"
     scopeNote := "按所问行为核对许可范围，不推定个人取得具体职务或学校必须接受某项安排。"
     assumptions := ["所涉为学校。两项行为逐项判断，不沿用前款学校类型限制。"]
     externalFacts := ["主体、具体行为与形式适当性。"] },
    fun a x =>
      (a.enterpriseOrInstitution.or (a.socialOrganization.or a.individual)).and
        (x.appropriateForm.and (x.supportsSchoolConstruction.or x.schoolManagement))⟩

theorem permission_iff (a : Provider) (x : Participation) :
    (participationPermitted.expected a x = .established ↔
      (a.enterpriseOrInstitution = .established ∨ a.socialOrganization = .established ∨
        a.individual = .established) ∧ x.appropriateForm = .established ∧
      (x.supportsSchoolConstruction = .established ∨ x.schoolManagement = .established)) ∧
    (participationPermitted.expected a x = .negated ↔
      (a.enterpriseOrInstitution = .negated ∧ a.socialOrganization = .negated ∧
        a.individual = .negated) ∨ x.appropriateForm = .negated ∨
      (x.supportsSchoolConstruction = .negated ∧ x.schoolManagement = .negated)) := by
  simp only [participationPermitted, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

/-! ## 第48条 学校组织的学生实习、社会实践 -/

@[legal_source] def practiceText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 48) "1"
    "国家机关、军队、企业事业组织及其他社会组织应当为学校组织的学生实习、社会实践活动提供帮助和便利。"

@[legal_model] structure Practice where
  organizedBySchool : FactStatus
  studentInternship : FactStatus
  socialPractice : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def practiceDuty : LegalModel (Provider → Practice → FactStatus) :=
  ⟨{ source := practiceText, methods := [.literal]
     conclusion := "国家机关、军队、企业事业组织及其他社会组织应为学校组织的学生实习、社会实践提供帮助和便利。"
     scopeNote := "不要求学生是本单位职工，也不据此认定劳动关系、接收义务或具体待遇。"
     assumptions := ["针对学校组织的同一项活动，已限定本次核查的协助主体。"]
     externalFacts := ["主体类别、学校组织事实、学生实习或社会实践的性质。"] },
    fun a p =>
      (a.stateOrgan.or
        (a.military.or (a.enterpriseOrInstitution.or a.socialOrganization))).and
        (p.organizedBySchool.and (p.studentInternship.or p.socialPractice))⟩

theorem practice_duty_iff (a : Provider) (p : Practice) :
    (practiceDuty.expected a p = .established ↔
      (a.stateOrgan = .established ∨ a.military = .established ∨
        a.enterpriseOrInstitution = .established ∨ a.socialOrganization = .established) ∧
      p.organizedBySchool = .established ∧
      (p.studentInternship = .established ∨ p.socialPractice = .established)) ∧
    (practiceDuty.expected a p = .negated ↔
      (a.stateOrgan = .negated ∧ a.military = .negated ∧ a.enterpriseOrInstitution = .negated ∧
        a.socialOrganization = .negated) ∨ p.organizedBySchool = .negated ∨
      (p.studentInternship = .negated ∧ p.socialPractice = .negated)) := by
  simp only [practiceDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Assistance where
  event : Practice
  help : FactStatus
  convenience : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def practiceGap : LegalModel (Provider → Assistance → FactStatus) :=
  ⟨{ source := practiceText, methods := [.literal]
     conclusion := "本条适用而未为该项活动提供所需帮助或便利。"
     scopeNote := "没有记录不能直接认定未提供。"
     assumptions := ["同一单位同一活动下的帮助、便利按相应要求核实。"]
     externalFacts := ["主体和活动范围、提供帮助与便利的情况。"] },
    fun a p => (practiceDuty.expected a p.event).and (p.help.not.or p.convenience.not)⟩

theorem practice_gap_iff (a : Provider) (p : Assistance) :
    (practiceGap.expected a p = .established ↔
      practiceDuty.expected a p.event = .established ∧ (p.help = .negated ∨ p.convenience = .negated)) ∧
    (practiceGap.expected a p = .negated ↔
      practiceDuty.expected a p.event = .negated ∨
      (p.help = .established ∧ p.convenience = .established)) := by
  simp only [practiceGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] def anyPracticeGap :
    LegalModel (Provider → FactStatus → List Assistance → FactStatus) :=
  ⟨{ source := practiceText, methods := [.literal]
     conclusion := "同一主体涉及多项活动时，至少一项存在本条帮助或便利缺口。"
     scopeNote := "先逐项判断。清单不完整时，仍可确认已发现的缺口。"
     assumptions := ["只在完整清单逐项排除时整体排除，不跨活动借用证据。"]
     externalFacts := ["同一主体、各次活动及协助情况、清单完整性。"] },
    fun a complete rows => (FactStatus.any (rows.map (practiceGap.expected a))).or
      (if complete = .established then .negated else .undetermined)⟩

theorem gap_witness (a : Provider) (complete : FactStatus) (rows : List Assistance) :
    anyPracticeGap.expected a complete rows = .established ↔
      ∃ p ∈ rows, practiceGap.expected a p = .established := by
  cases complete <;>
    simp [anyPracticeGap, FactStatus.or_eq_established_iff, FactStatus.any_eq_established_iff]

theorem clear_inventory (a : Provider) (complete : FactStatus) (rows : List Assistance) :
    anyPracticeGap.expected a complete rows = .negated ↔
      (∀ p ∈ rows, practiceGap.expected a p = .negated) ∧ complete = .established := by
  cases complete <;>
    simp [anyPracticeGap, FactStatus.or_eq_negated_iff, FactStatus.any_eq_negated_iff]

theorem incomplete_review (a : Provider) (complete : FactStatus) (rows : List Assistance)
    (hc : complete ≠ .established) (hr : ∀ p ∈ rows, practiceGap.expected a p ≠ .established) :
    anyPracticeGap.expected a complete rows = .undetermined := by
  rw [FactStatus.eq_undetermined_iff_of_established_negated
    (gap_witness a complete rows) (clear_inventory a complete rows)]
  exact ⟨fun ⟨p, hm, he⟩ => hr p hm he, fun h => hc h.2⟩

/-- 校方组织的实习已经获得支持。另一项未获支持的实践是否由学校组织仍须单独核实。 -/
theorem separate_events (organized : FactStatus) :
    let firm : Provider := ⟨.negated, .negated, .established, .negated, .negated⟩
    let first : Assistance := ⟨⟨.established, .established, .negated⟩, .established, .established⟩
    let second : Assistance := ⟨⟨organized, .negated, .established⟩, .negated, .established⟩
    anyPracticeGap.expected firm .established [first, second] = organized := by
  cases organized <;> rfl

theorem practice_without_employment (organized : FactStatus) :
    let firm : Provider := ⟨.negated, .negated, .established, .negated, .negated⟩
    practiceDuty.expected firm ⟨organized, .established, .negated⟩ = organized ∧
    staffDuty.expected firm ⟨.negated, .established, .established⟩ = .negated := by
  cases organized <;> exact ⟨rfl, rfl⟩

theorem individual_support (form : FactStatus) :
    let person : Provider := ⟨.negated, .negated, .negated, .negated, .established⟩
    participationPermitted.expected person ⟨form, .established, .negated⟩ = form ∧
    cooperationEncouraged.expected person
      ⟨.established, .negated, .established, .negated, .negated, .negated⟩ = .negated := by
  cases form <;> exact ⟨rfl, rfl⟩

theorem practice_sources :
    let item (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [workerLearning.reading.source.provision, staffDuty.reading.source.provision,
     staffGap.reading.source.provision, lifelongEncouragement.reading.source.provision,
     cooperationEncouraged.reading.source.provision,
     participationPermitted.reading.source.provision, practiceDuty.reading.source.provision,
     practiceGap.reading.source.provision, anyPracticeGap.reading.source.provision] =
    [item 41 "1", item 41 "2", item 41 "2", item 42 "1", item 47 "1", item 47 "2", item 48 "1",
     item 48 "1", item 48 "1"] := by rfl

example :
    let army : Provider := ⟨.negated, .established, .negated, .negated, .negated⟩
    practiceDuty.expected army ⟨.established, .negated, .established⟩ = .established ∧
    anyPracticeGap.expected army .undetermined [] = .undetermined := by decide

end CnLaw.Semantics.Administrative.Education.WorkAndPractice
