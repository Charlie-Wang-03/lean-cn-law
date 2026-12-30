import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 教育法第37至40条 平等受教育与特别保障
2021-04-29 第三次修正，2021-04-30 施行，2026-12-29 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

针对同一人、同一事项，每次只核一位所问主体在本条中的角色。家庭、社会、学校等角色须分别查明。
将明列保障的适用范围与具体措施分开。资助、残疾人教育保障与有违法犯罪行为的未成年人受教育
条件各有独立依据，不能在它们之间移用门槛。以下例子均为合成事实。
-/

namespace CnLaw.Semantics.Administrative.Education.AccessAndSupport
open CnLaw CnLaw.Organization

/-- 按本条所涉身份输入，不能由某项为否补推另一项。 -/
@[legal_model] structure Actor where
  state : FactStatus
  society : FactStatus
  family : FactStatus
  school : FactStatus
  otherInstitution : FactStatus
  relevantAuthority : FactStatus
  deriving Repr, DecidableEq

/-! ## 第37条 一般平等权与保障女子享有同等权利 -/

@[legal_model] structure Matter where
  admission : FactStatus
  progression : FactStatus
  employment : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def learnerEquality :
    LegalModel (FactStatus → Matter → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 37) "1"
       "受教育者在入学、升学、就业等方面依法享有平等权利。"
     methods := [.literal]
     conclusion := "受教育者在入学、升学、就业等方面依法享有平等权利。"
     scopeNote := "只核权利适用范围，不判定是否发生歧视。"
     assumptions := ["未列明的事项按第一款的开放范围另行核实。"]
     externalFacts := ["受教育者身份、所问事项及依法属于本款其他方面的认定。"] },
    fun learner x otherCovered =>
      learner.and
        (x.admission.or (x.progression.or (x.employment.or otherCovered)))⟩

theorem learner_iff (learner : FactStatus) (x : Matter) (otherCovered : FactStatus) :
    (learnerEquality.expected learner x otherCovered = .established ↔
      learner = .established ∧
      (x.admission = .established ∨ x.progression = .established ∨
        x.employment = .established ∨ otherCovered = .established)) ∧
    (learnerEquality.expected learner x otherCovered = .negated ↔
      learner = .negated ∨
      (x.admission = .negated ∧ x.progression = .negated ∧ x.employment = .negated ∧
        otherCovered = .negated)) := by
  simp only [learnerEquality, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_source] def womenText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 37) "2"
    "学校和有关行政部门应当按照国家有关规定，保障女子在入学、升学、就业、授予学位、派出留学等方面享有同男子平等的权利。"

@[legal_model] structure EqualAccess where
  woman : FactStatus
  degree : FactStatus
  studyAbroad : FactStatus
  otherCovered : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def womenDuty : LegalModel (Actor → Matter → EqualAccess → FactStatus) :=
  ⟨{ source := womenText, methods := [.literal]
     conclusion := "学校和有关行政部门应依规保障女子在列明及依法纳入的其他方面享有同男子平等的权利。"
     scopeNote := "派出留学限于派出事项。不得把第二款列项反向解释为第一款的排除事由。"
     assumptions := ["针对所问主体和同一事项，按第二款另核其他方面。"]
     externalFacts := ["学校或有关行政部门身份、女子身份、事项类别与其他适用情形。"] },
    fun a x w =>
      (a.school.or a.relevantAuthority).and
        (w.woman.and (x.admission.or (x.progression.or
          (x.employment.or (w.degree.or (w.studyAbroad.or w.otherCovered))))))⟩

theorem women_duty_iff (a : Actor) (x : Matter) (w : EqualAccess) :
    (womenDuty.expected a x w = .established ↔
      (a.school = .established ∨ a.relevantAuthority = .established) ∧
      w.woman = .established ∧
      (x.admission = .established ∨ x.progression = .established ∨
        x.employment = .established ∨ w.degree = .established ∨
        w.studyAbroad = .established ∨ w.otherCovered = .established)) ∧
    (womenDuty.expected a x w = .negated ↔
      (a.school = .negated ∧ a.relevantAuthority = .negated) ∨ w.woman = .negated ∨
      (x.admission = .negated ∧ x.progression = .negated ∧ x.employment = .negated ∧
        w.degree = .negated ∧ w.studyAbroad = .negated ∧ w.otherCovered = .negated)) := by
  simp only [womenDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def equalAccessGap :
    LegalModel (Actor → Matter → EqualAccess → FactStatus → FactStatus) :=
  ⟨{ source := womenText, methods := [.literal]
     conclusion := "该主体负有本款义务且未按国家有关规定保障同等权利。"
     scopeNote := "不因未录取、未获学位或未获派出直接推定未履行。"
     assumptions := ["比较对象、适用的特别规定及保障措施已在外部评价。"]
     externalFacts := ["本款主体与事项事实、是否依规保障同等权利。"] },
    fun a x w secured => (womenDuty.expected a x w).and secured.not⟩

theorem equality_gap_iff (a : Actor) (x : Matter) (w : EqualAccess) (secured : FactStatus) :
    (equalAccessGap.expected a x w secured = .established ↔
      womenDuty.expected a x w = .established ∧ secured = .negated) ∧
    (equalAccessGap.expected a x w secured = .negated ↔
      womenDuty.expected a x w = .negated ∨ secured = .established) := by
  simp only [equalAccessGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 第38条 资助对象与提供资助的主体 -/

@[legal_source] def aidText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 38) "1"
    "国家、社会对符合入学条件、家庭经济困难的儿童、少年、青年，提供各种形式的资助。"

@[legal_model] structure Applicant where
  child : FactStatus
  adolescent : FactStatus
  youth : FactStatus
  meetsAdmission : FactStatus
  familyHardship : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def aidRecipient : LegalModel (Applicant → FactStatus) :=
  ⟨{ source := aidText, methods := [.literal]
     conclusion := "符合入学条件且家庭经济困难的儿童、少年或青年属于本条资助对象。"
     scopeNote := "不设数值年龄、贫困线，也不以实际录取为前提。"
     assumptions := ["各项指向同一申请人。"]
     externalFacts := ["对象类别、入学条件与家庭经济困难事实。"] },
    fun p =>
      (p.child.or (p.adolescent.or p.youth)).and
        (p.meetsAdmission.and p.familyHardship)⟩

theorem recipient_iff (p : Applicant) :
    (aidRecipient.expected p = .established ↔
      (p.child = .established ∨ p.adolescent = .established ∨ p.youth = .established) ∧
      p.meetsAdmission = .established ∧ p.familyHardship = .established) ∧
    (aidRecipient.expected p = .negated ↔
      (p.child = .negated ∧ p.adolescent = .negated ∧ p.youth = .negated) ∨
      p.meetsAdmission = .negated ∨ p.familyHardship = .negated) := by
  simp only [aidRecipient, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def aidDuty : LegalModel (Actor → Applicant → FactStatus) :=
  ⟨{ source := aidText, methods := [.literal]
     conclusion := "国家、社会为本条资助对象提供各种形式的资助。"
     scopeNote := "不指定给付主体内部的具体分工、形式或金额。"
     assumptions := ["按国家或社会这一明列角色判断。"]
     externalFacts := ["主体角色与资助对象的各项事实。"] },
    fun a p => (a.state.or a.society).and (aidRecipient.expected p)⟩

theorem aid_iff (a : Actor) (p : Applicant) :
    (aidDuty.expected a p = .established ↔
      (a.state = .established ∨ a.society = .established) ∧
      aidRecipient.expected p = .established) ∧
    (aidDuty.expected a p = .negated ↔
      (a.state = .negated ∧ a.society = .negated) ∨ aidRecipient.expected p = .negated) := by
  simp only [aidDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-! ## 第39条 适应身心特性和需要的教育、帮助和便利 -/

@[legal_source] def disabilityText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 39) "1"
    "国家、社会、学校及其他教育机构应当根据残疾人身心特性和需要实施教育，并为其提供帮助和便利。"

@[legal_model] def disabilityDuty : LegalModel (Actor → FactStatus → FactStatus) :=
  ⟨{ source := disabilityText, methods := [.literal]
     conclusion := "国家、社会、学校及其他教育机构对残疾人负有本条教育保障义务。"
     scopeNote := "不附加贫困、未成年、已经入学等条件。"
     assumptions := ["就同一对象核对所问角色，不分配具体经费。"]
     externalFacts := ["主体与残疾人身份。"] },
    fun a personWithDisability =>
      (a.state.or (a.society.or (a.school.or a.otherInstitution))).and
        personWithDisability⟩

theorem disability_duty_iff (a : Actor) (personWithDisability : FactStatus) :
    (disabilityDuty.expected a personWithDisability = .established ↔
      (a.state = .established ∨ a.society = .established ∨ a.school = .established ∨
        a.otherInstitution = .established) ∧ personWithDisability = .established) ∧
    (disabilityDuty.expected a personWithDisability = .negated ↔
      (a.state = .negated ∧ a.society = .negated ∧ a.school = .negated ∧
        a.otherInstitution = .negated) ∨ personWithDisability = .negated) := by
  simp only [disabilityDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Measures where
  adaptedToTraits : FactStatus
  adaptedToNeeds : FactStatus
  help : FactStatus
  convenience : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def disabilityGap : LegalModel (Actor → FactStatus → Measures → FactStatus) :=
  ⟨{ source := disabilityText, methods := [.literal]
     conclusion := "本条义务适用且教育未适应身心特性或需要，或缺少帮助、便利中的任一项。"
     scopeNote := "一项明确缺失即可识别缺口，未取得材料不等于未提供。"
     assumptions := ["依所问主体的具体分工核定各项是否实现，帮助与便利可由同一措施提供。"]
     externalFacts := ["实施教育与身心特性、需要的适配性，以及帮助、便利的提供事实。"] },
    fun a personWithDisability b =>
      (disabilityDuty.expected a personWithDisability).and
        (b.adaptedToTraits.not.or
          (b.adaptedToNeeds.not.or (b.help.not.or b.convenience.not)))⟩

theorem disability_gap_iff (a : Actor) (personWithDisability : FactStatus) (b : Measures) :
    (disabilityGap.expected a personWithDisability b = .established ↔
      disabilityDuty.expected a personWithDisability = .established ∧
      (b.adaptedToTraits = .negated ∨ b.adaptedToNeeds = .negated ∨ b.help = .negated ∨
        b.convenience = .negated)) ∧
    (disabilityGap.expected a personWithDisability b = .negated ↔
      disabilityDuty.expected a personWithDisability = .negated ∨
      (b.adaptedToTraits = .established ∧ b.adaptedToNeeds = .established ∧
        b.help = .established ∧ b.convenience = .established)) := by
  simp only [disabilityGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 第40条 为特定未成年人接受教育创造条件 -/

@[legal_source] def minorText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 40) "1"
    "国家、社会、家庭、学校及其他教育机构应当为有违法犯罪行为的未成年人接受教育创造条件。"

@[legal_model] structure Conduct where
  minor : FactStatus
  unlawful : FactStatus
  criminal : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def minorDuty : LegalModel (Actor → Conduct → FactStatus) :=
  ⟨{ source := minorText, methods := [.literal]
     conclusion := "所列主体应当为有违法或犯罪行为的未成年人接受教育创造条件。"
     scopeNote := "仅有指控不足以确认行为。不把犯罪认定作为已有违法行为时的额外门槛。"
     assumptions := ["行为与未成年人为同一人，违法、犯罪可以重叠。"]
     externalFacts := ["所问主体、未成年人身份、依法核实的违法或犯罪行为。"] },
    fun a p =>
      (a.state.or (a.society.or (a.family.or (a.school.or a.otherInstitution)))).and
        (p.minor.and (p.unlawful.or p.criminal))⟩

theorem minor_duty_iff (a : Actor) (p : Conduct) :
    (minorDuty.expected a p = .established ↔
      (a.state = .established ∨ a.society = .established ∨ a.family = .established ∨
        a.school = .established ∨ a.otherInstitution = .established) ∧
      p.minor = .established ∧ (p.unlawful = .established ∨ p.criminal = .established)) ∧
    (minorDuty.expected a p = .negated ↔
      (a.state = .negated ∧ a.society = .negated ∧ a.family = .negated ∧ a.school = .negated ∧
        a.otherInstitution = .negated) ∨ p.minor = .negated ∨
      (p.unlawful = .negated ∧ p.criminal = .negated)) := by
  simp only [minorDuty, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def educationGap : LegalModel (Actor → Conduct → FactStatus → FactStatus) :=
  ⟨{ source := minorText, methods := [.literal]
     conclusion := "本条适用而所问主体未为该未成年人受教育创造条件。"
     scopeNote := "不从未实际就读直接推定条件未创造。"
     assumptions := ["已区分行为是否查明与所需教育条件是否具备。"]
     externalFacts := ["本条角色与对象事实、相应教育条件的提供情况。"] },
    fun a p conditionsCreated => (minorDuty.expected a p).and conditionsCreated.not⟩

theorem minor_gap_iff (a : Actor) (p : Conduct) (conditionsCreated : FactStatus) :
    (educationGap.expected a p conditionsCreated = .established ↔
      minorDuty.expected a p = .established ∧ conditionsCreated = .negated) ∧
    (educationGap.expected a p conditionsCreated = .negated ↔
      minorDuty.expected a p = .negated ∨ conditionsCreated = .established) := by
  simp only [educationGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

/-! ## 不能在不同保障之间移用条件 -/

theorem degree_and_outcome (secured : FactStatus) :
    let a : Actor := ⟨.negated, .negated, .negated, .established, .negated, .negated⟩
    let x : Matter := ⟨.negated, .negated, .negated⟩
    let w : EqualAccess := ⟨.established, .established, .negated, .negated⟩
    womenDuty.expected a x w = .established ∧ equalAccessGap.expected a x w secured = secured.not := by
  cases secured <;> exact ⟨rfl, rfl⟩

theorem independent_support (hardship : FactStatus) :
    let a : Actor := ⟨.established, .negated, .negated, .negated, .negated, .negated⟩
    aidDuty.expected a ⟨.established, .negated, .negated, .established, hardship⟩ = hardship ∧
    disabilityGap.expected a .established
      ⟨.established, .established, .established, .negated⟩ = .established := by
  cases hardship <;> exact ⟨rfl, rfl⟩

theorem unresolved_convenience (help : FactStatus) :
    let a : Actor := ⟨.negated, .negated, .negated, .negated, .established, .negated⟩
    disabilityGap.expected a .established
      ⟨.established, .established, help, .undetermined⟩ = help.not.or .undetermined := by
  cases help <;> rfl

theorem family_role (criminal : FactStatus) :
    let a : Actor := ⟨.negated, .negated, .established, .negated, .negated, .negated⟩
    minorDuty.expected a ⟨.established, .established, criminal⟩ = .established ∧
    disabilityDuty.expected a .established = .negated := by
  cases criminal <;> exact ⟨rfl, rfl⟩

theorem support_sources :
    let item (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [learnerEquality.reading.source.provision, womenDuty.reading.source.provision,
     equalAccessGap.reading.source.provision, aidRecipient.reading.source.provision,
     aidDuty.reading.source.provision, disabilityDuty.reading.source.provision,
     disabilityGap.reading.source.provision, minorDuty.reading.source.provision,
     educationGap.reading.source.provision] =
    [item 37 "1", item 37 "2", item 37 "2", item 38 "1", item 38 "1", item 39 "1", item 39 "1",
     item 40 "1", item 40 "1"] := by rfl

example :
    educationGap.expected ⟨.negated, .negated, .established, .negated, .negated, .negated⟩
      ⟨.established, .undetermined, .negated⟩ .negated = .undetermined := by decide

end CnLaw.Semantics.Administrative.Education.AccessAndSupport
