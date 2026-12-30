import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国现役军官法》第34至36条（2000-12-28第二次修正）
https://tyjrt.jl.gov.cn/gk/zcfg2022/zh_415516/202207/t20220712_8508043.html
对一名现役军官在同一核查时点的备选事实分别计算。改革期间适用范围另核。
-/
namespace CnLaw.Semantics.Administrative.ActiveOfficers.Discipline
open CnLaw CnLaw.Organization

@[legal_source] def breachText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_014", "2000-12-28", 34, "1"⟩
  quotation := "军官违反军纪的，按照中央军事委员会的规定给予处分。"

@[legal_source] def kindsText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_014", "2000-12-28", 34, "2"⟩
  quotation := "处分分为：警告、严重警告、记过、记大过、降职（级）或者降衔、撤职、开除军籍以及中央军事委员会规定的其他处分。"

@[legal_source] def removalText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_014", "2000-12-28", 35, "1"⟩
  quotation := "对被撤职的军官，根据其所犯错误的具体情况，任命新的职务；未任命新的职务的，应当确定职务等级待遇。"

@[legal_source] def crimeText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_014", "2000-12-28", 36, "1"⟩
  quotation := "军官违反法律，构成犯罪的，依法追究刑事责任。"

/-- 已核实的处分种类。兜底类别要求另有军委规定依据。 -/
@[legal_model, legal_non_action] inductive Sanction where
  | warning | seriousWarning | demerit | majorDemerit | demotion | rankReduction
  | removal | expulsion | otherByCommission
  deriving DecidableEq, Repr

@[legal_model] def kinds : LegalModel (List Sanction) :=
  kindsText.literalModel "区分职级、军衔、撤职与开除军籍，保留军委规定的其他处分。"
    "只认定类别，不从违纪事实选择处分。"
    [.warning, .seriousWarning, .demerit, .majorDemerit, .demotion, .rankReduction,
     .removal, .expulsion, .otherByCommission]

@[legal_model] def kindsMapping : LegalModel.EnumerationMapping kinds :=
  kinds.mapEntries [
    ("处分分为：警告", [.warning]), ("严重警告", [.seriousWarning]), ("记过", [.demerit]),
    ("记大过", [.majorDemerit]), ("降职（级）或者降衔", [.demotion, .rankReduction]),
    ("撤职", [.removal]), ("开除军籍以及中央军事委员会规定的其他处分", [.expulsion, .otherByCommission])]
    (termsPresent := by decide +kernel) (distinctTerms := by decide +kernel)

@[norm_projection] def kindsProjection : LegalModel.EnumerationProjection kinds :=
  kindsMapping.statement .composition "现役军官处分"
    (decode := kindsMapping.decodeStrippedSplit "、" "处分分为" "" "处分分为：" "")
    (territorialScope := some "现役军官处分种类")

/-- 每个候选均为完整事实。处分表记录本次核查所涉处分，不判断能否并处。空表表示确认无处分。 -/
@[legal_model] structure Record where
  breach : Bool
  sanctions : List Sanction
  underCommissionRules : Bool
  appointed : Bool
  consideredError : Bool
  gradeSet : Bool
  unlawful : Bool
  criminal : Bool
  deriving DecidableEq, Repr

/-- 所查规范事项，两种撤职处置分别检查任命依据和待遇。 -/
@[legal_model, legal_non_action] inductive Issue where
  | commissionDiscipline | appointmentBasis | gradeTreatment | criminalLiability
  deriving DecidableEq, Repr

@[legal_model] def discipline : LegalModel (List Issue) :=
  breachText.literalModel "违纪时依据中央军委规定处分。" "处分轻重另核。" [.commissionDiscipline]

@[legal_model] def disciplineMapping : LegalModel.EnumerationMapping discipline :=
  discipline.mapSingleExplicit "军官违反军纪的，按照中央军事委员会的规定给予处分" [.commissionDiscipline]

@[norm_projection] def disciplineProjection : LegalModel.EnumerationProjection discipline :=
  disciplineMapping.statement .other "军官"
    (decode := disciplineMapping.decodeWrapped "军官违反军纪的，" "")
    (prerequisites := ["违反军纪"])

@[legal_model] def followUp : LegalModel (List Issue) :=
  removalText.literalModel "撤职后按错误具体情况任新职，未任新职须确定职务等级待遇。"
    "被撤职军官是处理对象，条文未指名任命主体。" [.appointmentBasis, .gradeTreatment]

@[legal_model] def followUpMapping : LegalModel.EnumerationMapping followUp :=
  followUp.mapAtoms [("对被撤职的军官，根据其所犯错误的具体情况，任命新的职务", .appointmentBasis),
    ("未任命新的职务的，应当确定职务等级待遇", .gradeTreatment)]

@[norm_projection] def followUpProjection : LegalModel.EnumerationProjection followUp :=
  followUpMapping.statement .other "被撤职的军官"
    (decode := followUpMapping.decodeSplit "；" "对被撤职的军官，" "")
    (wrongStatements := ["根据其所犯错误的具体情况，任命新的职务"])

@[legal_model] def liability : LegalModel (List Issue) :=
  crimeText.literalModel "违法构罪时依法追究刑责。" "不判断罪名、刑罚。" [.criminalLiability]

@[legal_model] def liabilityMapping : LegalModel.EnumerationMapping liability :=
  liability.mapSingleExplicit "军官违反法律，构成犯罪的，依法追究刑事责任" [.criminalLiability]

@[norm_projection] def liabilityProjection : LegalModel.EnumerationProjection liability :=
  liabilityMapping.statement .penalty "军官"
    (decode := liabilityMapping.decodeWrapped "军官违反法律，构成犯罪的，" "")
    (prerequisites := ["违反法律，构成犯罪"])

/-- 任命依据仅在已有新任命时检查。无新任命即进入待遇分支。 -/
@[legal_model] def applies (r : Record) : Issue → Bool
  | .commissionDiscipline => r.breach
  | .appointmentBasis => decide (Sanction.removal ∈ r.sanctions) && r.appointed
  | .gradeTreatment => decide (Sanction.removal ∈ r.sanctions) && !r.appointed
  | .criminalLiability => r.unlawful && r.criminal

/-- 第34条只检查违纪后的处分及其依据，不从违纪程度推算应选种类。 -/
@[legal_model] def disciplineGap (r : Record) : Bool :=
  applies r .commissionDiscipline && (r.sanctions.isEmpty || !r.underCommissionRules)

/-- 同一候选内比较应有处置和履行事实。 -/
@[legal_model] def outstanding (r : Record) : Bool :=
  (applies r .appointmentBasis && !r.consideredError) ||
  (applies r .gradeTreatment && !r.gradeSet)

/-- 空表无证据。只有所有备选结论一致时才给出肯定或否定。 -/
@[legal_model] def review (rs : List Record) (test : Record → Bool) : FactStatus :=
  if rs.isEmpty then .undetermined
  else if rs.all test then .established
  else if rs.any test then .undetermined else .negated

@[legal_model] def assessment (rs : List Record) (i : Issue) : FactStatus :=
  review rs (fun r => applies r i)

@[legal_model] def disciplineBinding :=
  breachText.literalModel "核查违纪后是否已依据中央军委规定给予处分。"
    "军委规定的符合性由外部核实，缺项不直接认定逾期。" (disciplineGap, review)

@[legal_model] def removalBinding :=
  removalText.literalModel "逐一核查撤职后的任命依据或待遇是否缺失，再汇总备选事实。"
    "空表或分歧待核，不判断待遇数额或任命效力。" (review, outstanding, assessment, applies)

@[legal_model] def crimeBinding :=
  crimeText.literalModel "违法与构罪须同时成立。" "构罪由外部认定。" (fun rs => assessment rs .criminalLiability)

/-- 两端均要求至少一个候选，余者为未定。 -/
private theorem consensus (rs : List Record) (p : Record → Bool) :
    (review rs p = .established ↔ rs ≠ [] ∧ ∀ r ∈ rs, p r = true) ∧
    (review rs p = .negated ↔ rs ≠ [] ∧ ∀ r ∈ rs, p r = false) := by
  cases rs with
  | nil => simp [review]
  | cons r rs =>
    cases h : p r <;> simp [review, h, List.all_eq_true, List.any_eq_true] <;> split <;> simp

theorem discipline_status (rs : List Record) :
    (assessment rs .commissionDiscipline = .established ↔
      rs ≠ [] ∧ ∀ r ∈ rs, r.breach = true) ∧
    (assessment rs .commissionDiscipline = .negated ↔
      rs ≠ [] ∧ ∀ r ∈ rs, r.breach = false) :=
  consensus rs (fun r => r.breach)

theorem discipline_gap_iff (r : Record) :
    disciplineGap r = true ↔
      r.breach = true ∧ (r.sanctions = [] ∨ r.underCommissionRules = false) := by
  simp [disciplineGap, applies]

/-- 无处分与依据待核不同。不能因违纪确定便推定撤职。 -/
theorem missing_and_uncertain (r : Record) :
    let a := { r with breach := true, sanctions := [], underCommissionRules := true }
    let b := { a with sanctions := [.demotion] }
    review [a] disciplineGap = .established ∧
    review [b, { b with underCommissionRules := false }] disciplineGap = .undetermined ∧
    assessment [a, b] .gradeTreatment = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第34条第2款的任何其他处分单独出现都不能替代撤职。 -/
theorem sole_sanction (r : Record) (s : Sanction) :
    (applies { r with sanctions := [s] } .gradeTreatment = true ↔
      s = .removal ∧ r.appointed = false) ∧
    (applies { r with sanctions := [s] } .appointmentBasis = true ↔
      s = .removal ∧ r.appointed = true) := by
  cases s <;> simp [applies]

theorem grade_status (rs : List Record) :
    (assessment rs .gradeTreatment = .established ↔
      rs ≠ [] ∧ ∀ r ∈ rs, .removal ∈ r.sanctions ∧ r.appointed = false) ∧
    (assessment rs .gradeTreatment = .negated ↔
      rs ≠ [] ∧ ∀ r ∈ rs, Sanction.removal ∈ r.sanctions → r.appointed = true) := by
  simpa [assessment, applies, Bool.and_eq_false_iff] using
    consensus rs (fun r => applies r .gradeTreatment)

theorem appointment_status (rs : List Record) :
    (assessment rs .appointmentBasis = .established ↔
      rs ≠ [] ∧ ∀ r ∈ rs, .removal ∈ r.sanctions ∧ r.appointed = true) ∧
    (assessment rs .appointmentBasis = .negated ↔
      rs ≠ [] ∧ ∀ r ∈ rs, Sanction.removal ∈ r.sanctions → r.appointed = false) := by
  simpa [assessment, applies, Bool.and_eq_false_iff] using
    consensus rs (fun r => applies r .appointmentBasis)

theorem criminal_status (rs : List Record) :
    (assessment rs .criminalLiability = .established ↔
      rs ≠ [] ∧ ∀ r ∈ rs, r.unlawful = true ∧ r.criminal = true) ∧
    (assessment rs .criminalLiability = .negated ↔
      rs ≠ [] ∧ ∀ r ∈ rs, r.unlawful = true → r.criminal = false) := by
  simpa [assessment, applies, Bool.and_eq_false_iff] using
    consensus rs (fun r => applies r .criminalLiability)

theorem omission_iff (r : Record) :
    outstanding r = true ↔ .removal ∈ r.sanctions ∧
      (if r.appointed then r.consideredError = false else r.gradeSet = false) := by
  cases h : r.appointed <;> simp [outstanding, applies, h]

/-- 对全部候选给出撤职处置缺项的肯定与否定标准。 -/
theorem review_status (rs : List Record) :
    (review rs outstanding = .established ↔ rs ≠ [] ∧ ∀ r ∈ rs,
      .removal ∈ r.sanctions ∧
        (if r.appointed then r.consideredError = false else r.gradeSet = false)) ∧
    (review rs outstanding = .negated ↔ rs ≠ [] ∧ ∀ r ∈ rs,
      Sanction.removal ∈ r.sanctions →
        (if r.appointed then r.consideredError = true else r.gradeSet = true)) := by
  have cleared (r : Record) : outstanding r = false ↔
      Sanction.removal ∈ r.sanctions →
        (if r.appointed then r.consideredError = true else r.gradeSet = true) := by
    rw [← Bool.not_eq_true, omission_iff]
    cases r.appointed <;> simp
  simpa only [omission_iff, cleared] using consensus rs outstanding

/-- 任命状态不明，但若两种处置均缺依据或履行，仍可确认有缺项。 -/
theorem split_but_outstanding (r : Record) :
    let base := { r with sanctions := [.removal], consideredError := false, gradeSet := false }
    let rs := [{ base with appointed := true }, { base with appointed := false }]
    assessment rs .gradeTreatment = .undetermined ∧
    assessment rs .appointmentBasis = .undetermined ∧
    review rs outstanding = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-- 已任命的撤职军官和未任命的降衔军官为两个备选时，不拼接事实。 -/
theorem correlated_alternatives (r : Record) :
    assessment [{ r with sanctions := [.removal], appointed := true },
      { r with sanctions := [.rankReduction], appointed := false }]
      .gradeTreatment = .negated := by rfl

/-- 违纪且违法构罪，撤职后未任新职。刑责不能冲抵待遇义务。 -/
theorem concurrent_tracks :
    let rs := [Record.mk true [.removal] true false false false true true]
    assessment rs .commissionDiscipline = .established ∧
    assessment rs .gradeTreatment = .established ∧
    review rs outstanding = .established ∧
    assessment rs .criminalLiability = .established := by decide

/-- 已确定待遇消除缺项，不消灭义务的触发，也不把违法推成构罪。 -/
theorem fulfilled_without_crime :
    let rs := [Record.mk true [.removal] true false false true true false]
    assessment rs .gradeTreatment = .established ∧
    review rs outstanding = .negated ∧
    assessment rs .criminalLiability = .negated := by decide

/-- 未查明是否任新职时，不能径按未任处理。空候选表也不能证明未触发。 -/
example (r : Record) :
    let a := { r with sanctions := [.removal], appointed := false, gradeSet := false }
    let b := { a with appointed := true, consideredError := true }
    assessment [] .gradeTreatment = .undetermined ∧
    assessment [a, b] .gradeTreatment = .undetermined ∧
    review [a, b] outstanding = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 四个公开模型分别指向固定版本中的对应款。 -/
theorem model_provisions :
    [discipline.provision, kinds.provision, followUp.provision, liability.provision] =
    [⟨.registered "cn_04_014", "2000-12-28", .ordinary 34, "1"⟩,
     ⟨.registered "cn_04_014", "2000-12-28", .ordinary 34, "2"⟩,
     ⟨.registered "cn_04_014", "2000-12-28", .ordinary 35, "1"⟩,
     ⟨.registered "cn_04_014", "2000-12-28", .ordinary 36, "1"⟩] := by rfl

/-- 通过公开绑定核查每个完整事实和任意候选表。 -/
theorem discipline_binding_status (rs : List Record) (r : Record) :
    let (gap, check) := disciplineBinding.expected
    (gap r = true ↔ r.breach = true ∧
      (r.sanctions = [] ∨ r.underCommissionRules = false)) ∧
    (check rs gap = .established ↔ rs ≠ [] ∧ ∀ r ∈ rs,
      r.breach = true ∧ (r.sanctions = [] ∨ r.underCommissionRules = false)) ∧
    (check rs gap = .negated ↔ rs ≠ [] ∧ ∀ r ∈ rs,
      ¬ (r.breach = true ∧ (r.sanctions = [] ∨ r.underCommissionRules = false))) := by
  dsimp [disciplineBinding, LawSource.SourceText.literalModel, LegalModel.literal]
  exact ⟨discipline_gap_iff r, by simpa only [discipline_gap_iff] using (consensus rs disciplineGap).1,
    by simpa only [← Bool.not_eq_true, discipline_gap_iff] using (consensus rs disciplineGap).2⟩

/-- 撤职绑定各公开分量的触发、缺项和备选汇总标准。 -/
theorem removal_binding_status (rs : List Record) (r : Record) :
    let (check, gap, assess, trigger) := removalBinding.expected
    (trigger r .gradeTreatment = true ↔ .removal ∈ r.sanctions ∧ r.appointed = false) ∧
    (trigger r .appointmentBasis = true ↔ .removal ∈ r.sanctions ∧ r.appointed = true) ∧
    (gap r = true ↔ .removal ∈ r.sanctions ∧
      (if r.appointed then r.consideredError = false else r.gradeSet = false)) ∧
    (assess rs .gradeTreatment = .established ↔ rs ≠ [] ∧ ∀ r ∈ rs,
      .removal ∈ r.sanctions ∧ r.appointed = false) ∧
    (check rs gap = .established ↔ rs ≠ [] ∧ ∀ r ∈ rs,
      .removal ∈ r.sanctions ∧
        (if r.appointed then r.consideredError = false else r.gradeSet = false)) ∧
    (check rs gap = .negated ↔ rs ≠ [] ∧ ∀ r ∈ rs,
      Sanction.removal ∈ r.sanctions →
        (if r.appointed then r.consideredError = true else r.gradeSet = true)) := by
  dsimp [removalBinding, LawSource.SourceText.literalModel, LegalModel.literal]
  exact ⟨by simp [applies], by simp [applies], omission_iff r,
    (grade_status rs).1, (review_status rs).1, (review_status rs).2⟩

/-- 两种撤职事项各自的完整三态规格；未定包括空表与备选分歧。 -/
theorem removal_binding_assessment_complete (rs : List Record) :
    let (_, _, assess, _) := removalBinding.expected
    (assess rs .appointmentBasis = .established ↔ rs ≠ [] ∧ ∀ r ∈ rs,
      .removal ∈ r.sanctions ∧ r.appointed = true) ∧
    (assess rs .appointmentBasis = .negated ↔ rs ≠ [] ∧ ∀ r ∈ rs,
      Sanction.removal ∈ r.sanctions → r.appointed = false) ∧
    (assess rs .appointmentBasis = .undetermined ↔
      ¬ (rs ≠ [] ∧ ∀ r ∈ rs, .removal ∈ r.sanctions ∧ r.appointed = true) ∧
      ¬ (rs ≠ [] ∧ ∀ r ∈ rs, Sanction.removal ∈ r.sanctions → r.appointed = false)) ∧
    (assess rs .gradeTreatment = .established ↔ rs ≠ [] ∧ ∀ r ∈ rs,
      .removal ∈ r.sanctions ∧ r.appointed = false) ∧
    (assess rs .gradeTreatment = .negated ↔ rs ≠ [] ∧ ∀ r ∈ rs,
      Sanction.removal ∈ r.sanctions → r.appointed = true) ∧
    (assess rs .gradeTreatment = .undetermined ↔
      ¬ (rs ≠ [] ∧ ∀ r ∈ rs, .removal ∈ r.sanctions ∧ r.appointed = false) ∧
      ¬ (rs ≠ [] ∧ ∀ r ∈ rs, Sanction.removal ∈ r.sanctions → r.appointed = true)) := by
  dsimp [removalBinding, LawSource.SourceText.literalModel, LegalModel.literal]
  have u (s : FactStatus) : (s = .undetermined ↔ s ≠ .established ∧ s ≠ .negated) := by
    cases s <;> simp
  exact ⟨(appointment_status rs).1, (appointment_status rs).2,
    by rw [u]; simp only [ne_eq, (appointment_status rs).1, (appointment_status rs).2],
    (grade_status rs).1, (grade_status rs).2,
    by rw [u]; simp only [ne_eq, (grade_status rs).1, (grade_status rs).2]⟩

/-- 刑责公开绑定对全部备选保留违法与构罪的共同条件。 -/
theorem crime_binding_status (rs : List Record) :
    (crimeBinding.expected rs = .established ↔ rs ≠ [] ∧ ∀ r ∈ rs,
      r.unlawful = true ∧ r.criminal = true) ∧
    (crimeBinding.expected rs = .negated ↔ rs ≠ [] ∧ ∀ r ∈ rs,
      r.unlawful = true → r.criminal = false) := criminal_status rs

/-- 三处组合绑定的法源与其对应法律模型一致。 -/
theorem binding_sources :
    disciplineBinding.provision = discipline.provision ∧
    removalBinding.provision = followUp.provision ∧
    crimeBinding.provision = liability.provision ∧
    disciplineBinding.reading.source = discipline.reading.source ∧
    removalBinding.reading.source = followUp.reading.source ∧
    crimeBinding.reading.source = liability.reading.source := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.Administrative.ActiveOfficers.Discipline
