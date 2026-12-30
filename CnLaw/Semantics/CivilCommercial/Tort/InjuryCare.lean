import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Tort.InjuryPeriodicPayments

/-! 人身损害赔偿司法解释第八条，2022-02-15修正，2022-05-01施行。 -/
namespace CnLaw.Semantics.Tort.InjuryCare
open CnLaw CnLaw.Organization

@[legal_model] structure CareFacts where
  income : FactStatus
  hired : FactStatus
  medicalOpinion : FactStatus
  appraisalOpinion : FactStatus
  disabilityPreventsRecovery : FactStatus
  recovered : FactStatus
  postDisability : FactStatus
  dependencyAssessed : FactStatus
  deviceSituationAssessed : FactStatus
  years : Nat

/-- 依次输出两条报酬参照、明确意见、特殊期限上限内、恢复终点及级别因素评价。 -/
@[legal_model] def care : LegalModel
    (CareFacts → (FactStatus × FactStatus) × (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := { provision := ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 8, "1"⟩
                 quotation := "护理费根据护理人员的收入状况和护理人数、护理期限确定。" }
     methods := [.literal]
     conclusion := "护理费考虑收入、人数及期限；分别表示报酬、人数意见、期限和级别评价路径。"
     scopeNote := "不预判护理人数、合理期限、具体级别或金额。特殊期限仅验证整数年上界。"
     supporting := [
       { source := { provision := ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 8, "2"⟩
                     quotation := "护理人员有收入的，参照误工费的规定计算；护理人员没有收入或者雇佣护工的，参照当地护工从事同等级别护理的劳务报酬标准计算。护理人员原则上为一人，但医疗机构或者鉴定机构有明确意见的，可以参照确定护理人员人数。" }, role := .relatedProvision, scopeNote := "报酬及人数。" },
       { source := { provision := ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 8, "3"⟩
                     quotation := "护理期限应计算至受害人恢复生活自理能力时止。受害人因残疾不能恢复生活自理能力的，可以根据其年龄、健康状况等因素确定合理的护理期限，但最长不超过二十年。" }, role := .relatedProvision, scopeNote := "护理期限。" },
       { source := { provision := ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 8, "4"⟩
                     quotation := "受害人定残后的护理，应当根据其护理依赖程度并结合配制残疾辅助器具的情况确定护理级别。" }, role := .relatedProvision, scopeNote := "定残后级别。" }]
     assumptions := ["整数年仅用于上界检查，不处理不足一年的精确期间。", "两条报酬参照路径并列，不预设交叠时的优先级。"]
     externalFacts := ["收入、雇佣、两种机构的明确意见、恢复状况、因残疾不能恢复、年限、定残及两因素的评价情况。"] },
   fun f => ((f.income, f.income.not.or f.hired),
     (f.medicalOpinion.or f.appraisalOpinion,
       f.disabilityPreventsRecovery.and (if f.years ≤ 20 then .established else .negated)),
     (f.recovered, f.postDisability.and (f.dependencyAssessed.and f.deviceSituationAssessed)))⟩

theorem components (f : CareFacts) :
    (care.expected f).1.1 = f.income ∧
    (care.expected f).1.2 = f.income.not.or f.hired ∧
    (care.expected f).2.1.1 = f.medicalOpinion.or f.appraisalOpinion ∧
    (care.expected f).2.1.2 = (f.disabilityPreventsRecovery.and (if f.years ≤ 20 then .established else .negated)) ∧
    (care.expected f).2.2.1 = f.recovered ∧
    (care.expected f).2.2.2 = f.postDisability.and (f.dependencyAssessed.and f.deviceSituationAssessed) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem routes (f : CareFacts) :
    ((care.expected f).1.2 = .established ↔ f.income = .negated ∨ f.hired = .established) ∧
    ((care.expected f).2.1.1 = .established ↔ f.medicalOpinion = .established ∨ f.appraisalOpinion = .established) ∧
    ((care.expected f).2.2.2 = .established ↔ f.postDisability = .established ∧ f.dependencyAssessed = .established ∧ f.deviceSituationAssessed = .established) := by
  simp [care, FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem special_bound (f : CareFacts) :
    (care.expected f).2.1.2 = .established ↔ f.years ≤ 20 ∧ f.disabilityPreventsRecovery = .established := by
  by_cases h : f.years ≤ 20 <;> simp [care, h, FactStatus.and_eq_established_iff]

theorem pending_opinion :
    (care.expected ⟨.established, .negated, .undetermined, .negated, .undetermined,
      .undetermined, .established, .established, .undetermined, 20⟩).2.1.1 = .undetermined := by decide

theorem pending_device :
    (care.expected ⟨.established, .negated, .negated, .negated, .undetermined,
      .undetermined, .established, .established, .undetermined, 20⟩).2.2.2 = .undetermined := by decide

theorem overlap_paths :
    (care.expected ⟨.established, .established, .negated, .negated, .established,
      .negated, .established, .established, .established, 20⟩).1 = (.established, .established) := by decide

theorem source_check :
    care.reading.source.provision = ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 8, "1"⟩ ∧
    care.reading.source.quotation = "护理费根据护理人员的收入状况和护理人数、护理期限确定。" ∧
    care.reading.supporting.length = 3 := by decide

theorem support_check :
    care.reading.supporting.map (fun s => (s.source.provision, s.source.quotation)) =
      [(⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 8, "2"⟩,
        "护理人员有收入的，参照误工费的规定计算；护理人员没有收入或者雇佣护工的，参照当地护工从事同等级别护理的劳务报酬标准计算。护理人员原则上为一人，但医疗机构或者鉴定机构有明确意见的，可以参照确定护理人员人数。"),
       (⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 8, "3"⟩,
        "护理期限应计算至受害人恢复生活自理能力时止。受害人因残疾不能恢复生活自理能力的，可以根据其年龄、健康状况等因素确定合理的护理期限，但最长不超过二十年。"),
       (⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 8, "4"⟩,
        "受害人定残后的护理，应当根据其护理依赖程度并结合配制残疾辅助器具的情况确定护理级别。")] := by rfl

theorem over_limit (f : CareFacts) (h : 20 < f.years) :
    (care.expected f).2.1.2 = .negated := by
  cases hs : f.disabilityPreventsRecovery <;> simp [care, Nat.not_le_of_gt h, hs, FactStatus.and]

@[legal_model] structure CountFacts where
  medical : FactStatus
  appraisal : FactStatus
  proposedCount : Nat
  courtRefers : FactStatus

@[legal_model] def countRule : LegalModel (CountFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 8, "2"⟩
                 quotation := "护理人员有收入的，参照误工费的规定计算；护理人员没有收入或者雇佣护工的，参照当地护工从事同等级别护理的劳务报酬标准计算。护理人员原则上为一人，但医疗机构或者鉴定机构有明确意见的，可以参照确定护理人员人数。" }
     methods := [.literal]
     conclusion := "一人为原则；有明确机构意见时可以参照确定人数。"
     scopeNote := "第一项只表示所提人数是否为一人；第二项表示明确意见及法院参照均已确认，不代表最终人数合法或意见内容已核实。"
     externalFacts := ["意见内容及是否明确、法院是否参照、具体人数由外部认定。"] },
   fun f => (if f.proposedCount = 1 then .established else .negated,
     (f.medical.or f.appraisal).and f.courtRefers)⟩

theorem count_spec (f : CountFacts) :
    (countRule.expected f).1 = (if f.proposedCount = 1 then .established else .negated) ∧
    ((countRule.expected f).2 = .established ↔
      (f.medical = .established ∨ f.appraisal = .established) ∧ f.courtRefers = .established) ∧
    ((countRule.expected f).2 = .negated ↔
      (f.medical = .negated ∧ f.appraisal = .negated) ∨ f.courtRefers = .negated) := by
  simp [countRule, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

example : countRule.expected ⟨.established, .negated, 2, .established⟩ =
    (.negated, .established) := by decide
example : countRule.expected ⟨.undetermined, .negated, 2, .established⟩ =
    (.negated, .undetermined) := by decide
example : countRule.expected ⟨.established, .negated, 2, .negated⟩ =
    (.negated, .negated) := by decide

theorem level_spec (f : CareFacts) :
    ((care.expected f).2.2.2 = .established ↔ f.postDisability = .established ∧
      f.dependencyAssessed = .established ∧ f.deviceSituationAssessed = .established) ∧
    ((care.expected f).2.2.2 = .negated ↔ f.postDisability = .negated ∨
      f.dependencyAssessed = .negated ∨ f.deviceSituationAssessed = .negated) := by
  simp [care, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

example (f : CareFacts) (h : f.disabilityPreventsRecovery = .undetermined)
    (y : f.years ≤ 20) : (care.expected f).2.1.2 = .undetermined := by
  simp [care, h, y, FactStatus.and]

/-- 两个模型的结果并列；续付输入未与护理事实关联到同一案件或费用。 -/
theorem independent_continuation_conditions (f : CareFacts) (elapsed sued needs : FactStatus) :
    ((care.expected f).2.1.2 = .established ∧
      (CnLaw.Semantics.Tort.InjuryPeriodicPayments.continuation.expected elapsed sued needs).2 =
        some (5, 10)) ↔
    (f.years ≤ 20 ∧ f.disabilityPreventsRecovery = .established) ∧
      (elapsed = .established ∧ sued = .established ∧ needs = .established) := by
  rw [special_bound, (CnLaw.Semantics.Tort.InjuryPeriodicPayments.continuation_iff elapsed sued needs).2.2.1]

theorem count_source_check :
    countRule.reading.source.provision = ⟨.registered "personal_injury_interp", "2022-02-15", .ordinary 8, "2"⟩ ∧
    countRule.reading.source.quotation = "护理人员有收入的，参照误工费的规定计算；护理人员没有收入或者雇佣护工的，参照当地护工从事同等级别护理的劳务报酬标准计算。护理人员原则上为一人，但医疗机构或者鉴定机构有明确意见的，可以参照确定护理人员人数。" := by exact ⟨rfl, rfl⟩

/-- 第八条第二款。参照误工费的条件只看护理人员是否有收入。 -/
theorem lost_earnings_status (f : CareFacts) :
    ((care.expected f).1.1 = .established ↔ f.income = .established) ∧
    ((care.expected f).1.1 = .negated ↔ f.income = .negated) ∧
    ((care.expected f).1.1 = .undetermined ↔ f.income = .undetermined) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- 无收入或雇佣护工均可触发当地同等级别护理劳务报酬参照。 -/
theorem local_rate_status (f : CareFacts) :
    ((care.expected f).1.2 = .established ↔
      f.income = .negated ∨ f.hired = .established) ∧
    ((care.expected f).1.2 = .negated ↔
      f.income = .established ∧ f.hired = .negated) ∧
    ((care.expected f).1.2 = .undetermined ↔
      (f.income = .undetermined ∧ f.hired ≠ .established) ∨
      (f.income ≠ .negated ∧ f.hired = .undetermined)) := by
  simp only [care]
  cases f.income <;> cases f.hired <;> decide

/-- 医疗机构或鉴定机构就人数有明确意见，法院是否参照另查。 -/
theorem opinion_status (f : CareFacts) :
    ((care.expected f).2.1.1 = .established ↔
      f.medicalOpinion = .established ∨ f.appraisalOpinion = .established) ∧
    ((care.expected f).2.1.1 = .negated ↔
      f.medicalOpinion = .negated ∧ f.appraisalOpinion = .negated) ∧
    ((care.expected f).2.1.1 = .undetermined ↔
      (f.medicalOpinion = .undetermined ∧ f.appraisalOpinion ≠ .established) ∨
      (f.medicalOpinion ≠ .established ∧ f.appraisalOpinion = .undetermined)) := by
  simp only [care, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.or_eq_undetermined_iff, and_self]

/-- 第三款。超过上限足以排除所提特殊期限，即使不能恢复的原因仍待核。 -/
theorem special_term_status (f : CareFacts) :
    ((care.expected f).2.1.2 = .established ↔
      f.years ≤ 20 ∧ f.disabilityPreventsRecovery = .established) ∧
    ((care.expected f).2.1.2 = .negated ↔
      20 < f.years ∨ f.disabilityPreventsRecovery = .negated) ∧
    ((care.expected f).2.1.2 = .undetermined ↔
      f.years ≤ 20 ∧ f.disabilityPreventsRecovery = .undetermined) := by
  by_cases h : f.years ≤ 20
  · simp [care, h, Nat.not_lt.mpr h, FactStatus.and_established]
  · simp [care, h, Nat.lt_of_not_ge h, FactStatus.and_negated]

/-- 是否已经恢复生活自理能力单独核实。 -/
theorem recovery_status (f : CareFacts) :
    ((care.expected f).2.2.1 = .established ↔ f.recovered = .established) ∧
    ((care.expected f).2.2.1 = .negated ↔ f.recovered = .negated) ∧
    ((care.expected f).2.2.1 = .undetermined ↔ f.recovered = .undetermined) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- 第四款。已评价辅助器具配制情况与实际配制器具是不同事实。 -/
theorem care_level_status (f : CareFacts) :
    ((care.expected f).2.2.2 = .established ↔
      f.postDisability = .established ∧ f.dependencyAssessed = .established ∧
      f.deviceSituationAssessed = .established) ∧
    ((care.expected f).2.2.2 = .negated ↔
      f.postDisability = .negated ∨ f.dependencyAssessed = .negated ∨
      f.deviceSituationAssessed = .negated) ∧
    ((care.expected f).2.2.2 = .undetermined ↔
      f.postDisability ≠ .negated ∧ f.dependencyAssessed ≠ .negated ∧
      f.deviceSituationAssessed ≠ .negated ∧
      (f.postDisability = .undetermined ∨ f.dependencyAssessed = .undetermined ∨
        f.deviceSituationAssessed = .undetermined)) := by
  simp only [care]
  cases f.postDisability <;> cases f.dependencyAssessed <;>
    cases f.deviceSituationAssessed <;> decide

/-- 两条报酬参照可同时成立，也可都未确认，但不能同时被否定。 -/
theorem remuneration_pairs (f : CareFacts) :
    ((care.expected f).1 = (.established, .established) ↔
      f.income = .established ∧ f.hired = .established) ∧
    (((care.expected f).1.1 ≠ .established ∧ (care.expected f).1.2 ≠ .established) ↔
      f.income = .undetermined ∧ f.hired ≠ .established) ∧
    (care.expected f).1 ≠ (.negated, .negated) := by
  simp only [care]
  cases f.income <;> cases f.hired <;> decide

/-- 两个模型使用相同的机构意见时，另核法院参照这一事实如何影响人数判断。 -/
theorem opinion_reference_status (f : CareFacts) (n : Nat) (refers : FactStatus) :
    let result := countRule.expected ⟨f.medicalOpinion, f.appraisalOpinion, n, refers⟩
    result.2 = (care.expected f).2.1.1.and refers ∧
    (result.2 = .undetermined ↔
      ((f.medicalOpinion = .established ∨ f.appraisalOpinion = .established) ∧
        refers = .undetermined) ∨
      (f.medicalOpinion ≠ .established ∧ f.appraisalOpinion ≠ .established ∧
        (f.medicalOpinion = .undetermined ∨ f.appraisalOpinion = .undetermined) ∧
        refers ≠ .negated)) := by
  refine ⟨rfl, ?_⟩
  simp only [countRule]
  cases f.medicalOpinion <;> cases f.appraisalOpinion <;> cases refers <;> decide

/-- 只换所提年限，精确刻画何时跨越上限会改变结果。 -/
theorem changing_years_iff (f : CareFacts) (a b : Nat) :
    let x := care.expected { f with years := a }
    let y := care.expected { f with years := b }
    x.1 = y.1 ∧ x.2.1.1 = y.2.1.1 ∧ x.2.2 = y.2.2 ∧
    (x ≠ y ↔ f.disabilityPreventsRecovery ≠ .negated ∧
      ((a ≤ 20 ∧ 20 < b) ∨ (b ≤ 20 ∧ 20 < a))) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  by_cases ha : a ≤ 20 <;> by_cases hb : b ≤ 20 <;>
    simp [care, ← Nat.not_le, ha, hb, FactStatus.and_established, FactStatus.and_negated, ne_comm]

/-- 已知尚未恢复，因残疾不能恢复仍待核。雇佣、鉴定意见、器具情况评价各自变动。 -/
theorem mixed_evidence (hired opinion device : FactStatus) :
    let f : CareFacts := ⟨.undetermined, hired, .undetermined, opinion, .undetermined,
      .negated, .established, .undetermined, device, 20⟩
    care.expected f =
      ((.undetermined, if hired = .established then .established else .undetermined),
       (if opinion = .established then .established else .undetermined, .undetermined),
       (.negated, if device = .negated then .negated else .undetermined)) := by
  cases hired <;> cases opinion <;> cases device <;> decide

end CnLaw.Semantics.Tort.InjuryCare
