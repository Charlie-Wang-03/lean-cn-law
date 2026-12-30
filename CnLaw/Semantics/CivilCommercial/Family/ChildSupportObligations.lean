import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 解释（一）法释〔2020〕22号，2020-12-25通过的原公布版。 -/
namespace CnLaw.Semantics.Family.ChildSupportObligations
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  age : Nat
  school : FactStatus
  workLoss : FactStatus
  otherCause : FactStatus
  nonSubjective : FactStatus
  unableMaintain : FactStatus
  recognized : FactStatus
  marriage : FactStatus
  refusal : FactStatus
  request : FactStatus
  obligation : FactStatus
  lumpConditions : FactStatus
  noIncome : FactStatus
  missing : FactStatus
  agreement : FactStatus
  directCare : FactStatus
  allExpenses : FactStatus
  inadequate : FactStatus
  harm : FactStatus
  surnameChanged : FactStatus
  refusedForSurname : FactStatus
  unauthorizedStepparentSurname : FactStatus
  dispute : FactStatus

@[legal_model] def recognition : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 41, "1"⟩
                 quotation := "尚在校接受高中及其以下学历教育，或者丧失、部分丧失劳动能力等非因主观原因而无法维持正常生活的成年子女，可以认定为民法典第一千零六十七条规定的“不能独立生活的成年子女”。" }
     methods := [.literal]
     conclusion := "可供认定的候选，非实际认定；学校分支与非主观原因的关系有待法学复核。"
     scopeNote := "仅原公布版的本条特定路径；待核不等于否定。"
     externalFacts := ["相关事实、法院认定与裁量由外部确定。"] },
   fun f => (if f.age ≥ 18 then FactStatus.established else FactStatus.negated).and ((f.school.or (f.workLoss.or f.otherCause)).and (f.nonSubjective.and f.unableMaintain))⟩

theorem recognition_spec (f : Facts) : recognition.expected f = (if f.age ≥ 18 then FactStatus.established else FactStatus.negated).and ((f.school.or (f.workLoss.or f.otherCause)).and (f.nonSubjective.and f.unableMaintain)) := by rfl

@[legal_model] def recognitionSchoolSeparate : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 41, "1"⟩
                 quotation := "尚在校接受高中及其以下学历教育，或者丧失、部分丧失劳动能力等非因主观原因而无法维持正常生活的成年子女，可以认定为民法典第一千零六十七条规定的“不能独立生活的成年子女”。" }
     methods := [.literal]
     conclusion := "可供认定的候选，非实际认定；学校分支独立于后续非主观原因及无法维持生活要件；仅为待复核读法。"
     scopeNote := "仅原公布版的本条特定路径；待核不等于否定。"
     externalFacts := ["相关事实、法院认定与裁量由外部确定。"] },
   fun f => (if f.age ≥ 18 then FactStatus.established else FactStatus.negated).and (f.school.or ((f.workLoss.or f.otherCause).and (f.nonSubjective.and f.unableMaintain)))⟩

theorem recognitionSchoolSeparate_spec (f : Facts) : recognitionSchoolSeparate.expected f = (if f.age ≥ 18 then FactStatus.established else FactStatus.negated).and (f.school.or ((f.workLoss.or f.otherCause).and (f.nonSubjective.and f.unableMaintain))) := by rfl

@[legal_model] def claim : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 43, "1"⟩
                 quotation := "婚姻关系存续期间，父母双方或者一方拒不履行抚养子女义务，未成年子女或者不能独立生活的成年子女请求支付抚养费的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "仅针对本条应支持分支；成年资格须外部认定。"
     scopeNote := "仅原公布版的本条特定路径；待核不等于否定。"
     externalFacts := ["相关事实、法院认定与裁量由外部确定。"] },
   fun f => f.marriage.and (f.refusal.and (f.request.and ((if f.age < 18 then FactStatus.established else FactStatus.negated).or ((if f.age ≥ 18 then FactStatus.established else FactStatus.negated).and f.recognized))))⟩

theorem claim_spec (f : Facts) : claim.expected f = f.marriage.and (f.refusal.and (f.request.and ((if f.age < 18 then FactStatus.established else FactStatus.negated).or ((if f.age ≥ 18 then FactStatus.established else FactStatus.negated).and f.recognized)))) := by rfl

@[legal_model] def periodic : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 50, "1"⟩
                 quotation := "抚养费应当定期给付，有条件的可以一次性给付。" }
     methods := [.literal]
     conclusion := "已存在抚养费义务的定期给付；具体履行另审。"
     scopeNote := "仅原公布版的本条特定路径；待核不等于否定。"
     externalFacts := ["相关事实、法院认定与裁量由外部确定。"] },
   fun f => f.obligation⟩

theorem periodic_spec (f : Facts) : periodic.expected f = f.obligation := by rfl

@[legal_model] def lump : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 50, "1"⟩
                 quotation := "抚养费应当定期给付，有条件的可以一次性给付。" }
     methods := [.literal]
     conclusion := "有条件时可一次给付，不代表必须选择。"
     scopeNote := "仅原公布版的本条特定路径；待核不等于否定。"
     externalFacts := ["相关事实、法院认定与裁量由外部确定。"] },
   fun f => f.obligation.and f.lumpConditions⟩

theorem lump_spec (f : Facts) : lump.expected f = f.obligation.and f.lumpConditions := by rfl

@[legal_model] def offset : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 51, "1"⟩
                 quotation := "父母一方无经济收入或者下落不明的，可以用其财物折抵抚养费。" }
     methods := [.literal]
     conclusion := "可以考虑财物折抵，不保证有财物或可执行。"
     scopeNote := "仅原公布版的本条特定路径；待核不等于否定。"
     externalFacts := ["相关事实、法院认定与裁量由外部确定。"] },
   fun f => f.obligation.and (f.noIncome.or f.missing)⟩

theorem offset_spec (f : Facts) : offset.expected f = f.obligation.and (f.noIncome.or f.missing) := by rfl

@[legal_model] def agreement : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 52, "1"⟩
                 quotation := "父母双方可以协议由一方直接抚养子女并由直接抚养方负担子女全部抚养费。但是，直接抚养方的抚养能力明显不能保障子女所需费用，影响子女健康成长的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "协议的法定类型，不保证法院必然支持。"
     scopeNote := "仅原公布版的本条特定路径；待核不等于否定。"
     externalFacts := ["相关事实、法院认定与裁量由外部确定。"] },
   fun f => f.agreement.and (f.directCare.and f.allExpenses)⟩

theorem agreement_spec (f : Facts) : agreement.expected f = f.agreement.and (f.directCare.and f.allExpenses) := by rfl

@[legal_model] def agreementRejected : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 52, "1"⟩
                 quotation := "父母双方可以协议由一方直接抚养子女并由直接抚养方负担子女全部抚养费。但是，直接抚养方的抚养能力明显不能保障子女所需费用，影响子女健康成长的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "两个损害条件同时成立时不予支持。"
     scopeNote := "仅原公布版的本条特定路径；待核不等于否定。"
     externalFacts := ["相关事实、法院认定与裁量由外部确定。"] },
   fun f => f.agreement.and (f.directCare.and (f.allExpenses.and (f.inadequate.and f.harm)))⟩

theorem agreementRejected_spec (f : Facts) : agreementRejected.expected f = f.agreement.and (f.directCare.and (f.allExpenses.and (f.inadequate.and f.harm))) := by rfl

@[legal_model] def surnameRefusal : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 59, "1"⟩
                 quotation := "父母不得因子女变更姓氏而拒付子女抚养费。父或者母擅自将子女姓氏改为继母或继父姓氏而引起纠纷的，应当责令恢复原姓氏。" }
     methods := [.literal]
     conclusion := "识别已发生的因变更姓氏拒付行为；否定不表示禁止规则失效，也不决定其他抗辩。"
     scopeNote := "仅原公布版的本条特定路径；待核不等于否定。"
     externalFacts := ["相关事实、法院认定与裁量由外部确定。"] },
   fun f => f.surnameChanged.and f.refusedForSurname⟩

theorem surnameRefusal_spec (f : Facts) : surnameRefusal.expected f = f.surnameChanged.and f.refusedForSurname := by rfl

/-- 尚未因改姓拒付：行为未发生，而非禁止规则不成立。 -/
theorem surnameRefusal_no_actual_refusal (f : Facts)
    (h : f.refusedForSurname = .negated) :
    surnameRefusal.expected f = .negated := by
  cases hs : f.surnameChanged <;> simp [surnameRefusal, h, hs, FactStatus.and]

@[legal_model] def restoreSurname : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 59, "1"⟩
                 quotation := "父母不得因子女变更姓氏而拒付子女抚养费。父或者母擅自将子女姓氏改为继母或继父姓氏而引起纠纷的，应当责令恢复原姓氏。" }
     methods := [.literal]
     conclusion := "应责令恢复原姓；擅自与纠纷由外部认定。"
     scopeNote := "仅原公布版的本条特定路径；待核不等于否定。"
     externalFacts := ["相关事实、法院认定与裁量由外部确定。"] },
   fun f => f.unauthorizedStepparentSurname.and f.dispute⟩

theorem restoreSurname_spec (f : Facts) : restoreSurname.expected f = f.unauthorizedStepparentSurname.and f.dispute := by rfl

theorem recognition_readings_disagree (f : Facts) (age : f.age ≥ 18)
    (school : f.school = .established) (reason : f.nonSubjective = .negated) :
    recognition.expected f = .negated ∧ recognitionSchoolSeparate.expected f = .established := by
  simp [recognition, recognitionSchoolSeparate, age, school, reason, FactStatus.and, FactStatus.or]

theorem claim_established (f : Facts) :
    claim.expected f = .established ↔
      f.marriage = .established ∧ f.refusal = .established ∧ f.request = .established ∧
      (f.age < 18 ∨ (f.age ≥ 18 ∧ f.recognized = .established)) := by
  simp [claim, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem agreementRejected_established (f : Facts) :
    agreementRejected.expected f = .established ↔
      f.agreement = .established ∧ f.directCare = .established ∧
      f.allExpenses = .established ∧ f.inadequate = .established ∧ f.harm = .established := by
  simp [agreementRejected, FactStatus.and_eq_established_iff]

theorem offset_established (f : Facts) :
    offset.expected f = .established ↔ f.obligation = .established ∧
      (f.noIncome = .established ∨ f.missing = .established) := by
  simp [offset, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem source_exact_1 :
    recognition.reading.source.provision.law = .registered "civil_code_family_interp1" ∧
    recognition.reading.source.provision.edition = "2020-12-25" ∧
    recognition.reading.source.provision.article = .ordinary 41 ∧
    recognition.reading.source.provision.paragraph = "1" ∧
    recognition.reading.source.quotation = "尚在校接受高中及其以下学历教育，或者丧失、部分丧失劳动能力等非因主观原因而无法维持正常生活的成年子女，可以认定为民法典第一千零六十七条规定的“不能独立生活的成年子女”。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact_2 :
    recognitionSchoolSeparate.reading.source.provision.law = .registered "civil_code_family_interp1" ∧
    recognitionSchoolSeparate.reading.source.provision.edition = "2020-12-25" ∧
    recognitionSchoolSeparate.reading.source.provision.article = .ordinary 41 ∧
    recognitionSchoolSeparate.reading.source.provision.paragraph = "1" ∧
    recognitionSchoolSeparate.reading.source.quotation = "尚在校接受高中及其以下学历教育，或者丧失、部分丧失劳动能力等非因主观原因而无法维持正常生活的成年子女，可以认定为民法典第一千零六十七条规定的“不能独立生活的成年子女”。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact_3 :
    claim.reading.source.provision.law = .registered "civil_code_family_interp1" ∧
    claim.reading.source.provision.edition = "2020-12-25" ∧
    claim.reading.source.provision.article = .ordinary 43 ∧
    claim.reading.source.provision.paragraph = "1" ∧
    claim.reading.source.quotation = "婚姻关系存续期间，父母双方或者一方拒不履行抚养子女义务，未成年子女或者不能独立生活的成年子女请求支付抚养费的，人民法院应予支持。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact_4 :
    periodic.reading.source.provision.law = .registered "civil_code_family_interp1" ∧
    periodic.reading.source.provision.edition = "2020-12-25" ∧
    periodic.reading.source.provision.article = .ordinary 50 ∧
    periodic.reading.source.provision.paragraph = "1" ∧
    periodic.reading.source.quotation = "抚养费应当定期给付，有条件的可以一次性给付。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact_5 :
    lump.reading.source.provision.law = .registered "civil_code_family_interp1" ∧
    lump.reading.source.provision.edition = "2020-12-25" ∧
    lump.reading.source.provision.article = .ordinary 50 ∧
    lump.reading.source.provision.paragraph = "1" ∧
    lump.reading.source.quotation = "抚养费应当定期给付，有条件的可以一次性给付。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact_6 :
    offset.reading.source.provision.law = .registered "civil_code_family_interp1" ∧
    offset.reading.source.provision.edition = "2020-12-25" ∧
    offset.reading.source.provision.article = .ordinary 51 ∧
    offset.reading.source.provision.paragraph = "1" ∧
    offset.reading.source.quotation = "父母一方无经济收入或者下落不明的，可以用其财物折抵抚养费。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact_7 :
    agreement.reading.source.provision.law = .registered "civil_code_family_interp1" ∧
    agreement.reading.source.provision.edition = "2020-12-25" ∧
    agreement.reading.source.provision.article = .ordinary 52 ∧
    agreement.reading.source.provision.paragraph = "1" ∧
    agreement.reading.source.quotation = "父母双方可以协议由一方直接抚养子女并由直接抚养方负担子女全部抚养费。但是，直接抚养方的抚养能力明显不能保障子女所需费用，影响子女健康成长的，人民法院不予支持。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact_8 :
    agreementRejected.reading.source.provision.law = .registered "civil_code_family_interp1" ∧
    agreementRejected.reading.source.provision.edition = "2020-12-25" ∧
    agreementRejected.reading.source.provision.article = .ordinary 52 ∧
    agreementRejected.reading.source.provision.paragraph = "1" ∧
    agreementRejected.reading.source.quotation = "父母双方可以协议由一方直接抚养子女并由直接抚养方负担子女全部抚养费。但是，直接抚养方的抚养能力明显不能保障子女所需费用，影响子女健康成长的，人民法院不予支持。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact_9 :
    surnameRefusal.reading.source.provision.law = .registered "civil_code_family_interp1" ∧
    surnameRefusal.reading.source.provision.edition = "2020-12-25" ∧
    surnameRefusal.reading.source.provision.article = .ordinary 59 ∧
    surnameRefusal.reading.source.provision.paragraph = "1" ∧
    surnameRefusal.reading.source.quotation = "父母不得因子女变更姓氏而拒付子女抚养费。父或者母擅自将子女姓氏改为继母或继父姓氏而引起纠纷的，应当责令恢复原姓氏。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact_10 :
    restoreSurname.reading.source.provision.law = .registered "civil_code_family_interp1" ∧
    restoreSurname.reading.source.provision.edition = "2020-12-25" ∧
    restoreSurname.reading.source.provision.article = .ordinary 59 ∧
    restoreSurname.reading.source.provision.paragraph = "1" ∧
    restoreSurname.reading.source.quotation = "父母不得因子女变更姓氏而拒付子女抚养费。父或者母擅自将子女姓氏改为继母或继父姓氏而引起纠纷的，应当责令恢复原姓氏。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

example (f : Facts) (h : f.obligation = .established)
    (c : f.lumpConditions = .negated) :
    periodic.expected f = .established ∧ lump.expected f = .negated := by
  simp [periodic, lump, h, c, FactStatus.and]

example (f : Facts) (a : f.agreement = .established)
    (d : f.directCare = .established) (e : f.allExpenses = .established)
    (i : f.inadequate = .established) (h : f.harm = .undetermined) :
    agreementRejected.expected f = .undetermined := by
  simp [agreementRejected, a, d, e, i, h, FactStatus.and]


/-! Independent truth conditions for each public result. -/

theorem recognition_positive_iff (f : Facts) :
    recognition.expected f = .established ↔
    (f.age ≥ 18 ∧ ((f.school = .established ∨ (f.workLoss = .established ∨ f.otherCause = .established)) ∧ (f.nonSubjective = .established ∧ f.unableMaintain = .established))) := by
  simp [recognition, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem recognition_negative_iff (f : Facts) :
    recognition.expected f = .negated ↔
    (f.age < 18 ∨ ((f.school = .negated ∧ (f.workLoss = .negated ∧ f.otherCause = .negated)) ∨ (f.nonSubjective = .negated ∨ f.unableMaintain = .negated))) := by
  simp [recognition, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem recognition_unknown_iff (f : Facts) :
    recognition.expected f = .undetermined ↔
    ¬ (f.age ≥ 18 ∧ ((f.school = .established ∨ (f.workLoss = .established ∨ f.otherCause = .established)) ∧ (f.nonSubjective = .established ∧ f.unableMaintain = .established))) ∧ ¬ (f.age < 18 ∨ ((f.school = .negated ∧ (f.workLoss = .negated ∧ f.otherCause = .negated)) ∨ (f.nonSubjective = .negated ∨ f.unableMaintain = .negated))) := by
  rw [← recognition_positive_iff, ← recognition_negative_iff]
  cases h : recognition.expected f <;> simp

theorem recognitionSchoolSeparate_positive_iff (f : Facts) :
    recognitionSchoolSeparate.expected f = .established ↔
    (f.age ≥ 18 ∧ (f.school = .established ∨ ((f.workLoss = .established ∨ f.otherCause = .established) ∧ (f.nonSubjective = .established ∧ f.unableMaintain = .established)))) := by
  simp [recognitionSchoolSeparate, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem recognitionSchoolSeparate_negative_iff (f : Facts) :
    recognitionSchoolSeparate.expected f = .negated ↔
    (f.age < 18 ∨ (f.school = .negated ∧ ((f.workLoss = .negated ∧ f.otherCause = .negated) ∨ (f.nonSubjective = .negated ∨ f.unableMaintain = .negated)))) := by
  simp [recognitionSchoolSeparate, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem recognitionSchoolSeparate_unknown_iff (f : Facts) :
    recognitionSchoolSeparate.expected f = .undetermined ↔
    ¬ (f.age ≥ 18 ∧ (f.school = .established ∨ ((f.workLoss = .established ∨ f.otherCause = .established) ∧ (f.nonSubjective = .established ∧ f.unableMaintain = .established)))) ∧ ¬ (f.age < 18 ∨ (f.school = .negated ∧ ((f.workLoss = .negated ∧ f.otherCause = .negated) ∨ (f.nonSubjective = .negated ∨ f.unableMaintain = .negated)))) := by
  rw [← recognitionSchoolSeparate_positive_iff, ← recognitionSchoolSeparate_negative_iff]
  cases h : recognitionSchoolSeparate.expected f <;> simp

theorem claim_positive_iff (f : Facts) :
    claim.expected f = .established ↔
    (f.marriage = .established ∧ (f.refusal = .established ∧ (f.request = .established ∧ (f.age < 18 ∨ (f.age ≥ 18 ∧ f.recognized = .established))))) := by
  simp [claim, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem claim_negative_iff (f : Facts) :
    claim.expected f = .negated ↔
    (f.marriage = .negated ∨ (f.refusal = .negated ∨ (f.request = .negated ∨ (f.age ≥ 18 ∧ (f.age < 18 ∨ f.recognized = .negated))))) := by
  simp [claim, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem claim_unknown_iff (f : Facts) :
    claim.expected f = .undetermined ↔
    ¬ (f.marriage = .established ∧ (f.refusal = .established ∧ (f.request = .established ∧ (f.age < 18 ∨ (f.age ≥ 18 ∧ f.recognized = .established))))) ∧ ¬ (f.marriage = .negated ∨ (f.refusal = .negated ∨ (f.request = .negated ∨ (f.age ≥ 18 ∧ (f.age < 18 ∨ f.recognized = .negated))))) := by
  rw [← claim_positive_iff, ← claim_negative_iff]
  cases h : claim.expected f <;> simp

theorem periodic_positive_iff (f : Facts) :
    periodic.expected f = .established ↔
    f.obligation = .established := by
  simp [periodic]

theorem periodic_negative_iff (f : Facts) :
    periodic.expected f = .negated ↔
    f.obligation = .negated := by
  simp [periodic]

theorem periodic_unknown_iff (f : Facts) :
    periodic.expected f = .undetermined ↔
    ¬ f.obligation = .established ∧ ¬ f.obligation = .negated := by
  rw [← periodic_positive_iff, ← periodic_negative_iff]
  cases h : periodic.expected f <;> simp

theorem lump_positive_iff (f : Facts) :
    lump.expected f = .established ↔
    (f.obligation = .established ∧ f.lumpConditions = .established) := by
  simp [lump, FactStatus.and_eq_established_iff]

theorem lump_negative_iff (f : Facts) :
    lump.expected f = .negated ↔
    (f.obligation = .negated ∨ f.lumpConditions = .negated) := by
  simp [lump, FactStatus.and_eq_negated_iff]

theorem lump_unknown_iff (f : Facts) :
    lump.expected f = .undetermined ↔
    ¬ (f.obligation = .established ∧ f.lumpConditions = .established) ∧ ¬ (f.obligation = .negated ∨ f.lumpConditions = .negated) := by
  rw [← lump_positive_iff, ← lump_negative_iff]
  cases h : lump.expected f <;> simp

theorem offset_positive_iff (f : Facts) :
    offset.expected f = .established ↔
    (f.obligation = .established ∧ (f.noIncome = .established ∨ f.missing = .established)) := by
  simp [offset, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem offset_negative_iff (f : Facts) :
    offset.expected f = .negated ↔
    (f.obligation = .negated ∨ (f.noIncome = .negated ∧ f.missing = .negated)) := by
  simp [offset, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem offset_unknown_iff (f : Facts) :
    offset.expected f = .undetermined ↔
    ¬ (f.obligation = .established ∧ (f.noIncome = .established ∨ f.missing = .established)) ∧ ¬ (f.obligation = .negated ∨ (f.noIncome = .negated ∧ f.missing = .negated)) := by
  rw [← offset_positive_iff, ← offset_negative_iff]
  cases h : offset.expected f <;> simp

theorem agreement_positive_iff (f : Facts) :
    agreement.expected f = .established ↔
    (f.agreement = .established ∧ (f.directCare = .established ∧ f.allExpenses = .established)) := by
  simp [agreement, FactStatus.and_eq_established_iff]

theorem agreement_negative_iff (f : Facts) :
    agreement.expected f = .negated ↔
    (f.agreement = .negated ∨ (f.directCare = .negated ∨ f.allExpenses = .negated)) := by
  simp [agreement, FactStatus.and_eq_negated_iff]

theorem agreement_unknown_iff (f : Facts) :
    agreement.expected f = .undetermined ↔
    ¬ (f.agreement = .established ∧ (f.directCare = .established ∧ f.allExpenses = .established)) ∧ ¬ (f.agreement = .negated ∨ (f.directCare = .negated ∨ f.allExpenses = .negated)) := by
  rw [← agreement_positive_iff, ← agreement_negative_iff]
  cases h : agreement.expected f <;> simp

theorem agreementRejected_positive_iff (f : Facts) :
    agreementRejected.expected f = .established ↔
    (f.agreement = .established ∧ (f.directCare = .established ∧ (f.allExpenses = .established ∧ (f.inadequate = .established ∧ f.harm = .established)))) := by
  simp [agreementRejected, FactStatus.and_eq_established_iff]

theorem agreementRejected_negative_iff (f : Facts) :
    agreementRejected.expected f = .negated ↔
    (f.agreement = .negated ∨ (f.directCare = .negated ∨ (f.allExpenses = .negated ∨ (f.inadequate = .negated ∨ f.harm = .negated)))) := by
  simp [agreementRejected, FactStatus.and_eq_negated_iff]

theorem agreementRejected_unknown_iff (f : Facts) :
    agreementRejected.expected f = .undetermined ↔
    ¬ (f.agreement = .established ∧ (f.directCare = .established ∧ (f.allExpenses = .established ∧ (f.inadequate = .established ∧ f.harm = .established)))) ∧ ¬ (f.agreement = .negated ∨ (f.directCare = .negated ∨ (f.allExpenses = .negated ∨ (f.inadequate = .negated ∨ f.harm = .negated)))) := by
  rw [← agreementRejected_positive_iff, ← agreementRejected_negative_iff]
  cases h : agreementRejected.expected f <;> simp

theorem surnameRefusal_positive_iff (f : Facts) :
    surnameRefusal.expected f = .established ↔
    (f.surnameChanged = .established ∧ f.refusedForSurname = .established) := by
  simp [surnameRefusal, FactStatus.and_eq_established_iff]

theorem surnameRefusal_negative_iff (f : Facts) :
    surnameRefusal.expected f = .negated ↔
    (f.surnameChanged = .negated ∨ f.refusedForSurname = .negated) := by
  simp [surnameRefusal, FactStatus.and_eq_negated_iff]

theorem surnameRefusal_unknown_iff (f : Facts) :
    surnameRefusal.expected f = .undetermined ↔
    ¬ (f.surnameChanged = .established ∧ f.refusedForSurname = .established) ∧ ¬ (f.surnameChanged = .negated ∨ f.refusedForSurname = .negated) := by
  rw [← surnameRefusal_positive_iff, ← surnameRefusal_negative_iff]
  cases h : surnameRefusal.expected f <;> simp

theorem restoreSurname_positive_iff (f : Facts) :
    restoreSurname.expected f = .established ↔
    (f.unauthorizedStepparentSurname = .established ∧ f.dispute = .established) := by
  simp [restoreSurname, FactStatus.and_eq_established_iff]

theorem restoreSurname_negative_iff (f : Facts) :
    restoreSurname.expected f = .negated ↔
    (f.unauthorizedStepparentSurname = .negated ∨ f.dispute = .negated) := by
  simp [restoreSurname, FactStatus.and_eq_negated_iff]

theorem restoreSurname_unknown_iff (f : Facts) :
    restoreSurname.expected f = .undetermined ↔
    ¬ (f.unauthorizedStepparentSurname = .established ∧ f.dispute = .established) ∧ ¬ (f.unauthorizedStepparentSurname = .negated ∨ f.dispute = .negated) := by
  rw [← restoreSurname_positive_iff, ← restoreSurname_negative_iff]
  cases h : restoreSurname.expected f <;> simp

end CnLaw.Semantics.Family.ChildSupportObligations
