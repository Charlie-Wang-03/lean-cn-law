import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2015〕5号，2022年第二次修正，2022-04-10施行。 -/
namespace CnLaw.Semantics.CivilProcedure.SecondInstanceOmittedParties
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  absentFirst : FactStatus
  necessaryParty : FactStatus
  independentThird : FactStatus
  thirdPerson : FactStatus
  applies : FactStatus
  voluntary : FactStatus
  mediationFailed : FactStatus

@[legal_model] def admission : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 81, "2"⟩,
      "第一审程序中未参加诉讼的第三人，申请参加第二审程序的，人民法院可以准许。"⟩
     methods := [.literal]
     conclusion := "符合前提时法院可以准许申请。"
     scopeNote := "许可空间而非实际准许；第三人身份由外部核定。"
     externalFacts := ["一审未参加、第三人身份和二审申请。"] },
   fun f => f.absentFirst.and (f.thirdPerson.and f.applies)⟩

@[legal_model] def omitted : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 325, "1"⟩,
      "必须参加诉讼的当事人或者有独立请求权的第三人，在第一审程序中未参加诉讼，第二审人民法院可以根据当事人自愿的原则予以调解；调解不成的，发回重审。"⟩
     methods := [.literal]
     conclusion := "在自愿原则下可以调解；调解不成发回重审。"
     scopeNote := "未调解与调解不成分开；不判定个案身份，不穷尽其他处理依据。"
     externalFacts := ["一审未参加、必要当事人或有独立请求权第三人、自愿和调解不成。"] },
   fun f =>
     let scope := f.absentFirst.and (f.necessaryParty.or f.independentThird)
     (scope.and f.voluntary, scope.and f.mediationFailed)⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × (FactStatus × FactStatus)) :=
  ⟨{ source := admission.reading.source
     supporting := [{ source := omitted.reading.source, role := .relatedProvision,
                      scopeNote := "第325条遗漏人员调解与发回的完整依据。" }]
     methods := [.literal]
     conclusion := "依次输出二审参加许可、调解许可、调解不成发回。"
     scopeNote := "三个条件性结果互不代替；不推定法院实际许可或已经调解。"
     externalFacts := ["各项程序事实及身份由外部核实。"] },
   fun f => (admission.expected f, omitted.expected f)⟩

theorem combined_established (f : Facts) :
    ((combined.expected f).1 = .established ↔ f.absentFirst = .established ∧
      f.thirdPerson = .established ∧ f.applies = .established) ∧
    ((combined.expected f).2.1 = .established ↔ f.absentFirst = .established ∧
      (f.necessaryParty = .established ∨ f.independentThird = .established) ∧
      f.voluntary = .established) ∧
    ((combined.expected f).2.2 = .established ↔ f.absentFirst = .established ∧
      (f.necessaryParty = .established ∨ f.independentThird = .established) ∧
      f.mediationFailed = .established) := by
  simp [combined, admission, omitted, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, and_assoc]

theorem combined_negated (f : Facts) :
    ((combined.expected f).1 = .negated ↔ f.absentFirst = .negated ∨
      f.thirdPerson = .negated ∨ f.applies = .negated) ∧
    ((combined.expected f).2.1 = .negated ↔ f.absentFirst = .negated ∨
      (f.necessaryParty = .negated ∧ f.independentThird = .negated) ∨
      f.voluntary = .negated) ∧
    ((combined.expected f).2.2 = .negated ↔ f.absentFirst = .negated ∨
      (f.necessaryParty = .negated ∧ f.independentThird = .negated) ∨
      f.mediationFailed = .negated) := by
  simp [combined, admission, omitted, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, or_assoc]

example : combined.expected ⟨.established, .established, .negated, .negated,
    .negated, .established, .established⟩ = (.negated, .established, .established) := by decide
example : combined.expected ⟨.established, .undetermined, .negated, .established,
    .established, .undetermined, .established⟩ = (.established, .undetermined, .undetermined) := by decide
example : combined.expected ⟨.established, .negated, .established, .established,
    .established, .established, .undetermined⟩ = (.established, .established, .undetermined) := by decide
example : combined.expected ⟨.negated, .established, .established, .established,
    .established, .established, .established⟩ = (.negated, .negated, .negated) := by decide

example : admission.reading.source.provision =
    ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 81, "2"⟩ := rfl
example : admission.reading.source.quotation =
    "第一审程序中未参加诉讼的第三人，申请参加第二审程序的，人民法院可以准许。" := rfl
example : omitted.reading.source.provision =
    ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 325, "1"⟩ := rfl
example : omitted.reading.source.quotation =
    "必须参加诉讼的当事人或者有独立请求权的第三人，在第一审程序中未参加诉讼，第二审人民法院可以根据当事人自愿的原则予以调解；调解不成的，发回重审。" := rfl
example : combined.reading.source = admission.reading.source := rfl
example : combined.reading.supporting = [{ source := omitted.reading.source, role := .relatedProvision, scopeNote := "第325条遗漏人员调解与发回的完整依据。" }] := rfl
example : admission.reading.source.provision ≠
    ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 81, "1"⟩ := by decide
example : omitted.reading.source.provision ≠
    ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 326, "1"⟩ := by decide

end CnLaw.Semantics.CivilProcedure.SecondInstanceOmittedParties
