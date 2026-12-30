import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
namespace CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyBurden
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  unauthorized : FactStatus
  unratified : FactStatus
  claim : FactStatus
  proofKnowledge : FactStatus
  dispute : FactStatus
  appearance : FactStatus
  ignorance : FactStatus
  noFault : FactStatus

@[legal_model] def rule27 : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨(.registered "civil_code_general_interp"), "2021-12-30", .ordinary 27, "1"⟩
                 quotation := "无权代理行为未被追认，相对人请求行为人履行债务或者赔偿损失的，由行为人就相对人知道或者应当知道行为人无权代理承担举证责任。行为人不能证明的，人民法院依法支持相对人的相应诉讼请求；行为人能够证明的，人民法院应当按照各自的过错认定行为人与相对人的责任。" }
     methods := [.literal]
     conclusion := "行为人不能证明时依法支持相应请求，能证明时按各自过错认定责任。"
     scopeNote := "证明不能是已完成的诉讼证明判断；依法支持不预断其他条件。"
     externalFacts := ["无权、追认、请求和证明结果须外部认定。"] },
   fun f => let s := f.unauthorized.and (f.unratified.and f.claim)
     (s.and f.proofKnowledge.not, s.and f.proofKnowledge)⟩

@[legal_model] def rule28 : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨(.registered "civil_code_general_interp"), "2021-12-30", .ordinary 28, "1"⟩
                 quotation := "同时符合下列条件的，人民法院可以认定为民法典第一百七十二条规定的相对人有理由相信行为人有代理权：\n（一）存在代理权的外观；\n（二）相对人不知道行为人行为时没有代理权，且无过失。" }
     methods := [.literal]
     conclusion := "同时满足外观、不知情和无过失时可以认定有理由相信。"
     scopeNote := "输入是外部认定事实；可以认定保留裁量。"
     externalFacts := ["外观、行为时认知与过失须外部认定。"] },
   fun f => f.appearance.and (f.ignorance.and f.noFault)⟩

@[legal_model, legal_non_action] inductive BurdenParty where
  | actor | counterparty | principal
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive ProofObject where
  | counterpartyKnewOrShouldHaveKnownUnauthorized
  | appearanceOfAuthority
  | failureOfIgnoranceAndNoFaultCondition
  deriving DecidableEq, Repr

@[legal_model] structure Burden where
  party : BurdenParty
  object : ProofObject
  applies : FactStatus

@[legal_model] def burden27 : LegalModel (Facts → Burden) :=
  ⟨{ source := rule27.reading.source
     methods := [.literal]
     conclusion := "行为人就相对人知道或者应当知道无权代理承担举证责任。"
     scopeNote := "仅表示责任及其适用条件，证明结果另由rule27处理。"
     externalFacts := ["无权、未追认及请求须外部认定。"] },
   fun f => ⟨.actor, .counterpartyKnewOrShouldHaveKnownUnauthorized,
     f.unauthorized.and (f.unratified.and f.claim)⟩⟩

@[legal_model] def burden28 : LegalModel (Facts → Burden × Burden) :=
  ⟨{ source := { provision := ⟨(.registered "civil_code_general_interp"), "2021-12-30", .ordinary 28, "2"⟩
                 quotation := "因是否构成表见代理发生争议的，相对人应当就无权代理符合前款第一项规定的条件承担举证责任；被代理人应当就相对人不符合前款第二项规定的条件承担举证责任。" }
     methods := [.literal]
     conclusion := "相对人证明外观，被代理人证明相对人不符合第二项。"
     scopeNote := "两项责任并列；证明标准和证明不能效果由法律适用判断。"
     externalFacts := ["是否因表见代理发生争议。"] },
   fun f => (⟨.counterparty, .appearanceOfAuthority, f.dispute⟩,
     ⟨.principal, .failureOfIgnoranceAndNoFaultCondition, f.dispute⟩)⟩

@[legal_model] def combined : LegalModel (Facts → (FactStatus × FactStatus) × FactStatus × (Burden × Burden)) :=
  ⟨{ source := rule27.reading.source
     methods := [.literal]
     conclusion := "并列呈现第27条处理路径、第28条可认定条件与举证责任。"
     scopeNote := "不预断路径的交汇、顺序或实体救济。"
     supporting := [{ source := rule28.reading.source, role := .relatedProvision, scopeNote := "第28条第1款。" },
       { source := burden28.reading.source, role := .relatedProvision, scopeNote := "第28条第2款。" }]
     externalFacts := ["证据及案件事实须外部认定。"] },
   fun f => (rule27.expected f, rule28.expected f, burden28.expected f)⟩

@[legal_model] def parties27 : LegalModel (List BurdenParty) :=
  ⟨{ source := rule27.reading.source
     methods := [.literal]
     conclusion := "列出本款举证责任中的对应主体或证明对象。"
     scopeNote := "只表示本款所列范围，不判断事实或证明结果。" },
   [.actor]⟩

@[legal_model] def parties27Mapping : LegalModel.EnumerationMapping parties27 :=
  { entries := [("行为人", [.actor])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def parties28 : LegalModel (List BurdenParty) :=
  ⟨{ source := burden28.reading.source
     methods := [.literal]
     conclusion := "列出本款举证责任中的对应主体或证明对象。"
     scopeNote := "只表示本款所列范围，不判断事实或证明结果。" },
   [.counterparty, .principal]⟩

@[legal_model] def parties28Mapping : LegalModel.EnumerationMapping parties28 :=
  { entries := [("相对人", [.counterparty]), ("被代理人", [.principal])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def objects27 : LegalModel (List ProofObject) :=
  ⟨{ source := rule27.reading.source
     methods := [.literal]
     conclusion := "列出本款举证责任中的对应主体或证明对象。"
     scopeNote := "只表示本款所列范围，不判断事实或证明结果。" },
   [.counterpartyKnewOrShouldHaveKnownUnauthorized]⟩

@[legal_model] def objects27Mapping : LegalModel.EnumerationMapping objects27 :=
  { entries := [("相对人知道或者应当知道行为人无权代理", [.counterpartyKnewOrShouldHaveKnownUnauthorized])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def objects28 : LegalModel (List ProofObject) :=
  ⟨{ source := burden28.reading.source
     methods := [.literal]
     conclusion := "列出本款举证责任中的对应主体或证明对象。"
     scopeNote := "只表示本款所列范围，不判断事实或证明结果。" },
   [.appearanceOfAuthority, .failureOfIgnoranceAndNoFaultCondition]⟩

@[legal_model] def objects28Mapping : LegalModel.EnumerationMapping objects28 :=
  { entries := [("无权代理符合前款第一项规定的条件", [.appearanceOfAuthority]), ("相对人不符合前款第二项规定的条件", [.failureOfIgnoranceAndNoFaultCondition])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 明列范围与实际举证责任的主体、证明对象一致。 -/
theorem burden_enumerations (f : Facts) :
    parties27.expected = [(burden27.expected f).party] ∧
    parties28.expected = [(burden28.expected f).1.party, (burden28.expected f).2.party] ∧
    objects27.expected = [(burden27.expected f).object] ∧
    objects28.expected = [(burden28.expected f).1.object, (burden28.expected f).2.object] := by
  simp [parties27, parties28, objects27, objects28, burden27, burden28]

theorem combined_established (f : Facts) :
    ((combined.expected f).1.1 = .established ↔ f.unauthorized = .established ∧ f.unratified = .established ∧ f.claim = .established ∧ f.proofKnowledge = .negated) ∧
    ((combined.expected f).1.2 = .established ↔ f.unauthorized = .established ∧ f.unratified = .established ∧ f.claim = .established ∧ f.proofKnowledge = .established) ∧
    ((combined.expected f).2.1 = .established ↔ f.appearance = .established ∧ f.ignorance = .established ∧ f.noFault = .established) ∧
    ((combined.expected f).2.2.1.applies = .established ↔ f.dispute = .established) ∧
    ((combined.expected f).2.2.2.applies = .established ↔ f.dispute = .established) := by
  simp only [combined, rule27, rule28, burden28, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, and_assoc, iff_self, true_and]

theorem combined_negated (f : Facts) :
    ((combined.expected f).1.1 = .negated ↔ f.unauthorized = .negated ∨ f.unratified = .negated ∨ f.claim = .negated ∨ f.proofKnowledge = .established) ∧
    ((combined.expected f).1.2 = .negated ↔ f.unauthorized = .negated ∨ f.unratified = .negated ∨ f.claim = .negated ∨ f.proofKnowledge = .negated) ∧
    ((combined.expected f).2.1 = .negated ↔ f.appearance = .negated ∨ f.ignorance = .negated ∨ f.noFault = .negated) ∧
    ((combined.expected f).2.2.1.applies = .negated ↔ f.dispute = .negated) ∧
    ((combined.expected f).2.2.2.applies = .negated ↔ f.dispute = .negated) := by
  simp only [combined, rule27, rule28, burden28, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, or_assoc, iff_self, true_and]

theorem burden_assignment (f : Facts) :
    (burden27.expected f).party = .actor ∧
    (burden27.expected f).object = .counterpartyKnewOrShouldHaveKnownUnauthorized ∧
    ((burden27.expected f).applies = .established ↔
      f.unauthorized = .established ∧ f.unratified = .established ∧ f.claim = .established) ∧
    (burden28.expected f).1.party = .counterparty ∧
    (burden28.expected f).1.object = .appearanceOfAuthority ∧
    (burden28.expected f).2.party = .principal ∧
    (burden28.expected f).2.object = .failureOfIgnoranceAndNoFaultCondition := by
  simp [burden27, burden28, FactStatus.and_eq_established_iff]

@[legal_auxiliary "事实三态的通用分类，不引入法律判断"]
theorem pending_iff (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by
  cases x <;> decide

example : rule27.expected ⟨.established, .established, .established, .undetermined, .established, .established, .established, .established⟩ = (.undetermined, .undetermined) := by decide
example : rule27.expected ⟨.established, .established, .established, .negated, .established, .established, .established, .established⟩ = (.established, .negated) := by decide
example : rule28.expected ⟨.established, .established, .established, .undetermined, .established, .negated, .undetermined, .established⟩ = .negated := by decide

theorem exact_sources :
    rule27.reading.source.provision.law = (.registered "civil_code_general_interp") ∧
    rule27.reading.source.provision.edition = "2021-12-30" ∧
    rule27.reading.source.provision.article = .ordinary 27 ∧
    rule27.reading.source.provision.paragraph = "1" ∧
    rule27.reading.source.quotation = "无权代理行为未被追认，相对人请求行为人履行债务或者赔偿损失的，由行为人就相对人知道或者应当知道行为人无权代理承担举证责任。行为人不能证明的，人民法院依法支持相对人的相应诉讼请求；行为人能够证明的，人民法院应当按照各自的过错认定行为人与相对人的责任。" ∧
    rule28.reading.source.provision.law = (.registered "civil_code_general_interp") ∧
    rule28.reading.source.provision.edition = "2021-12-30" ∧
    rule28.reading.source.provision.article = .ordinary 28 ∧
    rule28.reading.source.provision.paragraph = "1" ∧
    rule28.reading.source.quotation = "同时符合下列条件的，人民法院可以认定为民法典第一百七十二条规定的相对人有理由相信行为人有代理权：\n（一）存在代理权的外观；\n（二）相对人不知道行为人行为时没有代理权，且无过失。" ∧
    burden28.reading.source.provision.law = (.registered "civil_code_general_interp") ∧
    burden28.reading.source.provision.edition = "2021-12-30" ∧
    burden28.reading.source.provision.article = .ordinary 28 ∧
    burden28.reading.source.provision.paragraph = "2" ∧
    burden28.reading.source.quotation = "因是否构成表见代理发生争议的，相对人应当就无权代理符合前款第一项规定的条件承担举证责任；被代理人应当就相对人不符合前款第二项规定的条件承担举证责任。" := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 第28条第1款的三段以两个换行字符分隔，不含字面反斜杠。 -/
theorem quotation28_line_breaks :
    (rule28.reading.source.quotation.toList.filter (· == Char.ofNat 10)).length = 2 ∧
    (rule28.reading.source.quotation.toList.filter (· == Char.ofNat 92)).length = 0 := by
  decide +kernel

example : rule27.reading.source.provision.article ≠ .ordinary 28 ∧
    burden28.reading.source.provision.paragraph ≠ "1" := by decide

end CnLaw.Semantics.CivilCommercial.GeneralProvisions.AgencyBurden
