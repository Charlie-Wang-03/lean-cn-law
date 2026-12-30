import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
namespace CnLaw.Semantics.Contracts.GuaranteeLimitationStart
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] structure Facts where
  generalGuarantee : FactStatus
  effectiveInstrument : FactStatus
  lawfulApplication : FactStatus
  qualifyingRuling : FactStatus
  served : FactStatus
  serviceDate : Option Ymd
  yearElapsed : FactStatus
  noRulingWithinYear : FactStatus
  guarantorProvesProperty : FactStatus
  receiptDate : Option Ymd
  timelyAction : FactStatus
  provisoCircumstance : FactStatus
  creditorProves : FactStatus
  awareness : FactStatus
  awarenessDate : Option Ymd

@[legal_model, legal_non_action] inductive Result where
  | excluded | pending | date (day : Ymd)
  deriving DecidableEq, Repr

attribute [legal_auxiliary "计算结果状态，并非法条列举"]
  Result.excluded Result.pending Result.date

@[legal_auxiliary "将资格与有效日期合成为候选结果"]
def resolve (s : FactStatus) (d : Option Ymd) : Result :=
  match s with
  | .negated => .excluded
  | .undetermined => .pending
  | .established => match d with
    | none => .pending
    | some day => if day.valid then .date day else .pending

@[legal_auxiliary "执行程序共同前提"]
def scope (f : Facts) : FactStatus :=
  f.generalGuarantee.and (f.effectiveInstrument.and f.lawfulApplication)

@[legal_model] def rulingRule : LegalModel (Facts → Result) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 28, "1.1"⟩
                 quotation := "（一）人民法院作出终结本次执行程序裁定，或者依照民事诉讼法第二百五十七条第三项、第五项的规定作出终结执行裁定的，自裁定送达债权人之日起开始计算；" }
     methods := [.literal]
     conclusion := "指定裁定送达债权人之日。"
     scopeNote := "历史民诉条号与事实由外部核定。"
     externalFacts := ["执行前提、指定裁定及送达日期。"] },
   fun f => resolve ((scope f).and (f.qualifyingRuling.and f.served)) f.serviceDate⟩

@[legal_model] def yearRule : LegalModel (Facts → Result) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 28, "1.2"⟩
                 quotation := "（二）人民法院自收到申请执行书之日起一年内未作出前项裁定的，自人民法院收到申请执行书满一年之日起开始计算，但是保证人有证据证明债务人仍有财产可供执行的除外。" }
     methods := [.literal]
     conclusion := "一年内未作指定裁定且不满足证明例外时的周年日。"
     scopeNote := "闰日及节假日的法律适用待复核。"
     externalFacts := ["法定一年是否已经届满、一年内未作指定裁定与保证人证明财产可供执行。"] },
   fun f => resolve ((scope f).and (f.yearElapsed.and (f.noRulingWithinYear.and f.guarantorProvesProperty.not)))
     (f.receiptDate.bind (fun d => d.addYearsClamped? 1))⟩

@[legal_model] def provisoRule : LegalModel (Facts → Result) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 28, "2"⟩
                 quotation := "一般保证的债权人在保证期间届满前对债务人提起诉讼或者申请仲裁，债权人举证证明存在民法典第六百八十七条第二款但书规定情形的，保证债务的诉讼时效自债权人知道或者应当知道该情形之日起开始计算。" }
     methods := [.literal]
     conclusion := "符合及时起诉或仲裁及举证等要件时，候选日为知道或应当知道日。"
     scopeNote := "事实、举证和知悉分别认定。"
     externalFacts := ["保证性质、及时起诉或仲裁、但书情形、证明及知道或应知日期。"] },
   fun f => resolve (f.generalGuarantee.and (f.timelyAction.and
     (f.provisoCircumstance.and (f.creditorProves.and f.awareness)))) f.awarenessDate⟩

@[legal_model] def combined : LegalModel (Facts → Result × Result × Result) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 28, "1"⟩,
                   quotation := "一般保证中，债权人依据生效法律文书对债务人的财产依法申请强制执行，保证债务诉讼时效的起算时间按照下列规则确定：" }
     methods := [.literal]
     conclusion := "并列输出送达、周年与但书路径。"
     scopeNote := "不决定竞合、胜诉或时效届满。"
     supporting := [{ source := rulingRule.reading.source, role := .relatedProvision, scopeNote := "裁定送达规则。" },
       { source := yearRule.reading.source, role := .relatedProvision, scopeNote := "一年规则。" },
       { source := provisoRule.reading.source, role := .relatedProvision, scopeNote := "但书规则。" }]
     externalFacts := ["各路径事实分别核定。"] },
   fun f => (rulingRule.expected f, yearRule.expected f, provisoRule.expected f)⟩

theorem ruling_spec (f : Facts) : (combined.expected f).1 =
    resolve ((f.generalGuarantee.and (f.effectiveInstrument.and f.lawfulApplication)).and
      (f.qualifyingRuling.and f.served)) f.serviceDate := by rfl

theorem year_spec (f : Facts) : (combined.expected f).2.1 =
    resolve ((f.generalGuarantee.and (f.effectiveInstrument.and f.lawfulApplication)).and
      (f.yearElapsed.and (f.noRulingWithinYear.and f.guarantorProvesProperty.not)))
      (f.receiptDate.bind (fun d => d.addYearsClamped? 1)) := by rfl

theorem proviso_spec (f : Facts) : (combined.expected f).2.2 =
    resolve (f.generalGuarantee.and (f.timelyAction.and
      (f.provisoCircumstance.and (f.creditorProves.and f.awareness)))) f.awarenessDate := by rfl

@[legal_auxiliary "三态合取的否定条件"]
theorem and_neg_iff (a b : FactStatus) : a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide
@[legal_auxiliary "三态合取的成立条件"]
theorem and_yes_iff (a b : FactStatus) : a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide
@[legal_auxiliary "三态否定的条件"]
theorem not_neg_iff (a : FactStatus) : a.not = .negated ↔ a = .established := by cases a <;> decide
@[legal_auxiliary "三态否定的成立条件"]
theorem not_yes_iff (a : FactStatus) : a.not = .established ↔ a = .negated := by cases a <;> decide
@[legal_auxiliary "结果容器的排除条件"]
theorem resolve_excluded_iff (s : FactStatus) (d : Option Ymd) : resolve s d = .excluded ↔ s = .negated := by
  cases s <;> cases d <;> simp [resolve] <;> split <;> simp_all
@[legal_auxiliary "结果容器的日期条件"]
theorem resolve_date_iff (s : FactStatus) (d : Option Ymd) (day : Ymd) : resolve s d = .date day ↔ s = .established ∧ d = some day ∧ day.valid = true := by
  cases s <;> cases d <;> simp [resolve] <;> split <;> simp_all
  all_goals intro h; subst day; assumption
@[legal_auxiliary "结果容器的待核条件"]
theorem resolve_pending_iff (s : FactStatus) (d : Option Ymd) : resolve s d = .pending ↔ s ≠ .negated ∧ ¬ (s = .established ∧ ∃ day, d = some day ∧ day.valid = true) := by
  cases s <;> cases d <;> simp [resolve] <;> split <;> simp_all

theorem ruling_outcomes (f : Facts) (day : Ymd) :
    ((combined.expected f).1 = .excluded ↔ (f.generalGuarantee = .negated ∨ f.effectiveInstrument = .negated ∨ f.lawfulApplication = .negated ∨ f.qualifyingRuling = .negated ∨ f.served = .negated)) ∧
    ((combined.expected f).1 = .date day ↔ ((f.generalGuarantee = .established ∧ f.effectiveInstrument = .established ∧ f.lawfulApplication = .established ∧ f.qualifyingRuling = .established ∧ f.served = .established) ∧ f.serviceDate = some day ∧ day.valid = true)) ∧
    ((combined.expected f).1 = .pending ↔ (¬ (f.generalGuarantee = .negated ∨ f.effectiveInstrument = .negated ∨ f.lawfulApplication = .negated ∨ f.qualifyingRuling = .negated ∨ f.served = .negated) ∧ ¬ ((f.generalGuarantee = .established ∧ f.effectiveInstrument = .established ∧ f.lawfulApplication = .established ∧ f.qualifyingRuling = .established ∧ f.served = .established) ∧ ∃ d, f.serviceDate = some d ∧ d.valid = true))) := by
  simp [combined, rulingRule, yearRule, provisoRule, scope, resolve_excluded_iff, resolve_date_iff, resolve_pending_iff, and_neg_iff, and_yes_iff, and_assoc, or_assoc]

theorem year_outcomes (f : Facts) (day : Ymd) :
    ((combined.expected f).2.1 = .excluded ↔ (f.generalGuarantee = .negated ∨ f.effectiveInstrument = .negated ∨ f.lawfulApplication = .negated ∨ f.yearElapsed = .negated ∨ f.noRulingWithinYear = .negated ∨ f.guarantorProvesProperty = .established)) ∧
    ((combined.expected f).2.1 = .date day ↔ ((f.generalGuarantee = .established ∧ f.effectiveInstrument = .established ∧ f.lawfulApplication = .established ∧ f.yearElapsed = .established ∧ f.noRulingWithinYear = .established ∧ f.guarantorProvesProperty = .negated) ∧ (f.receiptDate.bind (fun d => d.addYearsClamped? 1)) = some day ∧ day.valid = true)) ∧
    ((combined.expected f).2.1 = .pending ↔ (¬ (f.generalGuarantee = .negated ∨ f.effectiveInstrument = .negated ∨ f.lawfulApplication = .negated ∨ f.yearElapsed = .negated ∨ f.noRulingWithinYear = .negated ∨ f.guarantorProvesProperty = .established) ∧ ¬ ((f.generalGuarantee = .established ∧ f.effectiveInstrument = .established ∧ f.lawfulApplication = .established ∧ f.yearElapsed = .established ∧ f.noRulingWithinYear = .established ∧ f.guarantorProvesProperty = .negated) ∧ ∃ d, (f.receiptDate.bind (fun d => d.addYearsClamped? 1)) = some d ∧ d.valid = true))) := by
  simp [combined, rulingRule, yearRule, provisoRule, scope, resolve_excluded_iff, resolve_date_iff, resolve_pending_iff, and_neg_iff, and_yes_iff, not_neg_iff, not_yes_iff, and_assoc, or_assoc]

theorem proviso_outcomes (f : Facts) (day : Ymd) :
    ((combined.expected f).2.2 = .excluded ↔ (f.generalGuarantee = .negated ∨ f.timelyAction = .negated ∨ f.provisoCircumstance = .negated ∨ f.creditorProves = .negated ∨ f.awareness = .negated)) ∧
    ((combined.expected f).2.2 = .date day ↔ ((f.generalGuarantee = .established ∧ f.timelyAction = .established ∧ f.provisoCircumstance = .established ∧ f.creditorProves = .established ∧ f.awareness = .established) ∧ f.awarenessDate = some day ∧ day.valid = true)) ∧
    ((combined.expected f).2.2 = .pending ↔ (¬ (f.generalGuarantee = .negated ∨ f.timelyAction = .negated ∨ f.provisoCircumstance = .negated ∨ f.creditorProves = .negated ∨ f.awareness = .negated) ∧ ¬ ((f.generalGuarantee = .established ∧ f.timelyAction = .established ∧ f.provisoCircumstance = .established ∧ f.creditorProves = .established ∧ f.awareness = .established) ∧ ∃ d, f.awarenessDate = some d ∧ d.valid = true))) := by
  simp [combined, rulingRule, yearRule, provisoRule, scope, resolve_excluded_iff, resolve_date_iff, resolve_pending_iff, and_neg_iff, and_yes_iff, and_assoc]

theorem combined_source_locked : combined.reading.source =
  ⟨⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 28, "1"⟩,
   "一般保证中，债权人依据生效法律文书对债务人的财产依法申请强制执行，保证债务诉讼时效的起算时间按照下列规则确定："⟩ := by rfl

theorem rulingRule_source_locked : rulingRule.reading.source =
  ⟨⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 28, "1.1"⟩,
   "（一）人民法院作出终结本次执行程序裁定，或者依照民事诉讼法第二百五十七条第三项、第五项的规定作出终结执行裁定的，自裁定送达债权人之日起开始计算；"⟩ := by rfl

theorem yearRule_source_locked : yearRule.reading.source =
  ⟨⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 28, "1.2"⟩,
   "（二）人民法院自收到申请执行书之日起一年内未作出前项裁定的，自人民法院收到申请执行书满一年之日起开始计算，但是保证人有证据证明债务人仍有财产可供执行的除外。"⟩ := by rfl

theorem provisoRule_source_locked : provisoRule.reading.source =
  ⟨⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 28, "2"⟩,
   "一般保证的债权人在保证期间届满前对债务人提起诉讼或者申请仲裁，债权人举证证明存在民法典第六百八十七条第二款但书规定情形的，保证债务的诉讼时效自债权人知道或者应当知道该情形之日起开始计算。"⟩ := by rfl

theorem combined_source_order : combined.reading.supporting.map (fun s => s.source) =
  [rulingRule.reading.source, yearRule.reading.source, provisoRule.reading.source] := by rfl

@[legal_auxiliary "结果容器的穷尽性，独立于具体法律判断"]
theorem resolve_classification (s : FactStatus) (d : Option Ymd) :
    resolve s d = .excluded ∨ resolve s d = .pending ∨ ∃ day, resolve s d = .date day := by
  cases h : resolve s d with
  | excluded => exact Or.inl rfl
  | pending => exact Or.inr (Or.inl rfl)
  | date day => exact Or.inr (Or.inr ⟨day, rfl⟩)

example : resolve .established (some ⟨2025, 6, 10⟩) = .date ⟨2025, 6, 10⟩ := by decide
example : resolve .undetermined (some ⟨2025, 6, 10⟩) = .pending := by decide
example : resolve .established (some ⟨2025, 13, 10⟩) = .pending := by decide
example : yearRule.expected ⟨.established, .established, .established, .negated,
  .negated, none, .established, .established, .established, some ⟨2024, 1, 1⟩,
  .negated, .negated, .negated, .negated, none⟩ = .excluded := by decide
example : yearRule.expected ⟨.established, .established, .established, .negated,
  .negated, none, .established, .established, .undetermined, some ⟨2024, 1, 1⟩,
  .negated, .negated, .negated, .negated, none⟩ = .pending := by decide
example : provisoRule.expected ⟨.established, .undetermined, .undetermined, .undetermined,
  .undetermined, none, .undetermined, .undetermined, .undetermined, none, .established, .established,
  .established, .established, some ⟨2025, 9, 1⟩⟩ = .date ⟨2025, 9, 1⟩ := by decide

-- Calendar arithmetic is distinct from the externally determined legal expiry.
example : (⟨2024, 2, 29⟩ : Ymd).addYearsClamped? 1 = some ⟨2025, 2, 28⟩ := by decide
example : (⟨2023, 2, 29⟩ : Ymd).addYearsClamped? 1 = none := by decide
example : (⟨2024, 1, 1⟩ : Ymd).addYearsClamped? 1 = some ⟨2025, 1, 1⟩ := by decide
example : yearRule.expected ⟨.established, .established, .established, .negated,
  .negated, none, .undetermined, .established, .negated, some ⟨2024, 1, 1⟩,
  .negated, .negated, .negated, .negated, none⟩ = .pending := by decide
example : yearRule.expected ⟨.established, .established, .established, .negated,
  .negated, none, .negated, .established, .negated, some ⟨2024, 1, 1⟩,
  .negated, .negated, .negated, .negated, none⟩ = .excluded := by decide

end CnLaw.Semantics.Contracts.GuaranteeLimitationStart
