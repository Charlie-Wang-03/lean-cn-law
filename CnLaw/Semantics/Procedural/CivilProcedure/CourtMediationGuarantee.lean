import CnLaw.Kernel.LegalModel.Attributes

/-! 法释〔2004〕12号，2020年第二次修正，自2021年1月1日起施行。 -/
namespace CnLaw.Semantics.CourtMediationGuarantee
open CnLaw CnLaw.Organization

@[legal_model] structure GuaranteeFacts where
  partyUndertaking : FactStatus
  outsiderConsent : FactStatus
  outsiderProvided : FactStatus
  guaranteeProvided : FactStatus
  civilCodeConditions : FactStatus

@[legal_model] def guarantee : LegalModel (GuaranteeFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "court_mediation_provisions" "最高人民法院关于人民法院民事调解工作若干问题的规定", "2020-12-23", .ordinary 9, "0"⟩
                 quotation := "调解协议约定一方提供担保或者案外人同意为当事人提供担保的，人民法院应当准许。\n案外人提供担保的，人民法院制作调解书应当列明担保人，并将调解书送交担保人。担保人不签收调解书的，不影响调解书生效。\n当事人或者案外人提供的担保符合民法典规定的条件时生效。" }
     methods := [.literal]
     conclusion := "准许约定或同意的担保；案外担保人列明并送交；担保符合民法典条件时生效。"
     scopeNote := "不从调解书生效推定担保生效；担保提供事实限当事人或案外人，其他条件另核。"
     externalFacts := ["协议约定、案外人同意和提供担保、民法典条件由外部核实。"] },
   fun f => (f.partyUndertaking.or f.outsiderConsent, f.outsiderProvided,
     f.guaranteeProvided.and f.civilCodeConditions)⟩

@[legal_model] structure ReceiptFacts where
  outsiderGuarantor : FactStatus
  party : FactStatus
  noRight : FactStatus
  noDuty : FactStatus
  refusal : FactStatus

@[legal_model] def receipt : LegalModel (ReceiptFacts → FactStatus × FactStatus) :=
  ⟨{ source := guarantee.reading.source.atPosition (.ordinary 9) "2" "案外人提供担保的，人民法院制作调解书应当列明担保人，并将调解书送交担保人。担保人不签收调解书的，不影响调解书生效。"
     methods := [.literal]
     conclusion := "担保人拒收及对调解书内容既无权又无义务的当事人拒收，分别不影响调解书效力。"
     scopeNote := "仅判断特定拒收是否落入例外，不判断调解书其他生效条件；其他主体拒收不自动导致无效。"
     supporting := [{ source := guarantee.reading.source.atPosition (.ordinary 12) "1" "对调解书的内容既不享有权利又不承担义务的当事人不签收调解书的，不影响调解书的效力。"
                      role := .relatedProvision, scopeNote := "第十二条是无权无义务当事人拒收的直接依据。" }]
     externalFacts := ["担保人身份、当事人对调解书的权利义务及不签收均独立核实。"] },
   fun f => (f.outsiderGuarantor.and f.refusal, f.party.and (f.noRight.and (f.noDuty.and f.refusal)))⟩

@[legal_model] structure EnforcementFacts where
  guaranteeCondition : FactStatus
  liabilityCondition : FactStatus
  application : FactStatus
  defaultingParty : FactStatus
  borneLiabilityUnderFirstParagraph : FactStatus
  oppositePartyRequestSameDelayLiability : FactStatus

@[legal_model] def enforcement : LegalModel (EnforcementFacts → FactStatus × FactStatus) :=
  ⟨{ source := guarantee.reading.source.atPosition (.ordinary 15) "0" "调解书确定的担保条款条件或者承担民事责任的条件成就时，当事人申请执行的，人民法院应当依法执行。\n不履行调解协议的当事人按照前款规定承担了调解书确定的民事责任后，对方当事人又要求其承担民事诉讼法第二百五十三条规定的迟延履行责任的，人民法院不予支持。"
     methods := [.literal]
     conclusion := "两种条件任一成就并申请时依法执行；已按前款承担调解书确定的民事责任后，特定迟延责任请求不予支持。"
     scopeNote := "条件须为调解书确定的条件；依法执行的具体方式及原条所引民诉法条号的现行对应另核。未满足本条前提不推出其他路径不存在。"
     externalFacts := ["两项条件、申请、不履行身份、依前款承担责任及对方请求由外部核实。"] },
   fun f => ((f.guaranteeCondition.or f.liabilityCondition).and f.application,
     f.defaultingParty.and (f.borneLiabilityUnderFirstParagraph.and f.oppositePartyRequestSameDelayLiability))⟩

@[legal_model] def combined : LegalModel (GuaranteeFacts → ReceiptFacts → EnforcementFacts →
    (FactStatus × FactStatus × FactStatus) × (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := guarantee.reading.source
     methods := [.literal]
     conclusion := "组合担保、拒收例外及条件成就执行与迟延责任请求处理。"
     scopeNote := "各输入为独立待核事实；组合不认定具体案件或其他执行路径。"
     supporting := [{ source := receipt.reading.source, role := .relatedProvision, scopeNote := "第九条第二款担保人拒收。" },
       { source := guarantee.reading.source.atPosition (.ordinary 12) "1" "对调解书的内容既不享有权利又不承担义务的当事人不签收调解书的，不影响调解书的效力。", role := .relatedProvision, scopeNote := "第十二条无权义务当事人拒收。" },
       { source := enforcement.reading.source, role := .relatedProvision, scopeNote := "第十五条两款执行和迟延责任请求。" }]
     externalFacts := ["担保、拒收和执行各自事实均须核实。"] },
   fun g r e => (guarantee.expected g, receipt.expected r, enforcement.expected e)⟩

 theorem combined_components (g : GuaranteeFacts) (r : ReceiptFacts) (e : EnforcementFacts) :
    ((combined.expected g r e).1.1 = .established ↔ g.partyUndertaking = .established ∨ g.outsiderConsent = .established) ∧
    ((combined.expected g r e).1.2.1 = .established ↔ g.outsiderProvided = .established) ∧
    ((combined.expected g r e).1.2.2 = .established ↔ g.guaranteeProvided = .established ∧ g.civilCodeConditions = .established) ∧
    ((combined.expected g r e).2.1.1 = .established ↔ r.outsiderGuarantor = .established ∧ r.refusal = .established) ∧
    ((combined.expected g r e).2.1.2 = .established ↔ r.party = .established ∧ r.noRight = .established ∧ r.noDuty = .established ∧ r.refusal = .established) ∧
    ((combined.expected g r e).2.2.1 = .established ↔ (e.guaranteeCondition = .established ∨ e.liabilityCondition = .established) ∧ e.application = .established) ∧
    ((combined.expected g r e).2.2.2 = .established ↔ e.defaultingParty = .established ∧ e.borneLiabilityUnderFirstParagraph = .established ∧ e.oppositePartyRequestSameDelayLiability = .established) := by
  simp [combined, guarantee, receipt, enforcement, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem combined_negated_components (g : GuaranteeFacts) (r : ReceiptFacts) (e : EnforcementFacts) :
    ((combined.expected g r e).1.1 = .negated ↔ g.partyUndertaking = .negated ∧ g.outsiderConsent = .negated) ∧
    ((combined.expected g r e).1.2.1 = .negated ↔ g.outsiderProvided = .negated) ∧
    ((combined.expected g r e).1.2.2 = .negated ↔ g.guaranteeProvided = .negated ∨ g.civilCodeConditions = .negated) ∧
    ((combined.expected g r e).2.1.1 = .negated ↔ r.outsiderGuarantor = .negated ∨ r.refusal = .negated) ∧
    ((combined.expected g r e).2.1.2 = .negated ↔ r.party = .negated ∨ r.noRight = .negated ∨ r.noDuty = .negated ∨ r.refusal = .negated) ∧
    ((combined.expected g r e).2.2.1 = .negated ↔ (e.guaranteeCondition = .negated ∧ e.liabilityCondition = .negated) ∨ e.application = .negated) ∧
    ((combined.expected g r e).2.2.2 = .negated ↔ e.defaultingParty = .negated ∨ e.borneLiabilityUnderFirstParagraph = .negated ∨ e.oppositePartyRequestSameDelayLiability = .negated) := by
  simp [combined, guarantee, receipt, enforcement, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

 theorem pending_guarantee : guarantee.expected ⟨.established, .negated, .negated, .established, .undetermined⟩ =
    (.established, .negated, .undetermined) := by decide
 theorem receipt_controls : receipt.expected ⟨.established, .established, .established, .negated, .established⟩ =
    (.established, .negated) := by decide
 theorem execution_controls : enforcement.expected ⟨.negated, .established, .established, .established, .undetermined, .established⟩ =
    (.established, .undetermined) := by decide

 theorem source_positions :
    guarantee.reading.source.provision.law = .pending "court_mediation_provisions" "最高人民法院关于人民法院民事调解工作若干问题的规定" ∧
    guarantee.reading.source.provision.edition = "2020-12-23" ∧
    guarantee.reading.source.provision.article = .ordinary 9 ∧ guarantee.reading.source.provision.paragraph = "0" ∧
    receipt.reading.source.provision.article = .ordinary 9 ∧ receipt.reading.source.provision.paragraph = "2" ∧
    enforcement.reading.source.provision.article = .ordinary 15 ∧ enforcement.reading.source.provision.paragraph = "0" := by decide
theorem source_text_exact :
    guarantee.reading.source.quotation = "调解协议约定一方提供担保或者案外人同意为当事人提供担保的，人民法院应当准许。\n案外人提供担保的，人民法院制作调解书应当列明担保人，并将调解书送交担保人。担保人不签收调解书的，不影响调解书生效。\n当事人或者案外人提供的担保符合民法典规定的条件时生效。" ∧
    receipt.reading.source.quotation = "案外人提供担保的，人民法院制作调解书应当列明担保人，并将调解书送交担保人。担保人不签收调解书的，不影响调解书生效。" ∧
    enforcement.reading.source.quotation = "调解书确定的担保条款条件或者承担民事责任的条件成就时，当事人申请执行的，人民法院应当依法执行。\n不履行调解协议的当事人按照前款规定承担了调解书确定的民事责任后，对方当事人又要求其承担民事诉讼法第二百五十三条规定的迟延履行责任的，人民法院不予支持。" := by
  exact ⟨rfl, rfl, rfl⟩

theorem article12_source :
    (combined.reading.supporting[1]'(by decide)).source =
      ⟨⟨.pending "court_mediation_provisions" "最高人民法院关于人民法院民事调解工作若干问题的规定", "2020-12-23", .ordinary 12, "1"⟩,
       "对调解书的内容既不享有权利又不承担义务的当事人不签收调解书的，不影响调解书的效力。"⟩ := by rfl

theorem support_alignment :
    (receipt.reading.supporting[0]'(by decide)).source =
      (combined.reading.supporting[1]'(by decide)).source ∧
    (combined.reading.supporting[0]'(by decide)).source = receipt.reading.source ∧
    (combined.reading.supporting[2]'(by decide)).source = enforcement.reading.source ∧
    receipt.reading.source.provision.law = guarantee.reading.source.provision.law ∧
    receipt.reading.source.provision.edition = guarantee.reading.source.provision.edition ∧
    enforcement.reading.source.provision.law = guarantee.reading.source.provision.law ∧
    enforcement.reading.source.provision.edition = guarantee.reading.source.provision.edition := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.CourtMediationGuarantee
