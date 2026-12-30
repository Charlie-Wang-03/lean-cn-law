import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2009〕1号，依照法释〔2020〕18号修正，自2021-01-01施行的版本。 -/
namespace CnLaw.Semantics.Maritime.BillOfLadingDelivery
open CnLaw CnLaw.Organization

@[legal_model] structure AuthorityFacts where
  arrived : FactStatus
  statedPortLawRequires : FactStatus
  deliveredToCustomsOrPortAuthority : FactStatus

@[legal_model] structure DisposalFacts where
  arrived : FactStatus
  statutoryPeriodExpired : FactStatus
  noCustomsDeclaration : FactStatus
  customsExtracted : FactStatus
  lawfulSale : FactStatus
  carrierLien : FactStatus
  courtLawfullyOrderedAuction : FactStatus
  carrierClaimsRelease : FactStatus

@[legal_model] structure MultipleFacts where
  multipleOriginalsIssued : FactStatus
  deliveryToFirstPresenter : FactStatus
  otherHolderSameOriginal : FactStatus
  claimForDeliveryWithoutOriginal : FactStatus

@[legal_model] def authorityRule : LegalModel (AuthorityFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "original_bill_delivery_interpretation" "最高人民法院关于审理无正本提单交付货物案件适用法律若干问题的规定", "2021-01-01", .ordinary 7, "1"⟩
                 quotation := "承运人依照提单载明的卸货港所在地法律规定，必须将承运到港的货物交付给当地海关或者港口当局的，不承担无正本提单交付货物的民事责任。" }
     methods := [.literal]
     conclusion := "对该依法强制向指定当局交付的行为，不承担无正本提单交付货物的民事责任。"
     scopeNote := "不判断后续放行行为或其他责任；当地法及实际交付由外部查明。"
     externalFacts := ["提单载明的卸货港所在地法律强制交付及实际向海关或港口当局交付。"] },
    fun f => f.arrived.and (f.statedPortLawRequires.and f.deliveredToCustomsOrPortAuthority)⟩

@[legal_model] def disposalRule : LegalModel (DisposalFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "original_bill_delivery_interpretation" "最高人民法院关于审理无正本提单交付货物案件适用法律若干问题的规定", "2021-01-01", .ordinary 8, "1"⟩
                 quotation := "承运到港的货物超过法律规定期限无人向海关申报，被海关提取并依法变卖处理，或者法院依法裁定拍卖承运人留置的货物，承运人主张免除交付货物责任的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "满足海关依法变卖或法院依法裁定拍卖留置货物之一且承运人主张时，支持免除交付货物责任。"
     scopeNote := "法院裁定拍卖分支不另加拍卖成交条件；不判其他责任。"
     externalFacts := ["到港、法定期限、申报、海关提取及依法变卖、留置、法院裁定和承运人主张。"] },
    fun f => ((f.arrived.and (f.statutoryPeriodExpired.and (f.noCustomsDeclaration.and
       (f.customsExtracted.and f.lawfulSale)))).or (f.carrierLien.and f.courtLawfullyOrderedAuction)).and f.carrierClaimsRelease⟩

@[legal_model] def multipleRule : LegalModel (MultipleFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "original_bill_delivery_interpretation" "最高人民法院关于审理无正本提单交付货物案件适用法律若干问题的规定", "2021-01-01", .ordinary 10, "1"⟩
                 quotation := "承运人签发一式数份正本提单，向最先提交正本提单的人交付货物后，其他持有相同正本提单的人要求承运人承担无正本提单交付货物民事责任的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "不支持其他相同正本持有人要求承运人承担无正本提单交付货物民事责任的请求。"
     scopeNote := "不判断其他请求或正本真实性及持有人资格；先后次序与交付须另查明。"
     externalFacts := ["一式数份正本、最先提交人及向其交付、其他相同正本持有人及特定请求。"] },
    fun f => f.multipleOriginalsIssued.and (f.deliveryToFirstPresenter.and
       (f.otherHolderSameOriginal.and f.claimForDeliveryWithoutOriginal))⟩

@[legal_model] def combined : LegalModel (AuthorityFacts → DisposalFacts → MultipleFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := authorityRule.reading.source
     methods := [.literal]
     conclusion := "依次输出强制交当局的无单交付免责、依法处置后的交付责任免除请求支持、及其他正本持有人无单交付责任请求不予支持。"
     scopeNote := "分别判断不同责任与请求，不假定三组事实属于同一案件。"
     supporting := [{ source := disposalRule.reading.source, role := .relatedProvision, scopeNote := "第八条完整规定依法处置后的交付责任。" },
                    { source := multipleRule.reading.source, role := .relatedProvision, scopeNote := "第十条完整规定数份正本交付后的特定请求。" }]
     externalFacts := ["各规则输入的事实均须独立查明。"] },
    fun a d m => (authorityRule.expected a, disposalRule.expected d, multipleRule.expected m)⟩

theorem combined_established (a : AuthorityFacts) (d : DisposalFacts) (m : MultipleFacts) :
  ((combined.expected a d m).1 = .established ↔ a.arrived = .established ∧ a.statedPortLawRequires = .established ∧ a.deliveredToCustomsOrPortAuthority = .established) ∧
  ((combined.expected a d m).2.1 = .established ↔ ((d.arrived = .established ∧ d.statutoryPeriodExpired = .established ∧ d.noCustomsDeclaration = .established ∧ d.customsExtracted = .established ∧ d.lawfulSale = .established) ∨ (d.carrierLien = .established ∧ d.courtLawfullyOrderedAuction = .established)) ∧ d.carrierClaimsRelease = .established) ∧
  ((combined.expected a d m).2.2 = .established ↔ m.multipleOriginalsIssued = .established ∧ m.deliveryToFirstPresenter = .established ∧ m.otherHolderSameOriginal = .established ∧ m.claimForDeliveryWithoutOriginal = .established) := by
  simp only [combined, authorityRule, disposalRule, multipleRule, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, iff_self, true_and]

theorem combined_negated (a : AuthorityFacts) (d : DisposalFacts) (m : MultipleFacts) :
  ((combined.expected a d m).1 = .negated ↔ a.arrived = .negated ∨ a.statedPortLawRequires = .negated ∨ a.deliveredToCustomsOrPortAuthority = .negated) ∧
  ((combined.expected a d m).2.1 = .negated ↔ ((d.arrived = .negated ∨ d.statutoryPeriodExpired = .negated ∨ d.noCustomsDeclaration = .negated ∨ d.customsExtracted = .negated ∨ d.lawfulSale = .negated) ∧ (d.carrierLien = .negated ∨ d.courtLawfullyOrderedAuction = .negated)) ∨ d.carrierClaimsRelease = .negated) ∧
  ((combined.expected a d m).2.2 = .negated ↔ m.multipleOriginalsIssued = .negated ∨ m.deliveryToFirstPresenter = .negated ∨ m.otherHolderSameOriginal = .negated ∨ m.claimForDeliveryWithoutOriginal = .negated) := by
  simp only [combined, authorityRule, disposalRule, multipleRule, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, iff_self, true_and]

theorem combined_pending (a : AuthorityFacts) (d : DisposalFacts) (m : MultipleFacts) :
  ((combined.expected a d m).1 = .undetermined ↔ (combined.expected a d m).1 ≠ .established ∧ (combined.expected a d m).1 ≠ .negated) ∧
  ((combined.expected a d m).2.1 = .undetermined ↔ (combined.expected a d m).2.1 ≠ .established ∧ (combined.expected a d m).2.1 ≠ .negated) ∧
  ((combined.expected a d m).2.2 = .undetermined ↔ (combined.expected a d m).2.2 ≠ .established ∧ (combined.expected a d m).2.2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _⟩

theorem pending_port_law : authorityRule.expected ⟨.established, .undetermined, .established⟩ = .undetermined := by decide
theorem permission_is_not_compulsion : authorityRule.expected ⟨.established, .negated, .established⟩ = .negated := by decide
theorem sale_pending : disposalRule.expected ⟨.established, .established, .established, .established, .undetermined, .negated, .negated, .established⟩ = .undetermined := by decide
theorem order_suffices : disposalRule.expected ⟨.undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .established, .established, .established⟩ = .established := by decide
theorem no_delivery_to_first : multipleRule.expected ⟨.established, .negated, .established, .established⟩ = .negated := by decide
theorem first_presenter_pending : multipleRule.expected ⟨.established, .undetermined, .established, .established⟩ = .undetermined := by decide

theorem source_locations :
    authorityRule.reading.source.provision.law = .pending "original_bill_delivery_interpretation" "最高人民法院关于审理无正本提单交付货物案件适用法律若干问题的规定" ∧
    disposalRule.reading.source.provision.law = authorityRule.reading.source.provision.law ∧
    multipleRule.reading.source.provision.law = authorityRule.reading.source.provision.law ∧
    authorityRule.reading.source.provision.edition = "2021-01-01" ∧
    disposalRule.reading.source.provision.edition = "2021-01-01" ∧
    multipleRule.reading.source.provision.edition = "2021-01-01" ∧
    authorityRule.reading.source.provision.article = .ordinary 7 ∧
    disposalRule.reading.source.provision.article = .ordinary 8 ∧
    multipleRule.reading.source.provision.article = .ordinary 10 ∧
    authorityRule.reading.source.provision.paragraph = "1" ∧
    disposalRule.reading.source.provision.paragraph = "1" ∧
    multipleRule.reading.source.provision.paragraph = "1" := by decide

theorem source_mismatch :
    authorityRule.reading.source.provision.article ≠ .ordinary 8 ∧
    disposalRule.reading.source.provision.article ≠ .ordinary 7 ∧
    disposalRule.reading.source.provision.article ≠ .ordinary 9 ∧
    multipleRule.reading.source.provision.article ≠ .ordinary 9 ∧
    multipleRule.reading.source.provision.article ≠ .ordinary 11 ∧
    authorityRule.reading.source.provision.law ≠ .registered "cn_03_005" ∧
    disposalRule.reading.source.provision.law ≠ .registered "cn_03_005" ∧
    multipleRule.reading.source.provision.law ≠ .registered "cn_03_005" ∧
    authorityRule.reading.source.provision.edition ≠ "2009-03-05" ∧
    disposalRule.reading.source.provision.edition ≠ "2009-03-05" ∧
    multipleRule.reading.source.provision.edition ≠ "2009-03-05" ∧
    authorityRule.reading.source.provision.paragraph ≠ "2" ∧
    disposalRule.reading.source.provision.paragraph ≠ "2" ∧
    multipleRule.reading.source.provision.paragraph ≠ "2" := by decide

theorem source_quotations :
    authorityRule.reading.source.quotation = "承运人依照提单载明的卸货港所在地法律规定，必须将承运到港的货物交付给当地海关或者港口当局的，不承担无正本提单交付货物的民事责任。" ∧
    disposalRule.reading.source.quotation = "承运到港的货物超过法律规定期限无人向海关申报，被海关提取并依法变卖处理，或者法院依法裁定拍卖承运人留置的货物，承运人主张免除交付货物责任的，人民法院应予支持。" ∧
    multipleRule.reading.source.quotation = "承运人签发一式数份正本提单，向最先提交正本提单的人交付货物后，其他持有相同正本提单的人要求承运人承担无正本提单交付货物民事责任的，人民法院不予支持。" := ⟨rfl, rfl, rfl⟩

theorem combined_primary_source : combined.reading.source = authorityRule.reading.source := rfl

theorem combined_supporting_sources :
    combined.reading.supporting =
      [{ source := disposalRule.reading.source, role := .relatedProvision, scopeNote := "第八条完整规定依法处置后的交付责任。" },
       { source := multipleRule.reading.source, role := .relatedProvision, scopeNote := "第十条完整规定数份正本交付后的特定请求。" }] := rfl

end CnLaw.Semantics.Maritime.BillOfLadingDelivery
