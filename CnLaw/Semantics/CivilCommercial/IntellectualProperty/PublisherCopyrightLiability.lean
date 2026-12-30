import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

namespace CnLaw.Semantics.PublisherCopyrightLiability
open CnLaw CnLaw.Organization

@[legal_model] structure CurrentFacts where
  infringement : FactStatus
  attentionFailed : FactStatus

@[legal_model] structure HistoricFacts where
  infringement : FactStatus
  attentionMet : FactStatus
  noEvidenceOfShouldKnow : FactStatus

@[legal_model] def current : LegalModel (CurrentFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "copyright_civil_interpretation" "最高人民法院关于审理著作权民事纠纷案件适用法律若干问题的解释", "2026-05-25", .ordinary 18, "1"⟩
                 quotation := "出版物侵害他人著作权的，出版者应当根据其过错、侵权程度及损害后果等承担民事责任。" }
     methods := [.literal]
     conclusion := "侵权时按过错、侵权程度及损害后果等确定民事责任；未尽合理注意依著作权法第52条承担民事责任；出版者对已尽注意负举证责任。"
     scopeNote := "不计算责任或赔偿，不将证明不能等同已认定未尽注意，注意义务列举不穷尽。"
     supporting := [
       { source := { provision := ⟨.pending "copyright_civil_interpretation" "最高人民法院关于审理著作权民事纠纷案件适用法律若干问题的解释", "2026-05-25", .ordinary 18, "2"⟩
                     quotation := "出版者对其出版行为的授权、稿件来源和署名、所编辑出版物的内容等未尽到合理注意义务的，依据著作权法第五十二条的规定，承担民事责任。" }, role := .relatedProvision, scopeNote := "第2款未尽注意的责任。" },
       { source := { provision := ⟨.pending "copyright_civil_interpretation" "最高人民法院关于审理著作权民事纠纷案件适用法律若干问题的解释", "2026-05-25", .ordinary 18, "3"⟩
                     quotation := "出版者应对其已尽合理注意义务承担举证责任。" }, role := .relatedProvision, scopeNote := "第3款举证责任。" }]
     externalFacts := ["侵权及是否未尽注意由外部认定；举证责任不预判证据结果。"] },
   fun f => (f.infringement, f.infringement.and f.attentionFailed, .established)⟩

@[legal_model] def historic : LegalModel (HistoricFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "copyright_civil_interpretation" "最高人民法院关于审理著作权民事纠纷案件适用法律若干问题的解释", "2002-10-12", .ordinary 20, "3"⟩
                 quotation := "出版者尽了合理注意义务，著作权人也无证据证明出版者应当知道其出版涉及侵权的，依据民法通则第一百一十七条第一款的规定，出版者承担停止侵权、返还其侵权所得利润的民事责任。" }
     methods := [.literal]
     conclusion := "旧版条件具备时分别给出停止侵权与返还侵权所得利润。"
     scopeNote := "仅为旧版文本的条件推演，不判断个案跨时适用；无证据证明不等同于应知事实不存在。"
     externalFacts := ["出版侵权、已尽注意及权利人无证据证明应知均由外部核定。"] },
   fun f => let trigger := f.infringement.and (f.attentionMet.and f.noEvidenceOfShouldKnow)
            (trigger, trigger)⟩

@[legal_model] def combined : LegalModel (CurrentFacts → HistoricFacts → (FactStatus × FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := current.reading.source
     methods := [.literal]
     conclusion := "分别输出现行责任裁量入口、未尽注意责任和举证责任，以及旧版停止和返利。"
     scopeNote := "不同版本分别输入，不推断适用时间；旧版规则已被改写，现行文本不独立重述不等于排除其他法律依据。"
     supporting := [
       { source := (current.reading.supporting[0]'(by decide)).source, role := .relatedProvision, scopeNote := "现行第18条第2款。" },
       { source := (current.reading.supporting[1]'(by decide)).source, role := .relatedProvision, scopeNote := "现行第18条第3款。" },
       { source := historic.reading.source, role := .relatedProvision, scopeNote := "2002年原版第20条第3款。" }]
     externalFacts := ["两版规则适用前提、侵权和举证状态由外部判断。"] },
   fun c h => (current.expected c, historic.expected h)⟩

theorem combined_established (c : CurrentFacts) (h : HistoricFacts) :
    ((combined.expected c h).1.1 = .established ↔ c.infringement = .established) ∧
    ((combined.expected c h).1.2.1 = .established ↔ c.infringement = .established ∧ c.attentionFailed = .established) ∧
    (combined.expected c h).1.2.2 = .established ∧
    ((combined.expected c h).2.1 = .established ↔ h.infringement = .established ∧ h.attentionMet = .established ∧ h.noEvidenceOfShouldKnow = .established) ∧
    ((combined.expected c h).2.2 = .established ↔ h.infringement = .established ∧ h.attentionMet = .established ∧ h.noEvidenceOfShouldKnow = .established) := by
  simp [combined, current, historic, FactStatus.and_eq_established_iff]

theorem combined_negated (c : CurrentFacts) (h : HistoricFacts) :
    ((combined.expected c h).1.1 = .negated ↔ c.infringement = .negated) ∧
    ((combined.expected c h).1.2.1 = .negated ↔ c.infringement = .negated ∨ c.attentionFailed = .negated) ∧
    (combined.expected c h).1.2.2 ≠ .negated ∧
    ((combined.expected c h).2.1 = .negated ↔ h.infringement = .negated ∨ h.attentionMet = .negated ∨ h.noEvidenceOfShouldKnow = .negated) ∧
    ((combined.expected c h).2.2 = .negated ↔ h.infringement = .negated ∨ h.attentionMet = .negated ∨ h.noEvidenceOfShouldKnow = .negated) := by
  simp [combined, current, historic, FactStatus.and_eq_negated_iff]

theorem pending_attention : current.expected ⟨.established, .undetermined⟩ = (.established, .undetermined, .established) := by decide
theorem pending_old_evidence : historic.expected ⟨.established, .established, .undetermined⟩ = (.undetermined, .undetermined) := by decide
theorem old_evidence_present : historic.expected ⟨.established, .established, .negated⟩ = (.negated, .negated) := by decide

theorem source_locations :
    current.reading.source.provision = ⟨.pending "copyright_civil_interpretation" "最高人民法院关于审理著作权民事纠纷案件适用法律若干问题的解释", "2026-05-25", .ordinary 18, "1"⟩ ∧
    (current.reading.supporting[0]'(by decide)).source.provision = ⟨.pending "copyright_civil_interpretation" "最高人民法院关于审理著作权民事纠纷案件适用法律若干问题的解释", "2026-05-25", .ordinary 18, "2"⟩ ∧
    (current.reading.supporting[1]'(by decide)).source.provision = ⟨.pending "copyright_civil_interpretation" "最高人民法院关于审理著作权民事纠纷案件适用法律若干问题的解释", "2026-05-25", .ordinary 18, "3"⟩ ∧
    historic.reading.source.provision = ⟨.pending "copyright_civil_interpretation" "最高人民法院关于审理著作权民事纠纷案件适用法律若干问题的解释", "2002-10-12", .ordinary 20, "3"⟩ := by decide

theorem all_pending (c : CurrentFacts) (h : HistoricFacts) :
    ((combined.expected c h).1.1 = .undetermined ↔ (combined.expected c h).1.1 ≠ .established ∧ (combined.expected c h).1.1 ≠ .negated) ∧
    ((combined.expected c h).1.2.1 = .undetermined ↔ (combined.expected c h).1.2.1 ≠ .established ∧ (combined.expected c h).1.2.1 ≠ .negated) ∧
    ((combined.expected c h).1.2.2 = .undetermined ↔ (combined.expected c h).1.2.2 ≠ .established ∧ (combined.expected c h).1.2.2 ≠ .negated) ∧
    ((combined.expected c h).2.1 = .undetermined ↔ (combined.expected c h).2.1 ≠ .established ∧ (combined.expected c h).2.1 ≠ .negated) ∧
    ((combined.expected c h).2.2 = .undetermined ↔ (combined.expected c h).2.2 ≠ .established ∧ (combined.expected c h).2.2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _, status _, status _⟩

theorem exact_quotations :
    current.reading.source.quotation = "出版物侵害他人著作权的，出版者应当根据其过错、侵权程度及损害后果等承担民事责任。" ∧
    (current.reading.supporting[0]'(by decide)).source.quotation = "出版者对其出版行为的授权、稿件来源和署名、所编辑出版物的内容等未尽到合理注意义务的，依据著作权法第五十二条的规定，承担民事责任。" ∧
    (current.reading.supporting[1]'(by decide)).source.quotation = "出版者应对其已尽合理注意义务承担举证责任。" ∧
    historic.reading.source.quotation = "出版者尽了合理注意义务，著作权人也无证据证明出版者应当知道其出版涉及侵权的，依据民法通则第一百一十七条第一款的规定，出版者承担停止侵权、返还其侵权所得利润的民事责任。" := by exact ⟨rfl, rfl, rfl, rfl⟩

theorem mismatched_sources :
    current.reading.source.provision.law ≠ .registered "cn_03_004" ∧ current.reading.source.provision.article ≠ .ordinary 19 ∧ current.reading.source.provision.edition ≠ "2002-10-12" ∧ current.reading.source.provision.paragraph ≠ "2" ∧
    (current.reading.supporting[0]'(by decide)).source.provision.law ≠ .registered "cn_03_004" ∧ (current.reading.supporting[0]'(by decide)).source.provision.article ≠ .ordinary 19 ∧ (current.reading.supporting[0]'(by decide)).source.provision.edition ≠ "2002-10-12" ∧ (current.reading.supporting[0]'(by decide)).source.provision.paragraph ≠ "3" ∧
    (current.reading.supporting[1]'(by decide)).source.provision.law ≠ .registered "cn_03_004" ∧ (current.reading.supporting[1]'(by decide)).source.provision.article ≠ .ordinary 19 ∧ (current.reading.supporting[1]'(by decide)).source.provision.edition ≠ "2002-10-12" ∧ (current.reading.supporting[1]'(by decide)).source.provision.paragraph ≠ "2" ∧
    historic.reading.source.provision.law ≠ .registered "cn_03_004" ∧ historic.reading.source.provision.article ≠ .ordinary 18 ∧ historic.reading.source.provision.edition ≠ "2026-05-25" ∧ historic.reading.source.provision.paragraph ≠ "2" := by decide

end CnLaw.Semantics.PublisherCopyrightLiability
