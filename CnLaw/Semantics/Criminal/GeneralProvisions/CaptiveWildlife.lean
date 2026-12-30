import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2022〕12号公布初版，2022年4月9日起施行。 -/
namespace CnLaw.Semantics.Criminal.CaptiveWildlife
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  captive : FactStatus
  listed : FactStatus
  mature : FactStatus
  scale : FactStatus
  petTradeOrTransport : FactStatus
  prosecutionNecessary : FactStatus
  difficultIdentification : FactStatus

@[legal_model] def specialTreatment : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "wildlife_criminal_interp" "最高人民法院 最高人民检察院关于办理破坏野生动物资源刑事案件适用法律若干问题的解释", "2022-04-06", .ordinary 13, "2"⟩
                 quotation := "涉案动物系人工繁育，具有下列情形之一的，对所涉案件一般不作为犯罪处理；需要追究刑事责任的，应当依法从宽处理：（一）列入人工繁育国家重点保护野生动物名录的；（二）人工繁育技术成熟、已成规模，作为宠物买卖、运输的。" }
     methods := [.literal]
     conclusion := "一般不作为犯罪处理的特殊路径条件，以及需要追责时依法从宽。"
     scopeNote := "第一项仅为一般规则的适用条件，并非自动宣告无罪；必要追责由外部依法认定。"
     externalFacts := ["人工繁育、名录、成熟技术、规模、宠物买卖或运输及追责必要性。"] },
   fun f =>
     let eligible := f.captive.and (f.listed.or (f.mature.and (f.scale.and f.petTradeOrTransport)))
     (eligible, eligible.and f.prosecutionNecessary)⟩

@[legal_model] def evidenceReview : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "wildlife_criminal_interp" "最高人民法院 最高人民检察院关于办理破坏野生动物资源刑事案件适用法律若干问题的解释", "2022-04-06", .ordinary 17, "1"⟩
                 quotation := "对于涉案动物的种属类别、是否系人工繁育，非法捕捞、狩猎的工具、方法，以及对野生动物资源的损害程度等专门性问题，可以由野生动物保护主管部门、侦查机关依据现场勘验、检查笔录等出具认定意见；难以确定的，依据司法鉴定机构出具的鉴定意见、本解释第十六条所列机构出具的报告，被告人及其辩护人提供的证据材料，结合其他证据材料综合审查，依法作出认定。" }
     methods := [.literal]
     conclusion := "专门性问题难以确定时，依法综合审查相关材料并作出认定。"
     scopeNote := "输入限于本条专门性问题；并不要求所有证据实际存在，更不以缺证推断来源。"
     externalFacts := ["专门性问题是否难以确定及依法可得的证据材料。"] },
   fun f => f.difficultIdentification⟩

@[legal_model] def combined : LegalModel (Facts → (FactStatus × FactStatus) × FactStatus) :=
  ⟨{ source := specialTreatment.reading.source
     supporting := [{ source := evidenceReview.reading.source, role := .relatedProvision
                      scopeNote := "第十七条规定专门性问题难以确定时的认定程序。" }]
     methods := [.literal]
     conclusion := "依次输出特殊路径条件、必要追责时从宽及难以确定时综合审查。"
     scopeNote := "事实与追责必要性由外部依法核定；不代替个案裁断。"
     externalFacts := ["人工繁育及两项替代条件、追责必要性及专门问题是否难以确定。"] },
   fun f => (specialTreatment.expected f, evidenceReview.expected f)⟩

theorem components (f : Facts) :
    ((combined.expected f).1.1 = .established ↔ f.captive = .established ∧
      (f.listed = .established ∨ (f.mature = .established ∧ f.scale = .established ∧ f.petTradeOrTransport = .established))) ∧
    ((combined.expected f).1.2 = .established ↔ f.captive = .established ∧
      (f.listed = .established ∨ (f.mature = .established ∧ f.scale = .established ∧ f.petTradeOrTransport = .established)) ∧ f.prosecutionNecessary = .established) ∧
    ((combined.expected f).2 = .established ↔ f.difficultIdentification = .established) := by
  simp only [combined, specialTreatment, evidenceReview, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, and_assoc, iff_self, true_and]

theorem negated_components (f : Facts) :
    ((combined.expected f).1.1 = .negated ↔ f.captive = .negated ∨
      (f.listed = .negated ∧ (f.mature = .negated ∨ f.scale = .negated ∨ f.petTradeOrTransport = .negated))) ∧
    ((combined.expected f).1.2 = .negated ↔ f.captive = .negated ∨
      (f.listed = .negated ∧ (f.mature = .negated ∨ f.scale = .negated ∨ f.petTradeOrTransport = .negated)) ∨ f.prosecutionNecessary = .negated) ∧
    ((combined.expected f).2 = .negated ↔ f.difficultIdentification = .negated) := by
  simp only [combined, specialTreatment, evidenceReview, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, or_assoc, iff_self, true_and]

theorem pending_components (f : Facts) :
    ((combined.expected f).1.1 = .undetermined ↔ (combined.expected f).1.1 ≠ .established ∧ (combined.expected f).1.1 ≠ .negated) ∧
    ((combined.expected f).1.2 = .undetermined ↔ (combined.expected f).1.2 ≠ .established ∧ (combined.expected f).1.2 ≠ .negated) ∧
    ((combined.expected f).2 = .undetermined ↔ (combined.expected f).2 ≠ .established ∧ (combined.expected f).2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _⟩

example : combined.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established⟩ = ((.undetermined, .undetermined), .established) := by decide
example : combined.expected ⟨.established, .established, .negated, .negated, .negated, .established, .negated⟩ = ((.established, .established), .negated) := by decide
example : combined.expected ⟨.established, .negated, .established, .established, .established, .undetermined, .undetermined⟩ = ((.established, .undetermined), .undetermined) := by decide
example : combined.expected ⟨.negated, .established, .established, .established, .established, .established, .established⟩ = ((.negated, .negated), .established) := by decide

theorem source_locations :
    specialTreatment.reading.source.provision.law = .pending "wildlife_criminal_interp" "最高人民法院 最高人民检察院关于办理破坏野生动物资源刑事案件适用法律若干问题的解释" ∧
    specialTreatment.reading.source.provision.edition = "2022-04-06" ∧
    specialTreatment.reading.source.provision.article = .ordinary 13 ∧ specialTreatment.reading.source.provision.paragraph = "2" ∧
    evidenceReview.reading.source.provision.law = .pending "wildlife_criminal_interp" "最高人民法院 最高人民检察院关于办理破坏野生动物资源刑事案件适用法律若干问题的解释" ∧
    evidenceReview.reading.source.provision.edition = "2022-04-06" ∧
    evidenceReview.reading.source.provision.article = .ordinary 17 ∧ evidenceReview.reading.source.provision.paragraph = "1" := by decide

theorem source_mismatch_rejected :
    specialTreatment.reading.source.provision.article ≠ .ordinary 12 ∧
    specialTreatment.reading.source.provision.article ≠ .ordinary 14 ∧
    specialTreatment.reading.source.provision.paragraph ≠ "1" ∧
    specialTreatment.reading.source.provision.edition ≠ "2022-04-09" ∧
    specialTreatment.reading.source.provision.law ≠ .registered "cn_08_001" ∧
    evidenceReview.reading.source.provision.article ≠ .ordinary 16 ∧
    evidenceReview.reading.source.provision.article ≠ .ordinary 18 ∧
    evidenceReview.reading.source.provision.paragraph ≠ "2" ∧
    evidenceReview.reading.source.provision.edition ≠ "2022-04-09" ∧
    evidenceReview.reading.source.provision.law ≠ .registered "cn_07_008" := by decide

theorem source_quotations :
    specialTreatment.reading.source.quotation = "涉案动物系人工繁育，具有下列情形之一的，对所涉案件一般不作为犯罪处理；需要追究刑事责任的，应当依法从宽处理：（一）列入人工繁育国家重点保护野生动物名录的；（二）人工繁育技术成熟、已成规模，作为宠物买卖、运输的。" ∧
    evidenceReview.reading.source.quotation = "对于涉案动物的种属类别、是否系人工繁育，非法捕捞、狩猎的工具、方法，以及对野生动物资源的损害程度等专门性问题，可以由野生动物保护主管部门、侦查机关依据现场勘验、检查笔录等出具认定意见；难以确定的，依据司法鉴定机构出具的鉴定意见、本解释第十六条所列机构出具的报告，被告人及其辩护人提供的证据材料，结合其他证据材料综合审查，依法作出认定。" := by constructor <;> rfl

end CnLaw.Semantics.Criminal.CaptiveWildlife
