import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2016〕1号第八条，法释〔2020〕19号修正文本，自2021年1月1日施行。 -/
namespace CnLaw.Semantics.PatentFunctionalFeatures
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  functionalLimitation : FactStatus
  directlyDeterminesImplementationFromClaimsAlone : FactStatus
  indispensableFeatureInDescriptionAndDrawings : FactStatus
  substantiallySameMeans : FactStatus
  sameFunction : FactStatus
  sameEffect : FactStatus
  foreseeableWithoutInventiveEffortAtInfringement : FactStatus

@[legal_model] def classification : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2020-12-23", .ordinary 8, "1"⟩
                 quotation := "功能性特征，是指对于结构、组分、步骤、条件或其之间的关系等，通过其在发明创造中所起的功能或者效果进行限定的技术特征，但本领域普通技术人员仅通过阅读权利要求即可直接、明确地确定实现上述功能或者效果的具体实施方式的除外。" }
     methods := [.literal]
     conclusion := "功能或效果限定，且不满足仅凭权利要求直接明确确定具体实施方式的例外时，属于本条功能性特征。"
     scopeNote := "仅判断同一技术特征；例外不意味着权利要求不需解释或不侵权。"
     externalFacts := ["限定方式，以及普通技术人员仅阅读权利要求能否直接明确确定具体实施方式。"] },
   fun f => f.functionalLimitation.and f.directlyDeterminesImplementationFromClaimsAlone.not⟩

@[legal_model] def comparison : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2020-12-23", .ordinary 8, "2"⟩
                 quotation := "与说明书及附图记载的实现前款所称功能或者效果不可缺少的技术特征相比，被诉侵权技术方案的相应技术特征是以基本相同的手段，实现相同的功能，达到相同的效果，且本领域普通技术人员在被诉侵权行为发生时无需经过创造性劳动就能够联想到的，人民法院应当认定该相应技术特征与功能性特征相同或者等同。" }
     methods := [.literal]
     conclusion := "以前款功能性特征及说明书和附图记载的不可缺少的技术特征为基准，满足四项条件时，应认定相应特征相同或者等同。"
     scopeNote := "否定仅排除本款充分认定路径；不区分相同与等同，不判整案侵权。"
     supporting := [{ source := classification.reading.source, role := .relatedProvision, scopeNote := "前款所称功能性特征。" }]
     externalFacts := ["必要技术特征、基本相同手段、相同功能与效果，以及行为发生时无需创造性劳动可联想。"] },
   fun f => (classification.expected f).and (f.indispensableFeatureInDescriptionAndDrawings.and
      (f.substantiallySameMeans.and (f.sameFunction.and (f.sameEffect.and f.foreseeableWithoutInventiveEffortAtInfringement))))⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := classification.reading.source, methods := [.literal]
     conclusion := "先识别功能性特征，再判断本款相同或者等同的充分路径。"
     scopeNote := "对同一特征和相应被诉特征判断；不代替技术事实认定或整案裁判。"
     supporting := [{ source := comparison.reading.source, role := .relatedProvision, scopeNote := "第八条第二款的比对。" }]
     externalFacts := ["识别、比对基准及行为发生时的全部事实须独立核定。"] },
   fun f => (classification.expected f, comparison.expected f)⟩

theorem combined_established (f : Facts) :
    ((combined.expected f).1 = .established ↔ f.functionalLimitation = .established ∧
      f.directlyDeterminesImplementationFromClaimsAlone = .negated) ∧
    ((combined.expected f).2 = .established ↔ f.functionalLimitation = .established ∧
      f.directlyDeterminesImplementationFromClaimsAlone = .negated ∧
      f.indispensableFeatureInDescriptionAndDrawings = .established ∧
      f.substantiallySameMeans = .established ∧ f.sameFunction = .established ∧
      f.sameEffect = .established ∧ f.foreseeableWithoutInventiveEffortAtInfringement = .established) := by
  simp only [combined, comparison, classification, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, and_assoc, iff_self, true_and]

theorem combined_negated (f : Facts) :
    ((combined.expected f).1 = .negated ↔ f.functionalLimitation = .negated ∨
      f.directlyDeterminesImplementationFromClaimsAlone = .established) ∧
    ((combined.expected f).2 = .negated ↔ f.functionalLimitation = .negated ∨
      f.directlyDeterminesImplementationFromClaimsAlone = .established ∨
      f.indispensableFeatureInDescriptionAndDrawings = .negated ∨
      f.substantiallySameMeans = .negated ∨ f.sameFunction = .negated ∨
      f.sameEffect = .negated ∨ f.foreseeableWithoutInventiveEffortAtInfringement = .negated) := by
  simp only [combined, comparison, classification, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, or_assoc, iff_self, true_and]

theorem combined_undetermined (f : Facts) :
    ((combined.expected f).1 = .undetermined ↔ (combined.expected f).1 ≠ .established ∧ (combined.expected f).1 ≠ .negated) ∧
    ((combined.expected f).2 = .undetermined ↔ (combined.expected f).2 ≠ .established ∧ (combined.expected f).2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _⟩

example : combined.expected ⟨.established, .negated, .established, .established, .established, .established, .established⟩ = (.established, .established) := by decide
example : combined.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩ = (.negated, .negated) := by decide
example : combined.expected ⟨.established, .undetermined, .established, .established, .established, .established, .established⟩ = (.undetermined, .undetermined) := by decide
example : combined.expected ⟨.established, .negated, .established, .established, .established, .established, .undetermined⟩ = (.established, .undetermined) := by decide
example : combined.expected ⟨.established, .negated, .established, .established, .established, .established, .negated⟩ = (.established, .negated) := by decide

theorem sources_exact :
    classification.reading.source.provision = ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2020-12-23", .ordinary 8, "1"⟩ ∧
    comparison.reading.source.provision = ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2020-12-23", .ordinary 8, "2"⟩ ∧
    combined.reading.source = classification.reading.source := by exact ⟨rfl, rfl, rfl⟩

example : classification.reading.source.provision.article ≠ .ordinary 7 ∧
    classification.reading.source.provision.article ≠ .ordinary 9 ∧
    comparison.reading.source.provision.article ≠ .ordinary 7 ∧
    comparison.reading.source.provision.article ≠ .ordinary 9 ∧
    classification.reading.source.provision.law ≠ .registered "cn_03_003" ∧
    comparison.reading.source.provision.law ≠ .registered "cn_03_003" ∧
    classification.reading.source.provision.paragraph ≠ "2" ∧
    comparison.reading.source.provision.paragraph ≠ "1" ∧
    classification.reading.source.provision.edition ≠ "2016-01-25" ∧
    comparison.reading.source.provision.edition ≠ "2016-01-25" := by decide

theorem supporting_sources_exact :
    comparison.reading.supporting = [{ source := classification.reading.source, role := .relatedProvision, scopeNote := "前款所称功能性特征。" }] ∧
    combined.reading.supporting = [{ source := comparison.reading.source, role := .relatedProvision, scopeNote := "第八条第二款的比对。" }] := by exact ⟨rfl, rfl⟩

theorem quotations_exact :
    classification.reading.source.quotation = "功能性特征，是指对于结构、组分、步骤、条件或其之间的关系等，通过其在发明创造中所起的功能或者效果进行限定的技术特征，但本领域普通技术人员仅通过阅读权利要求即可直接、明确地确定实现上述功能或者效果的具体实施方式的除外。" ∧
    comparison.reading.source.quotation = "与说明书及附图记载的实现前款所称功能或者效果不可缺少的技术特征相比，被诉侵权技术方案的相应技术特征是以基本相同的手段，实现相同的功能，达到相同的效果，且本领域普通技术人员在被诉侵权行为发生时无需经过创造性劳动就能够联想到的，人民法院应当认定该相应技术特征与功能性特征相同或者等同。" := by exact ⟨rfl, rfl⟩

end CnLaw.Semantics.PatentFunctionalFeatures
