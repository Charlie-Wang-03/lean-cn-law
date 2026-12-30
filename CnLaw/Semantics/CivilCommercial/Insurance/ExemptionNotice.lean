import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 保险法解释（二）2020年修正。各输入均须由外部认定；结果不判断合同最终效力。 -/
namespace CnLaw.Semantics.Insurance.ExemptionNotice
open CnLaw CnLaw.Organization

@[legal_source] def source1 : LawSource.SourceText :=
  ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 9, "1"⟩,
   "保险人提供的格式合同文本中的责任免除条款、免赔额、免赔率、比例赔付或者给付等免除或者减轻保险人责任的条款，可以认定为保险法第十七条第二款规定的“免除保险人责任的条款”。"⟩

@[legal_source] def source2 : LawSource.SourceText :=
  ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 9, "2"⟩,
   "保险人因投保人、被保险人违反法定或者约定义务，享有解除合同权利的条款，不属于保险法第十七条第二款规定的“免除保险人责任的条款”。"⟩

@[legal_source] def source3 : LawSource.SourceText :=
  ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 10, "1"⟩,
   "保险人将法律、行政法规中的禁止性规定情形作为保险合同免责条款的免责事由，保险人对该条款作出提示后，投保人、被保险人或者受益人以保险人未履行明确说明义务为由主张该条款不成为合同内容的，人民法院不予支持。"⟩

@[legal_source] def source4 : LawSource.SourceText :=
  ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 11, "1"⟩,
   "保险合同订立时，保险人在投保单或者保险单等其他保险凭证上，对保险合同中免除保险人责任的条款，以足以引起投保人注意的文字、字体、符号或者其他明显标志作出提示的，人民法院应当认定其履行了保险法第十七条第二款规定的提示义务。"⟩

@[legal_source] def source5 : LawSource.SourceText :=
  ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 11, "2"⟩,
   "保险人对保险合同中有关免除保险人责任条款的概念、内容及其法律后果以书面或者口头形式向投保人作出常人能够理解的解释说明的，人民法院应当认定保险人履行了保险法第十七条第二款规定的明确说明义务。"⟩

@[legal_source] def source6 : LawSource.SourceText :=
  ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 12, "1"⟩,
   "通过网络、电话等方式订立的保险合同，保险人以网页、音频、视频等形式对免除保险人责任条款予以提示和明确说明的，人民法院可以认定其履行了提示和明确说明义务。"⟩

@[legal_source] def source7 : LawSource.SourceText :=
  ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 13, "1"⟩,
   "保险人对其履行了明确说明义务负举证责任。"⟩

@[legal_source] def source8 : LawSource.SourceText :=
  ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 13, "2"⟩,
   "投保人对保险人履行了符合本解释第十一条第二款要求的明确说明义务在相关文书上签字、盖章或者以其他形式予以确认的，应当认定保险人履行了该项义务。但另有证据证明保险人未履行明确说明义务的除外。"⟩

@[legal_model] structure Facts where
  formatInsurer : FactStatus
  reducesLiability : FactStatus
  /-- 第九条第二款限定事实：因投保人或被保险人违反法定或约定义务而享有解除权。 -/
  terminationClause : FactStatus
  lawOrAdministrativeRegulation : FactStatus
  prohibitedCircumstance : FactStatus
  usedAsExemption : FactStatus
  notice : FactStatus
  properClaimant : FactStatus
  soleReason : FactStatus
  atFormation : FactStatus
  policyDocument : FactStatus
  noticeAttention : FactStatus
  explainsConcept : FactStatus
  explainsContent : FactStatus
  explainsConsequences : FactStatus
  writtenOrOral : FactStatus
  ordinaryPersonCanUnderstand : FactStatus
  remoteContract : FactStatus
  remoteMedium : FactStatus
  remoteNotice : FactStatus
  remoteExplanation : FactStatus
  confirmation : FactStatus
  confirmationQualified : FactStatus
  counterEvidence : FactStatus

/-- 各项分别是可认定分类、解除条款排除、特定请求不予支持、提示、说明、远程可认定及确认规则的触发条件。 -/
@[legal_model] def assessment : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := source1, methods := [.literal]
     conclusion := "七项分别报告规范触发条件；可认定仍须法院判断。"
     scopeNote := "不推断最终效力、免责或其他抗辩；第十三条第一款的证明责任不依赖确认。"
     supporting := [{ source := source2, role := .relatedProvision, scopeNote := "同一专题的相邻条款。" },
       { source := source3, role := .relatedProvision, scopeNote := "同一专题的相邻条款。" },
       { source := source4, role := .relatedProvision, scopeNote := "同一专题的相邻条款。" },
       { source := source5, role := .relatedProvision, scopeNote := "同一专题的相邻条款。" },
       { source := source6, role := .relatedProvision, scopeNote := "同一专题的相邻条款。" },
       { source := source7, role := .relatedProvision, scopeNote := "同一专题的相邻条款。" },
       { source := source8, role := .relatedProvision, scopeNote := "同一专题的相邻条款。" }]
     externalFacts := ["条款内容、规范层级、提示说明、请求、确认与反证均由外部认定。"] },
   fun f => (f.formatInsurer.and f.reducesLiability, f.terminationClause, f.lawOrAdministrativeRegulation.and (f.prohibitedCircumstance.and (f.usedAsExemption.and (f.notice.and (f.properClaimant.and (f.soleReason))))), f.atFormation.and (f.policyDocument.and (f.noticeAttention)), f.explainsConcept.and (f.explainsContent.and (f.explainsConsequences.and (f.writtenOrOral.and (f.ordinaryPersonCanUnderstand)))), f.remoteContract.and (f.remoteMedium.and (f.remoteNotice.and (f.remoteExplanation))), f.confirmation.and (f.confirmationQualified.and (f.counterEvidence.not)))⟩

theorem component1_established (f : Facts) :
    (assessment.expected f).1 = .established ↔ f.formatInsurer = .established ∧ f.reducesLiability = .established := by
  simp only [assessment, FactStatus.and_eq_established_iff]

theorem component2_established (f : Facts) :
    (assessment.expected f).2.1 = .established ↔ f.terminationClause = .established := by
  simp only [assessment]

theorem component3_established (f : Facts) :
    (assessment.expected f).2.2.1 = .established ↔ f.lawOrAdministrativeRegulation = .established ∧ f.prohibitedCircumstance = .established ∧ f.usedAsExemption = .established ∧ f.notice = .established ∧ f.properClaimant = .established ∧ f.soleReason = .established := by
  simp only [assessment, FactStatus.and_eq_established_iff]

theorem component4_established (f : Facts) :
    (assessment.expected f).2.2.2.1 = .established ↔ f.atFormation = .established ∧ f.policyDocument = .established ∧ f.noticeAttention = .established := by
  simp only [assessment, FactStatus.and_eq_established_iff]

theorem component5_established (f : Facts) :
    (assessment.expected f).2.2.2.2.1 = .established ↔ f.explainsConcept = .established ∧ f.explainsContent = .established ∧ f.explainsConsequences = .established ∧ f.writtenOrOral = .established ∧ f.ordinaryPersonCanUnderstand = .established := by
  simp only [assessment, FactStatus.and_eq_established_iff]

theorem component6_established (f : Facts) :
    (assessment.expected f).2.2.2.2.2.1 = .established ↔ f.remoteContract = .established ∧ f.remoteMedium = .established ∧ f.remoteNotice = .established ∧ f.remoteExplanation = .established := by
  simp only [assessment, FactStatus.and_eq_established_iff]

theorem component7_established (f : Facts) :
    (assessment.expected f).2.2.2.2.2.2 = .established ↔ f.confirmation = .established ∧ f.confirmationQualified = .established ∧ f.counterEvidence = .negated := by
  simp only [assessment, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem component1_negated (f : Facts) :
    (assessment.expected f).1 = .negated ↔ f.formatInsurer = .negated ∨ f.reducesLiability = .negated := by
  simp only [assessment, FactStatus.and_eq_negated_iff]

theorem component2_negated (f : Facts) :
    (assessment.expected f).2.1 = .negated ↔ f.terminationClause = .negated := by
  simp only [assessment]

theorem component3_negated (f : Facts) :
    (assessment.expected f).2.2.1 = .negated ↔ f.lawOrAdministrativeRegulation = .negated ∨ f.prohibitedCircumstance = .negated ∨ f.usedAsExemption = .negated ∨ f.notice = .negated ∨ f.properClaimant = .negated ∨ f.soleReason = .negated := by
  simp only [assessment, FactStatus.and_eq_negated_iff]

theorem component4_negated (f : Facts) :
    (assessment.expected f).2.2.2.1 = .negated ↔ f.atFormation = .negated ∨ f.policyDocument = .negated ∨ f.noticeAttention = .negated := by
  simp only [assessment, FactStatus.and_eq_negated_iff]

theorem component5_negated (f : Facts) :
    (assessment.expected f).2.2.2.2.1 = .negated ↔ f.explainsConcept = .negated ∨ f.explainsContent = .negated ∨ f.explainsConsequences = .negated ∨ f.writtenOrOral = .negated ∨ f.ordinaryPersonCanUnderstand = .negated := by
  simp only [assessment, FactStatus.and_eq_negated_iff]

theorem component6_negated (f : Facts) :
    (assessment.expected f).2.2.2.2.2.1 = .negated ↔ f.remoteContract = .negated ∨ f.remoteMedium = .negated ∨ f.remoteNotice = .negated ∨ f.remoteExplanation = .negated := by
  simp only [assessment, FactStatus.and_eq_negated_iff]

theorem component7_negated (f : Facts) :
    (assessment.expected f).2.2.2.2.2.2 = .negated ↔ f.confirmation = .negated ∨ f.confirmationQualified = .negated ∨ f.counterEvidence = .established := by
  simp only [assessment, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

@[legal_auxiliary "三态事实状态的通用穷举等价，不涉及具体法律判断"]
private theorem status_unknown (s : FactStatus) :
    s = .undetermined ↔ s ≠ .established ∧ s ≠ .negated := by
  cases s <;> simp

theorem component1_undetermined (f : Facts) :
    (assessment.expected f).1 = .undetermined ↔ ¬ (f.formatInsurer = .established ∧ f.reducesLiability = .established) ∧ ¬ (f.formatInsurer = .negated ∨ f.reducesLiability = .negated) := by
  simp only [status_unknown, ne_eq, component1_established, component1_negated]

theorem component2_undetermined (f : Facts) :
    (assessment.expected f).2.1 = .undetermined ↔ ¬ (f.terminationClause = .established) ∧ ¬ (f.terminationClause = .negated) := by
  simp only [status_unknown, ne_eq, component2_established, component2_negated]

theorem component3_undetermined (f : Facts) :
    (assessment.expected f).2.2.1 = .undetermined ↔ ¬ (f.lawOrAdministrativeRegulation = .established ∧ f.prohibitedCircumstance = .established ∧ f.usedAsExemption = .established ∧ f.notice = .established ∧ f.properClaimant = .established ∧ f.soleReason = .established) ∧ ¬ (f.lawOrAdministrativeRegulation = .negated ∨ f.prohibitedCircumstance = .negated ∨ f.usedAsExemption = .negated ∨ f.notice = .negated ∨ f.properClaimant = .negated ∨ f.soleReason = .negated) := by
  simp only [status_unknown, ne_eq, component3_established, component3_negated]

theorem component4_undetermined (f : Facts) :
    (assessment.expected f).2.2.2.1 = .undetermined ↔ ¬ (f.atFormation = .established ∧ f.policyDocument = .established ∧ f.noticeAttention = .established) ∧ ¬ (f.atFormation = .negated ∨ f.policyDocument = .negated ∨ f.noticeAttention = .negated) := by
  simp only [status_unknown, ne_eq, component4_established, component4_negated]

theorem component5_undetermined (f : Facts) :
    (assessment.expected f).2.2.2.2.1 = .undetermined ↔ ¬ (f.explainsConcept = .established ∧ f.explainsContent = .established ∧ f.explainsConsequences = .established ∧ f.writtenOrOral = .established ∧ f.ordinaryPersonCanUnderstand = .established) ∧ ¬ (f.explainsConcept = .negated ∨ f.explainsContent = .negated ∨ f.explainsConsequences = .negated ∨ f.writtenOrOral = .negated ∨ f.ordinaryPersonCanUnderstand = .negated) := by
  simp only [status_unknown, ne_eq, component5_established, component5_negated]

theorem component6_undetermined (f : Facts) :
    (assessment.expected f).2.2.2.2.2.1 = .undetermined ↔ ¬ (f.remoteContract = .established ∧ f.remoteMedium = .established ∧ f.remoteNotice = .established ∧ f.remoteExplanation = .established) ∧ ¬ (f.remoteContract = .negated ∨ f.remoteMedium = .negated ∨ f.remoteNotice = .negated ∨ f.remoteExplanation = .negated) := by
  simp only [status_unknown, ne_eq, component6_established, component6_negated]

theorem component7_undetermined (f : Facts) :
    (assessment.expected f).2.2.2.2.2.2 = .undetermined ↔ ¬ (f.confirmation = .established ∧ f.confirmationQualified = .established ∧ f.counterEvidence = .negated) ∧ ¬ (f.confirmation = .negated ∨ f.confirmationQualified = .negated ∨ f.counterEvidence = .established) := by
  simp only [status_unknown, ne_eq, component7_established, component7_negated]

/-- 客观可理解标准不要求特定投保人实际理解。 -/
theorem explanation_objective (f : Facts)
    (hc : f.explainsConcept = .established) (ht : f.explainsContent = .established)
    (hl : f.explainsConsequences = .established) (hw : f.writtenOrOral = .established)
    (ho : f.ordinaryPersonCanUnderstand = .established) :
    (assessment.expected f).2.2.2.2.1 = .established := by
  exact (component5_established f).2 ⟨hc, ht, hl, hw, ho⟩

@[legal_auxiliary "逐字核对来源位置和原文的数据等式，不作法律判断"] theorem source_exact :
    source1 = ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 9, "1"⟩, "保险人提供的格式合同文本中的责任免除条款、免赔额、免赔率、比例赔付或者给付等免除或者减轻保险人责任的条款，可以认定为保险法第十七条第二款规定的“免除保险人责任的条款”。"⟩ ∧
    source2 = ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 9, "2"⟩, "保险人因投保人、被保险人违反法定或者约定义务，享有解除合同权利的条款，不属于保险法第十七条第二款规定的“免除保险人责任的条款”。"⟩ ∧
    source3 = ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 10, "1"⟩, "保险人将法律、行政法规中的禁止性规定情形作为保险合同免责条款的免责事由，保险人对该条款作出提示后，投保人、被保险人或者受益人以保险人未履行明确说明义务为由主张该条款不成为合同内容的，人民法院不予支持。"⟩ ∧
    source4 = ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 11, "1"⟩, "保险合同订立时，保险人在投保单或者保险单等其他保险凭证上，对保险合同中免除保险人责任的条款，以足以引起投保人注意的文字、字体、符号或者其他明显标志作出提示的，人民法院应当认定其履行了保险法第十七条第二款规定的提示义务。"⟩ ∧
    source5 = ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 11, "2"⟩, "保险人对保险合同中有关免除保险人责任条款的概念、内容及其法律后果以书面或者口头形式向投保人作出常人能够理解的解释说明的，人民法院应当认定保险人履行了保险法第十七条第二款规定的明确说明义务。"⟩ ∧
    source6 = ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 12, "1"⟩, "通过网络、电话等方式订立的保险合同，保险人以网页、音频、视频等形式对免除保险人责任条款予以提示和明确说明的，人民法院可以认定其履行了提示和明确说明义务。"⟩ ∧
    source7 = ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 13, "1"⟩, "保险人对其履行了明确说明义务负举证责任。"⟩ ∧
    source8 = ⟨⟨.pending "insurance_interpretation_2_2020" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（二）", "2020-12-23", .ordinary 13, "2"⟩, "投保人对保险人履行了符合本解释第十一条第二款要求的明确说明义务在相关文书上签字、盖章或者以其他形式予以确认的，应当认定保险人履行了该项义务。但另有证据证明保险人未履行明确说明义务的除外。"⟩ := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 仅公司内部规则不能触发第十条例外，即使其他条件成立。 -/
example (f : Facts) (h : f.lawOrAdministrativeRegulation = .negated) :
    (assessment.expected f).2.2.1 = .negated := by
  simp [assessment, h, FactStatus.and]

/-- 已有证明未说明的相反证据时，确认不能触发第十三条的认定。 -/
example (f : Facts) (h : f.counterEvidence = .established) :
    (assessment.expected f).2.2.2.2.2.2 = .negated := by
  cases hc : f.confirmation <;> cases hq : f.confirmationQualified <;> simp [assessment, h, hc, hq, FactStatus.not, FactStatus.and]

end CnLaw.Semantics.Insurance.ExemptionNotice
