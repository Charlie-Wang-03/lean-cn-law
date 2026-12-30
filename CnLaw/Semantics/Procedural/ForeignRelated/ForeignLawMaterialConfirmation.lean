import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2023〕12号，2023-08-30通过，公告署日2023-11-30，2023-12-01发布，2024-01-01施行。
https://www.court.gov.cn/fabu/xiangqing/419042.html
只处理人民法院审理涉外民商事案件查明外国法律；未登记司法解释，不是全国法条覆盖。
-/
namespace CnLaw.Semantics.ForeignLawAscertainment.MaterialConfirmation
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  partyProvides : FactStatus
  caseLaw : FactStatus
  provisions : FactStatus
  provenance : FactStatus
  effectiveness : FactStatus
  relevance : FactStatus
  fullJudgment : FactStatus
  materialDisplayStatuses : List FactStatus
  partyHearingStatuses : List FactStatus
  noObjections : FactStatus
  objection : FactStatus
  necessary : FactStatus
  supplemented : FactStatus
  objectionPersists : FactStatus
  priorEffectiveJudgment : FactStatus
  sufficientContraryEvidence : FactStatus

/-- Outputs are triggers or fulfillment of the specified duty, not court findings. -/
@[legal_model] def provision : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "foreign_law_ascertainment_interp2" "最高人民法院关于适用《中华人民共和国涉外民事关系法律适用法》若干问题的解释（二）", "2023-08-30", 3, "1"⟩,
       "当事人提供外国法律的，应当提交该国法律的具体规定并说明获得途径、效力情况、与案件争议的关联性等。外国法律为判例法的，还应当提交判例全文。"⟩
     methods := [.literal]
     conclusion := "当事人提供时须提交具体规定并说明所列事项；判例法须另提交全文。"
     scopeNote := "所列事项之外仍有开放的等；输出仅核对所建模事项，不判定整体合规。"
     externalFacts := ["是否由当事人提供、材料内容和外国法律是否为判例法。"] },
   fun f => (f.partyProvides.and (f.provisions.and (f.provenance.and (f.effectiveness.and f.relevance))),
     f.partyProvides.and (f.caseLaw.and f.fullJudgment))⟩

@[legal_model] def hearing : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "foreign_law_ascertainment_interp2" "最高人民法院关于适用《中华人民共和国涉外民事关系法律适用法》若干问题的解释（二）", "2023-08-30", 5, "1"⟩,
       "查明的外国法律的相关材料均应当在法庭上出示。人民法院应当听取各方当事人对外国法律的内容及其理解与适用的意见。"⟩
     methods := [.literal]
     conclusion := "分别核对所有相关材料出示和听取各方意见。"
     scopeNote := "汇总事实由外部逐份、逐方核定，不因来源排除法院材料；未知保持未知。"
     externalFacts := ["各相关材料及其出示状态，各方意见听取状态。"] },
   fun f => (FactStatus.all f.materialDisplayStatuses, FactStatus.all f.partyHearingStatuses)⟩

@[legal_model] def confirmation : LegalModel (Facts → (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := ⟨⟨.pending "foreign_law_ascertainment_interp2" "最高人民法院关于适用《中华人民共和国涉外民事关系法律适用法》若干问题的解释（二）", "2023-08-30", 8, "0"⟩,
       "人民法院对外国法律的内容及其理解与适用，根据以下情形分别作出处理：（一）当事人对外国法律的内容及其理解与适用均无异议的，人民法院可以予以确认；（二）当事人对外国法律的内容及其理解与适用有异议的，应当说明理由。人民法院认为有必要的，可以补充查明或者要求当事人补充提供材料。经过补充查明或者补充提供材料，当事人仍有异议的，由人民法院审查认定；（三）外国法律的内容已为人民法院生效裁判所认定的，人民法院应当予以确认，但有相反证据足以推翻的除外。"⟩
     methods := [.literal]
     conclusion := "无异议确认是许可；有异议说明理由，必要时允许补充，补充后仍异议由法院审查；既有生效裁判认定且无足以推翻的相反证据时应确认。"
     scopeNote := "四项依次为无异议许可、异议说明理由义务、必要时补充许可、既有裁判确认义务；补充后仍有异议的审查义务另见 review。许可不代表已行使；不设各项互斥优先级。"
     externalFacts := ["异议、法院必要性判断、既有裁判和反证是否足以推翻。"] },
   fun f => ((f.noObjections, f.objection), (f.objection.and f.necessary,
     f.priorEffectiveJudgment.and f.sufficientContraryEvidence.not))⟩

@[legal_model] def review : LegalModel (Facts → FactStatus) :=
  ⟨{ source := confirmation.reading.source
     methods := [.literal]
     conclusion := "补充查明或者补充提供材料后仍有异议，由人民法院审查认定。"
     scopeNote := "补充状态包括两种法定途径；不由当事人单方确定外国法。"
     externalFacts := ["是否经过补充及是否仍有异议。"] },
   fun f => f.supplemented.and f.objectionPersists⟩

@[legal_model] def combined : LegalModel (Facts → ((FactStatus × FactStatus) × (FactStatus × FactStatus)) ×
    (((FactStatus × FactStatus) × (FactStatus × FactStatus)) × FactStatus)) :=
  ⟨{ source := provision.reading.source
     methods := [.literal]
     conclusion := "依次组合材料提供、法庭出示与听取、确认及补充后的审查。"
     scopeNote := "只组合各条结果，权限、义务、履行状态不能互换；不将前项作为后项法定前提。"
     supporting := [{ source := hearing.reading.source, role := .relatedProvision, scopeNote := "第五条两句对应出示和听取。" },
       { source := confirmation.reading.source, role := .relatedProvision, scopeNote := "第八条三项对应确认、说明、补充及审查。" }]
     externalFacts := ["各条分别输入的材料、异议和裁判事实。"] },
   fun f => ((provision.expected f, hearing.expected f), (confirmation.expected f, review.expected f))⟩

/-- Every position of the public combined output, for every input. -/
theorem combined_components (f : Facts) :
    (combined.expected f).1.1.1 = f.partyProvides.and (f.provisions.and (f.provenance.and (f.effectiveness.and f.relevance))) ∧
    (combined.expected f).1.1.2 = f.partyProvides.and (f.caseLaw.and f.fullJudgment) ∧
    (combined.expected f).1.2.1 = FactStatus.all f.materialDisplayStatuses ∧
    (combined.expected f).1.2.2 = FactStatus.all f.partyHearingStatuses ∧
    (combined.expected f).2.1.1.1 = f.noObjections ∧
    (combined.expected f).2.1.1.2 = f.objection ∧
    (combined.expected f).2.1.2.1 = f.objection.and f.necessary ∧
    (combined.expected f).2.1.2.2 = f.priorEffectiveJudgment.and f.sufficientContraryEvidence.not ∧
    (combined.expected f).2.2 = f.supplemented.and f.objectionPersists := by
  simp [combined, provision, hearing, confirmation, review]

theorem confirmation_iff (f : Facts) :
    (combined.expected f).2.1.2.2 = .established ↔
      f.priorEffectiveJudgment = .established ∧ f.sufficientContraryEvidence = .negated := by
  simp [combined, confirmation, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem unknown_counterevidence (f : Facts) (h : f.priorEffectiveJudgment = .established)
    (u : f.sufficientContraryEvidence = .undetermined) :
    (combined.expected f).2.1.2.2 = .undetermined := by
  simp [combined, confirmation, h, u, FactStatus.and, FactStatus.not]

theorem case_law_missing (f : Facts) (p : f.partyProvides = .established)
    (c : f.caseLaw = .established) (m : f.fullJudgment = .negated) :
    (combined.expected f).1.1.2 = .negated := by
  simp [combined, provision, p, c, m, FactStatus.and]


/-- A single undisplayed relevant item defeats the aggregate, regardless of its source. -/
theorem material_negative (f : Facts) (s : FactStatus)
    (member : s ∈ f.materialDisplayStatuses) (missing : s = .negated) :
    (combined.expected f).1.2.1 = .negated := by
  rw [combined_components f |>.2.2.1]
  exact (FactStatus.all_eq_negated_iff _).mpr ⟨s, member, missing⟩

theorem all_heard_iff (f : Facts) :
    (combined.expected f).1.2.2 = .established ↔
    ∀ s ∈ f.partyHearingStatuses, s = .established := by
  rw [combined_components f |>.2.2.2.1]
  exact FactStatus.all_eq_established_iff _

theorem provision_iff (f : Facts) :
    ((combined.expected f).1.1.1 = .established ↔
      f.partyProvides = .established ∧ f.provisions = .established ∧
      f.provenance = .established ∧ f.effectiveness = .established ∧ f.relevance = .established) ∧
    ((combined.expected f).1.1.2 = .established ↔
      f.partyProvides = .established ∧ f.caseLaw = .established ∧ f.fullJudgment = .established) := by
  simp [combined, provision, FactStatus.and_eq_established_iff]

theorem remaining_components_iff (f : Facts) :
    ((combined.expected f).1.2.1 = .established ↔ ∀ s ∈ f.materialDisplayStatuses, s = .established) ∧
    ((combined.expected f).2.1.2.1 = .established ↔ f.objection = .established ∧ f.necessary = .established) ∧
    ((combined.expected f).2.2 = .established ↔ f.supplemented = .established ∧ f.objectionPersists = .established) := by
  simp [combined, hearing, confirmation, review, FactStatus.all_eq_established_iff, FactStatus.and_eq_established_iff]

example : provision.reading.source = ⟨⟨.pending "foreign_law_ascertainment_interp2" "最高人民法院关于适用《中华人民共和国涉外民事关系法律适用法》若干问题的解释（二）", "2023-08-30", 3, "1"⟩,
       "当事人提供外国法律的，应当提交该国法律的具体规定并说明获得途径、效力情况、与案件争议的关联性等。外国法律为判例法的，还应当提交判例全文。"⟩ := rfl

example : hearing.reading.source = ⟨⟨.pending "foreign_law_ascertainment_interp2" "最高人民法院关于适用《中华人民共和国涉外民事关系法律适用法》若干问题的解释（二）", "2023-08-30", 5, "1"⟩,
       "查明的外国法律的相关材料均应当在法庭上出示。人民法院应当听取各方当事人对外国法律的内容及其理解与适用的意见。"⟩ := rfl

example : confirmation.reading.source = ⟨⟨.pending "foreign_law_ascertainment_interp2" "最高人民法院关于适用《中华人民共和国涉外民事关系法律适用法》若干问题的解释（二）", "2023-08-30", 8, "0"⟩,
       "人民法院对外国法律的内容及其理解与适用，根据以下情形分别作出处理：（一）当事人对外国法律的内容及其理解与适用均无异议的，人民法院可以予以确认；（二）当事人对外国法律的内容及其理解与适用有异议的，应当说明理由。人民法院认为有必要的，可以补充查明或者要求当事人补充提供材料。经过补充查明或者补充提供材料，当事人仍有异议的，由人民法院审查认定；（三）外国法律的内容已为人民法院生效裁判所认定的，人民法院应当予以确认，但有相反证据足以推翻的除外。"⟩ := rfl


/-- A non-case-law input does not engage the additional case-law submission. -/
theorem non_case_law (f : Facts) (h : f.caseLaw = .negated) :
    (combined.expected f).1.1.2 = .negated := by
  simp [combined, provision, h, FactStatus.negated_and, FactStatus.and_negated]

/-- Established prior recognition does not compel confirmation when rebuttal is sufficient. -/
theorem sufficient_rebuttal (f : Facts) (h : f.sufficientContraryEvidence = .established) :
    (combined.expected f).2.1.2.2 = .negated := by
  simp [combined, confirmation, h, FactStatus.not, FactStatus.and_negated]

/-- No objection permits confirmation, without asserting an actual confirmation. -/
theorem no_objection_permission (f : Facts) (h : f.noObjections = .established) :
    (combined.expected f).2.1.1.1 = .established := by
  simp [combined, confirmation, h]

end CnLaw.Semantics.ForeignLawAscertainment.MaterialConfirmation
