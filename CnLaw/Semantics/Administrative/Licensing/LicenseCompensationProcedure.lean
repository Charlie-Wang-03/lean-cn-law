import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-! 法释〔2009〕20号第十四、十五条：2009-11-09通过，2010-01-04施行。 -/
namespace CnLaw.Semantics.Administrative.Licensing.LicenseCompensationProcedure
open CnLaw CnLaw.Organization CnLaw.Interpretation

@[legal_model] structure ProcedureFacts where
  changedUnderArt8 : FactStatus
  onlyCompensation : FactStatus
  applied : FactStatus
  noReplyInPeriod : FactStatus
  decision : FactStatus
  dissatisfied : FactStatus

@[legal_model] structure StandardFacts where
  changeOrWithdrawal : FactStatus
  noStandard : FactStatus
  art12Item2 : FactStatus

@[legal_model] def procedure : LegalModel (ProcedureFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "fashi_2009_20" "最高人民法院关于审理行政许可案件若干问题的规定", "2009-11-09", .ordinary 14, "1"⟩
                 quotation := "行政机关依据行政许可法第八条第二款规定变更或者撤回已经生效的行政许可，公民、法人或者其他组织仅主张行政补偿的，应当先向行政机关提出申请；行政机关在法定期限或者合理期限内不予答复或者对行政机关作出的补偿决定不服的，可以依法提起行政诉讼。" }
     methods := [.literal]
     conclusion := "先申请要求及不答复、对决定不服两条诉讼路径。"
     scopeNote := "两路径以先申请为条件，不判断其他起诉条件或并提请求。"
     supporting := [{ source := { provision := ⟨.registered "cn_04_043", "2019-04-23", .ordinary 8, "2"⟩
                                  quotation := "行政许可所依据的法律、法规、规章修改或者废止，或者准予行政许可所依据的客观情况发生重大变化的，为了公共利益的需要，行政机关可以依法变更或者撤回已经生效的行政许可。由此给公民、法人或者其他组织造成财产损失的，行政机关应当依法给予补偿。" }, role := .relatedProvision, scopeNote := "第十四条援引的变更、撤回及补偿。" }]
     externalFacts := ["变更撤回、请求、申请、期限内不答复、决定及不服由外部核定。"] },
   fun f => let scope := f.changedUnderArt8.and f.onlyCompensation
     (scope, scope.and (f.applied.and f.noReplyInPeriod),
       scope.and (f.applied.and (f.decision.and f.dissatisfied)))⟩

@[legal_model] def standards : LegalModel (StandardFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "fashi_2009_20" "最高人民法院关于审理行政许可案件若干问题的规定", "2009-11-09", .ordinary 15, "1"⟩
                 quotation := "法律、法规、规章或者规范性文件对变更或者撤回行政许可的补偿标准未作规定的，一般在实际损失范围内确定补偿数额；行政许可属于行政许可法第十二条第（二）项规定情形的，一般按照实际投入的损失确定补偿数额。" }
     methods := [.literal]
     conclusion := "无规定标准时区分一般实际损失口径和第十二条第二项实际投入损失口径。"
     scopeNote := "两项均为一般规则，不计算金额，不排除例外；已有标准另行适用。"
     supporting := [{ source := { provision := ⟨.registered "cn_04_043", "2019-04-23", .ordinary 12, "1.2"⟩
                                  quotation := "有限自然资源开发利用、公共资源配置以及直接关系公共利益的特定行业的市场准入等，需要赋予特定权利的事项；" }, role := .relatedProvision, scopeNote := "第十五条援引的事项范围。" }]
     externalFacts := ["变更撤回、是否存在规定标准及许可事项类别由外部核定。"] },
   fun f => (f.changeOrWithdrawal.and (f.noStandard.and f.art12Item2.not), f.changeOrWithdrawal.and (f.noStandard.and f.art12Item2))⟩

@[legal_model] def combined : LegalModel (ProcedureFacts → StandardFacts → (FactStatus × FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := procedure.reading.source
     methods := [.literal]
     conclusion := "组合先申请、两条诉讼路径及两项一般标准口径。"
     scopeNote := "输入分别核定，不推断金额或最终诉讼结果。"
     supporting := [{ source := standards.reading.source, role := .relatedProvision
                      scopeNote := "第十五条完整规定补偿标准。" }] ++
       procedure.reading.supporting ++ standards.reading.supporting
     externalFacts := ["各输入事实由外部核定。"] },
   fun p s => (procedure.expected p, standards.expected s)⟩

theorem combined_components (p : ProcedureFacts) (s : StandardFacts) :
    ((combined.expected p s).1.1 = .established ↔ p.changedUnderArt8 = .established ∧ p.onlyCompensation = .established) ∧
    ((combined.expected p s).1.2.1 = .established ↔ p.changedUnderArt8 = .established ∧ p.onlyCompensation = .established ∧ p.applied = .established ∧ p.noReplyInPeriod = .established) ∧
    ((combined.expected p s).1.2.2 = .established ↔ p.changedUnderArt8 = .established ∧ p.onlyCompensation = .established ∧ p.applied = .established ∧ p.decision = .established ∧ p.dissatisfied = .established) ∧
    ((combined.expected p s).2.1 = .established ↔ s.changeOrWithdrawal = .established ∧ s.noStandard = .established ∧ s.art12Item2 = .negated) ∧
    ((combined.expected p s).2.2 = .established ↔ s.changeOrWithdrawal = .established ∧ s.noStandard = .established ∧ s.art12Item2 = .established) := by
  simp only [combined, procedure, standards, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, and_assoc, iff_self, true_and]

theorem combined_negated (p : ProcedureFacts) (s : StandardFacts) :
    ((combined.expected p s).1.1 = .negated ↔ p.changedUnderArt8 = .negated ∨ p.onlyCompensation = .negated) ∧
    ((combined.expected p s).1.2.1 = .negated ↔ p.changedUnderArt8 = .negated ∨ p.onlyCompensation = .negated ∨ p.applied = .negated ∨ p.noReplyInPeriod = .negated) ∧
    ((combined.expected p s).1.2.2 = .negated ↔ p.changedUnderArt8 = .negated ∨ p.onlyCompensation = .negated ∨ p.applied = .negated ∨ p.decision = .negated ∨ p.dissatisfied = .negated) ∧
    ((combined.expected p s).2.1 = .negated ↔ s.changeOrWithdrawal = .negated ∨ s.noStandard = .negated ∨ s.art12Item2 = .established) ∧
    ((combined.expected p s).2.2 = .negated ↔ s.changeOrWithdrawal = .negated ∨ s.noStandard = .negated ∨ s.art12Item2 = .negated) := by
  simp only [combined, procedure, standards, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, or_assoc, iff_self, true_and]

example : (procedure.expected ⟨.established, .established, .established, .undetermined, .negated, .undetermined⟩).2.1 = .undetermined := by decide
example : (procedure.expected ⟨.established, .established, .established, .negated, .established, .established⟩).2.2 = .established := by decide
example : (standards.expected ⟨.established, .established, .undetermined⟩) = (.undetermined, .undetermined) := by decide
example : (standards.expected ⟨.established, .negated, .established⟩) = (.negated, .negated) := by decide

example : procedure.reading.source.provision = ⟨.pending "fashi_2009_20" "最高人民法院关于审理行政许可案件若干问题的规定", "2009-11-09", .ordinary 14, "1"⟩ := rfl
example : standards.reading.source.provision = ⟨.pending "fashi_2009_20" "最高人民法院关于审理行政许可案件若干问题的规定", "2009-11-09", .ordinary 15, "1"⟩ := rfl
example : procedure.reading.source.quotation = "行政机关依据行政许可法第八条第二款规定变更或者撤回已经生效的行政许可，公民、法人或者其他组织仅主张行政补偿的，应当先向行政机关提出申请；行政机关在法定期限或者合理期限内不予答复或者对行政机关作出的补偿决定不服的，可以依法提起行政诉讼。" := rfl
example : standards.reading.source.quotation = "法律、法规、规章或者规范性文件对变更或者撤回行政许可的补偿标准未作规定的，一般在实际损失范围内确定补偿数额；行政许可属于行政许可法第十二条第（二）项规定情形的，一般按照实际投入的损失确定补偿数额。" := rfl
example : procedure.reading.source.provision.article ≠ .ordinary 15 := by decide
example : standards.reading.source.provision.article ≠ .ordinary 14 := by decide
example : procedure.reading.source.provision.law ≠ .registered "cn_04_043" := by decide

theorem combined_undetermined (p : ProcedureFacts) (s : StandardFacts) :
    ((combined.expected p s).1.1 = .undetermined ↔ (combined.expected p s).1.1 ≠ .established ∧ (combined.expected p s).1.1 ≠ .negated) ∧
    ((combined.expected p s).1.2.1 = .undetermined ↔ (combined.expected p s).1.2.1 ≠ .established ∧ (combined.expected p s).1.2.1 ≠ .negated) ∧
    ((combined.expected p s).1.2.2 = .undetermined ↔ (combined.expected p s).1.2.2 ≠ .established ∧ (combined.expected p s).1.2.2 ≠ .negated) ∧
    ((combined.expected p s).2.1 = .undetermined ↔ (combined.expected p s).2.1 ≠ .established ∧ (combined.expected p s).2.1 ≠ .negated) ∧
    ((combined.expected p s).2.2 = .undetermined ↔ (combined.expected p s).2.2 ≠ .established ∧ (combined.expected p s).2.2 ≠ .negated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases h : (combined.expected p s).1.1 <;> simp
  · cases h : (combined.expected p s).1.2.1 <;> simp
  · cases h : (combined.expected p s).1.2.2 <;> simp
  · cases h : (combined.expected p s).2.1 <;> simp
  · cases h : (combined.expected p s).2.2 <;> simp

example : (procedure.reading.supporting.map fun x => x.source.provision) = [⟨.registered "cn_04_043", "2019-04-23", .ordinary 8, "2"⟩] := rfl
example : (standards.reading.supporting.map fun x => x.source.provision) = [⟨.registered "cn_04_043", "2019-04-23", .ordinary 12, "1.2"⟩] := rfl
example : (procedure.reading.supporting.map fun x => x.source.quotation) = ["行政许可所依据的法律、法规、规章修改或者废止，或者准予行政许可所依据的客观情况发生重大变化的，为了公共利益的需要，行政机关可以依法变更或者撤回已经生效的行政许可。由此给公民、法人或者其他组织造成财产损失的，行政机关应当依法给予补偿。"] := rfl
example : (standards.reading.supporting.map fun x => x.source.quotation) = ["有限自然资源开发利用、公共资源配置以及直接关系公共利益的特定行业的市场准入等，需要赋予特定权利的事项；"] := rfl
example : combined.reading.supporting.length = 3 := rfl

example : (combined.reading.supporting.map fun x => x.source.provision) =
  [⟨.pending "fashi_2009_20" "最高人民法院关于审理行政许可案件若干问题的规定", "2009-11-09", .ordinary 15, "1"⟩,
   ⟨.registered "cn_04_043", "2019-04-23", .ordinary 8, "2"⟩,
   ⟨.registered "cn_04_043", "2019-04-23", .ordinary 12, "1.2"⟩] := rfl
example : (procedure.expected ⟨.established, .negated, .established, .established, .negated, .negated⟩).1 = .negated := by decide
example : (procedure.expected ⟨.established, .established, .negated, .established, .negated, .negated⟩).2.1 = .negated := by decide
example : (standards.expected ⟨.established, .established, .negated⟩) = (.established, .negated) := by decide
example : (standards.expected ⟨.established, .established, .established⟩) = (.negated, .established) := by decide

/-! ## 第十五条备选读法：第十二条第（二）项事项的具体化指引读法 -/

/-- 第十五条备选解释（具体化指引读法）：第二句不是以第十二条第（二）项特别类别排斥第一句
的一般实际损失裁量框架，而是在该框架内针对该项事项给出具体化裁量指引；两口径在该事项上并存。 -/
@[legal_model] def standardsConcretization : LegalModel (StandardFacts → FactStatus × FactStatus) :=
  ⟨{ source := standards.reading.source
     methods := [.literal, .systematic]
     conclusion := "无规定标准时，第十二条第（二）项事项仍落入一般实际损失框架；第二句仅为其具体化裁量指引，两口径在该事项上并存。"
     scopeNote := "与 `standards` 的特别类别优先读法并列登记为待法学复核的备选解释，不自行选定现行结论，不计算金额。"
     supporting := standards.reading.supporting
     externalFacts := ["变更撤回、是否存在规定标准及许可事项类别由外部核定。"] },
   fun f => (f.changeOrWithdrawal.and f.noStandard,
     f.changeOrWithdrawal.and (f.noStandard.and f.art12Item2))⟩

/-- 特别类别优先读法候选（`standards` 现行解释立场）：第一句一般实际损失口径仅适用于
不属于第十二条第（二）项的事项。 -/
@[legal_model] def standardsSpecialPriorityCandidate : Candidate StandardFacts where
  id := "fashi_2009_20_art15_special_priority"
  provisionId := "fashi_2009_20#art15"
  methods := [.literal]
  basis := { kind := .judicialInterpretation, sourceTitle := "最高人民法院关于审理行政许可案件若干问题的规定", documentNumber := "法释〔2009〕20号", effectiveDate := some 20100104 }
  status := .unverified
  applies := fun _ => True
  holds := fun f => (standards.expected f).1 = .established

/-- 具体化指引读法候选：第十二条第（二）项事项仍适用第一句一般实际损失口径，
第二句为该项事项的具体化裁量指引。 -/
@[legal_model] def standardsConcretizationCandidate : Candidate StandardFacts where
  id := "fashi_2009_20_art15_concretization"
  provisionId := "fashi_2009_20#art15"
  methods := [.literal, .systematic]
  basis := { kind := .judicialInterpretation, sourceTitle := "最高人民法院关于审理行政许可案件若干问题的规定", documentNumber := "法释〔2009〕20号", effectiveDate := some 20100104 }
  status := .unverified
  applies := fun _ => True
  holds := fun f => (standardsConcretization.expected f).1 = .established

@[legal_model] def standardsReadingCandidates : LegalModel (Candidate StandardFacts × Candidate StandardFacts) :=
  standards.withExpected (standardsSpecialPriorityCandidate, standardsConcretizationCandidate)
    "第十五条一般实际损失口径的两条候选解释并列登记：特别类别优先读法与具体化指引读法；提交法学复核裁断前不作默认选择。"
    "两候选均为未核实状态，不进入现行规则集；分歧输入条件见 `standards_readings_diverge_iff`。"

theorem standards_special_components (f : StandardFacts) :
    ((standards.expected f).1 = .established ↔ f.changeOrWithdrawal = .established ∧ f.noStandard = .established ∧ f.art12Item2 = .negated) ∧
    ((standards.expected f).2 = .established ↔ f.changeOrWithdrawal = .established ∧ f.noStandard = .established ∧ f.art12Item2 = .established) := by
  simp only [standards, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, iff_self, true_and]

theorem standards_special_negated (f : StandardFacts) :
    ((standards.expected f).1 = .negated ↔ f.changeOrWithdrawal = .negated ∨ f.noStandard = .negated ∨ f.art12Item2 = .established) ∧
    ((standards.expected f).2 = .negated ↔ f.changeOrWithdrawal = .negated ∨ f.noStandard = .negated ∨ f.art12Item2 = .negated) := by
  simp only [standards, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, iff_self, true_and]

theorem standards_concretization_components (f : StandardFacts) :
    ((standardsConcretization.expected f).1 = .established ↔ f.changeOrWithdrawal = .established ∧ f.noStandard = .established) ∧
    ((standardsConcretization.expected f).2 = .established ↔ f.changeOrWithdrawal = .established ∧ f.noStandard = .established ∧ f.art12Item2 = .established) := by
  simp only [standardsConcretization, FactStatus.and_eq_established_iff, iff_self, true_and]

theorem standards_concretization_negated (f : StandardFacts) :
    ((standardsConcretization.expected f).1 = .negated ↔ f.changeOrWithdrawal = .negated ∨ f.noStandard = .negated) ∧
    ((standardsConcretization.expected f).2 = .negated ↔ f.changeOrWithdrawal = .negated ∨ f.noStandard = .negated ∨ f.art12Item2 = .negated) := by
  simp only [standardsConcretization, FactStatus.and_eq_negated_iff, iff_self, true_and]

/-- 两读法输出不同的全部输入条件。设 `s = 变更撤回 ∧ 无规定标准`：
- `s` 成立且事项类别待查时，特别类别优先读法下一般实际损失口径因类别否定项待查而待核，
  具体化指引读法下该口径已成立；
- 事项类别成立且 `s` 未获否定（成立或待查）时，特别类别优先读法否定一般实际损失口径，
  具体化指引读法下该口径与 `s` 同值。
第二分量（实际投入损失口径）在两读法下恒同。 -/
theorem standards_readings_diverge_iff (f : StandardFacts) :
    ((standards.expected f).1 ≠ (standardsConcretization.expected f).1 ∨
     (standards.expected f).2 ≠ (standardsConcretization.expected f).2) ↔
    (f.changeOrWithdrawal.and f.noStandard = .established ∧ f.art12Item2 = .undetermined) ∨
    (f.art12Item2 = .established ∧ f.changeOrWithdrawal.and f.noStandard ≠ .negated) := by
  rcases f with ⟨c, n, t⟩
  cases c <;> cases n <;> cases t <;> decide

/-- 两读法在事项类别被否定时输出恒同：两读法第一分量同为变更撤回与无规定标准的合取。 -/
theorem standards_readings_agree_of_item2_negated (f : StandardFacts) (h : f.art12Item2 = .negated) :
    standards.expected f = standardsConcretization.expected f := by
  rcases f with ⟨c, n, t⟩
  simp only at h
  subst h
  cases c <;> cases n <;> decide

theorem standards_special_priority_candidate_unverified :
    standardsSpecialPriorityCandidate.status = .unverified := by decide

theorem standards_special_priority_candidate_not_current :
    standardsSpecialPriorityCandidate.isCurrent = false :=
  unverified_not_in_current _ standards_special_priority_candidate_unverified

theorem standards_concretization_candidate_unverified :
    standardsConcretizationCandidate.status = .unverified := by decide

theorem standards_concretization_candidate_not_current :
    standardsConcretizationCandidate.isCurrent = false :=
  unverified_not_in_current _ standards_concretization_candidate_unverified

/-- 组合模型登记的元组即公开的特别类别优先候选与具体化指引候选，位置不可互换。 -/
theorem standards_reading_candidates_expected :
    standardsReadingCandidates.expected =
      (standardsSpecialPriorityCandidate, standardsConcretizationCandidate) := rfl

theorem standards_reading_candidates_fst :
    standardsReadingCandidates.expected.1 = standardsSpecialPriorityCandidate := rfl

theorem standards_reading_candidates_snd :
    standardsReadingCandidates.expected.2 = standardsConcretizationCandidate := rfl

/-- 特别类别优先候选的 `holds` 与 `standards` 第一分量相连。 -/
theorem standards_special_priority_candidate_holds_iff (f : StandardFacts) :
    standardsSpecialPriorityCandidate.holds f ↔ (standards.expected f).1 = .established := by
  rfl

/-- 具体化指引候选的 `holds` 与 `standardsConcretization` 第一分量相连。 -/
theorem standards_concretization_candidate_holds_iff (f : StandardFacts) :
    standardsConcretizationCandidate.holds f ↔ (standardsConcretization.expected f).1 = .established := by
  rfl

theorem standards_special_priority_candidate_effective_date :
    standardsSpecialPriorityCandidate.basis.effectiveDate = some 20100104 := by decide

theorem standards_concretization_candidate_effective_date :
    standardsConcretizationCandidate.basis.effectiveDate = some 20100104 := by decide

/-- 分歧见证：变更撤回与无规定标准均成立、事项属第十二条第（二）项时，
特别类别优先读法否定一般实际损失口径，具体化指引读法肯定该口径。 -/
example : (standards.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (standardsConcretization.expected ⟨.established, .established, .established⟩).1 = .established := by decide

/-- 分歧见证：事项类别待查时，特别类别优先读法下一般实际损失口径待核，具体化指引读法下已成立。 -/
example : (standards.expected ⟨.established, .established, .undetermined⟩).1 = .undetermined ∧
    (standardsConcretization.expected ⟨.established, .established, .undetermined⟩).1 = .established := by decide

/-! ## 第十四条相邻分支：机关未经申请依职权主动作出补偿决定或主动拒绝补偿时的救济路径 -/

/-- 第十四条救济路径的统一事实输入：在申请后两条路径的输入之外，增加机关未经申请
依职权主动作出补偿决定、主动拒绝补偿两项事实。 -/
@[legal_model] structure RemedyFacts where
  changedUnderArt8 : FactStatus
  onlyCompensation : FactStatus
  applied : FactStatus
  noReplyInPeriod : FactStatus
  decision : FactStatus
  exOfficioDecision : FactStatus
  exOfficioRefusal : FactStatus
  dissatisfied : FactStatus

/-- 第十四条四条救济路径：申请后不答复、申请后对补偿决定不服两条申请类路径，与机关未经申请
依职权主动作出补偿决定、主动拒绝补偿两条依职权类路径；申请类与依职权类跨组互斥。
组内两条路径按外部事实分别触发，模型不对组内事实设互斥约定，故组内两条路径在部分输入下
可同时成立（见 `application_paths_can_coexist`、`ex_officio_paths_can_coexist`）。 -/
@[legal_model] def remedyBranches : LegalModel (RemedyFacts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := procedure.reading.source
     methods := [.literal, .systematic]
     conclusion := "申请类与依职权类跨组互斥：申请后两条路径以已申请为条件，依职权两条路径以未经申请为条件；组内两条路径按外部事实分别触发，模型不设组内互斥约定，同一输入下组内两条路径可同时成立。"
     scopeNote := "依职权路径为体系解释分支，先申请要求仅约束相对人仅主张补偿的申请路径；组内互斥未作约定，组内外部事实由外部核定；受案范围、起诉期限等其他起诉条件另行核定。"
     supporting := procedure.reading.supporting
     externalFacts := ["变更撤回、请求、申请、期限内不答复、决定、依职权决定或拒绝及不服由外部核定。"] },
   fun f =>
     let scope := f.changedUnderArt8.and f.onlyCompensation
     (scope,
       scope.and (f.applied.and f.noReplyInPeriod),
       scope.and (f.applied.and (f.decision.and f.dissatisfied)),
       scope.and (f.applied.not.and (f.exOfficioDecision.and f.dissatisfied)),
       scope.and (f.applied.not.and (f.exOfficioRefusal.and f.dissatisfied)))⟩

theorem remedy_branches_components (f : RemedyFacts) :
    ((remedyBranches.expected f).1 = .established ↔ f.changedUnderArt8 = .established ∧ f.onlyCompensation = .established) ∧
    ((remedyBranches.expected f).2.1 = .established ↔ f.changedUnderArt8 = .established ∧ f.onlyCompensation = .established ∧ f.applied = .established ∧ f.noReplyInPeriod = .established) ∧
    ((remedyBranches.expected f).2.2.1 = .established ↔ f.changedUnderArt8 = .established ∧ f.onlyCompensation = .established ∧ f.applied = .established ∧ f.decision = .established ∧ f.dissatisfied = .established) ∧
    ((remedyBranches.expected f).2.2.2.1 = .established ↔ f.changedUnderArt8 = .established ∧ f.onlyCompensation = .established ∧ f.applied = .negated ∧ f.exOfficioDecision = .established ∧ f.dissatisfied = .established) ∧
    ((remedyBranches.expected f).2.2.2.2 = .established ↔ f.changedUnderArt8 = .established ∧ f.onlyCompensation = .established ∧ f.applied = .negated ∧ f.exOfficioRefusal = .established ∧ f.dissatisfied = .established) := by
  simp only [remedyBranches, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    and_assoc, iff_self, true_and]

theorem remedy_branches_negated (f : RemedyFacts) :
    ((remedyBranches.expected f).2.1 = .negated ↔ f.changedUnderArt8 = .negated ∨ f.onlyCompensation = .negated ∨ f.applied = .negated ∨ f.noReplyInPeriod = .negated) ∧
    ((remedyBranches.expected f).2.2.1 = .negated ↔ f.changedUnderArt8 = .negated ∨ f.onlyCompensation = .negated ∨ f.applied = .negated ∨ f.decision = .negated ∨ f.dissatisfied = .negated) ∧
    ((remedyBranches.expected f).2.2.2.1 = .negated ↔ f.changedUnderArt8 = .negated ∨ f.onlyCompensation = .negated ∨ f.applied = .established ∨ f.exOfficioDecision = .negated ∨ f.dissatisfied = .negated) ∧
    ((remedyBranches.expected f).2.2.2.2 = .negated ↔ f.changedUnderArt8 = .negated ∨ f.onlyCompensation = .negated ∨ f.applied = .established ∨ f.exOfficioRefusal = .negated ∨ f.dissatisfied = .negated) := by
  simp only [remedyBranches, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    or_assoc, iff_self, true_and]

/-- 依职权主动决定路径成立时，第十四条申请后两条路径均被否定。 -/
theorem ex_officio_decision_excludes_application_paths (f : RemedyFacts)
    (h : (remedyBranches.expected f).2.2.2.1 = .established) :
    (remedyBranches.expected f).2.1 = .negated ∧ (remedyBranches.expected f).2.2.1 = .negated := by
  have ha : f.applied = .negated := ((remedy_branches_components f).2.2.2.1.mp h).2.2.1
  simp [remedyBranches, ha, FactStatus.negated_and, FactStatus.and_negated]

/-- 依职权主动拒绝补偿路径成立时，第十四条申请后两条路径均被否定。 -/
theorem ex_officio_refusal_excludes_application_paths (f : RemedyFacts)
    (h : (remedyBranches.expected f).2.2.2.2 = .established) :
    (remedyBranches.expected f).2.1 = .negated ∧ (remedyBranches.expected f).2.2.1 = .negated := by
  have ha : f.applied = .negated := ((remedy_branches_components f).2.2.2.2.mp h).2.2.1
  simp [remedyBranches, ha, FactStatus.negated_and, FactStatus.and_negated]

/-- 第十四条申请后任一路径成立时，两条依职权路径均被否定。 -/
theorem application_paths_exclude_ex_officio (f : RemedyFacts)
    (h : (remedyBranches.expected f).2.1 = .established ∨ (remedyBranches.expected f).2.2.1 = .established) :
    (remedyBranches.expected f).2.2.2.1 = .negated ∧ (remedyBranches.expected f).2.2.2.2 = .negated := by
  have ha : f.applied = .established := by
    rcases h with h | h
    · exact ((remedy_branches_components f).2.1.mp h).2.2.1
    · exact ((remedy_branches_components f).2.2.1.mp h).2.2.1
  have hnot : FactStatus.established.not = .negated := rfl
  simp [remedyBranches, ha, hnot, FactStatus.negated_and, FactStatus.and_negated]

/-- 申请状态待核时，四条救济路径均不成立。 -/
theorem remedy_branches_none_established_of_application_undetermined (f : RemedyFacts)
    (h : f.applied = .undetermined) :
    (remedyBranches.expected f).2.1 ≠ .established ∧
    (remedyBranches.expected f).2.2.1 ≠ .established ∧
    (remedyBranches.expected f).2.2.2.1 ≠ .established ∧
    (remedyBranches.expected f).2.2.2.2 ≠ .established := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he; have hc := ((remedy_branches_components f).2.1.mp he).2.2.1; rw [h] at hc; exact absurd hc (by decide)
  · intro he; have hc := ((remedy_branches_components f).2.2.1.mp he).2.2.1; rw [h] at hc; exact absurd hc (by decide)
  · intro he; have hc := ((remedy_branches_components f).2.2.2.1.mp he).2.2.1; rw [h] at hc; exact absurd hc (by decide)
  · intro he; have hc := ((remedy_branches_components f).2.2.2.2.mp he).2.2.1; rw [h] at hc; exact absurd hc (by decide)

/-- 申请组内两条路径可同时成立的全部输入条件：两条路径共用范围与已申请条件，
且期限内不答复、已作出补偿决定、相对人不服三项事实同时成立。 -/
theorem application_paths_coexist_iff (f : RemedyFacts) :
    ((remedyBranches.expected f).2.1 = .established ∧ (remedyBranches.expected f).2.2.1 = .established) ↔
    f.changedUnderArt8 = .established ∧ f.onlyCompensation = .established ∧ f.applied = .established ∧
      f.noReplyInPeriod = .established ∧ f.decision = .established ∧ f.dissatisfied = .established := by
  rw [(remedy_branches_components f).2.1, (remedy_branches_components f).2.2.1]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨_, _, _, h5, h6⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2, h3, h4⟩, ⟨h1, h2, h3, h5, h6⟩⟩

/-- 依职权组内两条路径可同时成立的全部输入条件：两条路径共用范围与未申请条件，
且主动作出补偿决定、主动拒绝补偿、相对人不服三项事实同时成立。 -/
theorem ex_officio_paths_coexist_iff (f : RemedyFacts) :
    ((remedyBranches.expected f).2.2.2.1 = .established ∧ (remedyBranches.expected f).2.2.2.2 = .established) ↔
    f.changedUnderArt8 = .established ∧ f.onlyCompensation = .established ∧ f.applied = .negated ∧
      f.exOfficioDecision = .established ∧ f.exOfficioRefusal = .established ∧ f.dissatisfied = .established := by
  rw [(remedy_branches_components f).2.2.2.1, (remedy_branches_components f).2.2.2.2]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h6⟩, ⟨_, _, _, h5, _⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2, h3, h4, h6⟩, ⟨h1, h2, h3, h5, h6⟩⟩

/-- 见证：申请组内两条路径可同时成立（组内事实在模型中相互独立，未设互斥约定）。 -/
theorem application_paths_can_coexist :
    ∃ f : RemedyFacts, (remedyBranches.expected f).2.1 = .established ∧
      (remedyBranches.expected f).2.2.1 = .established :=
  ⟨⟨.established, .established, .established, .established, .established, .undetermined, .undetermined, .established⟩,
    by decide⟩

/-- 见证：依职权组内两条路径可同时成立（组内事实在模型中相互独立，未设互斥约定）。 -/
theorem ex_officio_paths_can_coexist :
    ∃ f : RemedyFacts, (remedyBranches.expected f).2.2.2.1 = .established ∧
      (remedyBranches.expected f).2.2.2.2 = .established :=
  ⟨⟨.established, .established, .negated, .undetermined, .undetermined, .established, .established, .established⟩,
    by decide⟩

/-- 见证：未申请、机关依职权主动作出补偿决定、相对人不服时，依职权决定路径成立，
第十四条申请后两条路径及主动拒绝路径均被否定。 -/
example : (remedyBranches.expected ⟨.established, .established, .negated, .undetermined, .undetermined, .established, .negated, .established⟩).2.1 = .negated ∧
    (remedyBranches.expected ⟨.established, .established, .negated, .undetermined, .undetermined, .established, .negated, .established⟩).2.2.1 = .negated ∧
    (remedyBranches.expected ⟨.established, .established, .negated, .undetermined, .undetermined, .established, .negated, .established⟩).2.2.2.1 = .established ∧
    (remedyBranches.expected ⟨.established, .established, .negated, .undetermined, .undetermined, .established, .negated, .established⟩).2.2.2.2 = .negated := by decide

/-- 见证：未申请、机关依职权主动拒绝补偿、相对人不服时，依职权拒绝路径成立，
第十四条申请后两条路径及主动决定路径均被否定。 -/
example : (remedyBranches.expected ⟨.established, .established, .negated, .undetermined, .undetermined, .negated, .established, .established⟩).2.1 = .negated ∧
    (remedyBranches.expected ⟨.established, .established, .negated, .undetermined, .undetermined, .negated, .established, .established⟩).2.2.1 = .negated ∧
    (remedyBranches.expected ⟨.established, .established, .negated, .undetermined, .undetermined, .negated, .established, .established⟩).2.2.2.1 = .negated ∧
    (remedyBranches.expected ⟨.established, .established, .negated, .undetermined, .undetermined, .negated, .established, .established⟩).2.2.2.2 = .established := by decide

end CnLaw.Semantics.Administrative.Licensing.LicenseCompensationProcedure
