import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

namespace CnLaw.Semantics.Procedural.CriminalProcedure.PrivateProsecutionIntake
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  outsideScope : FactStatus
  noEvidence : FactStatus
  limitationExpired : FactStatus
  defendantDead : FactStatus
  defendantMissing : FactStatus
  priorWithdrawal : FactStatus
  insufficientReason : FactStatus
  sameFacts : FactStatus
  priorMediation : FactStatus
  regretted : FactStatus
  secondCategory : FactStatus
  policeInvestigating : FactStatus
  prosecutionReview : FactStatus
  juvenileDecisionChallenge : FactStatus
  refusesWithdrawal : FactStatus

@[legal_model] def intake : LegalModel (Facts → FactStatus × FactStatus) :=
 ⟨{ source := { provision := ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 320, "2"⟩, quotation := "具有下列情形之一的，应当说服自诉人撤回起诉；自诉人不撤回起诉的，裁定不予受理：（一）不属于本解释第一条规定的案件的；（二）缺乏罪证的；（三）犯罪已过追诉时效期限的；（四）被告人死亡的；（五）被告人下落不明的；（六）除因证据不足而撤诉的以外，自诉人撤诉后，就同一事实又告诉的；（七）经人民法院调解结案后，自诉人反悔，就同一事实再行告诉的；（八）属于本解释第一条第二项规定的案件，公安机关正在立案侦查或者人民检察院正在审查起诉的；（九）不服人民检察院对未成年犯罪嫌疑人作出的附条件不起诉决定或者附条件不起诉考验期满后作出的不起诉决定，向人民法院起诉的。" }
    methods := [.literal]
    conclusion := "九项情形任一成立时劝撤；不撤回时裁定不予受理。"
    scopeNote := "审查阶段；事实未明不视为不存在。"
    externalFacts := ["各项事实、同一事实、撤诉原因和是否撤回由外部查明。"] },
   fun f =>
    let grounds := f.outsideScope.or (f.noEvidence.or (f.limitationExpired.or
      (f.defendantDead.or (f.defendantMissing.or
      ((f.priorWithdrawal.and (f.insufficientReason.not.and f.sameFacts)).or
      ((f.priorMediation.and (f.regretted.and f.sameFacts)).or
      ((f.secondCategory.and (f.policeInvestigating.or f.prosecutionReview)).or
       f.juvenileDecisionChallenge)))))))
    (grounds, grounds.and f.refusesWithdrawal)⟩

@[legal_model] structure PostFilingFacts where
  filed : FactStatus
  noEvidence : FactStatus
  cannotSupplement : FactStatus
  priorWithdrawalOrDismissal : FactStatus
  newSufficientEvidence : FactStatus
  prosecutionAgain : FactStatus

@[legal_model] def postFiling : LegalModel (PostFilingFacts → FactStatus × FactStatus) :=
 ⟨{ source := { provision := ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 321, "1"⟩, quotation := "对已经立案，经审查缺乏罪证的自诉案件，自诉人提不出补充证据的，人民法院应当说服其撤回起诉或者裁定驳回起诉；自诉人撤回起诉或者被驳回起诉后，又提出了新的足以证明被告人有罪的证据，再次提起自诉的，人民法院应当受理。" }
    methods := [.literal]
    conclusion := "立案后缺乏罪证且不能补充时劝撤或者驳回；符合新证据再诉条件时受理。"
    scopeNote := "第一输出为两种方式的选择义务；再诉与其他条款衔接另核。"
    externalFacts := ["立案、证据、此前撤回或驳回及再次起诉均由外部查明。"] },
   fun f => (f.filed.and (f.noEvidence.and f.cannotSupplement),
      f.priorWithdrawalOrDismissal.and (f.newSufficientEvidence.and f.prosecutionAgain))⟩

theorem post_filing_spec (f : PostFilingFacts) :
 (postFiling.expected f).1 = .established ↔
 f.filed = .established ∧ f.noEvidence = .established ∧ f.cannotSupplement = .established := by
 simp [postFiling, FactStatus.and_eq_established_iff]

theorem renewed_spec (f : PostFilingFacts) :
 (postFiling.expected f).2 = .established ↔
 f.priorWithdrawalOrDismissal = .established ∧ f.newSufficientEvidence = .established ∧
 f.prosecutionAgain = .established := by
 simp [postFiling, FactStatus.and_eq_established_iff]

theorem intake_grounds_spec (f : Facts) :
 (intake.expected f).1 = .established ↔
 f.outsideScope = .established ∨ f.noEvidence = .established ∨
 f.limitationExpired = .established ∨ f.defendantDead = .established ∨
 f.defendantMissing = .established ∨
 (f.priorWithdrawal = .established ∧ f.insufficientReason = .negated ∧ f.sameFacts = .established) ∨
 (f.priorMediation = .established ∧ f.regretted = .established ∧ f.sameFacts = .established) ∨
 (f.secondCategory = .established ∧ (f.policeInvestigating = .established ∨ f.prosecutionReview = .established)) ∨
 f.juvenileDecisionChallenge = .established := by
 simp [intake, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
   FactStatus.not_eq_established_iff]

theorem intake_refusal_spec (f : Facts) :
 (intake.expected f).2 = .established ↔
 (intake.expected f).1 = .established ∧ f.refusesWithdrawal = .established := by
 simp [intake, FactStatus.and_eq_established_iff]

example : postFiling.expected ⟨.established, .established, .undetermined, .negated, .negated, .negated⟩ = (.undetermined, .negated) := by decide
example : postFiling.expected ⟨.established, .established, .established, .negated, .negated, .negated⟩ = (.established, .negated) := by decide
example : intake.expected ⟨.negated, .negated, .negated, .negated, .negated, .established, .established, .established, .negated, .negated, .negated, .negated, .negated, .negated, .established⟩ = (.negated, .negated) := by decide
example : intake.expected ⟨.negated, .negated, .negated, .negated, .negated, .established, .negated, .established, .negated, .negated, .negated, .negated, .negated, .negated, .established⟩ = (.established, .established) := by decide

@[legal_model] structure PoliceFacts where
  secondCategory : FactStatus
  insufficient : FactStatus
  policeMayAccept : FactStatus
  possibleThreeYears : FactStatus

@[legal_model] def policeLink : LegalModel (PoliceFacts → FactStatus) :=
 ⟨{ source := { provision := ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 1, "1.2"⟩, quotation := "本项规定的案件，被害人直接向人民法院起诉的，人民法院应当依法受理。对其中证据不足，可以由公安机关受理的，或者认为对被告人可能判处三年有期徒刑以上刑罚的，应当告知被害人向公安机关报案，或者移送公安机关立案侦查。" }
    methods := [.literal]
    conclusion := "公安衔接的两个法定方式择一。"
    scopeNote := "不将可选择的移送视为必然义务。"
    externalFacts := ["案件类别、证据、公安受理可能性及法院对可能刑罚的判断。"] },
   fun f => f.secondCategory.and ((f.insufficient.and f.policeMayAccept).or f.possibleThreeYears)⟩

theorem police_spec (f : PoliceFacts) :
 policeLink.expected f = .established ↔ f.secondCategory = .established ∧
 ((f.insufficient = .established ∧ f.policeMayAccept = .established) ∨
 f.possibleThreeYears = .established) := by
 simp [policeLink, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

example : policeLink.expected ⟨.established, .established, .undetermined, .undetermined⟩ = .undetermined := by decide
example : policeLink.expected ⟨.established, .established, .negated, .established⟩ = .established := by decide

@[legal_model] structure AppealFacts where
  dissatisfied : FactStatus
  refusalRuling : FactStatus
  dismissalRuling : FactStatus
  secondCourtError : FactStatus

@[legal_model] def appeal : LegalModel (AppealFacts → FactStatus × (FactStatus × FactStatus)) :=
 ⟨{ source := { provision := ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 322, "1"⟩, quotation := "自诉人对不予受理或者驳回起诉的裁定不服的，可以提起上诉。" }
    methods := [.literal]
    conclusion := "可以上诉；二审确认错误时撤销并分别指令立案受理或审理。"
    scopeNote := "二审查明错误为独立外部事实。"
    supporting := [{ source := { provision := ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 322, "2"⟩, quotation := "第二审人民法院查明第一审人民法院作出的不予受理裁定有错误的，应当在撤销原裁定的同时，指令第一审人民法院立案受理；查明第一审人民法院驳回起诉裁定有错误的，应当在撤销原裁定的同时，指令第一审人民法院进行审理。" }, role := .relatedProvision, scopeNote := "二审纠错。" }]
    externalFacts := ["裁定类型、不服和二审是否查明错误。"] },
   fun f => (f.dissatisfied.and (f.refusalRuling.or f.dismissalRuling),
     (f.secondCourtError.and f.refusalRuling, f.secondCourtError.and f.dismissalRuling))⟩

theorem appeal_allowed_spec (f : AppealFacts) :
 (appeal.expected f).1 = .established ↔ f.dissatisfied = .established ∧
 (f.refusalRuling = .established ∨ f.dismissalRuling = .established) := by
 simp [appeal, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
theorem appeal_refusal_spec (f : AppealFacts) :
 (appeal.expected f).2.1 = .established ↔ f.secondCourtError = .established ∧ f.refusalRuling = .established := by
 simp [appeal, FactStatus.and_eq_established_iff]
theorem appeal_dismissal_spec (f : AppealFacts) :
 (appeal.expected f).2.2 = .established ↔ f.secondCourtError = .established ∧ f.dismissalRuling = .established := by
 simp [appeal, FactStatus.and_eq_established_iff]


/-- 法源定位：待登记语料，日期为通过日。 -/
theorem intake_source_location : intake.provision =
  ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 320, "2"⟩ := rfl

theorem postFiling_source_location : postFiling.provision =
  ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 321, "1"⟩ := rfl

theorem policeLink_source_location : policeLink.provision =
  ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 1, "1.2"⟩ := rfl

theorem appeal_source_location : appeal.provision =
  ⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 322, "1"⟩ := rfl

theorem appeal_supporting_location : appeal.supporting.map (·.provision) =
  [⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释", "2020-12-07", .ordinary 322, "2"⟩] := rfl

/-- 全域三态结果规格，包含待核输入。 -/
theorem intake_all_statuses (f : Facts) : intake.expected f =
  (f.outsideScope.or (f.noEvidence.or (f.limitationExpired.or (f.defendantDead.or (f.defendantMissing.or ((f.priorWithdrawal.and (f.insufficientReason.not.and f.sameFacts)).or ((f.priorMediation.and (f.regretted.and f.sameFacts)).or ((f.secondCategory.and (f.policeInvestigating.or f.prosecutionReview)).or f.juvenileDecisionChallenge))))))), (f.outsideScope.or (f.noEvidence.or (f.limitationExpired.or (f.defendantDead.or (f.defendantMissing.or ((f.priorWithdrawal.and (f.insufficientReason.not.and f.sameFacts)).or ((f.priorMediation.and (f.regretted.and f.sameFacts)).or ((f.secondCategory.and (f.policeInvestigating.or f.prosecutionReview)).or f.juvenileDecisionChallenge)))))))).and f.refusesWithdrawal) := rfl

theorem postFiling_all_statuses (f : PostFilingFacts) : postFiling.expected f =
  (f.filed.and (f.noEvidence.and f.cannotSupplement),
   f.priorWithdrawalOrDismissal.and (f.newSufficientEvidence.and f.prosecutionAgain)) := rfl

theorem policeLink_all_statuses (f : PoliceFacts) : policeLink.expected f =
  f.secondCategory.and ((f.insufficient.and f.policeMayAccept).or f.possibleThreeYears) := rfl

theorem appeal_all_statuses (f : AppealFacts) : appeal.expected f =
  (f.dissatisfied.and (f.refusalRuling.or f.dismissalRuling),
   (f.secondCourtError.and f.refusalRuling, f.secondCourtError.and f.dismissalRuling)) := rfl

end CnLaw.Semantics.Procedural.CriminalProcedure.PrivateProsecutionIntake
