import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第 34 至 41 条：申请的公布、实质审查与救济

2020 年第四次修正，2021 年 6 月 1 日施行。
仅核验公布条件、实质审查请求期间、视为撤回、驳回与复审、起诉期限的条件组合；
月数以外部核定的整月数表示。

-/

namespace CnLaw.Semantics.PatentExamination

open CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Organization

@[legal_auxiliary "三值逻辑 Bool 转换引理，非法律判断"]
private theorem ofBool_established (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三值逻辑析取引理，非法律判断"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定引理，非法律判断"]
private theorem not_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_source] def statuteText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_003", "2021-06-01", 35, "1"⟩
  quotation := "发明专利申请自申请日起三年内，国务院专利行政部门可以根据申请人随时提出的请求，对其申请进行实质审查；申请人无正当理由逾期不请求实质审查的，该申请即被视为撤回。"

/-- 第 34 条：初步审查符合要求后，自申请日起满十八个月即行公布；可按请求早日公布。 -/
@[legal_model] structure PublicationFacts where
  preliminaryAccepted : FactStatus
  monthsSinceFiling : Nat
  earlyRequest : Bool

@[legal_model] def publicationDue (f : PublicationFacts) : FactStatus :=
  f.preliminaryAccepted.and
    (FactStatus.ofBool (18 ≤ f.monthsSinceFiling || f.earlyRequest))

theorem publication_due_iff (f : PublicationFacts) :
    publicationDue f = .established ↔
      f.preliminaryAccepted = .established ∧
        (18 ≤ f.monthsSinceFiling ∨ f.earlyRequest = true) := by
  unfold publicationDue
  simp [FactStatus.and_eq_established_iff, ofBool_established]

/-- 第 35 条：申请人在自申请日起三年内请求实质审查；无正当理由逾期不请求视为撤回。 -/
@[legal_model] structure SubstantiveFacts where
  monthsSinceFiling : Nat
  request : FactStatus
  justifiedReason : FactStatus
  authorityNecessary : FactStatus

@[legal_model] def requestInTime (f : SubstantiveFacts) : FactStatus :=
  (FactStatus.ofBool (f.monthsSinceFiling ≤ 36)).and f.request

@[legal_model] def deemedWithdrawnNoRequest (f : SubstantiveFacts) : FactStatus :=
  (FactStatus.ofBool (36 < f.monthsSinceFiling)).and
    (f.request.not.and f.justifiedReason.not)

@[legal_model] def examinationTriggered (f : SubstantiveFacts) : FactStatus :=
  (requestInTime f).or f.authorityNecessary

theorem request_in_time_iff (f : SubstantiveFacts) :
    requestInTime f = .established ↔
      f.monthsSinceFiling ≤ 36 ∧ f.request = .established := by
  unfold requestInTime
  simp [FactStatus.and_eq_established_iff, ofBool_established]

theorem deemed_withdrawn_iff (f : SubstantiveFacts) :
    deemedWithdrawnNoRequest f = .established ↔
      36 < f.monthsSinceFiling ∧ f.request = .negated ∧ f.justifiedReason = .negated := by
  unfold deemedWithdrawnNoRequest
  simp [FactStatus.and_eq_established_iff, ofBool_established, not_established, and_assoc]

theorem examination_triggered_iff (f : SubstantiveFacts) :
    examinationTriggered f = .established ↔
      (f.monthsSinceFiling ≤ 36 ∧ f.request = .established) ∨
        f.authorityNecessary = .established := by
  unfold examinationTriggered
  rw [or_established, request_in_time_iff]

/-- 第 37 条：实质审查发现不符合规定的，通知申请人在指定期限内陈述意见或修改；
无正当理由逾期不答复视为撤回。 -/
@[legal_model] structure OfficeActionFacts where
  notified : FactStatus
  respondedInTime : FactStatus
  justifiedReason : FactStatus

@[legal_model] def officeActionWithdrawn (f : OfficeActionFacts) : FactStatus :=
  f.notified.and (f.respondedInTime.not.and f.justifiedReason.not)

theorem office_action_withdrawn_iff (f : OfficeActionFacts) :
    officeActionWithdrawn f = .established ↔
      f.notified = .established ∧ f.respondedInTime = .negated ∧
        f.justifiedReason = .negated := by
  unfold officeActionWithdrawn
  simp [FactStatus.and_eq_established_iff, not_established]

/-- 第 38 条：陈述意见或修改后仍不符合规定的，应当予以驳回。 -/
@[legal_model] structure RejectionFacts where
  respondedOrAmended : FactStatus
  stillNonCompliant : FactStatus

@[legal_model] def rejectionRequired (f : RejectionFacts) : FactStatus :=
  f.respondedOrAmended.and f.stillNonCompliant

theorem rejection_required_iff (f : RejectionFacts) :
    rejectionRequired f = .established ↔
      f.respondedOrAmended = .established ∧ f.stillNonCompliant = .established := by
  unfold rejectionRequired
  simp [FactStatus.and_eq_established_iff]

/-- 第 41 条：对驳回决定不服的，自收到通知之日起三个月内请求复审；
对复审决定不服的，自收到通知之日起三个月内向人民法院起诉。 -/
@[legal_model] structure RemedyFacts where
  isRejectionDecision : FactStatus
  monthsSinceReceipt : Nat
  isReexaminationDecision : FactStatus
  monthsSinceReexaminationReceipt : Nat

@[legal_model] def reexaminationTimely (f : RemedyFacts) : FactStatus :=
  f.isRejectionDecision.and (FactStatus.ofBool (f.monthsSinceReceipt ≤ 3))

@[legal_model] def lawsuitTimely (f : RemedyFacts) : FactStatus :=
  f.isReexaminationDecision.and
    (FactStatus.ofBool (f.monthsSinceReexaminationReceipt ≤ 3))

theorem reexamination_timely_iff (f : RemedyFacts) :
    reexaminationTimely f = .established ↔
      f.isRejectionDecision = .established ∧ f.monthsSinceReceipt ≤ 3 := by
  unfold reexaminationTimely
  simp [FactStatus.and_eq_established_iff, ofBool_established]

theorem lawsuit_timely_iff (f : RemedyFacts) :
    lawsuitTimely f = .established ↔
      f.isReexaminationDecision = .established ∧ f.monthsSinceReexaminationReceipt ≤ 3 := by
  unfold lawsuitTimely
  simp [FactStatus.and_eq_established_iff, ofBool_established]

theorem reexamination_at_three_months :
    reexaminationTimely ⟨.established, 3, .negated, 0⟩ = .established := by
  unfold reexaminationTimely
  decide

theorem reexamination_after_three_months :
    reexaminationTimely ⟨.established, 4, .negated, 0⟩ = .negated := by
  unfold reexaminationTimely
  decide

@[legal_model] structure ModuleJudgments where
  publicationDue : PublicationFacts → FactStatus
  requestInTime : SubstantiveFacts → FactStatus
  deemedWithdrawnNoRequest : SubstantiveFacts → FactStatus
  examinationTriggered : SubstantiveFacts → FactStatus
  officeActionWithdrawn : OfficeActionFacts → FactStatus
  rejectionRequired : RejectionFacts → FactStatus
  reexaminationTimely : RemedyFacts → FactStatus
  lawsuitTimely : RemedyFacts → FactStatus

@[legal_model] def moduleJudgments : ModuleJudgments :=
  ⟨publicationDue, requestInTime, deemedWithdrawnNoRequest, examinationTriggered,
    officeActionWithdrawn, rejectionRequired, reexaminationTimely, lawsuitTimely⟩

@[legal_model] def statuteModel : LegalModel ModuleJudgments :=
  LegalModel.mk {
    source := statuteText
    methods := [.literal, .systematic]
    supporting := [
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 34, "1"⟩,
        "国务院专利行政部门收到发明专利申请后，经初步审查认为符合本法要求的，自申请日起满十八个月，即行公布。国务院专利行政部门可以根据申请人的请求早日公布其申请。"⟩,
        .relatedProvision, "第 34 条规定发明专利申请的公布时点与提前公布。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 35, "2"⟩,
        "国务院专利行政部门认为必要的时候，可以自行对发明专利申请进行实质审查。"⟩,
        .relatedProvision, "第 35 条第 2 款规定主管机关可依职权启动实质审查。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 37, "1"⟩,
        "国务院专利行政部门对发明专利申请进行实质审查后，认为不符合本法规定的，应当通知申请人，要求其在指定的期限内陈述意见，或者对其申请进行修改；无正当理由逾期不答复的，该申请即被视为撤回。"⟩,
        .relatedProvision, "第 37 条规定审查意见通知、答复期限与逾期不答复的后果。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 38, "1"⟩,
        "发明专利申请经申请人陈述意见或者进行修改后，国务院专利行政部门仍然认为不符合本法规定的，应当予以驳回。"⟩,
        .relatedProvision, "第 38 条规定驳回条件。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 41, "1"⟩,
        "专利申请人对国务院专利行政部门驳回申请的决定不服的，可以自收到通知之日起三个月内向国务院专利行政部门请求复审。国务院专利行政部门复审后，作出决定，并通知专利申请人。"⟩,
        .relatedProvision, "第 41 条第 1 款规定复审请求期限。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 41, "2"⟩,
        "专利申请人对国务院专利行政部门的复审决定不服的，可以自收到通知之日起三个月内向人民法院起诉。"⟩,
        .relatedProvision, "第 41 条第 2 款规定对复审决定起诉的期限。"⟩
    ]
    conclusion :=
      "第 34 条初步审查合格且满十八个月或经请求提前公布；第 35 条在三年内请求实质审查，无正当理由逾期不请求视为撤回，主管机关必要时可自行审查；" ++
      "第 37、38 条依次规定审查意见通知与驳回；第 41 条规定驳回后三个月内请求复审、复审后三个月内起诉。"
    scopeNote :=
      "仅核验条件组合与期限界限；不判断初步审查是否合格、是否存在正当理由、实质审查是否发现不符合规定、复审与诉讼的实体结果。"
    assumptions :=
      ["月数以外部核定的整月数表示；'三个月内'按不超过三个月处理；请求、答复、起诉是否在期限内由外部事实核定。"]
    externalFacts :=
      ["初步审查是否合格、申请日及经过月数、是否提出实质审查请求、是否有正当理由、主管机关是否认为必要时自行审查、是否通知、是否在指定期限内答复或修改、是否仍不符合规定、是否属于驳回或复审决定、收到通知及经过月数。"]
  } moduleJudgments

end CnLaw.Semantics.PatentExamination
