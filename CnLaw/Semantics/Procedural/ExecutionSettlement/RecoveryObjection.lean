import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2018〕3号，法释〔2020〕21号修正，自2021-01-01起施行的版本。
并存的处理指向分别输出，不在相互冲突时代替法院选择。 -/
namespace CnLaw.Semantics.Procedural.ExecutionSettlement.RecoveryObjection
open CnLaw CnLaw.Organization

@[legal_model] structure RecoveryFacts where
  applicationForDefault : FactStatus
  reviewedGroundsEstablished : FactStatus
  /-- 第11条第（一）项：申请恢复前协议已履行完毕，非审查时状态。 -/
  fulfilledBeforeApplication : FactStatus
  timeNotDue : FactStatus
  conditionNotMet : FactStatus
  civilCode578 : FactStatus
  performing : FactStatus
  otherIneligible : FactStatus

@[legal_model] def recovery : LegalModel (RecoveryFacts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "execution-settlement-provisions" "最高人民法院关于执行和解若干问题的规定", "2020-12-23", .ordinary 11, "0"⟩,
      "申请执行人以被执行人一方不履行执行和解协议为由申请恢复执行，人民法院经审查，理由成立的，裁定恢复执行；有下列情形之一的，裁定不予恢复执行：（一）执行和解协议履行完毕后申请恢复执行的；（二）执行和解协议约定的履行期限尚未届至或者履行条件尚未成就的，但符合民法典第五百七十八条规定情形的除外；（三）被执行人一方正在按照执行和解协议约定履行义务的；（四）其他不符合恢复执行条件的情形。"⟩
     methods := [.literal]
     conclusion := "审查理由成立与不予恢复的列举情形分别输出；并存时留待判断。"
     scopeNote := "第（一）项只表示申请前履行完毕；申请后履行完毕的处理未建模。578条事实应独立核定，例外仅排除第（二）项；本模型不代替法院判断理由成立或其他不符合条件。"
     externalFacts := ["以不履行为由申请、理由成立、申请前履行完毕、期限及条件、578条例外、正在履行、其他不符合条件。"] },
   fun f => (f.applicationForDefault.and f.reviewedGroundsEstablished,
     f.applicationForDefault.and (f.fulfilledBeforeApplication.or
       (((f.timeNotDue.or f.conditionNotMet).and f.civilCode578.not).or
       (f.performing.or f.otherIneligible))))⟩

@[legal_model] structure ObjectionFacts where
  duringExecution : FactStatus
  debtorObjection : FactStatus
  /-- 异议是否以本协议为根据。 -/
  basedOnAgreement : FactStatus
  /-- 当事人自行达成但未提交法院的协议之描述，不预决成立或效力。 -/
  notSubmitted : FactStatus
  submittedNotRecognized : FactStatus
  fulfilled : FactStatus
  timeNotDue : FactStatus
  conditionNotMet : FactStatus
  civilCode578 : FactStatus
  performing : FactStatus
  defaulted : FactStatus
  notFormed : FactStatus
  notEffective : FactStatus
  invalid : FactStatus

@[legal_model] def objection : LegalModel (ObjectionFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "execution-settlement-provisions" "最高人民法院关于执行和解若干问题的规定", "2020-12-23", .ordinary 19, "0"⟩,
    "执行过程中，被执行人根据当事人自行达成但未提交人民法院的和解协议，或者一方当事人提交人民法院但其他当事人不予认可的和解协议，依照民事诉讼法第二百二十五条规定提出异议的，人民法院按照下列情形，分别处理：（一）和解协议履行完毕的，裁定终结原生效法律文书的执行；（二）和解协议约定的履行期限尚未届至或者履行条件尚未成就的，裁定中止执行，但符合民法典第五百七十八条规定情形的除外；（三）被执行人一方正在按照和解协议约定履行义务的，裁定中止执行；（四）被执行人不履行和解协议的，裁定驳回异议；（五）和解协议不成立、未生效或者无效的，裁定驳回异议。"⟩
     methods := [.literal]
     conclusion := "分别输出终结、中止及驳回异议的条文指向。"
     scopeNote := "异议须以同一协议为根据；未提交分支的自行达成是协议描述，不预决成立或效力；多个指向并存时不规定优先次序；旧民诉法条号为解释原文。"
     externalFacts := ["执行、异议主体、异议与协议关联、自行达成及提交认可、履行及协议效力、578条情形。"] },
   fun f =>
    let scope := f.duringExecution.and (f.debtorObjection.and (f.basedOnAgreement.and (f.notSubmitted.or f.submittedNotRecognized)))
    (scope.and f.fulfilled,
     scope.and (((f.timeNotDue.or f.conditionNotMet).and f.civilCode578.not).or f.performing),
     scope.and (f.defaulted.or (f.notFormed.or (f.notEffective.or f.invalid))))⟩

theorem recovery_full (f : RecoveryFacts) :
    recovery.expected f =
      (f.applicationForDefault.and f.reviewedGroundsEstablished,
       f.applicationForDefault.and (f.fulfilledBeforeApplication.or
         (((f.timeNotDue.or f.conditionNotMet).and f.civilCode578.not).or
          (f.performing.or f.otherIneligible)))) := by rfl

theorem objection_full (f : ObjectionFacts) :
    objection.expected f =
     (f.duringExecution.and (f.debtorObjection.and (f.basedOnAgreement.and (f.notSubmitted.or f.submittedNotRecognized))) |>.and f.fulfilled,
      (f.duringExecution.and (f.debtorObjection.and (f.basedOnAgreement.and (f.notSubmitted.or f.submittedNotRecognized)))).and
        (((f.timeNotDue.or f.conditionNotMet).and f.civilCode578.not).or f.performing),
      (f.duringExecution.and (f.debtorObjection.and (f.basedOnAgreement.and (f.notSubmitted.or f.submittedNotRecognized)))).and
        (f.defaulted.or (f.notFormed.or (f.notEffective.or f.invalid)))) := by rfl

/-- 适用触发完整等式；不排除事实冲突。 -/
@[legal_auxiliary "第19条适用范围的公共表达式"] def objectionScope (f : ObjectionFacts) : FactStatus :=
  f.duringExecution.and (f.debtorObjection.and
    (f.basedOnAgreement.and (f.notSubmitted.or f.submittedNotRecognized)))

theorem objection_scope_full (f : ObjectionFacts) :
    objectionScope f = f.duringExecution.and (f.debtorObjection.and
      (f.basedOnAgreement.and (f.notSubmitted.or f.submittedNotRecognized))) := by rfl

theorem objection_outputs_by_scope (f : ObjectionFacts) :
    objection.expected f =
      ((objectionScope f).and f.fulfilled,
       (objectionScope f).and (((f.timeNotDue.or f.conditionNotMet).and f.civilCode578.not).or f.performing),
       (objectionScope f).and (f.defaulted.or (f.notFormed.or (f.notEffective.or f.invalid)))) := by rfl

/-- 其余触发条件、履行完毕成立，其他处理事由否定时的三态关联。 -/
theorem objection_ground_status (status : FactStatus) :
    objection.expected ⟨.established, .established, status, .established, .negated,
      .established, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated⟩ = (status, .negated, .negated) := by
  cases status <;> rfl

theorem unrelated_objection_counterexample :
    objection.expected ⟨.established, .established, .negated, .established, .negated,
      .established, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated⟩ = (.negated, .negated, .negated) := by decide

theorem related_objection_example :
    objection.expected ⟨.established, .established, .established, .established, .negated,
      .established, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated⟩ = (.established, .negated, .negated) := by decide

theorem submitted_unrecognized_example :
    objection.expected ⟨.established, .established, .established, .negated, .established,
      .established, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated⟩ = (.established, .negated, .negated) := by decide

/-- 其余拒绝事由均否定时，第（一）项由申请前履行完毕这一输入决定。 -/
theorem recovery_pre_application_completion (status : FactStatus) :
    (recovery.expected ⟨.established, .negated, status, .negated, .negated,
      .negated, .negated, .negated⟩).2 = status := by
  cases status <;> rfl

theorem exception_unknown :
    recovery.expected ⟨.established, .undetermined, .negated, .established, .negated,
      .undetermined, .negated, .negated⟩ = (.undetermined, .undetermined) := by decide

theorem exception_only_one_barrier :
    recovery.expected ⟨.established, .undetermined, .established, .established, .negated,
      .established, .negated, .negated⟩ = (.undetermined, .established) := by decide

theorem conflict_visible :
    objection.expected ⟨.established, .established, .established, .established, .negated,
      .established, .negated, .negated, .negated, .negated, .established,
      .negated, .negated, .negated⟩ = (.established, .negated, .established) := by decide

theorem source_locations :
    recovery.reading.source.provision.law = .pending "execution-settlement-provisions" "最高人民法院关于执行和解若干问题的规定" ∧
    recovery.reading.source.provision.edition = "2020-12-23" ∧
    recovery.reading.source.provision.article = .ordinary 11 ∧
    recovery.reading.source.provision.paragraph = "0" ∧
    objection.reading.source.provision.law = .pending "execution-settlement-provisions" "最高人民法院关于执行和解若干问题的规定" ∧
    objection.reading.source.provision.edition = "2020-12-23" ∧
    objection.reading.source.provision.article = .ordinary 19 ∧
    objection.reading.source.provision.paragraph = "0" := by decide

theorem source_mismatches_rejected :
    recovery.reading.source.provision.article ≠ .ordinary 10 ∧
    recovery.reading.source.provision.article ≠ .ordinary 12 ∧
    objection.reading.source.provision.article ≠ .ordinary 18 ∧
    objection.reading.source.provision.article ≠ .ordinary 20 ∧
    recovery.reading.source.provision.edition ≠ "2017-11-06" ∧
    objection.reading.source.provision.edition ≠ "2017-11-06" ∧
    recovery.reading.source.provision.law ≠ .registered "cn_09_003" ∧
    objection.reading.source.provision.law ≠ .registered "cn_09_003" := by decide

theorem recovery_exact_quotation :
    recovery.reading.source.quotation = "申请执行人以被执行人一方不履行执行和解协议为由申请恢复执行，人民法院经审查，理由成立的，裁定恢复执行；有下列情形之一的，裁定不予恢复执行：（一）执行和解协议履行完毕后申请恢复执行的；（二）执行和解协议约定的履行期限尚未届至或者履行条件尚未成就的，但符合民法典第五百七十八条规定情形的除外；（三）被执行人一方正在按照执行和解协议约定履行义务的；（四）其他不符合恢复执行条件的情形。" := by rfl

theorem objection_exact_quotation :
    objection.reading.source.quotation = "执行过程中，被执行人根据当事人自行达成但未提交人民法院的和解协议，或者一方当事人提交人民法院但其他当事人不予认可的和解协议，依照民事诉讼法第二百二十五条规定提出异议的，人民法院按照下列情形，分别处理：（一）和解协议履行完毕的，裁定终结原生效法律文书的执行；（二）和解协议约定的履行期限尚未届至或者履行条件尚未成就的，裁定中止执行，但符合民法典第五百七十八条规定情形的除外；（三）被执行人一方正在按照和解协议约定履行义务的，裁定中止执行；（四）被执行人不履行和解协议的，裁定驳回异议；（五）和解协议不成立、未生效或者无效的，裁定驳回异议。" := by rfl

end CnLaw.Semantics.Procedural.ExecutionSettlement.RecoveryObjection
