import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第 6 至 10、14、16 条：权属、转让与共有

2020 年第四次修正，2021 年 6 月 1 日施行。
仅核验职务发明认定、申请权归属、重复授权、转让生效、共有行使与署名标识的条件组合；
是否执行本单位任务、是否主要利用本单位物质技术条件、是否另有协议、是否订立书面合同、
是否登记、是否公告等均为外部核定的事实；公告履行另列，不参与转让生效判断。

-/

namespace CnLaw.Semantics.PatentOwnership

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
  provision := ⟨.registered "cn_03_003", "2021-06-01", 6, "1"⟩
  quotation := "执行本单位的任务或者主要是利用本单位的物质技术条件所完成的发明创造为职务发明创造。职务发明创造申请专利的权利属于该单位，申请被批准后，该单位为专利权人。该单位可以依法处置其职务发明创造申请专利的权利和专利权，促进相关发明创造的实施和运用。"

/-- 第 6 条：执行本单位任务或者主要利用本单位物质技术条件完成的为职务发明创造。 -/
@[legal_model] structure ServiceInventionFacts where
  performedUnitTask : FactStatus
  mainlyUsedUnitResources : FactStatus

@[legal_model] def serviceInvention (f : ServiceInventionFacts) : FactStatus :=
  f.performedUnitTask.or f.mainlyUsedUnitResources

theorem service_invention_iff (f : ServiceInventionFacts) :
    serviceInvention f = .established ↔
      f.performedUnitTask = .established ∨ f.mainlyUsedUnitResources = .established := by
  unfold serviceInvention
  rw [or_established]

theorem service_invention_of_unit_task (f : ServiceInventionFacts)
    (h : f.performedUnitTask = .established) : serviceInvention f = .established := by
  unfold serviceInvention
  rw [h]
  rfl

theorem service_invention_of_resources (f : ServiceInventionFacts)
    (h : f.mainlyUsedUnitResources = .established) : serviceInvention f = .established := by
  unfold serviceInvention
  rw [h]
  cases f.performedUnitTask <;> rfl

/-- 第 6 条第 2、3 款：非职务发明归发明人或者设计人；有约定从约定。 -/
@[legal_model] structure OwnershipAgreementFacts where
  serviceInvention : FactStatus
  hasAgreement : FactStatus
  agreementToInventor : FactStatus

@[legal_model] def applicationRightToInventor (f : OwnershipAgreementFacts) : FactStatus :=
  (f.hasAgreement.and f.agreementToInventor).or
    (f.serviceInvention.not.and f.hasAgreement.not)

@[legal_model] def applicationRightToUnit (f : OwnershipAgreementFacts) : FactStatus :=
  (f.hasAgreement.and f.agreementToInventor.not).or
    (f.serviceInvention.and f.hasAgreement.not)

theorem application_right_to_inventor_iff (f : OwnershipAgreementFacts) :
    applicationRightToInventor f = .established ↔
      (f.hasAgreement = .established ∧ f.agreementToInventor = .established) ∨
        (f.serviceInvention = .negated ∧ f.hasAgreement = .negated) := by
  unfold applicationRightToInventor
  cases f.serviceInvention <;> cases f.hasAgreement <;> cases f.agreementToInventor <;> decide

theorem application_right_to_unit_iff (f : OwnershipAgreementFacts) :
    applicationRightToUnit f = .established ↔
      (f.hasAgreement = .established ∧ f.agreementToInventor = .negated) ∨
        (f.serviceInvention = .established ∧ f.hasAgreement = .negated) := by
  unfold applicationRightToUnit
  cases f.serviceInvention <;> cases f.hasAgreement <;> cases f.agreementToInventor <;> decide

theorem inventor_owns_of_non_service_no_agreement (f : OwnershipAgreementFacts)
    (hs : f.serviceInvention = .negated) (ha : f.hasAgreement = .negated) :
    applicationRightToInventor f = .established := by
  unfold applicationRightToInventor
  rw [hs, ha]
  rfl

theorem unit_owns_of_service_no_agreement (f : OwnershipAgreementFacts)
    (hs : f.serviceInvention = .established) (ha : f.hasAgreement = .negated) :
    applicationRightToUnit f = .established := by
  unfold applicationRightToUnit
  rw [hs, ha]
  rfl

/-- 第 7 条：对非职务发明创造专利申请，任何单位或者个人不得压制。 -/
@[legal_model] structure NonServiceSuppressionFacts where
  isNonServiceInvention : FactStatus
  suppressedByUnitOrIndividual : FactStatus

@[legal_model] def unlawfulSuppression (f : NonServiceSuppressionFacts) : FactStatus :=
  f.isNonServiceInvention.and f.suppressedByUnitOrIndividual

theorem unlawful_suppression_iff (f : NonServiceSuppressionFacts) :
    unlawfulSuppression f = .established ↔
      f.isNonServiceInvention = .established ∧ f.suppressedByUnitOrIndividual = .established := by
  unfold unlawfulSuppression
  rw [FactStatus.and_eq_established_iff]

theorem unlawful_suppression_of_suppressed_non_service (f : NonServiceSuppressionFacts)
    (h1 : f.isNonServiceInvention = .established)
    (h2 : f.suppressedByUnitOrIndividual = .established) :
    unlawfulSuppression f = .established := by
  unfold unlawfulSuppression
  rw [h1, h2]
  rfl

/-- 第 8 条：合作或者委托完成的发明创造，除另有协议外归完成或者共同完成的一方。 -/
@[legal_model] structure JointCommissionFacts where
  completedByParties : FactStatus
  hasOtherAgreement : FactStatus

@[legal_model] def defaultVesting (f : JointCommissionFacts) : FactStatus :=
  f.completedByParties.and f.hasOtherAgreement.not

@[legal_model] def agreementControls (f : JointCommissionFacts) : FactStatus :=
  f.hasOtherAgreement

theorem default_vesting_iff (f : JointCommissionFacts) :
    defaultVesting f = .established ↔
      f.completedByParties = .established ∧ f.hasOtherAgreement = .negated := by
  unfold defaultVesting
  rw [FactStatus.and_eq_established_iff, not_established]

theorem agreement_controls_iff (f : JointCommissionFacts) :
    agreementControls f = .established ↔ f.hasOtherAgreement = .established := Iff.rfl

theorem default_vesting_excluded_by_agreement (f : JointCommissionFacts)
    (h : f.hasOtherAgreement = .established) : defaultVesting f = .negated := by
  unfold defaultVesting
  rw [h]
  cases f.completedByParties <;> rfl

/-- 第 9 条：同样的发明创造只能授予一项专利权，同人同日双申请为例外；先申请原则。 -/
@[legal_model] structure DoublePatentFacts where
  sameInvention : FactStatus
  sameApplicantSameDay : FactStatus
  earlierUtilityNotTerminated : FactStatus
  abandonmentDeclared : FactStatus

@[legal_model] def dualFilingException (f : DoublePatentFacts) : FactStatus :=
  f.sameInvention.and (f.sameApplicantSameDay.and
    (f.earlierUtilityNotTerminated.and f.abandonmentDeclared))

@[legal_model] def duplicatePatentBarred (f : DoublePatentFacts) : FactStatus :=
  f.sameInvention.and (dualFilingException f).not

theorem dual_filing_exception_iff (f : DoublePatentFacts) :
    dualFilingException f = .established ↔
      f.sameInvention = .established ∧ f.sameApplicantSameDay = .established ∧
        f.earlierUtilityNotTerminated = .established ∧ f.abandonmentDeclared = .established := by
  unfold dualFilingException
  simp [FactStatus.and_eq_established_iff]

theorem duplicate_patent_barred_iff (f : DoublePatentFacts) :
    duplicatePatentBarred f = .established ↔
      f.sameInvention = .established ∧ dualFilingException f = .negated := by
  unfold duplicatePatentBarred
  simp [FactStatus.and_eq_established_iff, not_established]

theorem duplicate_patent_barred_of_no_dual_filing (f : DoublePatentFacts)
    (h1 : f.sameInvention = .established) (h2 : f.sameApplicantSameDay = .negated) :
    duplicatePatentBarred f = .established := by
  unfold duplicatePatentBarred dualFilingException
  rw [h1, h2]
  rfl

@[legal_model] structure FirstToFileFacts where
  twoApplicantsSameInvention : FactStatus
  firstToFile : FactStatus

@[legal_model] def firstApplicantEntitled (f : FirstToFileFacts) : FactStatus :=
  f.twoApplicantsSameInvention.and f.firstToFile

theorem first_applicant_entitled_iff (f : FirstToFileFacts) :
    firstApplicantEntitled f = .established ↔
      f.twoApplicantsSameInvention = .established ∧ f.firstToFile = .established := by
  unfold firstApplicantEntitled
  rw [FactStatus.and_eq_established_iff]

/-- 第 10 条：转让的生效、登记后的公告履行与涉外转让手续分别记录。
`writtenContract`、`registration` 决定转让是否生效；`announcement` 只记录国务院专利
行政部门是否已经公告这一独立手续的履行状态，不进入生效判断；涉外转让另办手续。 -/
@[legal_model] structure TransferFacts where
  writtenContract : FactStatus
  registration : FactStatus
  announcement : FactStatus

/-- 第 10 条第 3 款：转让专利申请权或者专利权的，当事人应当订立书面合同并向国务院专利
行政部门登记，转让自登记之日起生效。生效以书面合同与登记均成立为充要条件；公告由国务院
专利行政部门在登记后作出，属于独立的履行事项（见 `transferAnnouncementPerformed`），
不是生效要件。合同与登记齐备只解决生效，不等同于公告已经履行。 -/
@[legal_model] def transferEffective (f : TransferFacts) : FactStatus :=
  f.writtenContract.and f.registration

theorem transfer_effective_iff (f : TransferFacts) :
    transferEffective f = .established ↔
      f.writtenContract = .established ∧ f.registration = .established := by
  unfold transferEffective
  rw [FactStatus.and_eq_established_iff]

theorem transfer_effective_negated_iff (f : TransferFacts) :
    transferEffective f = .negated ↔
      f.writtenContract = .negated ∨ f.registration = .negated := by
  unfold transferEffective
  rw [FactStatus.and_eq_negated_iff]

/-- 书面合同与登记均已确证时，转让已生效。 -/
theorem transfer_effective_of_contract_and_registration (f : TransferFacts)
    (hc : f.writtenContract = .established) (hr : f.registration = .established) :
    transferEffective f = .established := by
  unfold transferEffective
  rw [hc, hr]
  rfl

/-- 登记被否定时，无论书面合同与公告为何，转让均不得认定为已生效。 -/
theorem transfer_effective_requires_registration (f : TransferFacts)
    (h : f.registration = .negated) : transferEffective f = .negated := by
  unfold transferEffective
  rw [h]
  cases f.writtenContract <;> rfl

/-- 公告履行：记录国务院专利行政部门在登记后予以公告这一手续的履行状态，与转让是否生效
分开评价。登记未成立时公告无从完成；登记成立后，公告履行状态原样取 `announcement`
的三值（已公告为成立、未公告为否定、待核为未定）。 -/
@[legal_model] def transferAnnouncementPerformed (f : TransferFacts) : FactStatus :=
  f.registration.and f.announcement

theorem transfer_announcement_performed_iff (f : TransferFacts) :
    transferAnnouncementPerformed f = .established ↔
      f.registration = .established ∧ f.announcement = .established := by
  unfold transferAnnouncementPerformed
  rw [FactStatus.and_eq_established_iff]

theorem transfer_announcement_negated_iff (f : TransferFacts) :
    transferAnnouncementPerformed f = .negated ↔
      f.registration = .negated ∨ f.announcement = .negated := by
  unfold transferAnnouncementPerformed
  rw [FactStatus.and_eq_negated_iff]

/-- 公告履行对转让生效没有影响：固定其余事实，仅改写 `announcement` 字段，
`transferEffective` 的取值保持不变。 -/
theorem transfer_effective_independent_of_announcement (f : TransferFacts) (a : FactStatus) :
    transferEffective { f with announcement := a } = transferEffective f := rfl

/-- 书面合同与登记均成立时，公告已发、明确未发、待核三种状态下转让均为已生效。 -/
theorem transfer_effective_announcement_three_states :
    transferEffective ⟨.established, .established, .established⟩ = .established ∧
      transferEffective ⟨.established, .established, .negated⟩ = .established ∧
      transferEffective ⟨.established, .established, .undetermined⟩ = .established := by
  decide

/-- 公告履行与转让生效可分离：合同、登记成立且公告尚未发出时，转让已生效而公告尚未履行。 -/
theorem transfer_effective_while_announcement_pending :
    transferEffective ⟨.established, .established, .negated⟩ = .established ∧
      transferAnnouncementPerformed ⟨.established, .established, .negated⟩ = .negated := by
  decide

/-- 登记被否定时，即便书面合同与公告均成立，转让仍不生效。 -/
theorem transfer_ineffective_without_registration :
    transferEffective ⟨.established, .negated, .established⟩ = .negated := by
  decide

@[legal_model] structure ForeignTransferFacts where
  chineseTransferor : FactStatus
  foreignTransferee : FactStatus
  formalitiesCompleted : FactStatus

@[legal_model] def foreignTransferFormalitiesDue (f : ForeignTransferFacts) : FactStatus :=
  f.chineseTransferor.and (f.foreignTransferee.and f.formalitiesCompleted.not)

theorem foreign_transfer_formalities_due_iff (f : ForeignTransferFacts) :
    foreignTransferFormalitiesDue f = .established ↔
      f.chineseTransferor = .established ∧ f.foreignTransferee = .established ∧
        f.formalitiesCompleted = .negated := by
  unfold foreignTransferFormalitiesDue
  simp [FactStatus.and_eq_established_iff, not_established]

/-- 第 14 条：共有行使有约定从约定；无约定可单独实施或者普通许可；其余须全体同意。 -/
@[legal_model] structure CoOwnerFacts where
  hasAgreement : FactStatus
  solePractice : FactStatus
  ordinaryLicense : FactStatus
  allCoOwnersConsent : FactStatus

@[legal_model] def defaultCoOwnerExploitation (f : CoOwnerFacts) : FactStatus :=
  (f.solePractice.or f.ordinaryLicense).and f.hasAgreement.not

@[legal_model] def otherCoOwnerExploitation (f : CoOwnerFacts) : FactStatus :=
  f.allCoOwnersConsent.and f.hasAgreement.not

theorem default_coowner_exploitation_iff (f : CoOwnerFacts) :
    defaultCoOwnerExploitation f = .established ↔
      (f.solePractice = .established ∨ f.ordinaryLicense = .established) ∧
        f.hasAgreement = .negated := by
  unfold defaultCoOwnerExploitation
  rw [FactStatus.and_eq_established_iff, or_established, not_established]

theorem other_coowner_exploitation_iff (f : CoOwnerFacts) :
    otherCoOwnerExploitation f = .established ↔
      f.allCoOwnersConsent = .established ∧ f.hasAgreement = .negated := by
  unfold otherCoOwnerExploitation
  rw [FactStatus.and_eq_established_iff, not_established]

theorem default_exploitation_excluded_by_agreement (f : CoOwnerFacts)
    (h : f.hasAgreement = .established) : defaultCoOwnerExploitation f = .negated := by
  unfold defaultCoOwnerExploitation
  rw [h]
  cases f.solePractice <;> cases f.ordinaryLicense <;> rfl

/-- 第 16 条：发明人或者设计人的署名权与专利权人的专利标识权。 -/
@[legal_model] structure InventorNamingFacts where
  isInventorOrDesigner : FactStatus
  namedInPatentDocuments : FactStatus

@[legal_model] def namingClaim (f : InventorNamingFacts) : FactStatus :=
  f.isInventorOrDesigner.and f.namedInPatentDocuments

theorem naming_claim_iff (f : InventorNamingFacts) :
    namingClaim f = .established ↔
      f.isInventorOrDesigner = .established ∧ f.namedInPatentDocuments = .established := by
  unfold namingClaim
  rw [FactStatus.and_eq_established_iff]

@[legal_model] structure MarkingFacts where
  isPatentee : FactStatus
  markedOnProductOrPackaging : FactStatus

@[legal_model] def markingClaim (f : MarkingFacts) : FactStatus :=
  f.isPatentee.and f.markedOnProductOrPackaging

theorem marking_claim_iff (f : MarkingFacts) :
    markingClaim f = .established ↔
      f.isPatentee = .established ∧ f.markedOnProductOrPackaging = .established := by
  unfold markingClaim
  rw [FactStatus.and_eq_established_iff]

@[legal_model] structure ModuleJudgments where
  serviceInvention : ServiceInventionFacts → FactStatus
  applicationRightToInventor : OwnershipAgreementFacts → FactStatus
  applicationRightToUnit : OwnershipAgreementFacts → FactStatus
  unlawfulSuppression : NonServiceSuppressionFacts → FactStatus
  defaultVesting : JointCommissionFacts → FactStatus
  agreementControls : JointCommissionFacts → FactStatus
  dualFilingException : DoublePatentFacts → FactStatus
  duplicatePatentBarred : DoublePatentFacts → FactStatus
  firstApplicantEntitled : FirstToFileFacts → FactStatus
  transferEffective : TransferFacts → FactStatus
  transferAnnouncementPerformed : TransferFacts → FactStatus
  foreignTransferFormalitiesDue : ForeignTransferFacts → FactStatus
  defaultCoOwnerExploitation : CoOwnerFacts → FactStatus
  otherCoOwnerExploitation : CoOwnerFacts → FactStatus
  namingClaim : InventorNamingFacts → FactStatus
  markingClaim : MarkingFacts → FactStatus

@[legal_model] def moduleJudgments : ModuleJudgments :=
  ⟨serviceInvention, applicationRightToInventor, applicationRightToUnit,
    unlawfulSuppression, defaultVesting, agreementControls, dualFilingException,
    duplicatePatentBarred, firstApplicantEntitled, transferEffective,
    transferAnnouncementPerformed, foreignTransferFormalitiesDue,
    defaultCoOwnerExploitation, otherCoOwnerExploitation, namingClaim, markingClaim⟩

@[legal_model] def statuteModel : LegalModel ModuleJudgments :=
  LegalModel.mk {
    source := statuteText
    methods := [.literal, .systematic]
    supporting := [
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 6, "2"⟩,
        "非职务发明创造，申请专利的权利属于发明人或者设计人；申请被批准后，该发明人或者设计人为专利权人。"⟩,
        .relatedProvision, "第 6 条第 2 款规定非职务发明创造的申请权与专利权归属。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 6, "3"⟩,
        "利用本单位的物质技术条件所完成的发明创造，单位与发明人或者设计人订有合同，对申请专利的权利和专利权的归属作出约定的，从其约定。"⟩,
        .relatedProvision, "第 6 条第 3 款规定归属约定优先。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 7, "1"⟩,
        "对发明人或者设计人的非职务发明创造专利申请，任何单位或者个人不得压制。"⟩,
        .relatedProvision, "第 7 条规定不得压制非职务发明创造专利申请。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 8, "1"⟩,
        "两个以上单位或者个人合作完成的发明创造、一个单位或者个人接受其他单位或者个人委托所完成的发明创造，除另有协议的以外，申请专利的权利属于完成或者共同完成的单位或者个人；申请被批准后，申请的单位或者个人为专利权人。"⟩,
        .relatedProvision, "第 8 条规定合作、委托完成的发明创造的归属及协议优先。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 9, "1"⟩,
        "同样的发明创造只能授予一项专利权。但是，同一申请人同日对同样的发明创造既申请实用新型专利又申请发明专利，先获得的实用新型专利权尚未终止，且申请人声明放弃该实用新型专利权的，可以授予发明专利权。"⟩,
        .relatedProvision, "第 9 条第 1 款规定重复授权禁止及同日双申请例外。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 9, "2"⟩,
        "两个以上的申请人分别就同样的发明创造申请专利的，专利权授予最先申请的人。"⟩,
        .relatedProvision, "第 9 条第 2 款规定先申请原则。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 10, "1"⟩,
        "专利申请权和专利权可以转让。"⟩,
        .relatedProvision, "第 10 条第 1 款规定专利申请权和专利权的可转让性。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 10, "2"⟩,
        "中国单位或者个人向外国人、外国企业或者外国其他组织转让专利申请权或者专利权的，应当依照有关法律、行政法规的规定办理手续。"⟩,
        .relatedProvision, "第 10 条第 2 款规定涉外转让的手续要求。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 10, "3"⟩,
        "转让专利申请权或者专利权的，当事人应当订立书面合同，并向国务院专利行政部门登记，由国务院专利行政部门予以公告。专利申请权或者专利权的转让自登记之日起生效。"⟩,
        .relatedProvision, "第 10 条第 3 款规定转让合同、登记、公告与生效时点。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 14, "1"⟩,
        "专利申请权或者专利权的共有人对权利的行使有约定的，从其约定。没有约定的，共有人可以单独实施或者以普通许可方式许可他人实施该专利；许可他人实施该专利的，收取的使用费应当在共有人之间分配。"⟩,
        .relatedProvision, "第 14 条第 1 款规定共有的约定优先与法定行使方式。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 14, "2"⟩,
        "除前款规定的情形外，行使共有的专利申请权或者专利权应当取得全体共有人的同意。"⟩,
        .relatedProvision, "第 14 条第 2 款规定其余共有权利行使须经全体同意。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 16, "1"⟩,
        "发明人或者设计人有权在专利文件中写明自己是发明人或者设计人。"⟩,
        .relatedProvision, "第 16 条第 1 款规定发明人或者设计人的署名权。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 16, "2"⟩,
        "专利权人有权在其专利产品或者该产品的包装上标明专利标识。"⟩,
        .relatedProvision, "第 16 条第 2 款规定专利权人的专利标识权。"⟩
    ]
    conclusion :=
      "第 6 条区分职务发明与非职务发明，归属约定优先于法定归属；第 7 条禁止压制非职务发明创造专利申请；" ++
      "第 8 条合作、委托完成的发明创造除另有协议外归完成方；第 9 条同等发明创造只授一项专利权，同人同日双申请附条件例外，并采先申请原则；" ++
      "第 10 条转让须书面合同并登记、自登记之日起生效，公告履行另列且不是生效要件；第 14 条规定共有行使的约定优先、单方实施或者普通许可与全体同意三类路径；第 16 条规定署名权与专利标识权。"
    scopeNote :=
      "仅核验法定条件的逻辑组合；不判断是否执行本单位任务、是否主要利用本单位物质技术条件、协议内容与效力、同一发明创造的同一性、主体资格或者手续的具体办理；转让生效与公告履行分别评价，不把手续齐备等同为已生效。"
    assumptions :=
      ["各项事实均针对同一发明创造、同一申请日核定；FactStatus 采用强 Kleene 三值逻辑，未定不视为否定；约定只区分归发明人或者归单位两种归属结论。"]
    externalFacts :=
      ["是否执行本单位任务、是否主要利用本单位物质技术条件、是否存在归属约定及约定归属方、是否为非职务发明创造及是否被压制、是否合作或者委托完成及是否另有协议、是否属于同样的发明创造、是否同日申请及先获得的实用新型是否终止、是否声明放弃、是否最先申请、是否订立书面合同、是否登记（二者决定转让是否生效）、是否已由国务院专利行政部门公告（独立的公告履行事实，不参与生效判断）、是否为涉外转让及是否办理手续、共有人是否有约定及是否同意、署名与标识的事实状态。"]
  } moduleJudgments

end CnLaw.Semantics.PatentOwnership
