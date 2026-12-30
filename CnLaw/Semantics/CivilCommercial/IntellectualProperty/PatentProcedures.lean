import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第 27、32、36、43 至 46 条：申请文件、撤回、年费与无效宣告程序

2020 年第四次修正，2021 年 6 月 1 日施行。
仅核验外观设计申请文件、申请撤回、参考资料、年费与专利权终止、无效宣告请求与审查的
条件组合；是否清楚显示外观设计、是否有正当理由、期限起算与经过时间等均为外部核定的事实。

-/

namespace CnLaw.Semantics.PatentProcedures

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
  provision := ⟨.registered "cn_03_003", "2021-06-01", 27, "1"⟩
  quotation := "申请外观设计专利的，应当提交请求书、该外观设计的图片或者照片以及对该外观设计的简要说明等文件。"

/-- 第 27 条：外观设计申请文件及图片、照片的清楚显示要求。 -/
@[legal_model] structure DesignFilingFacts where
  request : FactStatus
  picturesOrPhotos : FactStatus
  briefExplanation : FactStatus
  clearlyDisplaysDesign : FactStatus

@[legal_model] def designFilingDocumentsComplete (f : DesignFilingFacts) : FactStatus :=
  FactStatus.all [f.request, f.picturesOrPhotos, f.briefExplanation]

@[legal_model] def designFilingCompliant (f : DesignFilingFacts) : FactStatus :=
  (designFilingDocumentsComplete f).and f.clearlyDisplaysDesign

theorem design_filing_documents_iff (f : DesignFilingFacts) :
    designFilingDocumentsComplete f = .established ↔
      f.request = .established ∧ f.picturesOrPhotos = .established ∧
        f.briefExplanation = .established := by
  simp [designFilingDocumentsComplete, FactStatus.all_eq_established_iff]

theorem design_filing_compliant_iff (f : DesignFilingFacts) :
    designFilingCompliant f = .established ↔
      (f.request = .established ∧ f.picturesOrPhotos = .established ∧
        f.briefExplanation = .established) ∧ f.clearlyDisplaysDesign = .established := by
  unfold designFilingCompliant
  rw [FactStatus.and_eq_established_iff, design_filing_documents_iff]

/-- 第 32 条：申请人可以在被授予专利权之前随时撤回其专利申请。 -/
@[legal_model] structure WithdrawalFacts where
  beforeGrant : FactStatus
  withdrawalFiled : FactStatus

@[legal_model] def withdrawalPermitted (f : WithdrawalFacts) : FactStatus :=
  f.beforeGrant.and f.withdrawalFiled

theorem withdrawal_permitted_iff (f : WithdrawalFacts) :
    withdrawalPermitted f = .established ↔
      f.beforeGrant = .established ∧ f.withdrawalFiled = .established := by
  unfold withdrawalPermitted
  rw [FactStatus.and_eq_established_iff]

theorem withdrawal_not_permitted_after_grant (f : WithdrawalFacts)
    (h : f.beforeGrant = .negated) : withdrawalPermitted f = .negated := by
  unfold withdrawalPermitted
  rw [h]
  cases f.withdrawalFiled <;> rfl

/-- 第 36 条：请求实质审查时提交参考资料；外国申请检索或者审查结果资料逾期不提交
且无正当理由的视为撤回。 -/
@[legal_model] structure ReferenceMaterialFacts where
  filedForeignApplication : FactStatus
  requestForSearchOrExaminationResult : FactStatus
  submittedInTime : FactStatus
  justifiedReason : FactStatus

@[legal_model] def foreignSearchMaterialWithdrawn (f : ReferenceMaterialFacts) : FactStatus :=
  f.filedForeignApplication.and (f.requestForSearchOrExaminationResult.and
    (f.submittedInTime.not.and f.justifiedReason.not))

theorem foreign_search_material_withdrawn_iff (f : ReferenceMaterialFacts) :
    foreignSearchMaterialWithdrawn f = .established ↔
      f.filedForeignApplication = .established ∧
        f.requestForSearchOrExaminationResult = .established ∧
        f.submittedInTime = .negated ∧ f.justifiedReason = .negated := by
  unfold foreignSearchMaterialWithdrawn
  simp [FactStatus.and_eq_established_iff, not_established]

@[legal_model] structure SubstantiveReferenceFacts where
  requestsSubstantiveExamination : FactStatus
  referenceMaterialsSubmitted : FactStatus

@[legal_model] def referenceMaterialsRequired (f : SubstantiveReferenceFacts) : FactStatus :=
  f.requestsSubstantiveExamination.and f.referenceMaterialsSubmitted.not

theorem reference_materials_required_iff (f : SubstantiveReferenceFacts) :
    referenceMaterialsRequired f = .established ↔
      f.requestsSubstantiveExamination = .established ∧
        f.referenceMaterialsSubmitted = .negated := by
  unfold referenceMaterialsRequired
  rw [FactStatus.and_eq_established_iff, not_established]

/-- 第 43 条：专利权人应当自被授予专利权的当年开始缴纳年费。 -/
@[legal_model] structure AnnualFeeFacts where
  granted : FactStatus
  grantedYear : Nat
  currentYear : Nat

@[legal_model] def annualFeeDue (f : AnnualFeeFacts) : FactStatus :=
  f.granted.and (FactStatus.ofBool (f.grantedYear ≤ f.currentYear))

theorem annual_fee_due_iff (f : AnnualFeeFacts) :
    annualFeeDue f = .established ↔
      f.granted = .established ∧ f.grantedYear ≤ f.currentYear := by
  simp [annualFeeDue, FactStatus.and_eq_established_iff, ofBool_established]

theorem annual_fee_due_in_grant_year :
    annualFeeDue ⟨.established, 2021, 2021⟩ = .established := by
  unfold annualFeeDue
  decide

theorem annual_fee_not_due_before_grant_year :
    annualFeeDue ⟨.established, 2021, 2020⟩ = .negated := by
  unfold annualFeeDue
  decide

/-- 第 44 条：未按规定缴纳年费或者专利权人书面声明放弃的，专利权在期限届满前终止。 -/
@[legal_model] structure PatentTerminationFacts where
  annualFeeNotPaid : FactStatus
  writtenAbandonment : FactStatus

@[legal_model] def patentTerminatedBeforeExpiry (f : PatentTerminationFacts) : FactStatus :=
  f.annualFeeNotPaid.or f.writtenAbandonment

theorem patent_terminated_before_expiry_iff (f : PatentTerminationFacts) :
    patentTerminatedBeforeExpiry f = .established ↔
      f.annualFeeNotPaid = .established ∨ f.writtenAbandonment = .established := by
  unfold patentTerminatedBeforeExpiry
  rw [or_established]

@[legal_model] structure TerminationNoticeFacts where
  terminated : FactStatus
  registeredAndAnnounced : FactStatus

@[legal_model] def terminationRegistered (f : TerminationNoticeFacts) : FactStatus :=
  f.terminated.and f.registeredAndAnnounced

theorem termination_registered_iff (f : TerminationNoticeFacts) :
    terminationRegistered f = .established ↔
      f.terminated = .established ∧ f.registeredAndAnnounced = .established := by
  unfold terminationRegistered
  rw [FactStatus.and_eq_established_iff]

/-- 第 45 条：自公告授予专利权之日起，任何单位或者个人可以请求宣告该专利权无效。 -/
@[legal_model] structure InvalidationRequestFacts where
  afterGrantAnnouncement : FactStatus
  requestByAnyParty : FactStatus

@[legal_model] def invalidationRequestPermitted (f : InvalidationRequestFacts) : FactStatus :=
  f.afterGrantAnnouncement.and f.requestByAnyParty

theorem invalidation_request_permitted_iff (f : InvalidationRequestFacts) :
    invalidationRequestPermitted f = .established ↔
      f.afterGrantAnnouncement = .established ∧ f.requestByAnyParty = .established := by
  unfold invalidationRequestPermitted
  rw [FactStatus.and_eq_established_iff]

theorem invalidation_request_negated_before_announcement (f : InvalidationRequestFacts)
    (h : f.afterGrantAnnouncement = .negated) :
    invalidationRequestPermitted f = .negated := by
  unfold invalidationRequestPermitted
  rw [h]
  cases f.requestByAnyParty <;> rfl

/-- 第 46 条：无效宣告请求的及时审查与通知；无效决定的三个月起诉期限与法院通知义务。 -/
@[legal_model] structure InvalidationExaminationFacts where
  requestReceived : FactStatus
  timelyExamined : FactStatus
  decisionMade : FactStatus
  notifiedRequestorAndPatentee : FactStatus

@[legal_model] def invalidationExaminationComplete
    (f : InvalidationExaminationFacts) : FactStatus :=
  f.requestReceived.and (f.timelyExamined.and
    (f.decisionMade.and f.notifiedRequestorAndPatentee))

theorem invalidation_examination_complete_iff (f : InvalidationExaminationFacts) :
    invalidationExaminationComplete f = .established ↔
      f.requestReceived = .established ∧ f.timelyExamined = .established ∧
        f.decisionMade = .established ∧ f.notifiedRequestorAndPatentee = .established := by
  unfold invalidationExaminationComplete
  simp [FactStatus.and_eq_established_iff]

/-- 行政阶段（第 46 条第 1 款）的通知由国务院专利行政部门作出；其他事实成立时，
审查完成与否随该通知事实的三态原样输出，通知缺证（未定）不能被改写成否定。 -/
theorem invalidation_examination_notice_output (f : InvalidationExaminationFacts)
    (hRequest : f.requestReceived = .established)
    (hTimely : f.timelyExamined = .established)
    (hDecision : f.decisionMade = .established) :
    invalidationExaminationComplete f = f.notifiedRequestorAndPatentee := by
  unfold invalidationExaminationComplete
  rw [hRequest, hTimely, hDecision]
  cases f.notifiedRequestorAndPatentee <;> decide

theorem invalidation_examination_notice_undetermined (f : InvalidationExaminationFacts)
    (hRequest : f.requestReceived = .established)
    (hTimely : f.timelyExamined = .established)
    (hDecision : f.decisionMade = .established)
    (hNotice : f.notifiedRequestorAndPatentee = .undetermined) :
    invalidationExaminationComplete f = .undetermined := by
  rw [invalidation_examination_notice_output f hRequest hTimely hDecision, hNotice]

@[legal_model] structure InvalidationLawsuitFacts where
  decisionMade : FactStatus
  monthsSinceReceipt : Nat

@[legal_model] def invalidationLawsuitTimely (f : InvalidationLawsuitFacts) : FactStatus :=
  f.decisionMade.and (FactStatus.ofBool (f.monthsSinceReceipt ≤ 3))

theorem invalidation_lawsuit_timely_iff (f : InvalidationLawsuitFacts) :
    invalidationLawsuitTimely f = .established ↔
      f.decisionMade = .established ∧ f.monthsSinceReceipt ≤ 3 := by
  simp [invalidationLawsuitTimely, FactStatus.and_eq_established_iff, ofBool_established]

theorem invalidation_lawsuit_after_three_months :
    invalidationLawsuitTimely ⟨.established, 4⟩ = .negated := by
  unfold invalidationLawsuitTimely
  decide

/-- 第 46 条第 2 款：已就无效或者维持专利权的决定起诉并进入诉讼时，法院对无效宣告请求
程序的对方当事人负有通知其作为第三人参加诉讼的义务。`inLawsuit` 记录该诉讼前提是否成立，
`counterpartyExists` 记录对方当事人是否存在，`courtNotifiedAsThirdParty` 只记录法院是否已经
通知；通知义务不因尚未通知或通知待核而消灭，已通知也不表示对方当事人已实际参加诉讼。 -/
@[legal_model] structure ThirdPartyNoticeFacts where
  inLawsuit : FactStatus
  counterpartyExists : FactStatus
  courtNotifiedAsThirdParty : FactStatus

/-- 第 46 条第 2 款：法院通知对方当事人作为第三人的义务是否存在。 -/
@[legal_model] def thirdPartyNoticeDuty (f : ThirdPartyNoticeFacts) : FactStatus :=
  f.inLawsuit.and f.counterpartyExists

/-- 第 46 条第 2 款：仅在通知义务已经确证时评价法院是否已履行通知；义务不存在或
义务是否存在尚未核定时，不评价为未履行。 -/
@[legal_model] def thirdPartyNoticePerformed (f : ThirdPartyNoticeFacts) : FactStatus :=
  if thirdPartyNoticeDuty f = .established then f.courtNotifiedAsThirdParty else .undetermined

theorem third_party_notice_duty_iff (f : ThirdPartyNoticeFacts) :
    thirdPartyNoticeDuty f = .established ↔
      f.inLawsuit = .established ∧ f.counterpartyExists = .established := by
  unfold thirdPartyNoticeDuty
  rw [FactStatus.and_eq_established_iff]

theorem third_party_notice_performed_iff (f : ThirdPartyNoticeFacts) :
    thirdPartyNoticePerformed f = .established ↔
      thirdPartyNoticeDuty f = .established ∧ f.courtNotifiedAsThirdParty = .established := by
  by_cases h : thirdPartyNoticeDuty f = .established <;>
    simp [thirdPartyNoticePerformed, h]

/-- 诉讼已提起且对方当事人存在时，通知义务成立，是否已履行随通知事实的原值输出。 -/
theorem third_party_notice_duty_of_lawsuit_and_counterparty (f : ThirdPartyNoticeFacts)
    (hLawsuit : f.inLawsuit = .established)
    (hCounterparty : f.counterpartyExists = .established) :
    thirdPartyNoticeDuty f = .established ∧
      thirdPartyNoticePerformed f = f.courtNotifiedAsThirdParty := by
  have hDuty : thirdPartyNoticeDuty f = .established := by
    unfold thirdPartyNoticeDuty
    rw [hLawsuit, hCounterparty]
    decide
  exact ⟨hDuty, by simp [thirdPartyNoticePerformed, hDuty]⟩

/-- 法院尚未通知时，通知义务仍然存在，只是通知尚未履行。 -/
theorem third_party_notice_duty_without_notice (f : ThirdPartyNoticeFacts)
    (hLawsuit : f.inLawsuit = .established)
    (hCounterparty : f.counterpartyExists = .established)
    (hNotNotified : f.courtNotifiedAsThirdParty = .negated) :
    thirdPartyNoticeDuty f = .established ∧ thirdPartyNoticePerformed f = .negated := by
  have hDuty : thirdPartyNoticeDuty f = .established :=
    (third_party_notice_duty_of_lawsuit_and_counterparty f hLawsuit hCounterparty).1
  exact ⟨hDuty, by simp [thirdPartyNoticePerformed, hDuty, hNotNotified]⟩

/-- 诉讼已提起且对方当事人存在时，对法院通知的肯定、否定、未定三态给出完整输出：
义务均为成立，履行分别为成立、否定、未定。 -/
theorem third_party_notice_three_states_complete :
    (thirdPartyNoticeDuty ⟨.established, .established, .established⟩ = .established ∧
      thirdPartyNoticePerformed ⟨.established, .established, .established⟩ = .established) ∧
    (thirdPartyNoticeDuty ⟨.established, .established, .negated⟩ = .established ∧
      thirdPartyNoticePerformed ⟨.established, .established, .negated⟩ = .negated) ∧
    (thirdPartyNoticeDuty ⟨.established, .established, .undetermined⟩ = .established ∧
      thirdPartyNoticePerformed ⟨.established, .established, .undetermined⟩ = .undetermined) := by
  decide

@[legal_model] structure ModuleJudgments where
  designFilingDocumentsComplete : DesignFilingFacts → FactStatus
  designFilingCompliant : DesignFilingFacts → FactStatus
  withdrawalPermitted : WithdrawalFacts → FactStatus
  foreignSearchMaterialWithdrawn : ReferenceMaterialFacts → FactStatus
  referenceMaterialsRequired : SubstantiveReferenceFacts → FactStatus
  annualFeeDue : AnnualFeeFacts → FactStatus
  patentTerminatedBeforeExpiry : PatentTerminationFacts → FactStatus
  terminationRegistered : TerminationNoticeFacts → FactStatus
  invalidationRequestPermitted : InvalidationRequestFacts → FactStatus
  invalidationExaminationComplete : InvalidationExaminationFacts → FactStatus
  invalidationLawsuitTimely : InvalidationLawsuitFacts → FactStatus
  thirdPartyNoticeDuty : ThirdPartyNoticeFacts → FactStatus
  thirdPartyNoticePerformed : ThirdPartyNoticeFacts → FactStatus

@[legal_model] def moduleJudgments : ModuleJudgments :=
  ⟨designFilingDocumentsComplete, designFilingCompliant, withdrawalPermitted,
    foreignSearchMaterialWithdrawn, referenceMaterialsRequired, annualFeeDue,
    patentTerminatedBeforeExpiry, terminationRegistered, invalidationRequestPermitted,
    invalidationExaminationComplete, invalidationLawsuitTimely,
    thirdPartyNoticeDuty, thirdPartyNoticePerformed⟩

@[legal_model] def statuteModel : LegalModel ModuleJudgments :=
  LegalModel.mk {
    source := statuteText
    methods := [.literal, .systematic]
    supporting := [
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 27, "2"⟩,
        "申请人提交的有关图片或者照片应当清楚地显示要求专利保护的产品的外观设计。"⟩,
        .relatedProvision, "第 27 条第 2 款规定图片、照片的清楚显示要求。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 32, "1"⟩,
        "申请人可以在被授予专利权之前随时撤回其专利申请。"⟩,
        .relatedProvision, "第 32 条规定授权前随时撤回专利申请。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 36, "1"⟩,
        "发明专利的申请人请求实质审查的时候，应当提交在申请日前与其发明有关的参考资料。"⟩,
        .relatedProvision, "第 36 条第 1 款规定请求实质审查时提交参考资料。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 36, "2"⟩,
        "发明专利已经在外国提出过申请的，国务院专利行政部门可以要求申请人在指定期限内提交该国为审查其申请进行检索的资料或者审查结果的资料；无正当理由逾期不提交的，该申请即被视为撤回。"⟩,
        .relatedProvision, "第 36 条第 2 款规定外国检索、审查结果资料的提交与逾期后果。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 43, "1"⟩,
        "专利权人应当自被授予专利权的当年开始缴纳年费。"⟩,
        .relatedProvision, "第 43 条规定年费自授权当年开始缴纳。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 44, "1"⟩,
        "有下列情形之一的，专利权在期限届满前终止：\n（一）没有按照规定缴纳年费的；\n（二）专利权人以书面声明放弃其专利权的。"⟩,
        .relatedProvision, "第 44 条第 1 款规定专利权期限届满前终止的两项事由。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 44, "2"⟩,
        "专利权在期限届满前终止的，由国务院专利行政部门登记和公告。"⟩,
        .relatedProvision, "第 44 条第 2 款规定终止的登记与公告。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 45, "1"⟩,
        "自国务院专利行政部门公告授予专利权之日起，任何单位或者个人认为该专利权的授予不符合本法有关规定的，可以请求国务院专利行政部门宣告该专利权无效。"⟩,
        .relatedProvision, "第 45 条规定无效宣告请求的时点与主体。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 46, "1"⟩,
        "国务院专利行政部门对宣告专利权无效的请求应当及时审查和作出决定，并通知请求人和专利权人。宣告专利权无效的决定，由国务院专利行政部门登记和公告。"⟩,
        .relatedProvision, "第 46 条第 1 款规定无效宣告请求的审查、决定与通知。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 46, "2"⟩,
        "对国务院专利行政部门宣告专利权无效或者维持专利权的决定不服的，可以自收到通知之日起三个月内向人民法院起诉。人民法院应当通知无效宣告请求程序的对方当事人作为第三人参加诉讼。"⟩,
        .relatedProvision, "第 46 条第 2 款规定无效决定起诉期限及第三人参诉。"⟩
    ]
    conclusion :=
      "第 27 条要求外观设计申请文件齐备且图片、照片清楚显示外观设计；第 32 条允许授权前随时撤回申请；" ++
      "第 36 条要求请求实质审查时提交参考资料，外国检索或者审查结果资料无正当理由逾期不提交视为撤回；" ++
      "第 43 条规定年费自授权当年开始缴纳；第 44 条规定未缴年费或者书面放弃致专利权在期限届满前终止并经登记公告；" ++
      "第 45 条规定公告授权后任何单位或者个人可请求宣告无效；第 46 条规定及时审查、通知、登记公告、三个月起诉期限；" ++
      "并分开核验法院通知对方当事人作为第三人的义务是否存在与是否已履行：义务存在而未通知只否定履行，不否定义务；已通知也不表示该当事人已实际参加诉讼。"
    scopeNote :=
      "仅核验法定条件组合与期限界限；不判断外观设计图片、照片是否清楚显示产品外观设计、撤回是否有效、是否有正当理由、期限起算与经过时间、无效宣告的实体理由以及审查、诉讼结果。" ++
      "第 46 条第 1 款行政阶段的通知与第 2 款法院通知是不同阶段的独立事实，行政通知不能代替法院通知；法院通知只查义务与已否通知，不判断对方当事人是否实际参加诉讼。三值逻辑下未定不转为否定。"
    assumptions :=
      ["年费以授予年份与当前年份比较；'内'按不超过三个月处理；各项事实由外部核定；FactStatus 采用强 Kleene 三值逻辑，未定不视为否定。"]
    externalFacts :=
      ["外观设计申请文件是否齐备、图片或者照片是否清楚显示外观设计、是否在授权前提出撤回申请、是否已向外国提出申请并收到提交要求、是否在指定期限内提交、是否有正当理由、是否被授予专利权及授予年份与当前年份、是否缴纳年费、是否书面声明放弃、是否公告授权、是否及时审查并作出决定、是否通知请求人和专利权人、是否登记公告、收到通知及经过月数、是否已就决定起诉并进入诉讼、对方当事人是否存在及身份、法院是否已经通知对方当事人作为第三人参加诉讼。"]
  } moduleJudgments

end CnLaw.Semantics.PatentProcedures
