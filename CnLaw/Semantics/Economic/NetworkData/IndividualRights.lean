import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《网络数据安全管理条例》个人权利请求、注销后处理与信息转移

国务院令第 790 号，版本日 2024-09-24，自 2025-01-01 施行。
https://www.cac.gov.cn/2024-09/30/c_1729384452307680.htm

本专题核验第23至27条行权支持、处置、可携带、境外主体报送与合规审计。
输入限适用本版条例的网络数据处理活动。第23条按行权请求逐件核验。
第24条同一处置对象只核当前义务，删除和匿名化可择一。
第25条接收方为个人指定的其他网络数据处理者。费用规则单独核定。
第26条仅核依个人信息保护法第五十三条设立机构或指定代表的情形。

使用强 Kleene 三值逻辑。已知事实能决定结果时，其他事实未核不妨碍判断。
否定和待核分开，否定只排除当前命题，不推导全面合规或免责。
-/

namespace CnLaw.Semantics.NetworkData.IndividualRights

open CnLaw CnLaw.Organization

/-- 逐件输入第23条所列请求、注销账号或撤回同意，以及实际受理和限制情况。 -/
@[legal_model] structure RequestFacts where
  coveredRequest : FactStatus
  timelyAccepted : FactStatus
  convenientChannel : FactStatus
  reasonableRequest : FactStatus
  unreasonableBarrier : FactStatus
  deriving DecidableEq, Repr

/-- 对法定行权事项，未及时受理、未提供便捷途径、以不合理条件限制合理请求任一成立即违反。 -/
@[legal_model] def requestBreach :
    LegalModel (RequestFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"network_data_security_regulation", "2024-09-24"⟩
        (ArticleId.ordinary 23) "1"
        "第二十三条　个人请求查阅、复制、更正、补充、删除、限制处理其个人信息，或者个人注销账号、撤回同意的，网络数据处理者应当及时受理，并提供便捷的支持个人行使权利的方法和途径，不得设置不合理条件限制个人的合理请求。"
     methods := [.literal]
     conclusion := "对法定行权事项，未及时受理、未提供便捷途径、以不合理条件限制合理请求任一成立即违反。"
     scopeNote := "合理性只约束限制请求这一分支，受理不代表已经满足请求。"
     externalFacts := ["法定事项归类、受理是否及时、途径是否便捷、请求合理性及限制事实。"] },
   fun f =>
     FactStatus.and f.coveredRequest
        (FactStatus.or f.timelyAccepted.not
          (FactStatus.or f.convenientChannel.not
            (FactStatus.and f.reasonableRequest f.unreasonableBarrier)))⟩

theorem request_breach_iff (f : RequestFacts) :
    (requestBreach.expected f = .established ↔
      f.coveredRequest = .established ∧ (f.timelyAccepted = .negated ∨
       f.convenientChannel = .negated ∨ (f.reasonableRequest = .established ∧
       f.unreasonableBarrier = .established))) ∧
    (requestBreach.expected f = .negated ↔
      f.coveredRequest = .negated ∨ (f.timelyAccepted = .established ∧
       f.convenientChannel = .established ∧ (f.reasonableRequest = .negated ∨
       f.unreasonableBarrier = .negated))) := by
  simp only [requestBreach,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 非必要或未依法取得同意的不可避免采集与注销分列。其他使用指超出存储及必要安全保护的处理。 -/
@[legal_model] structure DisposalFacts where
  unavoidableCapture : FactStatus
  unnecessary : FactStatus
  noLawfulConsent : FactStatus
  accountClosed : FactStatus
  retentionRunning : FactStatus
  technicalDifficulty : FactStatus
  deleted : FactStatus
  anonymized : FactStatus
  otherUse : FactStatus
  deriving DecidableEq, Repr

/-- 分别判断通常处置与限制处理的违反。通常应删除或匿名化，法定保存期未满或技术困难时须停止其他处理。 -/
@[legal_model] def disposalBreaches :
    LegalModel (DisposalFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"network_data_security_regulation", "2024-09-24"⟩
        (ArticleId.ordinary 24) "1"
        "第二十四条　因使用自动化采集技术等无法避免采集到非必要个人信息或者未依法取得个人同意的个人信息，以及个人注销账号的，网络数据处理者应当删除个人信息或者进行匿名化处理。法律、行政法规规定的保存期限未届满，或者删除、匿名化处理个人信息从技术上难以实现的，网络数据处理者应当停止除存储和采取必要的安全保护措施之外的处理。"
     methods := [.literal]
     conclusion := "分别判断通常处置与限制处理的违反。通常应删除或匿名化，法定保存期未满或技术困难时须停止其他处理。"
     scopeNote := "法定保存期未届满或处置技术困难时核限制处理，不把例外当成自由使用许可。注销账号独立触发，未要求同时发生自动采集。"
     externalFacts := ["不可避免采集、必要性、依法取得同意、注销、法律或行政法规规定的保存期、删除或匿名化的技术困难及实际处置。"] },
   fun f =>
     (FactStatus.and
        (FactStatus.or f.accountClosed
          (FactStatus.and f.unavoidableCapture
            (FactStatus.or f.unnecessary f.noLawfulConsent)))
        (FactStatus.and f.retentionRunning.not
          (FactStatus.and f.technicalDifficulty.not
            (FactStatus.and f.deleted.not f.anonymized.not))),
      FactStatus.and
        (FactStatus.or f.accountClosed
          (FactStatus.and f.unavoidableCapture
            (FactStatus.or f.unnecessary f.noLawfulConsent)))
        (FactStatus.and (FactStatus.or f.retentionRunning f.technicalDifficulty) f.otherUse))⟩

theorem disposal_default_iff (f : DisposalFacts) :
    ((disposalBreaches.expected f).1 = .established ↔
      (f.accountClosed = .established ∨ (f.unavoidableCapture = .established ∧
       (f.unnecessary = .established ∨ f.noLawfulConsent = .established))) ∧
       f.retentionRunning = .negated ∧ f.technicalDifficulty = .negated ∧
       f.deleted = .negated ∧ f.anonymized = .negated) ∧
    ((disposalBreaches.expected f).1 = .negated ↔
      (f.accountClosed = .negated ∧ (f.unavoidableCapture = .negated ∨
       (f.unnecessary = .negated ∧ f.noLawfulConsent = .negated))) ∨
       f.retentionRunning = .established ∨ f.technicalDifficulty = .established ∨
       f.deleted = .established ∨ f.anonymized = .established) := by
  simp only [disposalBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem disposal_restriction_iff (f : DisposalFacts) :
    ((disposalBreaches.expected f).2 = .established ↔
      (f.accountClosed = .established ∨ (f.unavoidableCapture = .established ∧
       (f.unnecessary = .established ∨ f.noLawfulConsent = .established))) ∧
       (f.retentionRunning = .established ∨ f.technicalDifficulty = .established) ∧
       f.otherUse = .established) ∧
    ((disposalBreaches.expected f).2 = .negated ↔
      (f.accountClosed = .negated ∧ (f.unavoidableCapture = .negated ∨
       (f.unnecessary = .negated ∧ f.noLawfulConsent = .negated))) ∨
       (f.retentionRunning = .negated ∧ f.technicalDifficulty = .negated) ∨
       f.otherUse = .negated) := by
  simp only [disposalBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 逐项核对个人请求将其信息转给其指定的其他网络数据处理者，最后一项指已提供访问和获取途径。 -/
@[legal_model] structure TransferFacts where
  identityVerifiable : FactStatus
  suppliedWithConsent : FactStatus
  collectedByContract : FactStatus
  feasible : FactStatus
  harmsOthers : FactStatus
  accessProvided : FactStatus
  deriving DecidableEq, Repr

/-- 身份可核、来源属于本人同意提供或基于合同收集、转移技术可行且不损害他人合法权益时应提供途径。分别输出义务与未履行。 -/
@[legal_model] def transferAccess :
    LegalModel (TransferFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"network_data_security_regulation", "2024-09-24"⟩
        (ArticleId.ordinary 25) "1"
        "第二十五条　对符合下列条件的个人信息转移请求，网络数据处理者应当为个人指定的其他网络数据处理者访问、获取有关个人信息提供途径：\n（一）能够验证请求人的真实身份；\n（二）请求转移的是本人同意提供的或者基于合同收集的个人信息；\n（三）转移个人信息具备技术可行性；\n（四）转移个人信息不损害他人合法权益。"
     methods := [.literal]
     conclusion := "身份可核、来源属于本人同意提供或基于合同收集、转移技术可行且不损害他人合法权益时应提供途径。分别输出义务与未履行。"
     scopeNote := "同意提供和基于合同收集满足其中一项即可。提供途径不等于必须保证接收方完成转移。"
     externalFacts := ["身份可验证性、信息来源、技术可行性、对他人合法权益的影响、是否向指定方提供访问获取途径。"] },
   fun f =>
     (FactStatus.and f.identityVerifiable
        (FactStatus.and
          (FactStatus.or f.suppliedWithConsent f.collectedByContract)
          (FactStatus.and f.feasible f.harmsOthers.not)),
      FactStatus.and f.identityVerifiable
        (FactStatus.and
          (FactStatus.or f.suppliedWithConsent f.collectedByContract)
          (FactStatus.and f.feasible (FactStatus.and f.harmsOthers.not f.accessProvided.not))))⟩

theorem access_required_iff (f : TransferFacts) :
    ((transferAccess.expected f).1 = .established ↔
      f.identityVerifiable = .established ∧ (f.suppliedWithConsent = .established ∨
       f.collectedByContract = .established) ∧ f.feasible = .established ∧
       f.harmsOthers = .negated) ∧
    ((transferAccess.expected f).1 = .negated ↔
      f.identityVerifiable = .negated ∨ (f.suppliedWithConsent = .negated ∧
       f.collectedByContract = .negated) ∨ f.feasible = .negated ∨
       f.harmsOthers = .established) := by
  simp only [transferAccess,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem access_breach_iff (f : TransferFacts) :
    ((transferAccess.expected f).2 = .established ↔
      f.identityVerifiable = .established ∧ (f.suppliedWithConsent = .established ∨
       f.collectedByContract = .established) ∧ f.feasible = .established ∧
       f.harmsOthers = .negated ∧ f.accessProvided = .negated) ∧
    ((transferAccess.expected f).2 = .negated ↔
      f.identityVerifiable = .negated ∨ (f.suppliedWithConsent = .negated ∧
       f.collectedByContract = .negated) ∨ f.feasible = .negated ∨
       f.harmsOthers = .established ∨ f.accessProvided = .established) := by
  simp only [transferAccess,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 针对拟收取的一笔转移费用，次数等是否明显超出合理范围与收费依据分开核定。 -/
@[legal_model] structure FeeFacts where
  clearlyExcessive : FactStatus
  costBased : FactStatus
  necessaryFee : FactStatus
  deriving DecidableEq, Repr

/-- 请求明显超出合理范围且费用基于转移成本、限于必要费用时，具备本款收费许可条件。 -/
@[legal_model] def feePermitted :
    LegalModel (FeeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"network_data_security_regulation", "2024-09-24"⟩
        (ArticleId.ordinary 25) "2"
        "请求转移个人信息次数等明显超出合理范围的，网络数据处理者可以根据转移个人信息的成本收取必要费用。"
     methods := [.literal]
     conclusion := "请求明显超出合理范围且费用基于转移成本、限于必要费用时，具备本款收费许可条件。"
     scopeNote := "未设固定次数、单价或金额上限。许可既不强制收费，也不免除前款义务。"
     externalFacts := ["请求次数等是否明显超出合理范围、是否按转移成本计费、金额必要性。"] },
   fun f =>
     FactStatus.and f.clearlyExcessive (FactStatus.and f.costBased f.necessaryFee)⟩

theorem fee_permitted_iff (f : FeeFacts) :
    (feePermitted.expected f = .established ↔
      f.clearlyExcessive = .established ∧ f.costBased = .established ∧
       f.necessaryFee = .established) ∧
    (feePermitted.expected f = .negated ↔
      f.clearlyExcessive = .negated ∨ f.costBased = .negated ∨ f.necessaryFee = .negated) := by
  simp only [feePermitted,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, iff_self, and_self]

/-- 境外网络数据处理者的境内机构或代表信息报送与所在地设区的市级网信部门通报。 -/
@[legal_model] structure OverseasFacts where
  processesDomesticPersons : FactStatus
  statutoryOfficeOrRepresentative : FactStatus
  identityAndContact : FactStatus
  reportedToCity : FactStatus
  receivedByCity : FactStatus
  timelyPeerNotice : FactStatus
  deriving DecidableEq, Repr

/-- 分别核验境外处理者报送资料或对象不符、收到该报送的市级网信部门未及时通报同级有关主管部门。 -/
@[legal_model] def overseasBreaches :
    LegalModel (OverseasFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"network_data_security_regulation", "2024-09-24"⟩
        (ArticleId.ordinary 26) "1"
        "第二十六条　中华人民共和国境外网络数据处理者处理境内自然人个人信息，依照《中华人民共和国个人信息保护法》第五十三条规定在境内设立专门机构或者指定代表的，应当将有关机构的名称或者代表的姓名、联系方式等报送所在地设区的市级网信部门；网信部门应当及时通报同级有关主管部门。"
     methods := [.literal]
     conclusion := "分别核验境外处理者报送资料或对象不符、收到该报送的市级网信部门未及时通报同级有关主管部门。"
     scopeNote := "是否依个人信息保护法第五十三条设立机构或指定代表由外部核定。通报从网信部门实际收到本条报送的情形核验。"
     externalFacts := ["境内自然人信息处理、法定机构或代表、所需名称或姓名及联系方式等、报送对象、主管机关收件与通报。"] },
   fun f =>
     (FactStatus.and f.processesDomesticPersons
        (FactStatus.and f.statutoryOfficeOrRepresentative
          (FactStatus.or f.identityAndContact.not f.reportedToCity.not)),
      FactStatus.and f.receivedByCity f.timelyPeerNotice.not)⟩

theorem overseas_filing_iff (f : OverseasFacts) :
    ((overseasBreaches.expected f).1 = .established ↔
      f.processesDomesticPersons = .established ∧ f.statutoryOfficeOrRepresentative = .established ∧
       (f.identityAndContact = .negated ∨ f.reportedToCity = .negated)) ∧
    ((overseasBreaches.expected f).1 = .negated ↔
      f.processesDomesticPersons = .negated ∨ f.statutoryOfficeOrRepresentative = .negated ∨
       (f.identityAndContact = .established ∧ f.reportedToCity = .established)) := by
  simp only [overseasBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem peer_notice_iff (f : OverseasFacts) :
    ((overseasBreaches.expected f).2 = .established ↔
      f.receivedByCity = .established ∧ f.timelyPeerNotice = .negated) ∧
    ((overseasBreaches.expected f).2 = .negated ↔
      f.receivedByCity = .negated ∨ f.timelyPeerNotice = .established) := by
  simp only [overseasBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 处理个人信息以及以两种法定方式定期就遵守法律、行政法规开展合规审计的事实。 -/
@[legal_model] structure AuditFacts where
  handlesPersonalData : FactStatus
  periodicSelfAudit : FactStatus
  periodicProfessionalAudit : FactStatus
  deriving DecidableEq, Repr

/-- 处理个人信息且既未定期自行审计也未定期委托专业机构合规审计时构成所查违反。 -/
@[legal_model] def auditBreach :
    LegalModel (AuditFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"network_data_security_regulation", "2024-09-24"⟩
        (ArticleId.ordinary 27) "1"
        "第二十七条　网络数据处理者应当定期自行或者委托专业机构对其处理个人信息遵守法律、行政法规的情况进行合规审计。"
     methods := [.literal]
     conclusion := "处理个人信息且既未定期自行审计也未定期委托专业机构合规审计时构成所查违反。"
     scopeNote := "不设定固定年度周期，审计范围和周期由适用规范另核。"
     externalFacts := ["实际处理及定期自行审计、委托专业机构审计履行情况。"] },
   fun f =>
     FactStatus.and f.handlesPersonalData
        (FactStatus.and f.periodicSelfAudit.not f.periodicProfessionalAudit.not)⟩

theorem audit_breach_iff (f : AuditFacts) :
    (auditBreach.expected f = .established ↔
      f.handlesPersonalData = .established ∧ f.periodicSelfAudit = .negated ∧
       f.periodicProfessionalAudit = .negated) ∧
    (auditBreach.expected f = .negated ↔
      f.handlesPersonalData = .negated ∨ f.periodicSelfAudit = .established ∨
       f.periodicProfessionalAudit = .established) := by
  simp only [auditBreach,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 法定保存期或技术困难会排除通常处置违反，两路违反不能同时成立。 -/
theorem disposal_breaches_exclusive (f : DisposalFacts)
    (h : (disposalBreaches.expected f).1 = .established) :
    (disposalBreaches.expected f).2 = .negated := by
  have hd := (disposal_default_iff f).1.mp h
  exact (disposal_restriction_iff f).2.mpr (Or.inr (Or.inl ⟨hd.2.1, hd.2.2.1⟩))

-- 注销后继续营销。只改变法定保存期时，两列违反交换。证据不足时保留待核。
example :
    let f : DisposalFacts := ⟨.negated, .negated, .negated, .established,
      .negated, .negated, .negated, .negated, .established⟩
    disposalBreaches.expected f = (.established, .negated) ∧
    disposalBreaches.expected { f with retentionRunning := .established } =
      (.negated, .established) ∧
    disposalBreaches.expected { f with retentionRunning := .undetermined } =
      (.undetermined, .undetermined) ∧
    disposalBreaches.expected { f with anonymized := .established, otherUse := .negated } =
      (.negated, .negated) := by decide

-- 合同来源可独立满足，不因请求频繁而自行免除提供途径的义务。
example :
    let t : TransferFacts := ⟨.established, .negated, .established,
      .established, .negated, .established⟩
    transferAccess.expected t = (.established, .negated) ∧
    transferAccess.expected { t with accessProvided := .negated } =
      (.established, .established) ∧
    transferAccess.expected { t with harmsOthers := .undetermined } =
      (.undetermined, .negated) ∧
    feePermitted.expected ⟨.established, .established, .negated⟩ = .negated ∧
    feePermitted.expected ⟨.established, .established, .established⟩ = .established := by decide

example :
    overseasBreaches.expected ⟨.established, .established, .established,
      .established, .established, .negated⟩ = (.negated, .established) ∧
    auditBreach.expected ⟨.established, .negated, .established⟩ = .negated ∧
    requestBreach.expected ⟨.established, .negated, .established,
      .undetermined, .undetermined⟩ = .established := by decide

/-- 按适用前提、行为和法律后果定位原文。各词项保留原有标点及换行。 -/
@[legal_model, legal_non_action] inductive Clause where
  | coveredRequest | timelyAccepted | convenientChannel | unreasonableBarrier
  | unavoidableCapture | accountClosed | deleteOrAnonymize | retentionRunning | technicalDifficulty | stopOtherUse
  | accessProvided | identityVerifiable | consentOrContract | feasible | noHarmToOthers
  | clearlyExcessive | costBased | necessaryFee
  | processesDomesticPersons | officeOrRepresentative | identityAndContact | reportedToCity | timelyPeerNotice
  | periodicSelfAudit | professionalAudit | auditScope
  deriving DecidableEq, Repr

@[legal_model] def requestBreachTerms : LegalModel (List Clause) :=
  requestBreach.reading.source.literalModel
    "行权事项、受理、便捷渠道与不合理限制。" "按原文顺序定位，适用关系由对应规则判断。"
    [.coveredRequest, .timelyAccepted, .convenientChannel, .unreasonableBarrier]

@[legal_model] def requestBreachTermsMap : LegalModel.EnumerationMapping requestBreachTerms :=
  requestBreachTerms.mapAtoms [
    ("第二十三条　个人请求查阅、复制、更正、补充、删除、限制处理其个人信息，或者个人注销账号、撤回同意的，", .coveredRequest),
    ("网络数据处理者应当及时受理，", .timelyAccepted),
    ("并提供便捷的支持个人行使权利的方法和途径，", .convenientChannel),
    ("不得设置不合理条件限制个人的合理请求。", .unreasonableBarrier)]

@[legal_model] def disposalBreachesTerms : LegalModel (List Clause) :=
  disposalBreaches.reading.source.literalModel
    "无法避免的采集与注销、处置方式及限制处理例外。" "按原文顺序定位，适用关系由对应规则判断。"
    [.unavoidableCapture, .accountClosed, .deleteOrAnonymize, .retentionRunning, .technicalDifficulty, .stopOtherUse]

@[legal_model] def disposalBreachesTermsMap : LegalModel.EnumerationMapping disposalBreachesTerms :=
  disposalBreachesTerms.mapAtoms [
    ("第二十四条　因使用自动化采集技术等无法避免采集到非必要个人信息或者未依法取得个人同意的个人信息，", .unavoidableCapture),
    ("以及个人注销账号的，", .accountClosed),
    ("网络数据处理者应当删除个人信息或者进行匿名化处理。", .deleteOrAnonymize),
    ("法律、行政法规规定的保存期限未届满，", .retentionRunning),
    ("或者删除、匿名化处理个人信息从技术上难以实现的，", .technicalDifficulty),
    ("网络数据处理者应当停止除存储和采取必要的安全保护措施之外的处理。", .stopOtherUse)]

@[legal_model] def transferAccessTerms : LegalModel (List Clause) :=
  transferAccess.reading.source.literalModel
    "提供途径义务及四个并列条件。" "按原文顺序定位，适用关系由对应规则判断。"
    [.accessProvided, .identityVerifiable, .consentOrContract, .feasible, .noHarmToOthers]

@[legal_model] def transferAccessTermsMap : LegalModel.EnumerationMapping transferAccessTerms :=
  transferAccessTerms.mapAtoms [
    ("第二十五条　对符合下列条件的个人信息转移请求，网络数据处理者应当为个人指定的其他网络数据处理者访问、获取有关个人信息提供途径：\n", .accessProvided),
    ("（一）能够验证请求人的真实身份；\n", .identityVerifiable),
    ("（二）请求转移的是本人同意提供的或者基于合同收集的个人信息；\n", .consentOrContract),
    ("（三）转移个人信息具备技术可行性；\n", .feasible),
    ("（四）转移个人信息不损害他人合法权益。", .noHarmToOthers)]

@[legal_model] def feePermittedTerms : LegalModel (List Clause) :=
  feePermitted.reading.source.literalModel
    "超出合理范围的请求、转移成本与必要费用。" "按原文顺序定位，适用关系由对应规则判断。"
    [.clearlyExcessive, .costBased, .necessaryFee]

@[legal_model] def feePermittedTermsMap : LegalModel.EnumerationMapping feePermittedTerms :=
  feePermittedTerms.mapAtoms [
    ("请求转移个人信息次数等明显超出合理范围的，", .clearlyExcessive),
    ("网络数据处理者可以根据转移个人信息的成本", .costBased),
    ("收取必要费用。", .necessaryFee)]

@[legal_model] def overseasBreachesTerms : LegalModel (List Clause) :=
  overseasBreaches.reading.source.literalModel
    "境外处理者的适用条件、报送内容和接收机关的通报义务。" "按原文顺序定位，适用关系由对应规则判断。"
    [.processesDomesticPersons, .officeOrRepresentative, .identityAndContact, .reportedToCity, .timelyPeerNotice]

@[legal_model] def overseasBreachesTermsMap : LegalModel.EnumerationMapping overseasBreachesTerms :=
  overseasBreachesTerms.mapAtoms [
    ("第二十六条　中华人民共和国境外网络数据处理者处理境内自然人个人信息，", .processesDomesticPersons),
    ("依照《中华人民共和国个人信息保护法》第五十三条规定在境内设立专门机构或者指定代表的，", .officeOrRepresentative),
    ("应当将有关机构的名称或者代表的姓名、联系方式等", .identityAndContact),
    ("报送所在地设区的市级网信部门；", .reportedToCity),
    ("网信部门应当及时通报同级有关主管部门。", .timelyPeerNotice)]

@[legal_model] def auditBreachTerms : LegalModel (List Clause) :=
  auditBreach.reading.source.literalModel
    "定期合规审计的义务主体、履行途径与审计对象。" "按原文顺序定位，适用关系由对应规则判断。"
    [.periodicSelfAudit, .professionalAudit, .auditScope]

@[legal_model] def auditBreachTermsMap : LegalModel.EnumerationMapping auditBreachTerms :=
  auditBreachTerms.mapAtoms [
    ("第二十七条　网络数据处理者应当定期自行", .periodicSelfAudit),
    ("或者委托专业机构", .professionalAudit),
    ("对其处理个人信息遵守法律、行政法规的情况进行合规审计。", .auditScope)]

end CnLaw.Semantics.NetworkData.IndividualRights
