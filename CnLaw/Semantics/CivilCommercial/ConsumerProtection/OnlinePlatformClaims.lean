import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.CivilCommercial.ConsumerProtection.Intermediaries

/-!
# 消费者权益保护法 · 第44条第1款网络交易平台先行赔偿、承诺履行与追偿

2013-10-25 第二次修正，2014-03-15 施行（cn_03_006）。
第44条第1款区分信息缺失先行赔偿、更有利承诺履行与赔偿后追偿；承诺履行独立于赔偿请求，
只有承诺内容明确覆盖本次赔偿且相应条件满足时才另行构成平台赔偿请求。
本模块同时提供第44条全部五条规范记录的词项映射与对照投影，供 NormVerify 完整覆盖核验。
-/

namespace CnLaw.Semantics.ConsumerIntermediaries
open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.ConsumerProtection.Editions (family)

/-! ## 第44条第1款 · 平台不能提供销售者或服务者信息时先行赔偿、承诺履行与追偿 -/

@[legal_source] def art44p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 44 "1"
  quotation := "消费者通过网络交易平台购买商品或者接受服务，其合法权益受到损害的，可以向销售者或者服务者要求赔偿。网络交易平台提供者不能提供销售者或者服务者的真实名称、地址和有效联系方式的，消费者也可以向网络交易平台提供者要求赔偿；网络交易平台提供者作出更有利于消费者的承诺的，应当履行承诺。网络交易平台提供者赔偿后，有权向销售者或者服务者追偿。"

@[legal_source] def art44P2JointSource : LawSource.SourceText where
  provision := .fromFamily family .v2013 44 "2"
  quotation := "网络交易平台提供者明知或者应知销售者或者服务者利用其平台侵害消费者合法权益，未采取必要措施的，依法与该销售者或者服务者承担连带责任。"

/-- 一笔网络交易的权益损害、三项信息提供情况、更有利承诺内容与平台已赔偿事实。
`canProvide*` 以 established 表示已能提供，negated 表示已经认定不能提供，undetermined 表示尚未查明。
`promiseCoversThisCompensation` 表示更有利承诺的内容明确覆盖本次赔偿责任且相应条件已满足；
仅存在有利承诺（如免费上门取件等售后服务）不等于承诺覆盖本次赔偿。 -/
@[legal_model] structure OnlineTransaction where
  rightsHarmed : FactStatus
  canProvideName : FactStatus
  canProvideAddress : FactStatus
  canProvideContact : FactStatus
  favorablePromise : FactStatus
  promiseCoversThisCompensation : FactStatus
  platformPaid : FactStatus

/-- 对消费者列示可请求的对象，并分列承诺履行、平台赔偿请求与事后追偿的依据。 -/
@[legal_model] structure OnlineClaims where
  supplier : FactStatus
  platformByInfo : FactStatus
  promisePerformance : FactStatus
  /-- 平台赔偿请求依据：信息缺失先行赔偿路径，或有利承诺明确覆盖本次赔偿。 -/
  platformClaim : FactStatus
  recourse : FactStatus
  deriving DecidableEq

/-- 消费者权益受损后可向销售者或服务者索赔；平台就真实名称、地址、有效联系方式三项中
任一已经认定不能提供的，须向消费者先行赔偿；平台作出更有利于消费者的承诺的，应当履行
（承诺履行独立于权益损害与赔偿请求）；平台依据本款负有赔偿义务（信息缺失路径或承诺内容
明确覆盖本次赔偿）并已对本笔损害作出赔偿后，可向销售者或服务者追偿。 -/
@[legal_model] def onlinePlatform : LegalModel (OnlineTransaction → OnlineClaims) :=
  ⟨{ source := art44p1
     methods := [.literal, .systematic]
     conclusion := "权益受损时可向销售者或服务者索赔；真实名称、地址、有效联系方式三项中任一已经认定不能提供，且权益受损，消费者即可向平台要求赔偿；平台作出更有利于消费者的承诺的，应当履行，但承诺履行独立于平台赔偿请求，只有承诺内容明确覆盖本次赔偿且相应条件满足时才另行构成赔偿依据；平台依据本款赔偿后，有权向销售者或服务者追偿。"
     scopeNote := "仅核验本款信息缺失、承诺履行与追偿路径；承诺履行不等于赔偿请求，追偿以信息缺失赔偿路径或覆盖本次赔偿的承诺为依据；不与第2款明知或应知的过错连带互相推定，不判断资质审核、惩罚性赔偿及金额。"
     assumptions := ["三项信息提供情况、承诺存在与内容、赔偿性质按同一笔交易分别核实，不预设互斥。"]
     supporting := [
       ⟨art44P2JointSource, .relatedProvision, "同条第2款为明知或应知的过错连带路径，与本款信息缺失路径分列，互不推定。"⟩]
     externalFacts := ["消费者经网络交易平台购买商品或接受服务后权益受损、平台对销售者或服务者真实名称/地址/有效联系方式的提供情况、更有利承诺的存在及其内容是否明确覆盖本次赔偿、平台系依据本款对本笔损害作出赔偿。"] },
   fun t =>
     let missing := t.canProvideName.not.or (t.canProvideAddress.not.or t.canProvideContact.not)
     let platformByInfo := t.rightsHarmed.and missing
     let promisePerformance := t.favorablePromise
     let promiseCompensation := t.favorablePromise.and t.promiseCoversThisCompensation
     let platformClaim := platformByInfo.or promiseCompensation
     let recourse := platformClaim.and t.platformPaid
     ⟨t.rightsHarmed, platformByInfo, promisePerformance, platformClaim, recourse⟩⟩

theorem online_supplier_claim_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).supplier = .established ↔ t.rightsHarmed = .established := by
  simp [onlinePlatform]

theorem online_platform_by_info_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).platformByInfo = .established ↔
      t.rightsHarmed = .established ∧
        (t.canProvideName = .negated ∨ t.canProvideAddress = .negated ∨
          t.canProvideContact = .negated) := by
  simp only [onlinePlatform, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem online_platform_by_info_negated_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).platformByInfo = .negated ↔
      t.rightsHarmed = .negated ∨
        (t.canProvideName = .established ∧ t.canProvideAddress = .established ∧
          t.canProvideContact = .established) := by
  simp only [onlinePlatform, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem online_promise_performance_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).promisePerformance = .established ↔
      t.favorablePromise = .established := by
  simp [onlinePlatform]

/-- 仅存在有利承诺（如售后服务）但承诺内容不覆盖本次赔偿时，不因此产生平台赔偿请求。 -/
theorem online_promise_performance_not_compensation (t : OnlineTransaction)
    (hCov : t.promiseCoversThisCompensation = .negated)
    (hInfo : (onlinePlatform.expected t).platformByInfo = .negated) :
    (onlinePlatform.expected t).platformClaim = .negated := by
  simp only [onlinePlatform, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_negated_iff] at hInfo ⊢
  exact ⟨hInfo, by simp [hCov]⟩

theorem online_platform_claim_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).platformClaim = .established ↔
      (t.rightsHarmed = .established ∧
        (t.canProvideName = .negated ∨ t.canProvideAddress = .negated ∨
          t.canProvideContact = .negated)) ∨
        (t.favorablePromise = .established ∧ t.promiseCoversThisCompensation = .established) := by
  simp only [onlinePlatform, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem online_platform_claim_negated_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).platformClaim = .negated ↔
      (t.rightsHarmed = .negated ∨
        (t.canProvideName = .established ∧ t.canProvideAddress = .established ∧
          t.canProvideContact = .established)) ∧
      (t.favorablePromise = .negated ∨ t.promiseCoversThisCompensation = .negated) := by
  simp only [onlinePlatform, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem online_recourse_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).recourse = .established ↔
      ((t.rightsHarmed = .established ∧
        (t.canProvideName = .negated ∨ t.canProvideAddress = .negated ∨
          t.canProvideContact = .negated)) ∨
        (t.favorablePromise = .established ∧ t.promiseCoversThisCompensation = .established)) ∧
      t.platformPaid = .established := by
  simp only [onlinePlatform, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem online_recourse_negated_iff (t : OnlineTransaction) :
    (onlinePlatform.expected t).recourse = .negated ↔
      ((t.rightsHarmed = .negated ∨
        (t.canProvideName = .established ∧ t.canProvideAddress = .established ∧
          t.canProvideContact = .established)) ∧
        (t.favorablePromise = .negated ∨ t.promiseCoversThisCompensation = .negated)) ∨
      t.platformPaid = .negated := by
  simp only [onlinePlatform, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 仅真实名称一项已经认定不能提供，在权益受损已确认时即足以触发平台先行赔偿。 -/
theorem online_missing_name_triggers (t : OnlineTransaction)
    (h : t.rightsHarmed = .established) (hn : t.canProvideName = .negated) :
    (onlinePlatform.expected t).platformByInfo = .established := by
  rw [online_platform_by_info_iff]
  exact ⟨h, .inl hn⟩

/-- 任一信息要素尚未查明、其余两项已能提供时，先行赔偿路径不得直接认定成立。 -/
theorem online_unknown_info_not_established (t : OnlineTransaction)
    (ha : t.canProvideAddress = .established) (hc : t.canProvideContact = .established)
    (hu : t.canProvideName = .undetermined) :
    (onlinePlatform.expected t).platformByInfo ≠ .established := by
  intro h
  rw [online_platform_by_info_iff] at h
  rcases h with ⟨_, h | h | h⟩ <;> simp [hu, ha, hc] at h

/-- 赔偿依据不成立时，仅凭平台已付款不能取得本款追偿权。 -/
theorem online_recourse_requires_basis (t : OnlineTransaction)
    (hclaim : (onlinePlatform.expected t).platformClaim = .negated) :
    (onlinePlatform.expected t).recourse = .negated := by
  have h : (onlinePlatform.expected t).recourse =
      (onlinePlatform.expected t).platformClaim.and t.platformPaid := by
    simp [onlinePlatform]
  rw [h, hclaim]
  rfl

open FactStatus in
example :
    let t : OnlineTransaction :=
      ⟨negated, established, established, established, established, negated, negated⟩
    (onlinePlatform.expected t).supplier = negated ∧
    (onlinePlatform.expected t).platformByInfo = negated ∧
    (onlinePlatform.expected t).promisePerformance = established ∧
    (onlinePlatform.expected t).platformClaim = negated ∧
    (onlinePlatform.expected t).recourse = negated := by decide

open FactStatus in
example :
    let t : OnlineTransaction :=
      ⟨established, established, established, established, established, established, established⟩
    (onlinePlatform.expected t).supplier = established ∧
    (onlinePlatform.expected t).platformByInfo = negated ∧
    (onlinePlatform.expected t).promisePerformance = established ∧
    (onlinePlatform.expected t).platformClaim = established ∧
    (onlinePlatform.expected t).recourse = established := by decide

open FactStatus in
example :
    let t : OnlineTransaction :=
      ⟨established, negated, established, established, negated, negated, established⟩
    (onlinePlatform.expected t).supplier = established ∧
    (onlinePlatform.expected t).platformByInfo = established ∧
    (onlinePlatform.expected t).promisePerformance = negated ∧
    (onlinePlatform.expected t).platformClaim = established ∧
    (onlinePlatform.expected t).recourse = established := by decide

/-! ## 第44条 NormVerify 词项映射与完整覆盖投影 -/

@[legal_model, legal_non_action] inductive Art44P1SupplierItem where
  | supplierClaim
  deriving DecidableEq, Repr

@[legal_model] def art44P1SupplierRule : LegalModel (List Art44P1SupplierItem) :=
  family.literalModel .v2013 44 "1"
    "消费者通过网络交易平台购买商品或者接受服务，其合法权益受到损害的，可以向销售者或者服务者要求赔偿。"
    "消费者权益受损时可向销售者或服务者要求赔偿。" "仅作该句词项对照载体。" [.supplierClaim]

@[legal_model] def art44P1SupplierMapping : LegalModel.EnumerationMapping art44P1SupplierRule :=
  art44P1SupplierRule.mapSingleExplicit "消费者通过网络交易平台购买商品或者接受服务，其合法权益受到损害的，可以向销售者或者服务者要求赔偿。" [.supplierClaim]

@[norm_projection] def art44P1SupplierProjection : LegalModel.EnumerationProjection art44P1SupplierRule :=
  art44P1SupplierMapping.statement .right "消费者"
    (decode := art44P1SupplierMapping.decodeExact "向销售者或者服务者要求赔偿" "消费者通过网络交易平台购买商品或者接受服务，其合法权益受到损害的，可以向销售者或者服务者要求赔偿。")
    (prerequisites := ["通过网络交易平台购买商品或者接受服务，合法权益受到损害"])

@[legal_model, legal_non_action] inductive Art44P1PlatformInfoItem where
  | platformInfoClaim
  deriving DecidableEq, Repr

@[legal_model] def art44P1PlatformInfoRule : LegalModel (List Art44P1PlatformInfoItem) :=
  family.literalModel .v2013 44 "1"
    "网络交易平台提供者不能提供销售者或者服务者的真实名称、地址和有效联系方式的，消费者也可以向网络交易平台提供者要求赔偿；"
    "信息缺失时消费者可向平台要求赔偿。" "仅作该句词项对照载体。" [.platformInfoClaim]

@[legal_model] def art44P1PlatformInfoMapping : LegalModel.EnumerationMapping art44P1PlatformInfoRule :=
  art44P1PlatformInfoRule.mapSingleExplicit "网络交易平台提供者不能提供销售者或者服务者的真实名称、地址和有效联系方式的，消费者也可以向网络交易平台提供者要求赔偿；" [.platformInfoClaim]

@[norm_projection] def art44P1PlatformInfoProjection : LegalModel.EnumerationProjection art44P1PlatformInfoRule :=
  art44P1PlatformInfoMapping.statement .right "消费者"
    (decode := art44P1PlatformInfoMapping.decodeExact "向网络交易平台提供者要求赔偿" "网络交易平台提供者不能提供销售者或者服务者的真实名称、地址和有效联系方式的，消费者也可以向网络交易平台提供者要求赔偿；")
    (prerequisites := ["网络交易平台提供者不能提供销售者或者服务者的真实名称、地址和有效联系方式"])

@[legal_model, legal_non_action] inductive Art44P1PromiseItem where
  | promisePerformance
  deriving DecidableEq, Repr

@[legal_model] def art44P1PromiseRule : LegalModel (List Art44P1PromiseItem) :=
  family.literalModel .v2013 44 "1"
    "网络交易平台提供者作出更有利于消费者的承诺的，应当履行承诺。"
    "更有利于消费者的承诺应当履行。" "仅作该句词项对照载体。" [.promisePerformance]

@[legal_model] def art44P1PromiseMapping : LegalModel.EnumerationMapping art44P1PromiseRule :=
  art44P1PromiseRule.mapSingleExplicit "网络交易平台提供者作出更有利于消费者的承诺的，应当履行承诺。" [.promisePerformance]

@[norm_projection] def art44P1PromiseProjection : LegalModel.EnumerationProjection art44P1PromiseRule :=
  art44P1PromiseMapping.statement .duty "网络交易平台提供者"
    (decode := art44P1PromiseMapping.decodeExact "履行更有利于消费者的承诺" "网络交易平台提供者作出更有利于消费者的承诺的，应当履行承诺。")
    (prerequisites := ["作出更有利于消费者的承诺"])

@[legal_model, legal_non_action] inductive Art44P1RecourseItem where
  | recourse
  deriving DecidableEq, Repr

@[legal_model] def art44P1RecourseRule : LegalModel (List Art44P1RecourseItem) :=
  family.literalModel .v2013 44 "1"
    "网络交易平台提供者赔偿后，有权向销售者或者服务者追偿。"
    "平台赔偿后可向销售者或服务者追偿。" "仅作该句词项对照载体。" [.recourse]

@[legal_model] def art44P1RecourseMapping : LegalModel.EnumerationMapping art44P1RecourseRule :=
  art44P1RecourseRule.mapSingleExplicit "网络交易平台提供者赔偿后，有权向销售者或者服务者追偿。" [.recourse]

@[norm_projection] def art44P1RecourseProjection : LegalModel.EnumerationProjection art44P1RecourseRule :=
  art44P1RecourseMapping.statement .right "网络交易平台提供者"
    (decode := art44P1RecourseMapping.decodeExact "向销售者或者服务者追偿" "网络交易平台提供者赔偿后，有权向销售者或者服务者追偿。")
    (prerequisites := ["赔偿后"])

@[legal_model, legal_non_action] inductive Art44P2JointItem where
  | jointLiability
  deriving DecidableEq, Repr

@[legal_model] def art44P2JointRule : LegalModel (List Art44P2JointItem) :=
  family.literalModel .v2013 44 "2" "网络交易平台提供者明知或者应知销售者或者服务者利用其平台侵害消费者合法权益，未采取必要措施的，依法与该销售者或者服务者承担连带责任。"
    "平台明知或应知且未采取必要措施时承担连带责任。" "仅作该句词项对照载体。" [.jointLiability]

@[legal_model] def art44P2JointMapping : LegalModel.EnumerationMapping art44P2JointRule :=
  art44P2JointRule.mapSingleExplicit "网络交易平台提供者明知或者应知销售者或者服务者利用其平台侵害消费者合法权益，未采取必要措施的，依法与该销售者或者服务者承担连带责任。" [.jointLiability]

@[norm_projection] def art44P2JointProjection : LegalModel.EnumerationProjection art44P2JointRule :=
  art44P2JointMapping.statement .penalty "网络交易平台提供者"
    (decode := art44P2JointMapping.decodeExact "与销售者或者服务者承担连带责任" "网络交易平台提供者明知或者应知销售者或者服务者利用其平台侵害消费者合法权益，未采取必要措施的，依法与该销售者或者服务者承担连带责任。")
    (prerequisites := ["明知或者应知销售者或者服务者利用其平台侵害消费者合法权益，未采取必要措施"])

end CnLaw.Semantics.ConsumerIntermediaries
