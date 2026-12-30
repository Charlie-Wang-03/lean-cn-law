import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2009〕11号，经法释〔2020〕17号修正，2021-01-01施行。
只核已确定适用解释的单项装修；各原因是独立待证的因果事实，可并列，不能互相推定。
-/
namespace CnLaw.Semantics.CivilCommercial.UrbanLeaseTerminationDecoration
open CnLaw Organization FactStatus

@[legal_model] structure Facts where
  consent : FactStatus
  ended : FactStatus
  expired : FactStatus
  attached : FactStatus
  removalAgreement : FactStatus
  attachedAgreement : FactStatus
  expiryAgreement : FactStatus
  damage : FactStatus
  landlordCause : FactStatus
  tenantCause : FactStatus
  bothCause : FactStatus
  neitherCause : FactStatus
  claimResidual : FactStatus
  reuse : FactStatus
  otherLaw : FactStatus
  claimExpiry : FactStatus

@[legal_model] structure Outcomes where
  remove : FactStatus
  restore : FactStatus
  support : FactStatus
  reject : FactStatus
  reuseCompensation : FactStatus
  faultSharing : FactStatus
  fairSharing : FactStatus
  otherLawRoute : FactStatus
  expiryReject : FactStatus

@[legal_model] def rule : LegalModel (Facts → Outcomes) :=
  ⟨{ source := ⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 8, "1"⟩, "承租人经出租人同意装饰装修，租赁期间届满或者合同解除时，除当事人另有约定外，未形成附合的装饰装修物，可由承租人拆除。因拆除造成房屋毁损的，承租人应当恢复原状。"⟩
     methods := [.literal]
     conclusion := "分别核对拆除、恢复、残值请求、利用补偿、过错及公平分担、法律另有规定和届满请求。"
     scopeNote := "以适用本解释为前提；否定仅排除本路径。约定、原因、数额、过错及适用法律由外部判断。"
     supporting := [
       ⟨⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 9, "1"⟩, "承租人经出租人同意装饰装修，合同解除时，双方对已形成附合的装饰装修物的处理没有约定的，人民法院按照下列情形分别处理："⟩, .relatedProvision, "第九条总则"⟩,
       ⟨⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 9, "1.1"⟩, "（一）因出租人违约导致合同解除，承租人请求出租人赔偿剩余租赁期内装饰装修残值损失的，应予支持；"⟩, .relatedProvision, "第九条第1项"⟩,
       ⟨⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 9, "1.2"⟩, "（二）因承租人违约导致合同解除，承租人请求出租人赔偿剩余租赁期内装饰装修残值损失的，不予支持。但出租人同意利用的，应在利用价值范围内予以适当补偿；"⟩, .relatedProvision, "第九条第2项"⟩,
       ⟨⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 9, "1.3"⟩, "（三）因双方违约导致合同解除，剩余租赁期内的装饰装修残值损失，由双方根据各自的过错承担相应的责任；"⟩, .relatedProvision, "第九条第3项"⟩,
       ⟨⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 9, "1.4"⟩, "（四）因不可归责于双方的事由导致合同解除的，剩余租赁期内的装饰装修残值损失，由双方按照公平原则分担。法律另有规定的，适用其规定。"⟩, .relatedProvision, "第九条第4项"⟩,
       ⟨⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 10, "1"⟩, "承租人经出租人同意装饰装修，租赁期间届满时，承租人请求出租人补偿附合装饰装修费用的，不予支持。但当事人另有约定的除外。"⟩, .relatedProvision, "第十条"⟩]
     externalFacts := ["同意、解除或届满、附合、约定、实际拆除致损、原因及其因果、请求、利用和法律另有规定。"] },
   fun f =>
     let endedOrExpired := f.ended.or f.expired
     {
       remove := (f.consent.and (endedOrExpired.and (f.attached.not.and f.removalAgreement.not)))
       restore := (f.consent.and (endedOrExpired.and (f.attached.not.and f.damage)))
       support := (f.consent.and (f.ended.and (f.attached.and (f.attachedAgreement.not.and (f.landlordCause.and f.claimResidual)))))
       reject := (f.consent.and (f.ended.and (f.attached.and (f.attachedAgreement.not.and (f.tenantCause.and f.claimResidual)))))
       reuseCompensation := (f.consent.and (f.ended.and (f.attached.and (f.attachedAgreement.not.and (f.tenantCause.and f.reuse)))))
       faultSharing := (f.consent.and (f.ended.and (f.attached.and (f.attachedAgreement.not.and f.bothCause))))
       fairSharing := (f.consent.and (f.ended.and (f.attached.and (f.attachedAgreement.not.and (f.neitherCause.and f.otherLaw.not)))))
       otherLawRoute := (f.consent.and (f.ended.and (f.attached.and (f.attachedAgreement.not.and (f.neitherCause.and f.otherLaw)))))
       expiryReject := (f.consent.and (f.expired.and (f.attached.and (f.claimExpiry.and f.expiryAgreement.not))))
     }⟩

theorem remove_exact (f : Facts) :
    ((rule.expected f).remove = .established ↔
      f.consent = .established ∧
      (f.ended = .established ∨ f.expired = .established) ∧
      f.attached = .negated ∧
      f.removalAgreement = .negated) ∧
    ((rule.expected f).remove = .negated ↔
      f.consent = .negated ∨
      (f.ended = .negated ∧ f.expired = .negated) ∨
      f.attached = .established ∨
      f.removalAgreement = .established) := by
  simp [rule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem restore_exact (f : Facts) :
    ((rule.expected f).restore = .established ↔
      f.consent = .established ∧
      (f.ended = .established ∨ f.expired = .established) ∧
      f.attached = .negated ∧
      f.damage = .established) ∧
    ((rule.expected f).restore = .negated ↔
      f.consent = .negated ∨
      (f.ended = .negated ∧ f.expired = .negated) ∨
      f.attached = .established ∨
      f.damage = .negated) := by
  simp [rule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem support_exact (f : Facts) :
    ((rule.expected f).support = .established ↔
      f.consent = .established ∧
      f.ended = .established ∧
      f.attached = .established ∧
      f.attachedAgreement = .negated ∧
      f.landlordCause = .established ∧
      f.claimResidual = .established) ∧
    ((rule.expected f).support = .negated ↔
      f.consent = .negated ∨
      f.ended = .negated ∨
      f.attached = .negated ∨
      f.attachedAgreement = .established ∨
      f.landlordCause = .negated ∨
      f.claimResidual = .negated) := by
  simp [rule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem reject_exact (f : Facts) :
    ((rule.expected f).reject = .established ↔
      f.consent = .established ∧
      f.ended = .established ∧
      f.attached = .established ∧
      f.attachedAgreement = .negated ∧
      f.tenantCause = .established ∧
      f.claimResidual = .established) ∧
    ((rule.expected f).reject = .negated ↔
      f.consent = .negated ∨
      f.ended = .negated ∨
      f.attached = .negated ∨
      f.attachedAgreement = .established ∨
      f.tenantCause = .negated ∨
      f.claimResidual = .negated) := by
  simp [rule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem reuseCompensation_exact (f : Facts) :
    ((rule.expected f).reuseCompensation = .established ↔
      f.consent = .established ∧
      f.ended = .established ∧
      f.attached = .established ∧
      f.attachedAgreement = .negated ∧
      f.tenantCause = .established ∧
      f.reuse = .established) ∧
    ((rule.expected f).reuseCompensation = .negated ↔
      f.consent = .negated ∨
      f.ended = .negated ∨
      f.attached = .negated ∨
      f.attachedAgreement = .established ∨
      f.tenantCause = .negated ∨
      f.reuse = .negated) := by
  simp [rule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem faultSharing_exact (f : Facts) :
    ((rule.expected f).faultSharing = .established ↔
      f.consent = .established ∧
      f.ended = .established ∧
      f.attached = .established ∧
      f.attachedAgreement = .negated ∧
      f.bothCause = .established) ∧
    ((rule.expected f).faultSharing = .negated ↔
      f.consent = .negated ∨
      f.ended = .negated ∨
      f.attached = .negated ∨
      f.attachedAgreement = .established ∨
      f.bothCause = .negated) := by
  simp [rule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem fairSharing_exact (f : Facts) :
    ((rule.expected f).fairSharing = .established ↔
      f.consent = .established ∧
      f.ended = .established ∧
      f.attached = .established ∧
      f.attachedAgreement = .negated ∧
      f.neitherCause = .established ∧
      f.otherLaw = .negated) ∧
    ((rule.expected f).fairSharing = .negated ↔
      f.consent = .negated ∨
      f.ended = .negated ∨
      f.attached = .negated ∨
      f.attachedAgreement = .established ∨
      f.neitherCause = .negated ∨
      f.otherLaw = .established) := by
  simp [rule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem otherLawRoute_exact (f : Facts) :
    ((rule.expected f).otherLawRoute = .established ↔
      f.consent = .established ∧
      f.ended = .established ∧
      f.attached = .established ∧
      f.attachedAgreement = .negated ∧
      f.neitherCause = .established ∧
      f.otherLaw = .established) ∧
    ((rule.expected f).otherLawRoute = .negated ↔
      f.consent = .negated ∨
      f.ended = .negated ∨
      f.attached = .negated ∨
      f.attachedAgreement = .established ∨
      f.neitherCause = .negated ∨
      f.otherLaw = .negated) := by
  simp [rule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem expiryReject_exact (f : Facts) :
    ((rule.expected f).expiryReject = .established ↔
      f.consent = .established ∧
      f.expired = .established ∧
      f.attached = .established ∧
      f.claimExpiry = .established ∧
      f.expiryAgreement = .negated) ∧
    ((rule.expected f).expiryReject = .negated ↔
      f.consent = .negated ∨
      f.expired = .negated ∨
      f.attached = .negated ∨
      f.claimExpiry = .negated ∨
      f.expiryAgreement = .established) := by
  simp [rule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

@[legal_auxiliary "三态事实值的通用穷举性质，不表达独立法律判断"]
theorem pending_iff (v : FactStatus) :
    v = .undetermined ↔ v ≠ .established ∧ v ≠ .negated := by
  cases v <;> decide

example : let f : Facts := ⟨.established, .established, .negated, .established,
    .negated, .negated, .negated, .negated, .negated, .established, .negated, .negated,
    .established, .established, .negated, .negated⟩
    (rule.expected f).reject = .established ∧
      (rule.expected f).reuseCompensation = .established := by decide

example : let f : Facts := ⟨.established, .established, .negated, .established,
    .negated, .negated, .negated, .negated, .negated, .undetermined, .undetermined, .undetermined,
    .established, .established, .undetermined, .negated⟩
    (rule.expected f).reject = .undetermined ∧
      (rule.expected f).fairSharing = .undetermined := by decide

example : let f : Facts := ⟨.established, .negated, .established, .established,
    .established, .established, .established, .negated, .negated, .negated, .negated, .negated,
    .negated, .negated, .negated, .established⟩
    (rule.expected f).expiryReject = .negated := by decide

theorem source_texts_exact :
    rule.reading.source = ⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 8, "1"⟩, "承租人经出租人同意装饰装修，租赁期间届满或者合同解除时，除当事人另有约定外，未形成附合的装饰装修物，可由承租人拆除。因拆除造成房屋毁损的，承租人应当恢复原状。"⟩ ∧
    rule.reading.supporting.map (fun x => x.source) = [
      ⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 9, "1"⟩, "承租人经出租人同意装饰装修，合同解除时，双方对已形成附合的装饰装修物的处理没有约定的，人民法院按照下列情形分别处理："⟩,
      ⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 9, "1.1"⟩, "（一）因出租人违约导致合同解除，承租人请求出租人赔偿剩余租赁期内装饰装修残值损失的，应予支持；"⟩,
      ⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 9, "1.2"⟩, "（二）因承租人违约导致合同解除，承租人请求出租人赔偿剩余租赁期内装饰装修残值损失的，不予支持。但出租人同意利用的，应在利用价值范围内予以适当补偿；"⟩,
      ⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 9, "1.3"⟩, "（三）因双方违约导致合同解除，剩余租赁期内的装饰装修残值损失，由双方根据各自的过错承担相应的责任；"⟩,
      ⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 9, "1.4"⟩, "（四）因不可归责于双方的事由导致合同解除的，剩余租赁期内的装饰装修残值损失，由双方按照公平原则分担。法律另有规定的，适用其规定。"⟩,
      ⟨⟨.pending "urban_house_lease_interp" "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释", "2021-01-01", .ordinary 10, "1"⟩, "承租人经出租人同意装饰装修，租赁期间届满时，承租人请求出租人补偿附合装饰装修费用的，不予支持。但当事人另有约定的除外。"⟩] := ⟨rfl, rfl⟩

end CnLaw.Semantics.CivilCommercial.UrbanLeaseTerminationDecoration
