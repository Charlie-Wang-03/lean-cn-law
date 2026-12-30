import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2025〕1号第20条，2024-11-25通过，2025-02-01施行。
输出仅为特定条文路径，不是诉讼最终结论；事实、适用及裁量由外部核定。
-- anti-false-negative-ok: 本专题没有规定金额、比例或期限的数值门槛。
-/
namespace CnLaw.Semantics.Family.DivorceAgreementChildProperty
open CnLaw CnLaw.Organization

/-- agreement 包含协议约定部分或全部夫妻共同财产给予子女且本解释适用；
provenDefect 是签订时欺诈、胁迫等情形已获证据证明，而非单方声称。 -/
@[legal_model] structure Facts where
  agreement : FactStatus
  divorce : FactStatus
  beforeTransfer : FactStatus
  revokeRequest : FactStatus
  otherConsent : FactStatus
  nonperformance : FactStatus
  parentContinue : FactStatus
  parentLoss : FactStatus
  unable : FactStatus
  explicitChildRight : FactStatus
  childContinue : FactStatus
  childLoss : FactStatus
  provenDefect : FactStatus
  defectRevoke : FactStatus
  divisionRequest : FactStatus

/-- 通常撤销请求不予支持的事由；negated 仅表示该路径要件不成立。 -/
@[legal_model] def ordinaryRefusal : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp2", "2024-11-25", .ordinary 20, "1"⟩
                 quotation := "离婚协议约定将部分或者全部夫妻共同财产给予子女，离婚后，一方在财产权利转移之前请求撤销该约定的，人民法院不予支持，但另一方同意的除外。" }
     methods := [.literal]
     conclusion := "通常撤销请求不予支持的事由。"
     scopeNote := "本路径不预断其他请求、抗辩、责任认定或分割裁量；未知事实保留待核。"
     externalFacts := ["协议及适用、离婚、转移、请求、同意、不履行、履行不能及签约时情形均须依法查明。"] },
   fun f => f.agreement.and (f.divorce.and (f.beforeTransfer.and (f.revokeRequest.and (f.otherConsent.not))))⟩

theorem ordinaryRefusal_established (f : Facts) :
    (ordinaryRefusal.expected f = .established ↔ f.agreement = .established ∧ f.divorce = .established ∧ f.beforeTransfer = .established ∧ f.revokeRequest = .established ∧ f.otherConsent = .negated) := by
  simp only [ordinaryRefusal, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem ordinaryRefusal_negated (f : Facts) :
    (ordinaryRefusal.expected f = .negated ↔ f.agreement = .negated ∨ f.divorce = .negated ∨ f.beforeTransfer = .negated ∨ f.revokeRequest = .negated ∨ f.otherConsent = .established) := by
  simp only [ordinaryRefusal, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem ordinaryRefusal_undetermined (f : Facts) :
    ordinaryRefusal.expected f = .undetermined ↔
      ordinaryRefusal.expected f ≠ .established ∧ ordinaryRefusal.expected f ≠ .negated := by
  cases h : ordinaryRefusal.expected f <;> simp

/-- 另一方请求继续履行的支持事由；negated 仅表示该路径要件不成立。 -/
@[legal_model] def parentPerformance : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp2", "2024-11-25", .ordinary 20, "2"⟩
                 quotation := "一方不履行前款离婚协议约定的义务，另一方请求其承担继续履行或者因无法履行而赔偿损失等民事责任的，人民法院依法予以支持。" }
     methods := [.literal]
     conclusion := "另一方请求继续履行的支持事由。"
     scopeNote := "本路径不预断其他请求、抗辩、责任认定或分割裁量；未知事实保留待核。"
     externalFacts := ["协议及适用、离婚、转移、请求、同意、不履行、履行不能及签约时情形均须依法查明。"] },
   fun f => f.agreement.and (f.nonperformance.and (f.parentContinue))⟩

theorem parentPerformance_established (f : Facts) :
    (parentPerformance.expected f = .established ↔ f.agreement = .established ∧ f.nonperformance = .established ∧ f.parentContinue = .established) := by
  simp only [parentPerformance, FactStatus.and_eq_established_iff, ]

theorem parentPerformance_negated (f : Facts) :
    (parentPerformance.expected f = .negated ↔ f.agreement = .negated ∨ f.nonperformance = .negated ∨ f.parentContinue = .negated) := by
  simp only [parentPerformance, FactStatus.and_eq_negated_iff, ]

theorem parentPerformance_undetermined (f : Facts) :
    parentPerformance.expected f = .undetermined ↔
      parentPerformance.expected f ≠ .established ∧ parentPerformance.expected f ≠ .negated := by
  cases h : parentPerformance.expected f <;> simp

/-- 另一方请求不能履行损失赔偿的支持事由；negated 仅表示该路径要件不成立。 -/
@[legal_model] def parentDamages : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp2", "2024-11-25", .ordinary 20, "2"⟩
                 quotation := "一方不履行前款离婚协议约定的义务，另一方请求其承担继续履行或者因无法履行而赔偿损失等民事责任的，人民法院依法予以支持。" }
     methods := [.literal]
     conclusion := "另一方请求不能履行损失赔偿的支持事由。"
     scopeNote := "本路径不预断其他请求、抗辩、责任认定或分割裁量；未知事实保留待核。"
     externalFacts := ["协议及适用、离婚、转移、请求、同意、不履行、履行不能及签约时情形均须依法查明。"] },
   fun f => f.agreement.and (f.nonperformance.and (f.unable.and (f.parentLoss)))⟩

theorem parentDamages_established (f : Facts) :
    (parentDamages.expected f = .established ↔ f.agreement = .established ∧ f.nonperformance = .established ∧ f.unable = .established ∧ f.parentLoss = .established) := by
  simp only [parentDamages, FactStatus.and_eq_established_iff, ]

theorem parentDamages_negated (f : Facts) :
    (parentDamages.expected f = .negated ↔ f.agreement = .negated ∨ f.nonperformance = .negated ∨ f.unable = .negated ∨ f.parentLoss = .negated) := by
  simp only [parentDamages, FactStatus.and_eq_negated_iff, ]

theorem parentDamages_undetermined (f : Facts) :
    parentDamages.expected f = .undetermined ↔
      parentDamages.expected f ≠ .established ∧ parentDamages.expected f ≠ .negated := by
  cases h : parentDamages.expected f <;> simp

/-- 子女请求继续履行的支持事由；negated 仅表示该路径要件不成立。 -/
@[legal_model] def childPerformance : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp2", "2024-11-25", .ordinary 20, "3"⟩
                 quotation := "双方在离婚协议中明确约定子女可以就本条第一款中的相关财产直接主张权利，一方不履行离婚协议约定的义务，子女请求参照适用民法典第五百二十二条第二款规定，由该方承担继续履行或者因无法履行而赔偿损失等民事责任的，人民法院依法予以支持。" }
     methods := [.literal]
     conclusion := "子女请求继续履行的支持事由。"
     scopeNote := "本路径不预断其他请求、抗辩、责任认定或分割裁量；未知事实保留待核。"
     externalFacts := ["协议及适用、离婚、转移、请求、同意、不履行、履行不能及签约时情形均须依法查明。"] },
   fun f => f.agreement.and (f.explicitChildRight.and (f.nonperformance.and (f.childContinue)))⟩

theorem childPerformance_established (f : Facts) :
    (childPerformance.expected f = .established ↔ f.agreement = .established ∧ f.explicitChildRight = .established ∧ f.nonperformance = .established ∧ f.childContinue = .established) := by
  simp only [childPerformance, FactStatus.and_eq_established_iff, ]

theorem childPerformance_negated (f : Facts) :
    (childPerformance.expected f = .negated ↔ f.agreement = .negated ∨ f.explicitChildRight = .negated ∨ f.nonperformance = .negated ∨ f.childContinue = .negated) := by
  simp only [childPerformance, FactStatus.and_eq_negated_iff, ]

theorem childPerformance_undetermined (f : Facts) :
    childPerformance.expected f = .undetermined ↔
      childPerformance.expected f ≠ .established ∧ childPerformance.expected f ≠ .negated := by
  cases h : childPerformance.expected f <;> simp

/-- 子女请求不能履行损失赔偿的支持事由；negated 仅表示该路径要件不成立。 -/
@[legal_model] def childDamages : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp2", "2024-11-25", .ordinary 20, "3"⟩
                 quotation := "双方在离婚协议中明确约定子女可以就本条第一款中的相关财产直接主张权利，一方不履行离婚协议约定的义务，子女请求参照适用民法典第五百二十二条第二款规定，由该方承担继续履行或者因无法履行而赔偿损失等民事责任的，人民法院依法予以支持。" }
     methods := [.literal]
     conclusion := "子女请求不能履行损失赔偿的支持事由。"
     scopeNote := "本路径不预断其他请求、抗辩、责任认定或分割裁量；未知事实保留待核。"
     externalFacts := ["协议及适用、离婚、转移、请求、同意、不履行、履行不能及签约时情形均须依法查明。"] },
   fun f => f.agreement.and (f.explicitChildRight.and (f.nonperformance.and (f.unable.and (f.childLoss))))⟩

theorem childDamages_established (f : Facts) :
    (childDamages.expected f = .established ↔ f.agreement = .established ∧ f.explicitChildRight = .established ∧ f.nonperformance = .established ∧ f.unable = .established ∧ f.childLoss = .established) := by
  simp only [childDamages, FactStatus.and_eq_established_iff, ]

theorem childDamages_negated (f : Facts) :
    (childDamages.expected f = .negated ↔ f.agreement = .negated ∨ f.explicitChildRight = .negated ∨ f.nonperformance = .negated ∨ f.unable = .negated ∨ f.childLoss = .negated) := by
  simp only [childDamages, FactStatus.and_eq_negated_iff, ]

theorem childDamages_undetermined (f : Facts) :
    childDamages.expected f = .undetermined ↔
      childDamages.expected f ≠ .established ∧ childDamages.expected f ≠ .negated := by
  cases h : childDamages.expected f <;> simp

/-- 有证据证明欺诈胁迫等情形下撤销请求的支持事由；negated 仅表示该路径要件不成立。 -/
@[legal_model] def defectRevocation : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp2", "2024-11-25", .ordinary 20, "4"⟩
                 quotation := "离婚协议约定将部分或者全部夫妻共同财产给予子女，离婚后，一方有证据证明签订离婚协议时存在欺诈、胁迫等情形，请求撤销该约定的，人民法院依法予以支持；当事人同时请求分割该部分夫妻共同财产的，人民法院依照民法典第一千零八十七条规定处理。" }
     methods := [.literal]
     conclusion := "有证据证明欺诈胁迫等情形下撤销请求的支持事由。"
     scopeNote := "本路径不预断其他请求、抗辩、责任认定或分割裁量；未知事实保留待核。"
     externalFacts := ["协议及适用、离婚、转移、请求、同意、不履行、履行不能及签约时情形均须依法查明。"] },
   fun f => f.agreement.and (f.divorce.and (f.provenDefect.and (f.defectRevoke)))⟩

theorem defectRevocation_established (f : Facts) :
    (defectRevocation.expected f = .established ↔ f.agreement = .established ∧ f.divorce = .established ∧ f.provenDefect = .established ∧ f.defectRevoke = .established) := by
  simp only [defectRevocation, FactStatus.and_eq_established_iff, ]

theorem defectRevocation_negated (f : Facts) :
    (defectRevocation.expected f = .negated ↔ f.agreement = .negated ∨ f.divorce = .negated ∨ f.provenDefect = .negated ∨ f.defectRevoke = .negated) := by
  simp only [defectRevocation, FactStatus.and_eq_negated_iff, ]

theorem defectRevocation_undetermined (f : Facts) :
    defectRevocation.expected f = .undetermined ↔
      defectRevocation.expected f ≠ .established ∧ defectRevocation.expected f ≠ .negated := by
  cases h : defectRevocation.expected f <;> simp

/-- 同时请求分割时转介民法典第1087条处理的事由；negated 仅表示该路径要件不成立。 -/
@[legal_model] def divisionReferral : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp2", "2024-11-25", .ordinary 20, "4"⟩
                 quotation := "离婚协议约定将部分或者全部夫妻共同财产给予子女，离婚后，一方有证据证明签订离婚协议时存在欺诈、胁迫等情形，请求撤销该约定的，人民法院依法予以支持；当事人同时请求分割该部分夫妻共同财产的，人民法院依照民法典第一千零八十七条规定处理。" }
     methods := [.literal]
     conclusion := "同时请求分割时转介民法典第1087条处理的事由。"
     scopeNote := "本路径不预断其他请求、抗辩、责任认定或分割裁量；未知事实保留待核。"
     externalFacts := ["协议及适用、离婚、转移、请求、同意、不履行、履行不能及签约时情形均须依法查明。"] },
   fun f => f.agreement.and (f.divorce.and (f.provenDefect.and (f.defectRevoke.and (f.divisionRequest))))⟩

theorem divisionReferral_established (f : Facts) :
    (divisionReferral.expected f = .established ↔ f.agreement = .established ∧ f.divorce = .established ∧ f.provenDefect = .established ∧ f.defectRevoke = .established ∧ f.divisionRequest = .established) := by
  simp only [divisionReferral, FactStatus.and_eq_established_iff, ]

theorem divisionReferral_negated (f : Facts) :
    (divisionReferral.expected f = .negated ↔ f.agreement = .negated ∨ f.divorce = .negated ∨ f.provenDefect = .negated ∨ f.defectRevoke = .negated ∨ f.divisionRequest = .negated) := by
  simp only [divisionReferral, FactStatus.and_eq_negated_iff, ]

theorem divisionReferral_undetermined (f : Facts) :
    divisionReferral.expected f = .undetermined ↔
      divisionReferral.expected f ≠ .established ∧ divisionReferral.expected f ≠ .negated := by
  cases h : divisionReferral.expected f <;> simp

/-- 来源身份、版次、款次和原文逐项精确绑定。 -/
theorem ordinaryRefusal_source_exact :
    (ordinaryRefusal.reading.source.provision.law = .registered "civil_code_family_interp2" ∧
     ordinaryRefusal.reading.source.provision.edition = "2024-11-25" ∧
     ordinaryRefusal.reading.source.provision.article = .ordinary 20 ∧
     ordinaryRefusal.reading.source.provision.paragraph = "1" ∧
     ordinaryRefusal.reading.source.quotation = "离婚协议约定将部分或者全部夫妻共同财产给予子女，离婚后，一方在财产权利转移之前请求撤销该约定的，人民法院不予支持，但另一方同意的除外。") := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem parentPerformance_source_exact :
    (parentPerformance.reading.source.provision.law = .registered "civil_code_family_interp2" ∧
     parentPerformance.reading.source.provision.edition = "2024-11-25" ∧
     parentPerformance.reading.source.provision.article = .ordinary 20 ∧
     parentPerformance.reading.source.provision.paragraph = "2" ∧
     parentPerformance.reading.source.quotation = "一方不履行前款离婚协议约定的义务，另一方请求其承担继续履行或者因无法履行而赔偿损失等民事责任的，人民法院依法予以支持。") := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem parentDamages_source_exact :
    (parentDamages.reading.source.provision.law = .registered "civil_code_family_interp2" ∧
     parentDamages.reading.source.provision.edition = "2024-11-25" ∧
     parentDamages.reading.source.provision.article = .ordinary 20 ∧
     parentDamages.reading.source.provision.paragraph = "2" ∧
     parentDamages.reading.source.quotation = "一方不履行前款离婚协议约定的义务，另一方请求其承担继续履行或者因无法履行而赔偿损失等民事责任的，人民法院依法予以支持。") := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem childPerformance_source_exact :
    (childPerformance.reading.source.provision.law = .registered "civil_code_family_interp2" ∧
     childPerformance.reading.source.provision.edition = "2024-11-25" ∧
     childPerformance.reading.source.provision.article = .ordinary 20 ∧
     childPerformance.reading.source.provision.paragraph = "3" ∧
     childPerformance.reading.source.quotation = "双方在离婚协议中明确约定子女可以就本条第一款中的相关财产直接主张权利，一方不履行离婚协议约定的义务，子女请求参照适用民法典第五百二十二条第二款规定，由该方承担继续履行或者因无法履行而赔偿损失等民事责任的，人民法院依法予以支持。") := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem childDamages_source_exact :
    (childDamages.reading.source.provision.law = .registered "civil_code_family_interp2" ∧
     childDamages.reading.source.provision.edition = "2024-11-25" ∧
     childDamages.reading.source.provision.article = .ordinary 20 ∧
     childDamages.reading.source.provision.paragraph = "3" ∧
     childDamages.reading.source.quotation = "双方在离婚协议中明确约定子女可以就本条第一款中的相关财产直接主张权利，一方不履行离婚协议约定的义务，子女请求参照适用民法典第五百二十二条第二款规定，由该方承担继续履行或者因无法履行而赔偿损失等民事责任的，人民法院依法予以支持。") := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem defectRevocation_source_exact :
    (defectRevocation.reading.source.provision.law = .registered "civil_code_family_interp2" ∧
     defectRevocation.reading.source.provision.edition = "2024-11-25" ∧
     defectRevocation.reading.source.provision.article = .ordinary 20 ∧
     defectRevocation.reading.source.provision.paragraph = "4" ∧
     defectRevocation.reading.source.quotation = "离婚协议约定将部分或者全部夫妻共同财产给予子女，离婚后，一方有证据证明签订离婚协议时存在欺诈、胁迫等情形，请求撤销该约定的，人民法院依法予以支持；当事人同时请求分割该部分夫妻共同财产的，人民法院依照民法典第一千零八十七条规定处理。") := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem divisionReferral_source_exact :
    (divisionReferral.reading.source.provision.law = .registered "civil_code_family_interp2" ∧
     divisionReferral.reading.source.provision.edition = "2024-11-25" ∧
     divisionReferral.reading.source.provision.article = .ordinary 20 ∧
     divisionReferral.reading.source.provision.paragraph = "4" ∧
     divisionReferral.reading.source.quotation = "离婚协议约定将部分或者全部夫妻共同财产给予子女，离婚后，一方有证据证明签订离婚协议时存在欺诈、胁迫等情形，请求撤销该约定的，人民法院依法予以支持；当事人同时请求分割该部分夫妻共同财产的，人民法院依照民法典第一千零八十七条规定处理。") := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- 没有子女直接请求约定，另一方父母的履行请求仍可成立。 -/
example : ∃ f : Facts, parentPerformance.expected f = .established ∧
    childPerformance.expected f = .negated := by
  refine ⟨⟨.established, .established, .established, .established, .negated,
    .established, .established, .negated, .undetermined, .negated,
    .established, .negated, .negated, .negated, .negated⟩, ?_⟩
  decide

/-- 第四款路径不因第一款的通常不支持路径成立而消失。 -/
example : ∃ f : Facts, ordinaryRefusal.expected f = .established ∧
    defectRevocation.expected f = .established := by
  refine ⟨⟨.established, .established, .established, .established, .negated,
    .undetermined, .negated, .negated, .undetermined, .undetermined,
    .negated, .negated, .established, .established, .negated⟩, ?_⟩
  decide

/-- 对方同意时，通常不支持路径不成立；该结果不判定应否撤销。 -/
example (f : Facts) (h : f.otherConsent = .established) :
    ordinaryRefusal.expected f = .negated := by
  apply (ordinaryRefusal_negated f).2
  exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/- 独立规格：全部肯定时成立；出现任何已否定要件时不成立；其余待核。 -/
namespace Specification

@[legal_auxiliary "独立三态规格，用于核对对应的已绑定法源的公开入口"] def ordinaryRefusal (f : Facts) : FactStatus :=
  if f.agreement = .established ∧ f.divorce = .established ∧ f.beforeTransfer = .established ∧ f.revokeRequest = .established ∧ f.otherConsent = .negated then .established
  else if f.agreement = .negated ∨ f.divorce = .negated ∨ f.beforeTransfer = .negated ∨ f.revokeRequest = .negated ∨ f.otherConsent = .established then .negated else .undetermined

@[legal_auxiliary "独立三态规格，用于核对对应的已绑定法源的公开入口"] def parentPerformance (f : Facts) : FactStatus :=
  if f.agreement = .established ∧ f.nonperformance = .established ∧ f.parentContinue = .established then .established
  else if f.agreement = .negated ∨ f.nonperformance = .negated ∨ f.parentContinue = .negated then .negated else .undetermined

@[legal_auxiliary "独立三态规格，用于核对对应的已绑定法源的公开入口"] def parentDamages (f : Facts) : FactStatus :=
  if f.agreement = .established ∧ f.nonperformance = .established ∧ f.unable = .established ∧ f.parentLoss = .established then .established
  else if f.agreement = .negated ∨ f.nonperformance = .negated ∨ f.unable = .negated ∨ f.parentLoss = .negated then .negated else .undetermined

@[legal_auxiliary "独立三态规格，用于核对对应的已绑定法源的公开入口"] def childPerformance (f : Facts) : FactStatus :=
  if f.agreement = .established ∧ f.explicitChildRight = .established ∧ f.nonperformance = .established ∧ f.childContinue = .established then .established
  else if f.agreement = .negated ∨ f.explicitChildRight = .negated ∨ f.nonperformance = .negated ∨ f.childContinue = .negated then .negated else .undetermined

@[legal_auxiliary "独立三态规格，用于核对对应的已绑定法源的公开入口"] def childDamages (f : Facts) : FactStatus :=
  if f.agreement = .established ∧ f.explicitChildRight = .established ∧ f.nonperformance = .established ∧ f.unable = .established ∧ f.childLoss = .established then .established
  else if f.agreement = .negated ∨ f.explicitChildRight = .negated ∨ f.nonperformance = .negated ∨ f.unable = .negated ∨ f.childLoss = .negated then .negated else .undetermined

@[legal_auxiliary "独立三态规格，用于核对对应的已绑定法源的公开入口"] def defectRevocation (f : Facts) : FactStatus :=
  if f.agreement = .established ∧ f.divorce = .established ∧ f.provenDefect = .established ∧ f.defectRevoke = .established then .established
  else if f.agreement = .negated ∨ f.divorce = .negated ∨ f.provenDefect = .negated ∨ f.defectRevoke = .negated then .negated else .undetermined

@[legal_auxiliary "独立三态规格，用于核对对应的已绑定法源的公开入口"] def divisionReferral (f : Facts) : FactStatus :=
  if f.agreement = .established ∧ f.divorce = .established ∧ f.provenDefect = .established ∧ f.defectRevoke = .established ∧ f.divisionRequest = .established then .established
  else if f.agreement = .negated ∨ f.divorce = .negated ∨ f.provenDefect = .negated ∨ f.defectRevoke = .negated ∨ f.divisionRequest = .negated then .negated else .undetermined

end Specification

/-- 真实公开入口与独立三态规格逐分量相等。 -/
theorem ordinaryRefusal_specification (f : Facts) :
    ordinaryRefusal.expected f = Specification.ordinaryRefusal f := by
  simp only [Specification.ordinaryRefusal, ← ordinaryRefusal_established, ← ordinaryRefusal_negated]
  cases h : ordinaryRefusal.expected f <;> simp

/-- 真实公开入口与独立三态规格逐分量相等。 -/
theorem parentPerformance_specification (f : Facts) :
    parentPerformance.expected f = Specification.parentPerformance f := by
  simp only [Specification.parentPerformance, ← parentPerformance_established, ← parentPerformance_negated]
  cases h : parentPerformance.expected f <;> simp

/-- 真实公开入口与独立三态规格逐分量相等。 -/
theorem parentDamages_specification (f : Facts) :
    parentDamages.expected f = Specification.parentDamages f := by
  simp only [Specification.parentDamages, ← parentDamages_established, ← parentDamages_negated]
  cases h : parentDamages.expected f <;> simp

/-- 真实公开入口与独立三态规格逐分量相等。 -/
theorem childPerformance_specification (f : Facts) :
    childPerformance.expected f = Specification.childPerformance f := by
  simp only [Specification.childPerformance, ← childPerformance_established, ← childPerformance_negated]
  cases h : childPerformance.expected f <;> simp

/-- 真实公开入口与独立三态规格逐分量相等。 -/
theorem childDamages_specification (f : Facts) :
    childDamages.expected f = Specification.childDamages f := by
  simp only [Specification.childDamages, ← childDamages_established, ← childDamages_negated]
  cases h : childDamages.expected f <;> simp

/-- 真实公开入口与独立三态规格逐分量相等。 -/
theorem defectRevocation_specification (f : Facts) :
    defectRevocation.expected f = Specification.defectRevocation f := by
  simp only [Specification.defectRevocation, ← defectRevocation_established, ← defectRevocation_negated]
  cases h : defectRevocation.expected f <;> simp

/-- 真实公开入口与独立三态规格逐分量相等。 -/
theorem divisionReferral_specification (f : Facts) :
    divisionReferral.expected f = Specification.divisionReferral f := by
  simp only [Specification.divisionReferral, ← divisionReferral_established, ← divisionReferral_negated]
  cases h : divisionReferral.expected f <;> simp

end CnLaw.Semantics.Family.DivorceAgreementChildProperty
