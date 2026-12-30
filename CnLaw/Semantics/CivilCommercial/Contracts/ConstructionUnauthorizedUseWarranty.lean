import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2020〕25号，2020-12-25通过，2021-01-01施行。
本模型输出规则条件状态，不代替事实认定、过错比例或个案裁判。 -/
namespace CnLaw.Semantics.ConstructionUnauthorizedUseWarranty
open CnLaw CnLaw.Organization

@[legal_source] def s14 : LawSource.SourceText where
  provision := ⟨.registered "construction_contract_interp1", "2020-12-25", .ordinary 14, "1"⟩
  quotation := "建设工程未经竣工验收，发包人擅自使用后，又以使用部分质量不符合约定为由主张权利的，人民法院不予支持；但是承包人应当在建设工程的合理使用寿命内对地基基础工程和主体结构质量承担民事责任。"

@[legal_source] def s18a : LawSource.SourceText where
  provision := ⟨.registered "construction_contract_interp1", "2020-12-25", .ordinary 18, "1"⟩
  quotation := "因保修人未及时履行保修义务，导致建筑物毁损或者造成人身损害、财产损失的，保修人应当承担赔偿责任。"

@[legal_source] def s18b : LawSource.SourceText where
  provision := ⟨.registered "construction_contract_interp1", "2020-12-25", .ordinary 18, "2"⟩
  quotation := "保修人与建筑物所有人或者发包人对建筑物毁损均有过错的，各自承担相应的责任。"

@[legal_model] structure Facts where
  noAcceptance : FactStatus
  unauthorizedUse : FactStatus
  usedPart : FactStatus
  /-- 使用部分实际质量不符合约定的事实状态，不等于主张理由。 -/
  notAsAgreed : FactStatus
  /-- 发包人以使用部分质量不符合约定为由主张权利的事实状态。 -/
  claimOnThatGround : FactStatus
  reasonableLifetime : FactStatus
  foundation : FactStatus
  mainStructure : FactStatus
  warrantyObligation : FactStatus
  untimely : FactStatus
  buildingDamage : FactStatus
  personalInjury : FactStatus
  propertyLoss : FactStatus
  causedByDelay : FactStatus
  warrantorFault : FactStatus
  ownerFault : FactStatus
  employerFault : FactStatus

@[legal_model] def combined : LegalModel (Facts → (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := s14
     methods := [.literal, .systematic]
     conclusion := "分别记录第十四条前段条件、结构责任条件、保修迟延赔偿及共同过错相应责任条件。"
     scopeNote := "第一输出仅为前段条件状态，并非不予支持的最终裁判；须与结构责任条件共同读取。未成立不代表其他权利或责任不存在，主体身份及事实须外部认定。"
     supporting := [⟨s18a, .companionNorm, "保修迟延致损赔偿。"⟩,
                    ⟨s18b, .companionNorm, "建筑物毁损双方均有过错时各自承担相应责任。"⟩]
     assumptions := ["每组事实指向同一工程及相应具体损害；结构义务与具体判赔分开。",
       "第十八条第二款的过错与建筑物毁损相关；责任比例须另行认定。"]
     externalFacts := ["验收、擅用、使用部分与请求理由、结构和寿命、保修义务、损害及因果、各方过错。"] },
   fun f =>
     ((f.noAcceptance.and (f.unauthorizedUse.and (f.usedPart.and f.claimOnThatGround)),
       f.reasonableLifetime.and (f.foundation.or f.mainStructure)),
      (f.warrantyObligation.and (f.untimely.and ((f.buildingDamage.or (f.personalInjury.or f.propertyLoss)).and f.causedByDelay)),
       f.buildingDamage.and (f.warrantorFault.and (f.ownerFault.or f.employerFault))))⟩

theorem combined_established (f : Facts) :
    ((combined.expected f).1.1 = .established ↔ f.noAcceptance = .established ∧ f.unauthorizedUse = .established ∧ f.usedPart = .established ∧ f.claimOnThatGround = .established) ∧
    ((combined.expected f).1.2 = .established ↔ f.reasonableLifetime = .established ∧ (f.foundation = .established ∨ f.mainStructure = .established)) ∧
    ((combined.expected f).2.1 = .established ↔ f.warrantyObligation = .established ∧ f.untimely = .established ∧ (f.buildingDamage = .established ∨ f.personalInjury = .established ∨ f.propertyLoss = .established) ∧ f.causedByDelay = .established) ∧
    ((combined.expected f).2.2 = .established ↔ f.buildingDamage = .established ∧ f.warrantorFault = .established ∧ (f.ownerFault = .established ∨ f.employerFault = .established)) := by
  simp only [combined, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    iff_self, true_and]

theorem combined_negated (f : Facts) :
    ((combined.expected f).1.1 = .negated ↔ f.noAcceptance = .negated ∨ f.unauthorizedUse = .negated ∨ f.usedPart = .negated ∨ f.claimOnThatGround = .negated) ∧
    ((combined.expected f).1.2 = .negated ↔ f.reasonableLifetime = .negated ∨ (f.foundation = .negated ∧ f.mainStructure = .negated)) ∧
    ((combined.expected f).2.1 = .negated ↔ f.warrantyObligation = .negated ∨ f.untimely = .negated ∨ (f.buildingDamage = .negated ∧ f.personalInjury = .negated ∧ f.propertyLoss = .negated) ∨ f.causedByDelay = .negated) ∧
    ((combined.expected f).2.2 = .negated ↔ f.buildingDamage = .negated ∨ f.warrantorFault = .negated ∨ (f.ownerFault = .negated ∧ f.employerFault = .negated)) := by
  simp only [combined, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    iff_self, true_and]

theorem combined_unknown (f : Facts) :
    ((combined.expected f).1.1 = .undetermined ↔ (combined.expected f).1.1 ≠ .established ∧ (combined.expected f).1.1 ≠ .negated) ∧
    ((combined.expected f).1.2 = .undetermined ↔ (combined.expected f).1.2 ≠ .established ∧ (combined.expected f).1.2 ≠ .negated) ∧
    ((combined.expected f).2.1 = .undetermined ↔ (combined.expected f).2.1 ≠ .established ∧ (combined.expected f).2.1 ≠ .negated) ∧
    ((combined.expected f).2.2 = .undetermined ↔ (combined.expected f).2.2 ≠ .established ∧ (combined.expected f).2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨h _, h _, h _, h _⟩

theorem s14_identity :
    combined.reading.source = s14 ∧
    s14.provision = ⟨.registered "construction_contract_interp1", "2020-12-25", .ordinary 14, "1"⟩ ∧
    s14.quotation = "建设工程未经竣工验收，发包人擅自使用后，又以使用部分质量不符合约定为由主张权利的，人民法院不予支持；但是承包人应当在建设工程的合理使用寿命内对地基基础工程和主体结构质量承担民事责任。" ∧
    s14.provision.law ≠ .registered "cn_03_001" ∧
    s14.provision.edition ≠ "2021-01-01" ∧
    s14.provision.article ≠ .ordinary 15 ∧
    s14.provision.paragraph ≠ "2" := by
  exact ⟨by simp [combined], rfl, rfl, by decide, by decide, by decide, by decide⟩

theorem s18a_identity :
    s18a ∈ combined.reading.supporting.map (fun evidence => evidence.source) ∧
    s18a.provision = ⟨.registered "construction_contract_interp1", "2020-12-25", .ordinary 18, "1"⟩ ∧
    s18a.quotation = "因保修人未及时履行保修义务，导致建筑物毁损或者造成人身损害、财产损失的，保修人应当承担赔偿责任。" ∧
    s18a.provision.law ≠ .registered "cn_03_001" ∧
    s18a.provision.edition ≠ "2021-01-01" ∧
    s18a.provision.article ≠ .ordinary 19 ∧
    s18a.provision.paragraph ≠ "2" := by
  exact ⟨by simp [combined], rfl, rfl, by decide, by decide, by decide, by decide⟩

theorem s18b_identity :
    s18b ∈ combined.reading.supporting.map (fun evidence => evidence.source) ∧
    s18b.provision = ⟨.registered "construction_contract_interp1", "2020-12-25", .ordinary 18, "2"⟩ ∧
    s18b.quotation = "保修人与建筑物所有人或者发包人对建筑物毁损均有过错的，各自承担相应的责任。" ∧
    s18b.provision.law ≠ .registered "cn_03_001" ∧
    s18b.provision.edition ≠ "2021-01-01" ∧
    s18b.provision.article ≠ .ordinary 19 ∧
    s18b.provision.paragraph ≠ "1" := by
  exact ⟨by simp [combined], rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- 实际质量事实的三态变化不改变第十四条前段条件状态。 -/
theorem claim_independent_of_actual_quality (f : Facts) (q : FactStatus) :
    (combined.expected { f with notAsAgreed := q }).1.1 = (combined.expected f).1.1 := by
  rfl

/-- 理由已确定，实际质量待核时前段条件仍可成立。 -/
theorem claim_when_actual_quality_pending :
    (combined.expected ⟨.established, .established, .established, .undetermined,
      .established, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩).1.1 =
      .established := by decide

/-- 请求理由待核时不能把实际质量成立当作已提出该理由。 -/
theorem claim_reason_pending :
    (combined.expected ⟨.established, .established, .established, .established,
      .undetermined, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩).1.1 =
      .undetermined := by decide

/-- 同时发生擅用、主体结构责任保留及保修迟延赔偿。 -/
theorem coexistence :
    combined.expected ⟨.established, .established, .established, .established,
      .established, .established, .negated, .established,
      .established, .established, .established, .negated, .negated,
      .established, .established, .established, .negated⟩ =
      ((.established, .established), (.established, .established)) := by decide

/-- 未知擅用、因果和所有人过错不被当成否定；主体结构不依赖地基成立。 -/
theorem pending_facts :
    combined.expected ⟨.established, .undetermined, .established, .established,
      .established, .established, .negated, .established,
      .established, .established, .established, .negated, .negated,
      .undetermined, .established, .undetermined, .negated⟩ =
      ((.undetermined, .established), (.undetermined, .undetermined)) := by decide

/-- 两个条件可组合读取，前段条件本身不是裁判。 -/
theorem article14_conditions_together (f : Facts) :
    ((combined.expected f).1.1 = .established ∧ (combined.expected f).1.2 = .established) ↔
      (f.noAcceptance = .established ∧ f.unauthorizedUse = .established ∧
       f.usedPart = .established ∧ f.claimOnThatGround = .established) ∧
      (f.reasonableLifetime = .established ∧
       (f.foundation = .established ∨ f.mainStructure = .established)) := by
  rw [(combined_established f).1, (combined_established f).2.1]

/-- 结构条件否定或待核不改变前段条件；不决定具体请求。 -/
theorem article14_structure_boundaries (f : Facts)
    (h : (combined.expected f).1.1 = .established) :
    ((combined.expected { f with reasonableLifetime := .established, foundation := .negated, mainStructure := .negated }).1 = (.established, .negated)) ∧
    ((combined.expected { f with reasonableLifetime := .established, foundation := .negated, mainStructure := .undetermined }).1 = (.established, .undetermined)) := by
  have h' : f.noAcceptance = .established ∧ f.unauthorizedUse = .established ∧
      f.usedPart = .established ∧ f.claimOnThatGround = .established :=
    (combined_established f).1.mp h
  rcases h' with ⟨h1, h2, h3, h4⟩
  simp [combined, h1, h2, h3, h4, FactStatus.and, FactStatus.or]

/-- 人身损害可单独触发第一款，不自动触发仅限建筑物毁损的第二款。 -/
theorem personal_injury_boundary :
    combined.expected ⟨.negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated,
      .established, .established, .negated, .established, .negated,
      .established, .established, .established, .negated⟩ =
      ((.negated, .negated), (.established, .negated)) := by decide

end CnLaw.Semantics.ConstructionUnauthorizedUseWarranty
