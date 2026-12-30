import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2025〕1号第九、十条，2024-11-25通过，2025-02-01施行。 -/
namespace CnLaw.Semantics.Family.SpousalEquityDisposition
open CnLaw CnLaw.Organization

@[legal_model] structure TransferFacts where
  jointInvestment : FactStatus
  limitedCompany : FactStatus
  registeredToTransferor : FactStatus
  transfer : FactStatus
  noConsent : FactStatus
  claimOnThatGround : FactStatus
  evidence : FactStatus
  collusion : FactStatus
  harm : FactStatus

@[legal_model] def transferRule : LegalModel (TransferFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp2", "2024-11-25", .ordinary 9, "1"⟩
                 quotation := "夫妻一方转让用夫妻共同财产出资但登记在自己名下的有限责任公司股权，另一方以未经其同意侵害夫妻共同财产利益为由请求确认股权转让合同无效的，人民法院不予支持，但有证据证明转让人与受让人恶意串通损害另一方合法权益的除外。" }
     methods := [.literal]
     conclusion := "符合条件时不支持该特定无效请求；有证据证明恶意串通损害另一方合法权益时进入例外。"
     scopeNote := "例外不自动决定合同无效；未查明不作不存在。"
     externalFacts := ["共同出资、公司类型、登记、转让、同意、请求理由、证据与串通损害。"] },
   fun f =>
     let scope := f.jointInvestment.and (f.limitedCompany.and
       (f.registeredToTransferor.and (f.transfer.and (f.noConsent.and f.claimOnThatGround))))
     let exception := f.evidence.and (f.collusion.and f.harm)
     (scope.and exception.not, scope.and exception)⟩

@[legal_model] structure DivisionFacts where
  jointInvestment : FactStatus
  limitedCompany : FactStatus
  bothRegistered : FactStatus
  divorce : FactStatus
  noOrUnclearAgreement : FactStatus
  requestRecordedRatio : FactStatus
  requestDivision : FactStatus

@[legal_model] def divisionRule : LegalModel (DivisionFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp2", "2024-11-25", .ordinary 10, "1"⟩
                 quotation := "夫妻以共同财产投资有限责任公司，并均登记为股东，双方对相应股权的归属没有约定或者约定不明确，离婚时，一方请求按照股东名册或者公司章程记载的各自出资额确定股权分割比例的，人民法院不予支持；对当事人分割夫妻共同财产的请求，人民法院依照民法典第一千零八十七条规定处理。" }
     methods := [.literal]
     conclusion := "不支持按记载出资额确定分割比例的特定请求；共同财产分割请求依法处理。"
     scopeNote := "转介第1087条，并不计算比例；明确约定及其他分割依据另行判断。"
     externalFacts := ["共同投资、公司类型、双方登记、离婚、约定状态及各项请求。"] },
   fun f =>
     let scope := f.jointInvestment.and (f.limitedCompany.and (f.bothRegistered.and f.divorce))
     (scope.and (f.noOrUnclearAgreement.and f.requestRecordedRatio), scope.and f.requestDivision)⟩

@[legal_model] def combined : LegalModel
    (TransferFacts → DivisionFacts → (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := transferRule.reading.source
     methods := [.literal]
     conclusion := "分别组合第九条转让与第十条分割规则的结果。"
     scopeNote := "两组事实独立输入，不假定同一交易；各规则的解释边界不变。"
     supporting := [{ source := divisionRule.reading.source, role := .relatedProvision
                      scopeNote := "第十条作为组合中离婚分割规则的直接法源。" }]
     externalFacts := ["分别核定转让和分割规则的事实。"] },
   fun t d => (transferRule.expected t, divisionRule.expected d)⟩

/-- The second sentence may instead inherit the agreement condition. -/
@[legal_model] def divisionInherited : LegalModel (DivisionFacts → FactStatus × FactStatus) :=
  ⟨{ divisionRule.reading with
     conclusion := "两项输出均以无约定或约定不明为条件；转介不决定最终比例。"
     scopeNote := "第二分句承接前述约定条件的候选理解，尚待法学复核。" },
   fun d =>
     let scope := d.jointInvestment.and (d.limitedCompany.and (d.bothRegistered.and d.divorce))
     (scope.and (d.noOrUnclearAgreement.and d.requestRecordedRatio),
      (scope.and d.requestDivision).and d.noOrUnclearAgreement)⟩

/-- Both readings reuse the original combined entry, retaining the transfer output. -/
@[legal_model] def combinedReadings : LegalModel
    (TransferFacts → DivisionFacts → ((FactStatus × FactStatus) × (FactStatus × FactStatus)) ×
      ((FactStatus × FactStatus) × (FactStatus × FactStatus))) :=
  ⟨{ combined.reading with
     conclusion := "并列共同财产分割转介的两种候选解释。"
     scopeNote := "两组事实独立；两种理解仅比较本条转介，不决定第1087条的其他适用。" },
   fun t d => (combined.expected t d, ((combined.expected t d).1, divisionInherited.expected d))⟩

/-- Independent three-valued specification of the inherited referral. -/
theorem inherited_referral_states (t : TransferFacts) (d : DivisionFacts) :
    ((combinedReadings.expected t d).2.2.2 = .established ↔
      d.jointInvestment = .established ∧ d.limitedCompany = .established ∧
      d.bothRegistered = .established ∧ d.divorce = .established ∧
      d.requestDivision = .established ∧ d.noOrUnclearAgreement = .established) ∧
    ((combinedReadings.expected t d).2.2.2 = .negated ↔
      d.jointInvestment = .negated ∨ d.limitedCompany = .negated ∨
      d.bothRegistered = .negated ∨ d.divorce = .negated ∨
      d.requestDivision = .negated ∨ d.noOrUnclearAgreement = .negated) ∧
    ((combinedReadings.expected t d).2.2.2 = .undetermined ↔
      (d.jointInvestment ≠ .negated ∧ d.limitedCompany ≠ .negated ∧
       d.bothRegistered ≠ .negated ∧ d.divorce ≠ .negated ∧
       d.requestDivision ≠ .negated ∧ d.noOrUnclearAgreement ≠ .negated) ∧
      (d.jointInvestment = .undetermined ∨ d.limitedCompany = .undetermined ∨
       d.bothRegistered = .undetermined ∨ d.divorce = .undetermined ∨
       d.requestDivision = .undetermined ∨ d.noOrUnclearAgreement = .undetermined)) := by
  simp only [combinedReadings, divisionInherited, divisionRule]
  cases d.jointInvestment <;> cases d.limitedCompany <;> cases d.bothRegistered <;>
    cases d.divorce <;> cases d.requestDivision <;> cases d.noOrUnclearAgreement <;> decide

/-- Independent three-state specification for the original referral. -/
theorem original_referral_states (t : TransferFacts) (d : DivisionFacts) :
    ((combinedReadings.expected t d).1.2.2 = .established ↔
      d.jointInvestment = .established ∧ d.limitedCompany = .established ∧
      d.bothRegistered = .established ∧ d.divorce = .established ∧ d.requestDivision = .established) ∧
    ((combinedReadings.expected t d).1.2.2 = .negated ↔
      d.jointInvestment = .negated ∨ d.limitedCompany = .negated ∨
      d.bothRegistered = .negated ∨ d.divorce = .negated ∨ d.requestDivision = .negated) ∧
    ((combinedReadings.expected t d).1.2.2 = .undetermined ↔
      (d.jointInvestment ≠ .negated ∧ d.limitedCompany ≠ .negated ∧
       d.bothRegistered ≠ .negated ∧ d.divorce ≠ .negated ∧ d.requestDivision ≠ .negated) ∧
      (d.jointInvestment = .undetermined ∨ d.limitedCompany = .undetermined ∨
       d.bothRegistered = .undetermined ∨ d.divorce = .undetermined ∨ d.requestDivision = .undetermined)) := by
  simp only [combinedReadings, combined, divisionRule]
  cases d.jointInvestment <;> cases d.limitedCompany <;> cases d.bothRegistered <;>
    cases d.divorce <;> cases d.requestDivision <;> decide

/-- Exact equality boundary of the two complete combined outputs. -/
theorem readings_agree_iff (t : TransferFacts) (d : DivisionFacts) :
    (combinedReadings.expected t d).1 = (combinedReadings.expected t d).2 ↔
      (divisionRule.expected d).2 = .negated ∨
      d.noOrUnclearAgreement = .established ∨
      ((divisionRule.expected d).2 = .undetermined ∧ d.noOrUnclearAgreement = .undetermined) := by
  have inherited_eq : divisionInherited.expected d =
      ((divisionRule.expected d).1, (divisionRule.expected d).2.and d.noOrUnclearAgreement) := rfl
  cases h : divisionRule.expected d with
  | mk a b =>
    simp only [combinedReadings, combined, inherited_eq, h, Prod.mk.injEq, true_and]
    cases b <;> cases d.noOrUnclearAgreement <;> decide

/-- A pending agreement can change a definite referral to pending. -/
theorem pending_interpretations (t : TransferFacts) :
    let d : DivisionFacts := ⟨.established, .established, .established, .established,
      .undetermined, .established, .established⟩
    (combinedReadings.expected t d).1.2.2 = .established ∧
    (combinedReadings.expected t d).2.2.2 = .undetermined := by
  simp [combinedReadings, combined, divisionInherited, divisionRule, FactStatus.and]

/-- An explicit agreement distinguishes established from negated referral under the two readings. -/
theorem explicit_interpretations (t : TransferFacts) :
    let d : DivisionFacts := ⟨.established, .established, .established, .established,
      .negated, .established, .established⟩
    (combinedReadings.expected t d).1.2.2 = .established ∧
    (combinedReadings.expected t d).2.2.2 = .negated := by
  simp [combinedReadings, combined, divisionInherited, divisionRule, FactStatus.and]

theorem referral_interpretations_disagree :
    CnLaw.Interpretation.DisagreeOn (fun _ : DivisionFacts => True)
      (fun d => (divisionRule.expected d).2 = .established)
      (fun d => (divisionInherited.expected d).2 = .established) := by
  refine ⟨⟨.established, .established, .established, .established,
    .negated, .established, .established⟩, trivial, Or.inl ?_⟩
  decide

theorem combined_components (t : TransferFacts) (d : DivisionFacts) :
    ((combined.expected t d).1.1 = .established ↔ t.jointInvestment = .established ∧
      t.limitedCompany = .established ∧ t.registeredToTransferor = .established ∧
      t.transfer = .established ∧ t.noConsent = .established ∧ t.claimOnThatGround = .established ∧
      (t.evidence = .negated ∨ t.collusion = .negated ∨ t.harm = .negated)) ∧
    ((combined.expected t d).1.2 = .established ↔ t.jointInvestment = .established ∧
      t.limitedCompany = .established ∧ t.registeredToTransferor = .established ∧
      t.transfer = .established ∧ t.noConsent = .established ∧ t.claimOnThatGround = .established ∧
      t.evidence = .established ∧ t.collusion = .established ∧ t.harm = .established) ∧
    ((combined.expected t d).2.1 = .established ↔ d.jointInvestment = .established ∧
      d.limitedCompany = .established ∧ d.bothRegistered = .established ∧ d.divorce = .established ∧
      d.noOrUnclearAgreement = .established ∧ d.requestRecordedRatio = .established) ∧
    ((combined.expected t d).2.2 = .established ↔ d.jointInvestment = .established ∧
      d.limitedCompany = .established ∧ d.bothRegistered = .established ∧ d.divorce = .established ∧
      d.requestDivision = .established) := by
  simp only [combined, transferRule, divisionRule, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff, and_assoc, iff_self, true_and]

/-- Every way a combined conclusion is negated, including the transfer exception. -/
theorem combined_negated_components (t : TransferFacts) (d : DivisionFacts) :
    ((combined.expected t d).1.1 = .negated ↔ t.jointInvestment = .negated ∨
      t.limitedCompany = .negated ∨ t.registeredToTransferor = .negated ∨
      t.transfer = .negated ∨ t.noConsent = .negated ∨ t.claimOnThatGround = .negated ∨
      (t.evidence = .established ∧ t.collusion = .established ∧ t.harm = .established)) ∧
    ((combined.expected t d).1.2 = .negated ↔ t.jointInvestment = .negated ∨
      t.limitedCompany = .negated ∨ t.registeredToTransferor = .negated ∨
      t.transfer = .negated ∨ t.noConsent = .negated ∨ t.claimOnThatGround = .negated ∨
      t.evidence = .negated ∨ t.collusion = .negated ∨ t.harm = .negated) ∧
    ((combined.expected t d).2.1 = .negated ↔ d.jointInvestment = .negated ∨
      d.limitedCompany = .negated ∨ d.bothRegistered = .negated ∨ d.divorce = .negated ∨
      d.noOrUnclearAgreement = .negated ∨ d.requestRecordedRatio = .negated) ∧
    ((combined.expected t d).2.2 = .negated ↔ d.jointInvestment = .negated ∨
      d.limitedCompany = .negated ∨ d.bothRegistered = .negated ∨ d.divorce = .negated ∨
      d.requestDivision = .negated) := by
  simp only [combined, transferRule, divisionRule, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff, or_assoc,
    iff_self, true_and]

/-- Together with the two component theorems this characterizes every pending output. -/
theorem combined_undetermined_components (t : TransferFacts) (d : DivisionFacts) :
    ((combined.expected t d).1.1 = .undetermined ↔
      (combined.expected t d).1.1 ≠ .established ∧ (combined.expected t d).1.1 ≠ .negated) ∧
    ((combined.expected t d).1.2 = .undetermined ↔
      (combined.expected t d).1.2 ≠ .established ∧ (combined.expected t d).1.2 ≠ .negated) ∧
    ((combined.expected t d).2.1 = .undetermined ↔
      (combined.expected t d).2.1 ≠ .established ∧ (combined.expected t d).2.1 ≠ .negated) ∧
    ((combined.expected t d).2.2 = .undetermined ↔
      (combined.expected t d).2.2 ≠ .established ∧ (combined.expected t d).2.2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔
      x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _, status _⟩

theorem pending_exception :
    transferRule.expected ⟨.established, .established, .established, .established,
      .established, .established, .established, .undetermined, .established⟩ =
      (.undetermined, .undetermined) := by decide

theorem proven_exception :
    transferRule.expected ⟨.established, .established, .established, .established,
      .established, .established, .established, .established, .established⟩ =
      (.negated, .established) := by decide

theorem pending_agreement :
    divisionRule.expected ⟨.established, .established, .established, .established,
      .undetermined, .established, .established⟩ = (.undetermined, .established) := by decide

theorem source_locations :
    transferRule.reading.source.provision.law = .registered "civil_code_family_interp2" ∧
    transferRule.reading.source.provision.article = .ordinary 9 ∧
    transferRule.reading.source.provision.paragraph = "1" ∧
    divisionRule.reading.source.provision.law = .registered "civil_code_family_interp2" ∧
    divisionRule.reading.source.provision.article = .ordinary 10 ∧
    divisionRule.reading.source.provision.paragraph = "1" := by decide

theorem source_mismatch_rejected :
    transferRule.reading.source.provision.article ≠ .ordinary 8 ∧
    transferRule.reading.source.provision.article ≠ .ordinary 10 ∧
    divisionRule.reading.source.provision.article ≠ .ordinary 9 ∧
    divisionRule.reading.source.provision.article ≠ .ordinary 11 ∧
    transferRule.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    divisionRule.reading.source.provision.paragraph ≠ "2" := by decide

theorem excluded_collusion :
    transferRule.expected ⟨.established, .established, .established, .established,
      .established, .established, .established, .negated, .established⟩ =
      (.established, .negated) := by decide

theorem explicit_agreement :
    divisionRule.expected ⟨.established, .established, .established, .established,
      .negated, .established, .established⟩ = (.negated, .established) := by decide

end CnLaw.Semantics.Family.SpousalEquityDisposition
