import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Insurance.PersonalInsuranceContracts

/-! 法释〔2015〕21号，2020年修正，2021-01-01施行，第十、十一条。联查《保险法》2015年修正本第四十一条。 -/
namespace CnLaw.Semantics.Insurance.BeneficiaryChange
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  actorInsured : FactStatus
  actorPolicyholder : FactStatus
  sent : FactStatus
  consent : FactStatus
  claimEffective : FactStatus
  notified : FactStatus
  defenseClaim : FactStatus
  afterAccident : FactStatus
  paymentClaim : FactStatus

@[legal_model] def effective : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "1"⟩
                 quotation := "投保人或者被保险人变更受益人，当事人主张变更行为自变更意思表示发出时生效的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "支持自意思表示发出时生效的主张。"
     scopeNote := "本模型结合第十条第三款，投保人身份成立时须经同意；其他效力事由另核。"
     supporting := [{ source := ⟨⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "3"⟩, "投保人变更受益人未经被保险人同意，人民法院应认定变更行为无效。"⟩
                      role := .relatedProvision, scopeNote := "投保人未经同意的限制。" }]
     externalFacts := ["主体、发出、同意、当事人主张。"] },
   fun f => (f.actorInsured.or f.actorPolicyholder).and
     ((f.actorPolicyholder.not.or f.consent).and (f.sent.and f.claimEffective))⟩

@[legal_model] def defense : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "2"⟩
                 quotation := "投保人或者被保险人变更受益人未通知保险人，保险人主张变更对其不发生效力的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "支持保险人提出的不对其发生效力的主张。"
     scopeNote := "未通知不意味着对所有人无效。"
     externalFacts := ["主体、变更、通知及保险人主张。"] },
   fun f => (f.actorInsured.or f.actorPolicyholder).and
     (f.sent.and (f.notified.not.and f.defenseClaim))⟩

@[legal_model] def invalid : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "3"⟩
                 quotation := "投保人变更受益人未经被保险人同意，人民法院应认定变更行为无效。" }
     methods := [.literal]
     conclusion := "投保人未经被保险人同意变更的行为无效。"
     scopeNote := "同意待核不等于未经同意。"
     externalFacts := ["投保人变更、发出及被保险人同意。"] },
   fun f => f.actorPolicyholder.and (f.sent.and f.consent.not)⟩

@[legal_model] def postAccident : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 11, "1"⟩
                 quotation := "投保人或者被保险人在保险事故发生后变更受益人，变更后的受益人请求保险人给付保险金的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "事故后变更的新受益人请求给付不予支持。"
     scopeNote := "不推论变更在所有关系中无效；同时发生的次序另核。"
     externalFacts := ["主体、变更、事故时序及新受益人请求。"] },
   fun f => (f.actorInsured.or f.actorPolicyholder).and
     (f.sent.and (f.afterAccident.and f.paymentClaim))⟩

@[legal_model] def combined : LegalModel
    (Facts → (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := effective.reading.source
     methods := [.literal]
     conclusion := "依次输出生效主张支持、保险人抗辩支持、未经同意无效、事故后请求不支持。"
     scopeNote := "各分量是特定规则是否适用，不等于相反实体结论。"
     supporting := [
       { source := defense.reading.source, role := .relatedProvision, scopeNote := "第十条第二款抗辩。" },
       { source := invalid.reading.source, role := .relatedProvision, scopeNote := "第十条第三款未经同意无效。" },
       { source := postAccident.reading.source, role := .relatedProvision, scopeNote := "第十一条事故后请求。" }]
     externalFacts := ["分别核定主体、发出、同意、通知、各项请求及事故先后。"] },
   fun f => ((effective.expected f, defense.expected f),
     (invalid.expected f, postAccident.expected f))⟩

theorem combined_established (f : Facts) :
    ((combined.expected f).1.1 = .established ↔
      (f.actorInsured = .established ∨ f.actorPolicyholder = .established) ∧
      (f.actorPolicyholder = .negated ∨ f.consent = .established) ∧
      f.sent = .established ∧ f.claimEffective = .established) ∧
    ((combined.expected f).1.2 = .established ↔
      (f.actorInsured = .established ∨ f.actorPolicyholder = .established) ∧
      f.sent = .established ∧ f.notified = .negated ∧ f.defenseClaim = .established) ∧
    ((combined.expected f).2.1 = .established ↔
      f.actorPolicyholder = .established ∧ f.sent = .established ∧ f.consent = .negated) ∧
    ((combined.expected f).2.2 = .established ↔
      (f.actorInsured = .established ∨ f.actorPolicyholder = .established) ∧
      f.sent = .established ∧ f.afterAccident = .established ∧ f.paymentClaim = .established) := by
  simp only [combined, effective, defense, invalid, postAccident,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, iff_self, true_and]

theorem combined_negated (f : Facts) :
    ((combined.expected f).1.1 = .negated ↔
      (f.actorInsured = .negated ∧ f.actorPolicyholder = .negated) ∨
      (f.actorPolicyholder = .established ∧ f.consent = .negated) ∨
      f.sent = .negated ∨ f.claimEffective = .negated) ∧
    ((combined.expected f).1.2 = .negated ↔
      (f.actorInsured = .negated ∧ f.actorPolicyholder = .negated) ∨
      f.sent = .negated ∨ f.notified = .established ∨ f.defenseClaim = .negated) ∧
    ((combined.expected f).2.1 = .negated ↔
      f.actorPolicyholder = .negated ∨ f.sent = .negated ∨ f.consent = .established) ∧
    ((combined.expected f).2.2 = .negated ↔
      (f.actorInsured = .negated ∧ f.actorPolicyholder = .negated) ∨
      f.sent = .negated ∨ f.afterAccident = .negated ∨ f.paymentClaim = .negated) := by
  simp only [combined, effective, defense, invalid, postAccident,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, iff_self, true_and]

theorem combined_pending (f : Facts) :
    ((combined.expected f).1.1 = .undetermined ↔ (combined.expected f).1.1 ≠ .established ∧ (combined.expected f).1.1 ≠ .negated) ∧
    ((combined.expected f).1.2 = .undetermined ↔ (combined.expected f).1.2 ≠ .established ∧ (combined.expected f).1.2 ≠ .negated) ∧
    ((combined.expected f).2.1 = .undetermined ↔ (combined.expected f).2.1 ≠ .established ∧ (combined.expected f).2.1 ≠ .negated) ∧
    ((combined.expected f).2.2 = .undetermined ↔ (combined.expected f).2.2 ≠ .established ∧ (combined.expected f).2.2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _, status _⟩

theorem sources_exact :
    effective.reading.source.provision = ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "1"⟩ ∧
    defense.reading.source.provision = ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "2"⟩ ∧
    invalid.reading.source.provision = ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 10, "3"⟩ ∧
    postAccident.reading.source.provision = ⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 11, "1"⟩ := by decide

theorem quotations_exact :
    effective.reading.source.quotation = "投保人或者被保险人变更受益人，当事人主张变更行为自变更意思表示发出时生效的，人民法院应予支持。" ∧
    defense.reading.source.quotation = "投保人或者被保险人变更受益人未通知保险人，保险人主张变更对其不发生效力的，人民法院应予支持。" ∧
    invalid.reading.source.quotation = "投保人变更受益人未经被保险人同意，人民法院应认定变更行为无效。" ∧
    postAccident.reading.source.quotation = "投保人或者被保险人在保险事故发生后变更受益人，变更后的受益人请求保险人给付保险金的，人民法院不予支持。" := by exact ⟨rfl, rfl, rfl, rfl⟩

theorem source_mismatch :
    effective.reading.source.provision.article ≠ .ordinary 9 ∧
    effective.reading.source.provision.paragraph ≠ "2" ∧
    defense.reading.source.provision.paragraph ≠ "3" ∧
    invalid.reading.source.provision.paragraph ≠ "2" ∧
    postAccident.reading.source.provision.article ≠ .ordinary 12 ∧
    postAccident.reading.source.provision.paragraph ≠ "2" ∧
    effective.reading.source.provision.law ≠ .registered "cn_03_010" ∧
    defense.reading.source.provision.law ≠ .registered "cn_03_010" ∧
    invalid.reading.source.provision.law ≠ .registered "cn_03_010" ∧
    postAccident.reading.source.provision.law ≠ .registered "cn_03_010" ∧
    effective.reading.source.provision.edition ≠ "2015-12-01" := by decide

theorem coexistence (f : Facts) (hi : f.actorInsured = .established)
    (hp : f.actorPolicyholder = .negated) (hs : f.sent = .established)
    (hc : f.claimEffective = .established) (hn : f.notified = .negated)
    (hd : f.defenseClaim = .established) :
    (combined.expected f).1 = (.established, .established) := by
  simp [combined, effective, defense, hi, hp, hs, hc, hn, hd, FactStatus.or, FactStatus.and, FactStatus.not]

theorem no_consent (f : Facts) (hp : f.actorPolicyholder = .established)
    (hs : f.sent = .established) (hc : f.consent = .negated) :
    (combined.expected f).1.1 = .negated ∧ (combined.expected f).2.1 = .established := by
  constructor
  · exact (combined_negated f).1.mpr (Or.inr (Or.inl ⟨hp, hc⟩))
  · exact (combined_established f).2.2.1.mpr ⟨hp, hs, hc⟩

theorem unknown_consent (f : Facts) (hi : f.actorInsured = .negated)
    (hp : f.actorPolicyholder = .established) (hs : f.sent = .established)
    (hc : f.consent = .undetermined) (hclaim : f.claimEffective = .established) :
    (combined.expected f).1.1 = .undetermined ∧ (combined.expected f).2.1 = .undetermined := by
  simp [combined, effective, invalid, hi, hp, hs, hc, hclaim, FactStatus.or, FactStatus.and, FactStatus.not]

theorem unknown_time (f : Facts) (hi : f.actorInsured = .established)
    (hs : f.sent = .established) (ht : f.afterAccident = .undetermined)
    (hc : f.paymentClaim = .established) : (combined.expected f).2.2 = .undetermined := by
  cases h : f.actorPolicyholder <;> simp [combined, postAccident, hi, h, hs, ht, hc, FactStatus.or, FactStatus.and]

theorem combined_sources :
    combined.reading.source = effective.reading.source ∧
    combined.reading.supporting.map (·.source) =
      [defense.reading.source, invalid.reading.source, postAccident.reading.source] ∧
    effective.reading.supporting.map (·.source) = [invalid.reading.source] := by exact ⟨rfl, rfl, rfl⟩

theorem notified_does_not_cure (f : Facts) (hp : f.actorPolicyholder = .established)
    (hs : f.sent = .established) (hc : f.consent = .negated)
    (hn : f.notified = .established) :
    (combined.expected f).2.1 = .established ∧ (combined.expected f).1.2 = .negated := by
  constructor
  · exact (combined_established f).2.2.1.mpr ⟨hp, hs, hc⟩
  · exact (combined_negated f).2.1.mpr (Or.inr (Or.inr (Or.inl hn)))

theorem post_accident_claim (f : Facts) (hp : f.actorPolicyholder = .established)
    (hs : f.sent = .established) (ht : f.afterAccident = .established)
    (hc : f.paymentClaim = .established) : (combined.expected f).2.2 = .established := by
  exact (combined_established f).2.2.2.mpr ⟨Or.inr hp, hs, ht, hc⟩

open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.PersonalInsuranceContracts
  (Art41Outcome art41BeneficiaryChange art41_beneficiary_change_full_spec)

/-- 保留两个原模型的输出。最后一项只核对同一次变更的发出、通知与书面收件记录。 -/
@[legal_model] structure JointOutcome where
  court : (FactStatus × FactStatus) × (FactStatus × FactStatus)
  statute : Art41Outcome
  noticeDiscrepancy : FactStatus

/-- 同一次变更只录一次主体、发出和同意。通知与保险人收到书面通知分别核实。 -/
@[legal_model] def jointInquiry : LegalModel (Facts → FactStatus → JointOutcome) :=
  ⟨{ source := combined.reading.source
     methods := [.literal, .systematic]
     conclusion := "分别核对司法解释的四项判断、保险法的变更权限和批注或附贴批单义务。"
     scopeNote := "即使记录不一致也保留分项结果，提示复核，不推定口头通知的效力或保险人已经履行义务。"
     supporting := combined.reading.supporting ++
       [.related art41BeneficiaryChange.reading.source "保险法第四十一条第一款的变更主体和书面收件。"] ++
       art41BeneficiaryChange.reading.supporting
     assumptions := ["用身份与意思表示发出的合取填写由谁作出本次变更，这只是两模型的事实对应。",
       "同一变更、同一核对时点下，书面收件与未通知，或已有通知、收件之一却否认发出，均提示复核。"]
     externalFacts := combined.reading.externalFacts ++ ["保险人是否收到本次变更的书面通知。"] },
   fun f written =>
     { court := combined.expected f
       statute := art41BeneficiaryChange.expected {
         changedByPolicyholder := f.actorPolicyholder.and f.sent
         changedByInsured := f.actorInsured.and f.sent
         insuredConsentedToChange := f.consent
         writtenNoticeReceivedByInsurer := written }
       noticeDiscrepancy := (written.and f.notified.not).or ((f.notified.or written).and f.sent.not) }⟩

theorem joint_sources :
    jointInquiry.reading.source = effective.reading.source ∧
    jointInquiry.supporting.map (·.provision) =
      [defense.provision, invalid.provision, postAccident.provision,
       ⟨.registered "cn_03_010", "2015-04-24", .ordinary 41, "1"⟩,
       ⟨.registered "cn_03_010", "2015-04-24", .ordinary 41, "2"⟩] := by
  exact ⟨rfl, rfl⟩

/-- 对任意输入保留分查结果，改变书面收件不影响司法解释四项判断。 -/
theorem joint_separate_models (f : Facts) (written : FactStatus) :
    let q := jointInquiry.expected f written
    q.court = combined.expected f ∧
    q.statute = art41BeneficiaryChange.expected
      ⟨f.actorPolicyholder.and f.sent, f.actorInsured.and f.sent, f.consent, written⟩ := by
  exact ⟨rfl, rfl⟩

/-- 六项判断和记录复核提示逐一由原始事实刻画。待核须同时排除肯定与否定条件。 -/
theorem joint_conditions (f : Facts) (written : FactStatus) :
    let q := jointInquiry.expected f written
    let states (s : FactStatus) (yes no : Prop) :=
      (s = .established ↔ yes) ∧ (s = .negated ↔ no) ∧ (s = .undetermined ↔ ¬ yes ∧ ¬ no)
    let actor := f.actorInsured = .established ∨ f.actorPolicyholder = .established
    let neither := f.actorInsured = .negated ∧ f.actorPolicyholder = .negated
    let authorized := (f.actorInsured = .established ∧ f.sent = .established) ∨
      ((f.actorPolicyholder = .established ∧ f.sent = .established) ∧ f.consent = .established)
    let excluded := (f.actorInsured = .negated ∨ f.sent = .negated) ∧
      ((f.actorPolicyholder = .negated ∨ f.sent = .negated) ∨ f.consent = .negated)
    states q.court.1.1
      (actor ∧ (f.actorPolicyholder = .negated ∨ f.consent = .established) ∧
        f.sent = .established ∧ f.claimEffective = .established)
      (neither ∨ (f.actorPolicyholder = .established ∧ f.consent = .negated) ∨
        f.sent = .negated ∨ f.claimEffective = .negated) ∧
    states q.court.1.2
      (actor ∧ f.sent = .established ∧ f.notified = .negated ∧ f.defenseClaim = .established)
      (neither ∨ f.sent = .negated ∨ f.notified = .established ∨ f.defenseClaim = .negated) ∧
    states q.court.2.1
      (f.actorPolicyholder = .established ∧ f.sent = .established ∧ f.consent = .negated)
      (f.actorPolicyholder = .negated ∨ f.sent = .negated ∨ f.consent = .established) ∧
    states q.court.2.2
      (actor ∧ f.sent = .established ∧ f.afterAccident = .established ∧ f.paymentClaim = .established)
      (neither ∨ f.sent = .negated ∨ f.afterAccident = .negated ∨ f.paymentClaim = .negated) ∧
    states q.statute.changeSubstantivelyAuthorized authorized excluded ∧
    states q.statute.insurerEndorsementDutyTriggered
      (authorized ∧ written = .established) (excluded ∨ written = .negated) ∧
    states q.noticeDiscrepancy
      ((written = .established ∧ f.notified = .negated) ∨
        ((f.notified = .established ∨ written = .established) ∧ f.sent = .negated))
      ((written = .negated ∨ f.notified = .established) ∧
        ((f.notified = .negated ∧ written = .negated) ∨ f.sent = .established)) := by
  have full {s : FactStatus} {yes no : Prop} (e : s = .established ↔ yes)
      (n : s = .negated ↔ no) :=
    And.intro e (And.intro n (FactStatus.eq_undetermined_iff_of_established_negated e n))
  have e := combined_established f
  have n := combined_negated f
  have law := art41_beneficiary_change_full_spec
    ⟨f.actorPolicyholder.and f.sent, f.actorInsured.and f.sent, f.consent, written⟩
  simp only [FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff] at law
  refine ⟨full e.1 n.1, full e.2.1 n.2.1, full e.2.2.1 n.2.2.1, full e.2.2.2 n.2.2.2,
    full law.1 law.2.1, full law.2.2.1 law.2.2.2, ?_⟩
  simp only [jointInquiry, FactStatus.eq_undetermined_iff_not_established_and_not_negated,
    Ne, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, true_and]

/-- 被保险人单独变更且双方提出相应主张时，未通知抗辩与自发出时生效的主张可并存。
对任意通知、书面收件状态，二者各自决定抗辩和批注义务。 -/
theorem joint_notice_cases (f : Facts) (written : FactStatus)
    (hi : f.actorInsured = .established) (hp : f.actorPolicyholder = .negated)
    (hs : f.sent = .established) (hc : f.claimEffective = .established)
    (hd : f.defenseClaim = .established) :
    let q := jointInquiry.expected f written
    q.court.1 = (.established, f.notified.not) ∧ q.statute = ⟨.established, written⟩ ∧
    q.noticeDiscrepancy = written.and f.notified.not := by
  simp [jointInquiry, combined, effective, defense, art41BeneficiaryChange, LegalModel.literal,
    hi, hp, hs, hc, hd, FactStatus.established_and, FactStatus.and_established,
    FactStatus.established_or, FactStatus.or_negated, FactStatus.not, FactStatus.and_negated]

/-- 两项同时成立恰须未通知与书面收件同时被录为确定事实，必触发记录复核。 -/
theorem joint_defense_and_duty (f : Facts) (written : FactStatus) :
    let q := jointInquiry.expected f written
    let both := q.court.1.2 = .established ∧ q.statute.insurerEndorsementDutyTriggered = .established
    (both ↔ f.sent = .established ∧ f.defenseClaim = .established ∧
      (f.actorInsured = .established ∨
        (f.actorPolicyholder = .established ∧ f.consent = .established)) ∧
      f.notified = .negated ∧ written = .established) ∧
    (both → q.noticeDiscrepancy = .established) := by
  have spec := joint_conditions f written
  have d := spec.2.1.1
  have duty := spec.2.2.2.2.2.1.1
  have check := spec.2.2.2.2.2.2.1
  constructor
  · constructor
    · rintro ⟨a, b⟩
      obtain ⟨_, hs, hn, hd⟩ := d.mp a
      obtain ⟨ha, hw⟩ := duty.mp b
      exact ⟨hs, hd, ha.imp And.left (fun h => ⟨h.1.1, h.2⟩), hn, hw⟩
    · rintro ⟨hs, hd, ha, hn, hw⟩
      exact ⟨d.mpr ⟨ha.imp_right And.left, hs, hn, hd⟩,
        duty.mpr ⟨ha.imp (fun hi => ⟨hi, hs⟩) (fun h => ⟨⟨h.1, hs⟩, h.2⟩), hw⟩⟩
  · rintro ⟨a, b⟩
    exact check.mpr (Or.inl ⟨(duty.mp b).2, (d.mp a).2.2.1⟩)

/-- 投保人已发出、已通知且当事人主张生效。同意不明、未经同意和同意分别保留。
即使兼为被保险人，司法解释模型仍核同意。第十一条只另看事故次序与给付请求。 -/
theorem joint_policyholder_consent (f : Facts) (written : FactStatus)
    (hp : f.actorPolicyholder = .established) (hs : f.sent = .established)
    (hn : f.notified = .established) (hc : f.claimEffective = .established) :
    let q := jointInquiry.expected f written
    let authority := f.actorInsured.or f.consent
    q.court = ((f.consent, .negated), (f.consent.not, f.afterAccident.and f.paymentClaim)) ∧
    q.statute = ⟨authority, authority.and written⟩ ∧ q.noticeDiscrepancy = .negated := by
  simp [jointInquiry, combined, effective, defense, invalid, postAccident, art41BeneficiaryChange,
    LegalModel.literal, hp, hs, hn, hc, FactStatus.or_established, FactStatus.negated_or,
    FactStatus.and_established, FactStatus.established_and, FactStatus.negated_and,
    FactStatus.and_negated, FactStatus.not]

/-- 固定发出和生效主张后，精确列出变更权限与生效主张支持的三态结果何时不同。
两项所问有别。兼具身份的同意如何认定、身份待核时如何补证仍需另查。 -/
theorem joint_role_difference_iff (f : Facts) (written : FactStatus)
    (hs : f.sent = .established) (hc : f.claimEffective = .established) :
    let q := jointInquiry.expected f written
    q.statute.changeSubstantivelyAuthorized ≠ q.court.1.1 ↔
      (f.actorInsured = .established ∧ f.actorPolicyholder ≠ .negated ∧ f.consent ≠ .established) ∨
      (f.actorInsured = .undetermined ∧ f.actorPolicyholder = .established ∧ f.consent = .negated) ∨
      (f.actorInsured = .negated ∧ f.actorPolicyholder = .undetermined ∧ f.consent = .negated) := by
  simp only [jointInquiry, combined, effective, art41BeneficiaryChange, LegalModel.literal,
    hs, hc, FactStatus.and_established]
  cases f.actorInsured <;> cases f.actorPolicyholder <;> cases f.consent <;> decide

/-- 同一变更明确没有发出时，不能借通知或书面收件回填发出。 -/
theorem joint_without_dispatch (f : Facts) (written : FactStatus) (hs : f.sent = .negated) :
    let q := jointInquiry.expected f written
    q.court = ((.negated, .negated), (.negated, .negated)) ∧
    q.statute = ⟨.negated, .negated⟩ ∧ q.noticeDiscrepancy = f.notified.or written := by
  simp only [jointInquiry, combined, effective, defense, invalid, postAccident, art41BeneficiaryChange,
    LegalModel.literal, hs, FactStatus.negated_and, FactStatus.and_negated, FactStatus.negated_or,
    FactStatus.and_established, FactStatus.not]
  cases f.notified <;> cases written <;> decide

end CnLaw.Semantics.Insurance.BeneficiaryChange
