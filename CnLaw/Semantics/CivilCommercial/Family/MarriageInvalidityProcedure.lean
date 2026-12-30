import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Generated.CivilCommercial.CivilCodeFamilyInterp1
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! 法释〔2020〕22号，2020-12-25通过，2021-01-01施行；事实由外部核实。 -/
namespace CnLaw.Semantics.Family.MarriageInvalidityProcedure
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  registered : FactStatus
  party : FactStatus
  bigamy : FactStatus
  underage : FactStatus
  kinGround : FactStatus
  closeParty : FactStatus
  grassroots : FactStatus
  closeUnderage : FactStatus
  invalidAccepted : FactStatus
  withdrawal : FactStatus
  validityIssue : FactStatus
  propertyIssue : FactStatus
  childIssue : FactStatus
  agreement : FactStatus
  divorceAccepted : FactStatus
  invalidFound : FactStatus
  sameMarriage : FactStatus
  invalidJudgmentMade : FactStatus

@[legal_model] structure Outcomes where
  partyEligibility : FactStatus
  interestedEligibility : FactStatus
  refuseWithdrawal : FactStatus
  noValidityMediation : FactStatus
  validityJudgment : FactStatus
  ancillaryMayMediate : FactStatus
  separateMediationDocument : FactStatus
  jointJudgment : FactStatus
  notifyInvalidity : FactStatus
  invalidityJudgment : FactStatus
  waitForJudgment : FactStatus

@[legal_model] def procedure : LegalModel (Facts → Outcomes) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 9, "1"⟩, quotation := "有权依据民法典第一千零五十一条规定向人民法院就已办理结婚登记的婚姻请求确认婚姻无效的主体，包括婚姻当事人及利害关系人。其中，利害关系人包括：" }
     methods := [.literal]
     conclusion := "婚姻无效请求主体与审判程序的条件性结果。"
     scopeNote := "仅表达本解释对应规定；事实待核不作否定，不推定实体结果。"
     supporting := [
       { source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 9, "1.1"⟩, quotation := "（一）以重婚为由的，为当事人的近亲属及基层组织；" }, role := .relatedProvision, scopeNote := "对应本专题直接规则。" },
       { source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 9, "1.2"⟩, quotation := "（二）以未到法定婚龄为由的，为未到法定婚龄者的近亲属；" }, role := .relatedProvision, scopeNote := "对应本专题直接规则。" },
       { source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 9, "1.3"⟩, quotation := "（三）以有禁止结婚的亲属关系为由的，为当事人的近亲属。" }, role := .relatedProvision, scopeNote := "对应本专题直接规则。" },
       { source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 11, "1"⟩, quotation := "人民法院受理请求确认婚姻无效案件后，原告申请撤诉的，不予准许。" }, role := .relatedProvision, scopeNote := "对应本专题直接规则。" },
       { source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 11, "2"⟩, quotation := "对婚姻效力的审理不适用调解，应当依法作出判决。" }, role := .relatedProvision, scopeNote := "对应本专题直接规则。" },
       { source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 11, "3"⟩, quotation := "涉及财产分割和子女抚养的，可以调解。调解达成协议的，另行制作调解书；未达成调解协议的，应当一并作出判决。" }, role := .relatedProvision, scopeNote := "对应本专题直接规则。" },
       { source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 12, "1"⟩, quotation := "人民法院受理离婚案件后，经审理确属无效婚姻的，应当将婚姻无效的情形告知当事人，并依法作出确认婚姻无效的判决。" }, role := .relatedProvision, scopeNote := "对应本专题直接规则。" },
       { source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 13, "1"⟩, quotation := "人民法院就同一婚姻关系分别受理了离婚和请求确认婚姻无效案件的，对于离婚案件的审理，应当待请求确认婚姻无效案件作出判决后进行。" }, role := .relatedProvision, scopeNote := "对应本专题直接规则。" } ]
     externalFacts := ["登记、事由、身份、案件受理、事项、调解结果及判决作出均由外部核实。"] },
   fun f => ⟨(f.registered).and (((f.bigamy).or ((f.underage).or (f.kinGround))).and (f.party)),
     (f.registered).and (((f.bigamy).and ((f.closeParty).or (f.grassroots))).or (((f.underage).and (f.closeUnderage)).or ((f.kinGround).and (f.closeParty)))),
     (f.invalidAccepted).and (f.withdrawal),
     (f.invalidAccepted).and (f.validityIssue),
     (f.invalidAccepted).and (f.validityIssue),
     (f.invalidAccepted).and ((f.propertyIssue).or (f.childIssue)),
     (f.invalidAccepted).and (((f.propertyIssue).or (f.childIssue)).and (f.agreement)),
     (f.invalidAccepted).and (((f.propertyIssue).or (f.childIssue)).and ((f.agreement).not)),
     (f.divorceAccepted).and (f.invalidFound),
     (f.divorceAccepted).and (f.invalidFound),
     (f.sameMarriage).and ((f.divorceAccepted).and ((f.invalidAccepted).and ((f.invalidJudgmentMade).not)))⟩⟩

theorem components_established (f : Facts) :
    ((procedure.expected f).partyEligibility = .established ↔ (f.registered = .established ∧ (f.bigamy = .established ∨ f.underage = .established ∨ f.kinGround = .established) ∧ f.party = .established)) ∧
    ((procedure.expected f).interestedEligibility = .established ↔ (f.registered = .established ∧ ((f.bigamy = .established ∧ (f.closeParty = .established ∨ f.grassroots = .established)) ∨ (f.underage = .established ∧ f.closeUnderage = .established) ∨ (f.kinGround = .established ∧ f.closeParty = .established)))) ∧
    ((procedure.expected f).refuseWithdrawal = .established ↔ (f.invalidAccepted = .established ∧ f.withdrawal = .established)) ∧
    ((procedure.expected f).noValidityMediation = .established ↔ (f.invalidAccepted = .established ∧ f.validityIssue = .established)) ∧
    ((procedure.expected f).validityJudgment = .established ↔ (f.invalidAccepted = .established ∧ f.validityIssue = .established)) ∧
    ((procedure.expected f).ancillaryMayMediate = .established ↔ (f.invalidAccepted = .established ∧ (f.propertyIssue = .established ∨ f.childIssue = .established))) ∧
    ((procedure.expected f).separateMediationDocument = .established ↔ (f.invalidAccepted = .established ∧ (f.propertyIssue = .established ∨ f.childIssue = .established) ∧ f.agreement = .established)) ∧
    ((procedure.expected f).jointJudgment = .established ↔ (f.invalidAccepted = .established ∧ (f.propertyIssue = .established ∨ f.childIssue = .established) ∧ f.agreement = .negated)) ∧
    ((procedure.expected f).notifyInvalidity = .established ↔ (f.divorceAccepted = .established ∧ f.invalidFound = .established)) ∧
    ((procedure.expected f).invalidityJudgment = .established ↔ (f.divorceAccepted = .established ∧ f.invalidFound = .established)) ∧
    ((procedure.expected f).waitForJudgment = .established ↔ (f.sameMarriage = .established ∧ f.divorceAccepted = .established ∧ f.invalidAccepted = .established ∧ f.invalidJudgmentMade = .negated)) := by
  simp only [procedure, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff, iff_self, true_and]

theorem components_negated (f : Facts) :
    ((procedure.expected f).partyEligibility = .negated ↔ (f.registered = .negated ∨ (f.bigamy = .negated ∧ f.underage = .negated ∧ f.kinGround = .negated) ∨ f.party = .negated)) ∧
    ((procedure.expected f).interestedEligibility = .negated ↔ (f.registered = .negated ∨ ((f.bigamy = .negated ∨ (f.closeParty = .negated ∧ f.grassroots = .negated)) ∧ (f.underage = .negated ∨ f.closeUnderage = .negated) ∧ (f.kinGround = .negated ∨ f.closeParty = .negated)))) ∧
    ((procedure.expected f).refuseWithdrawal = .negated ↔ (f.invalidAccepted = .negated ∨ f.withdrawal = .negated)) ∧
    ((procedure.expected f).noValidityMediation = .negated ↔ (f.invalidAccepted = .negated ∨ f.validityIssue = .negated)) ∧
    ((procedure.expected f).validityJudgment = .negated ↔ (f.invalidAccepted = .negated ∨ f.validityIssue = .negated)) ∧
    ((procedure.expected f).ancillaryMayMediate = .negated ↔ (f.invalidAccepted = .negated ∨ (f.propertyIssue = .negated ∧ f.childIssue = .negated))) ∧
    ((procedure.expected f).separateMediationDocument = .negated ↔ (f.invalidAccepted = .negated ∨ (f.propertyIssue = .negated ∧ f.childIssue = .negated) ∨ f.agreement = .negated)) ∧
    ((procedure.expected f).jointJudgment = .negated ↔ (f.invalidAccepted = .negated ∨ (f.propertyIssue = .negated ∧ f.childIssue = .negated) ∨ f.agreement = .established)) ∧
    ((procedure.expected f).notifyInvalidity = .negated ↔ (f.divorceAccepted = .negated ∨ f.invalidFound = .negated)) ∧
    ((procedure.expected f).invalidityJudgment = .negated ↔ (f.divorceAccepted = .negated ∨ f.invalidFound = .negated)) ∧
    ((procedure.expected f).waitForJudgment = .negated ↔ (f.sameMarriage = .negated ∨ f.divorceAccepted = .negated ∨ f.invalidAccepted = .negated ∨ f.invalidJudgmentMade = .established)) := by
  simp only [procedure, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff, iff_self, true_and]

theorem components_undetermined (f : Facts) :
    ((procedure.expected f).partyEligibility = .undetermined ↔ (procedure.expected f).partyEligibility ≠ .established ∧ (procedure.expected f).partyEligibility ≠ .negated) ∧
    ((procedure.expected f).interestedEligibility = .undetermined ↔ (procedure.expected f).interestedEligibility ≠ .established ∧ (procedure.expected f).interestedEligibility ≠ .negated) ∧
    ((procedure.expected f).refuseWithdrawal = .undetermined ↔ (procedure.expected f).refuseWithdrawal ≠ .established ∧ (procedure.expected f).refuseWithdrawal ≠ .negated) ∧
    ((procedure.expected f).noValidityMediation = .undetermined ↔ (procedure.expected f).noValidityMediation ≠ .established ∧ (procedure.expected f).noValidityMediation ≠ .negated) ∧
    ((procedure.expected f).validityJudgment = .undetermined ↔ (procedure.expected f).validityJudgment ≠ .established ∧ (procedure.expected f).validityJudgment ≠ .negated) ∧
    ((procedure.expected f).ancillaryMayMediate = .undetermined ↔ (procedure.expected f).ancillaryMayMediate ≠ .established ∧ (procedure.expected f).ancillaryMayMediate ≠ .negated) ∧
    ((procedure.expected f).separateMediationDocument = .undetermined ↔ (procedure.expected f).separateMediationDocument ≠ .established ∧ (procedure.expected f).separateMediationDocument ≠ .negated) ∧
    ((procedure.expected f).jointJudgment = .undetermined ↔ (procedure.expected f).jointJudgment ≠ .established ∧ (procedure.expected f).jointJudgment ≠ .negated) ∧
    ((procedure.expected f).notifyInvalidity = .undetermined ↔ (procedure.expected f).notifyInvalidity ≠ .established ∧ (procedure.expected f).notifyInvalidity ≠ .negated) ∧
    ((procedure.expected f).invalidityJudgment = .undetermined ↔ (procedure.expected f).invalidityJudgment ≠ .established ∧ (procedure.expected f).invalidityJudgment ≠ .negated) ∧
    ((procedure.expected f).waitForJudgment = .undetermined ↔ (procedure.expected f).waitForJudgment ≠ .established ∧ (procedure.expected f).waitForJudgment ≠ .negated) := by
  have state (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨state _, state _, state _, state _, state _, state _, state _, state _, state _, state _, state _⟩



theorem source_paths :
    procedure.reading.source.provision.law = .registered Generated.CivilCodeFamilyInterp1.sec_9.lawId ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamilyInterp1.sec_9 [1]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamilyInterp1.sec_9 [1,1]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamilyInterp1.sec_9 [1,2]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamilyInterp1.sec_9 [1,3]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamilyInterp1.sec_11 [1]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamilyInterp1.sec_11 [2]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamilyInterp1.sec_11 [3]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamilyInterp1.sec_12 [1]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.CivilCodeFamilyInterp1.sec_13 [1]).isSome := by decide

theorem source_pins :
    procedure.reading.source.provision = ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 9, "1"⟩ ∧
    procedure.reading.source.quotation = "有权依据民法典第一千零五十一条规定向人民法院就已办理结婚登记的婚姻请求确认婚姻无效的主体，包括婚姻当事人及利害关系人。其中，利害关系人包括：" ∧
    (procedure.reading.supporting.map fun x => x.source.provision) = [
      ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 9, "1.1"⟩,
      ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 9, "1.2"⟩,
      ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 9, "1.3"⟩,
      ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 11, "1"⟩,
      ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 11, "2"⟩,
      ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 11, "3"⟩,
      ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 12, "1"⟩,
      ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 13, "1"⟩] := by exact ⟨rfl, rfl, rfl⟩

theorem source_quotations :
    (procedure.reading.supporting.map fun x => x.source.quotation) = ["（一）以重婚为由的，为当事人的近亲属及基层组织；", "（二）以未到法定婚龄为由的，为未到法定婚龄者的近亲属；", "（三）以有禁止结婚的亲属关系为由的，为当事人的近亲属。", "人民法院受理请求确认婚姻无效案件后，原告申请撤诉的，不予准许。", "对婚姻效力的审理不适用调解，应当依法作出判决。", "涉及财产分割和子女抚养的，可以调解。调解达成协议的，另行制作调解书；未达成调解协议的，应当一并作出判决。", "人民法院受理离婚案件后，经审理确属无效婚姻的，应当将婚姻无效的情形告知当事人，并依法作出确认婚姻无效的判决。", "人民法院就同一婚姻关系分别受理了离婚和请求确认婚姻无效案件的，对于离婚案件的审理，应当待请求确认婚姻无效案件作出判决后进行。"] := by rfl

theorem source_mismatch :
    procedure.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    procedure.reading.source.provision.edition ≠ "2021-01-01" ∧
    procedure.reading.source.provision.article ≠ .ordinary 10 ∧
    procedure.reading.source.provision.paragraph ≠ "2" := by decide

/-- 同时存在基层组织身份与身份效力不适用调解。 -/
theorem grassroots_bigamy (f : Facts) (hr : f.registered = .established)
    (hb : f.bigamy = .established) (hg : f.grassroots = .established) :
    (procedure.expected f).interestedEligibility = .established := by
  have h := (components_established f).2.1
  exact h.mpr ⟨hr, Or.inl ⟨hb, Or.inr hg⟩⟩

theorem underage_other_close (f : Facts) (hr : f.registered = .established)
    (hb : f.bigamy = .negated) (hu : f.underage = .established)
    (hk : f.kinGround = .negated) (hc : f.closeUnderage = .undetermined)
    (_other : f.closeParty = .established) :
    (procedure.expected f).interestedEligibility = .undetermined := by
  simp [procedure, hr, hb, hu, hk, hc, FactStatus.and, FactStatus.or]

theorem mediation_agreement (f : Facts) (ha : f.invalidAccepted = .established)
    (hv : f.validityIssue = .established) (hp : f.propertyIssue = .established)
    (hg : f.agreement = .established) :
    (procedure.expected f).noValidityMediation = .established ∧
    (procedure.expected f).ancillaryMayMediate = .established ∧
    (procedure.expected f).separateMediationDocument = .established ∧
    (procedure.expected f).jointJudgment = .negated := by
  simp [procedure, ha, hv, hp, hg, FactStatus.and, FactStatus.or, FactStatus.not]

theorem uncertain_judgment (f : Facts) (hs : f.sameMarriage = .established)
    (hd : f.divorceAccepted = .established) (hi : f.invalidAccepted = .established)
    (hj : f.invalidJudgmentMade = .undetermined) :
    (procedure.expected f).waitForJudgment = .undetermined := by
  simp [procedure, hs, hd, hi, hj, FactStatus.and, FactStatus.not]

theorem judgment_made (f : Facts) (hs : f.sameMarriage = .established)
    (hd : f.divorceAccepted = .established) (hi : f.invalidAccepted = .established)
    (hj : f.invalidJudgmentMade = .established) :
    (procedure.expected f).waitForJudgment = .negated := by
  simp [procedure, hs, hd, hi, hj, FactStatus.and, FactStatus.not]

theorem divorce_confirm_without_second_case (f : Facts)
    (hd : f.divorceAccepted = .established) (hf : f.invalidFound = .established) :
    (procedure.expected f).notifyInvalidity = .established ∧
    (procedure.expected f).invalidityJudgment = .established := by
  simp [procedure, hd, hf, FactStatus.and]

end CnLaw.Semantics.Family.MarriageInvalidityProcedure
