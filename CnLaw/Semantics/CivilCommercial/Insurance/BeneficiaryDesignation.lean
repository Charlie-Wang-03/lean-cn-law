import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Insurance.PersonalInsuranceContracts

/-! 保险法解释（三）第九条第二款第（二）、（三）项：身份认定时点与未指定。
法释〔2015〕21号，经法释〔2020〕18号修正，2021-01-01施行。未登记独立法源。
身份匹配、事故、合同成立、争议和另行约定均为外部事实；其他法定归属原因独立输入。
适用指定及主体由外部审定，包括指定、变更及对保险人的效力；三态均不由模型认定。
关系匹配列表是外部身份事实，不自动认定实体资格、最终受益权或支付。 -/
namespace CnLaw.Semantics.CivilCommercial.Insurance.BeneficiaryDesignation
open CnLaw CnLaw.LegalModel CnLaw.Organization
open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.PersonalInsuranceContracts

@[legal_auxiliary "合同中的约定形式和范围外情况"]
inductive Form where
  | identityOnly | nameAndIdentity | other | unknown
  deriving DecidableEq, Repr

@[legal_auxiliary "选择身份关系时点或保留待核"]
inductive Selection where
  | formation | accident | undesignated | outside | pending
  deriving DecidableEq, Repr

@[legal_model] structure Facts where
  dispute : FactStatus
  otherAgreement : FactStatus
  formed : FactStatus
  accidentOccurred : FactStatus
  samePerson : FactStatus
  formationPerson : Option (List Nat)
  accidentPerson : Option (List Nat)
  form : Form
  relationChanged : FactStatus
  insuredDied : FactStatus
  beneficiaryPredeceased : FactStatus
  sameEventUncertainOrder : FactStatus
  forfeitedOrWaived : FactStatus
  otherEligible : FactStatus
  otherDesignations : FactStatus -- 同一保险金范围内是否还有其他有效指定；与其他人是否仍有受益权不同
  applicableDesignation : FactStatus -- 本次评价中适用的有效指定及有关主体已审定；否定或待核均不推定替代指定
  deriving DecidableEq, Repr

@[legal_model] structure Outcome where
  selection : Selection
  identifiedPerson : Option (List Nat)
  estatePayment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def designation : LegalModel (Facts → Selection) :=
  LegalModel.literal
    ⟨⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 9, "2.2"⟩,
      "（二）受益人仅约定为身份关系的，投保人与被保险人为同一主体时，根据保险事故发生时与被保险人的身份关系确定受益人；投保人与被保险人为不同主体时，根据保险合同成立时与被保险人的身份关系确定受益人；"⟩
    "对受益人约定有争议且无合同外另行约定时，仅按身份约定的依主体是否相同选择认定时点；姓名与身份均约定且事故时身份变化的认定未指定。"
    "仅处理已审定适用的指定及有关主体；指定、变更、对抗效力、主体资格和身份关系由外部判断。"
    (fun f =>
      if f.dispute = .negated ∨ f.otherAgreement = .established then .outside
      else if f.dispute ≠ .established ∨ f.otherAgreement ≠ .negated ∨
          f.formed ≠ .established ∨ f.accidentOccurred ≠ .established ∨
          f.applicableDesignation ≠ .established then .pending
      else match f.form with
      | .identityOnly => match f.samePerson with
        | .established => .accident
        | .negated => .formation
        | .undetermined => .pending
      | .nameAndIdentity => match f.relationChanged with
        | .established => .undesignated
        | .negated => .outside
        | .undetermined => .pending
      | .other => .outside
      | .unknown => .pending)
    (supporting := [.related
      ⟨⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 9, "2.3"⟩,
        "（三）约定的受益人包括姓名和身份关系，保险事故发生时身份关系发生变化的，认定为未指定受益人。"⟩
      "姓名和身份兼有且发生变化"])
    (externalFacts := ["争议、另行约定、合同成立、事故发生、适用指定及有关主体、主体同一性及身份关系变化"])

@[legal_model] def combined : LegalModel (Facts → Outcome) :=
  LegalModel.literal
    ⟨⟨.pending "insurance_interpretation_iii" "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）", "2021-01-01", .ordinary 9, "2.3"⟩,
      "（三）约定的受益人包括姓名和身份关系，保险事故发生时身份关系发生变化的，认定为未指定受益人。"⟩
    "单项认定未指定且同一保险金范围内不存在其他有效指定时，才接入第四十二条第一款第一项；其他遗产原因独立计算。"
    "不判断多受益人份额；其他指定存在或待核时不据此单项认定整笔归遗产。"
    (fun f =>
      let s := designation.expected f
      let noBeneficiary := if s = .undesignated ∧ f.otherDesignations = .negated then FactStatus.established else FactStatus.undetermined
      let a : Art42Facts := ⟨f.insuredDied, noBeneficiary, f.beneficiaryPredeceased,
        f.sameEventUncertainOrder, f.forfeitedOrWaived, f.otherEligible⟩
      ⟨s, (match s with | .formation => f.formationPerson | .accident => f.accidentPerson | _ => none),
        (art42EstateReversionAndSimultaneousDeath.expected a).paidAsInsuredEstate⟩)
    (supporting := [.related
      (.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 42) "1.1"
        "（一）没有指定受益人，或者受益人指定不明无法确定的；")
      "保险法第四十二条第一款第一项"])


@[legal_auxiliary "默认规则适用的已核事实"]
def Ready (f : Facts) : Prop :=
  f.dispute = .established ∧ f.otherAgreement = .negated ∧
  f.formed = .established ∧ f.accidentOccurred = .established ∧
  f.applicableDesignation = .established

 theorem selection_full_spec (f : Facts) :
    ((combined.expected f).selection = .accident ↔ Ready f ∧ f.form = .identityOnly ∧ f.samePerson = .established) ∧
    ((combined.expected f).selection = .formation ↔ Ready f ∧ f.form = .identityOnly ∧ f.samePerson = .negated) ∧
    ((combined.expected f).selection = .undesignated ↔ Ready f ∧ f.form = .nameAndIdentity ∧ f.relationChanged = .established) ∧
    ((combined.expected f).selection = .outside ↔
      f.dispute = .negated ∨ f.otherAgreement = .established ∨
      (Ready f ∧ (f.form = .other ∨ (f.form = .nameAndIdentity ∧ f.relationChanged = .negated)))) ∧
    ((combined.expected f).selection = .pending ↔
      f.dispute ≠ .negated ∧ f.otherAgreement ≠ .established ∧
      (¬ Ready f ∨ f.form = .unknown ∨ (f.form = .identityOnly ∧ f.samePerson = .undetermined) ∨
        (f.form = .nameAndIdentity ∧ f.relationChanged = .undetermined))) := by
  cases h1 : f.dispute <;> cases h2 : f.otherAgreement <;>
    simp [combined, designation, LegalModel.literal, Ready, h1, h2]
  all_goals cases h0 : f.applicableDesignation <;> cases h3 : f.formed <;> cases h4 : f.accidentOccurred <;>
    simp_all
  all_goals cases h5 : f.form <;> cases h6 : f.samePerson <;>
    cases h7 : f.relationChanged <;> simp_all


 theorem people_full_spec (f : Facts) (people : List Nat) :
    ((combined.expected f).identifiedPerson = some people ↔
      (Ready f ∧ f.form = .identityOnly ∧ f.samePerson = .established ∧ f.accidentPerson = some people) ∨
      (Ready f ∧ f.form = .identityOnly ∧ f.samePerson = .negated ∧ f.formationPerson = some people)) := by
  have hs := selection_full_spec f
  change (match designation.expected f with
    | .formation => f.formationPerson | .accident => f.accidentPerson | _ => none) = some people ↔ _
  have ha := hs.1
  have hb := hs.2.1
  change (designation.expected f = .accident ↔ _) at ha
  change (designation.expected f = .formation ↔ _) at hb
  cases h : designation.expected f <;> simp_all

 theorem people_missing_full_spec (f : Facts) :
    ((combined.expected f).identifiedPerson = none ↔
      (∀ people, ¬ ((Ready f ∧ f.form = .identityOnly ∧ f.samePerson = .established ∧ f.accidentPerson = some people) ∨
                    (Ready f ∧ f.form = .identityOnly ∧ f.samePerson = .negated ∧ f.formationPerson = some people)))) := by
  constructor
  · intro h people hp
    have := (people_full_spec f people).2 hp
    rw [h] at this
    contradiction
  · intro h
    cases hp : (combined.expected f).identifiedPerson with
    | none => rfl
    | some people => exact False.elim (h people ((people_full_spec f people).1 hp))

 theorem estate_full_spec (f : Facts) :
    ((combined.expected f).estatePayment = .established ↔
      f.insuredDied = .established ∧
      ((Ready f ∧ f.form = .nameAndIdentity ∧ f.relationChanged = .established ∧ f.otherDesignations = .negated) ∨
       ((f.beneficiaryPredeceased = .established ∨ f.sameEventUncertainOrder = .established) ∧ f.otherEligible = .negated) ∨
       (f.forfeitedOrWaived = .established ∧ f.otherEligible = .negated))) ∧
    ((combined.expected f).estatePayment = .negated ↔ f.insuredDied = .negated) ∧
    ((combined.expected f).estatePayment = .undetermined ↔
      f.insuredDied ≠ .negated ∧ ¬(f.insuredDied = .established ∧
      ((Ready f ∧ f.form = .nameAndIdentity ∧ f.relationChanged = .established ∧ f.otherDesignations = .negated) ∨
       ((f.beneficiaryPredeceased = .established ∨ f.sameEventUncertainOrder = .established) ∧ f.otherEligible = .negated) ∨
       (f.forfeitedOrWaived = .established ∧ f.otherEligible = .negated)))) := by
  have hu := (selection_full_spec f).2.2.1
  change (designation.expected f = .undesignated ↔ _) at hu
  have h := art42_estate_reversion_full_spec
    ⟨f.insuredDied, (if designation.expected f = .undesignated ∧ f.otherDesignations = .negated then .established else .undetermined),
      f.beneficiaryPredeceased, f.sameEventUncertainOrder, f.forfeitedOrWaived, f.otherEligible⟩
  have he : (combined.expected f).estatePayment = .established ↔
      f.insuredDied = .established ∧
      ((Ready f ∧ f.form = .nameAndIdentity ∧ f.relationChanged = .established ∧ f.otherDesignations = .negated) ∨
       ((f.beneficiaryPredeceased = .established ∨ f.sameEventUncertainOrder = .established) ∧ f.otherEligible = .negated) ∨
       (f.forfeitedOrWaived = .established ∧ f.otherEligible = .negated)) := by
    simpa [combined, LegalModel.literal, hu] using h.2.2.1
  have hn : (combined.expected f).estatePayment = .negated ↔ f.insuredDied = .negated := by
    by_cases hs : designation.expected f = .undesignated ∧ f.otherDesignations = .negated <;>
      simpa [combined, LegalModel.literal, hs] using h.2.2.2
  refine ⟨he, hn, ?_⟩
  cases hx : (combined.expected f).estatePayment <;> simp_all

 theorem combined_components (f : Facts) :
    (combined.expected f).selection = designation.expected f ∧
    (combined.expected f).identifiedPerson = (match designation.expected f with
      | .formation => f.formationPerson | .accident => f.accidentPerson | _ => none) ∧
    (combined.expected f).estatePayment =
      (art42EstateReversionAndSimultaneousDeath.expected
        ⟨f.insuredDied, (if designation.expected f = .undesignated ∧ f.otherDesignations = .negated then .established else .undetermined),
         f.beneficiaryPredeceased, f.sameEventUncertainOrder, f.forfeitedOrWaived, f.otherEligible⟩).paidAsInsuredEstate := by
  exact ⟨rfl, rfl, rfl⟩

/-- 所有公开分量共同确定组合结果；各分量另有全称充要规格。 -/
theorem outcome_ext_iff (f : Facts) (o : Outcome) :
    combined.expected f = o ↔
      (combined.expected f).selection = o.selection ∧
      (combined.expected f).identifiedPerson = o.identifiedPerson ∧
      (combined.expected f).estatePayment = o.estatePayment := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
  · intro h
    cases ho : combined.expected f
    cases o
    simp_all

 theorem identity_times (f : Facts) (hd : f.dispute = .established)
    (ha : f.otherAgreement = .negated) (hc : f.formed = .established)
    (he : f.accidentOccurred = .established) (hv : f.applicableDesignation = .established) (hf : f.form = .identityOnly) :
    (f.samePerson = .established → (combined.expected f).selection = .accident) ∧
    (f.samePerson = .negated → (combined.expected f).selection = .formation) ∧
    (f.samePerson = .undetermined → (combined.expected f).selection = .pending) := by
  simp [combined, designation, LegalModel.literal, hd, ha, hc, he, hv, hf]
  cases f.samePerson <;> simp_all

 theorem named_changed (f : Facts) (hd : f.dispute = .established)
    (ha : f.otherAgreement = .negated) (hc : f.formed = .established)
    (he : f.accidentOccurred = .established) (hv : f.applicableDesignation = .established) (hf : f.form = .nameAndIdentity)
    (hr : f.relationChanged = .established) (death : f.insuredDied = .established)
    (noOthers : f.otherDesignations = .negated) :
    (combined.expected f).selection = .undesignated ∧
    (combined.expected f).estatePayment = .established := by
  simp [combined, designation, LegalModel.literal, hd, ha, hc, he, hv, hf, hr, death, noOthers,
    art42EstateReversionAndSimultaneousDeath, CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.fsOr3,
    FactStatus.and, FactStatus.or]

 theorem outside_agreement (f : Facts) (h : f.otherAgreement = .established) :
    (combined.expected f).selection = .outside ∧ (combined.expected f).identifiedPerson = none := by
  simp [combined, designation, LegalModel.literal, h]

 theorem unresolved_agreement (f : Facts) (d : f.dispute = .established)
    (h : f.otherAgreement = .undetermined) :
    (combined.expected f).selection = .pending ∧ (combined.expected f).identifiedPerson = none := by
  simp [combined, designation, LegalModel.literal, d, h]

 theorem exact_sources :
    designation.reading.source.provision.law = .pending "insurance_interpretation_iii"
      "最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）" ∧
    designation.reading.source.provision.article = .ordinary 9 ∧
    designation.reading.source.provision.paragraph = "2.2" ∧
    designation.reading.source.provision.edition = "2021-01-01" ∧
    combined.reading.source.provision.law = designation.reading.source.provision.law ∧
    combined.reading.source.provision.article = .ordinary 9 ∧
    combined.reading.source.provision.paragraph = "2.3" ∧
    designation.supporting.map (·.provision) = [combined.provision] ∧
    combined.supporting.map (·.provision) =
      [⟨.registered "cn_03_010", "2015-04-24", .ordinary 42, "1.1"⟩] := by decide

example :
    let sample : Facts := ⟨.established, .negated, .established, .established,
      .established, some [1], some [2], .identityOnly, .established, .undetermined,
      .negated, .negated, .negated, .negated, .negated, .established⟩
    (combined.expected sample).identifiedPerson = some [2] ∧
    (combined.expected {sample with samePerson := .negated}).identifiedPerson = some [1] := by decide
example :
    let sample : Facts := ⟨.established, .negated, .established, .established,
      .established, some [1], some [2], .identityOnly, .established, .undetermined,
      .negated, .negated, .negated, .negated, .negated, .established⟩
    (combined.expected sample).selection = .accident ∧
    (combined.expected {sample with form := .nameAndIdentity}).selection = .undesignated ∧
    (combined.expected {sample with form := .nameAndIdentity}).estatePayment = .undetermined ∧
    (combined.expected {sample with form := .nameAndIdentity, insuredDied := .established}).estatePayment = .established := by decide
example :
    let sample : Facts := ⟨.established, .negated, .established, .established,
      .established, some [1], some [2], .identityOnly, .established, .undetermined,
      .negated, .negated, .negated, .negated, .negated, .established⟩
    (combined.expected {sample with otherAgreement := .undetermined}).selection = .pending ∧
    (combined.expected {sample with otherAgreement := .established}).selection = .outside ∧
    (combined.expected {sample with accidentOccurred := .undetermined}).selection = .pending := by decide

example :
    let sample : Facts := ⟨.established, .negated, .established, .established,
      .established, some [1], some [2], .identityOnly, .established, .undetermined,
      .negated, .negated, .negated, .negated, .negated, .established⟩
    (combined.expected {sample with accidentPerson := some [2, 3]}).identifiedPerson = some [2, 3] ∧
    (combined.expected {sample with accidentPerson := some []}).identifiedPerson = some [] ∧
    (combined.expected {sample with accidentPerson := none}).identifiedPerson = none := by decide


/-- 指定、变更或相关主体尚未确定时，不推出人选或该项未指定。 -/
theorem unresolved_applicability (f : Facts)
    (d : f.dispute ≠ .negated) (a : f.otherAgreement ≠ .established)
    (v : f.applicableDesignation ≠ .established) :
    (combined.expected f).selection = .pending ∧
    (combined.expected f).identifiedPerson = none := by
  simp [combined, designation, LegalModel.literal, d, a, v]

/-- 适用指定未定不妨碍另一独立遗产事由。 -/
theorem independent_estate (f : Facts) (death : f.insuredDied = .established)
    (prior : f.beneficiaryPredeceased = .established) (noOther : f.otherEligible = .negated) :
    (combined.expected f).estatePayment = .established := by
  exact (estate_full_spec f).1.mpr ⟨death, Or.inr (Or.inl ⟨Or.inl prior, noOther⟩)⟩

example :
    let f : Facts := ⟨.established, .negated, .established, .established,
      .established, some [1], some [2], .nameAndIdentity, .established, .established,
      .negated, .negated, .negated, .negated, .negated, .undetermined⟩
    (combined.expected f).selection = .pending ∧
    (combined.expected f).identifiedPerson = none ∧
    (combined.expected f).estatePayment = .undetermined ∧
    (combined.expected {f with applicableDesignation := .negated}).selection = .pending ∧
    (combined.expected {f with applicableDesignation := .established}).estatePayment = .established ∧
    (combined.expected {f with beneficiaryPredeceased := .established}).estatePayment = .established := by decide

example :
    let f : Facts := ⟨.established, .negated, .established, .established,
      .undetermined, some [1], some [2], .identityOnly, .established, .undetermined,
      .negated, .negated, .negated, .negated, .negated, .established⟩
    (combined.expected f).selection = .pending ∧
    (combined.expected f).identifiedPerson = none := by decide

end CnLaw.Semantics.CivilCommercial.Insurance.BeneficiaryDesignation
