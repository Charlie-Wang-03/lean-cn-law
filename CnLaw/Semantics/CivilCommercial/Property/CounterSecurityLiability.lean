import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Property.InvalidSecurityLiability

namespace CnLaw.Semantics.SecurityGuarantee.CounterSecurity
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  originalInvalid : FactStatus
  paidCompensation : FactStatus
  accordingToAgreement : FactStatus
  paidFen : Option Nat
  requestedFen : Option Nat
  counterInvalid : FactStatus
  soleInvalidityGround : FactStatus
  deriving Repr

@[legal_auxiliary "同一笔赔偿的金额边界，未知金额保持待核"] def within (paid requested : Option Nat) : FactStatus :=
  match paid, requested with
  | some a, some r => if r ≤ a then .established else .negated
  | _, _ => .undetermined

/-- 第十九条第二款是原三项判断的关联条款，也是无效反担保转介的直接依据。 -/
@[legal_source] def referralText : LawSource.SourceText where
  provision := ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 19, "2"⟩
  quotation := "反担保合同无效的，依照本解释第十七条的有关规定处理。当事人仅以担保合同无效为由主张反担保合同无效的，人民法院不予支持。"

@[legal_model] def rule : LegalModel (Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 19, "1"⟩
                 quotation := "担保合同无效，承担了赔偿责任的担保人按照反担保合同的约定，在其承担赔偿责任的范围内请求反担保人承担担保责任的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "依次判断约定责任请求、无效反担保转介、特定无效理由的不予支持。"
     scopeNote := "第一项以反担保有效为审慎前提；效力不明待核，无效另看第二项，不作最终裁判。"
     supporting := [
       { source := referralText, role := .relatedProvision
         scopeNote := "两句分别规定转介和特定理由不予支持。" },
       { source := { provision := ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 17, "1"⟩
                     quotation := "主合同有效而第三人提供的担保合同无效，人民法院应当区分不同情形确定担保人的赔偿责任：（一）债权人与担保人均有过错的，担保人承担的赔偿责任不应超过债务人不能清偿部分的二分之一；（二）担保人有过错而债权人无过错的，担保人对债务人不能清偿的部分承担赔偿责任；（三）债权人有过错而担保人无过错的，担保人不承担赔偿责任。" }, role := .relatedProvision
         scopeNote := "反担保关系中的过错及不能清偿部分须独立认定。" },
       { source := { provision := ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 17, "2"⟩
                     quotation := "主合同无效导致第三人提供的担保合同无效，担保人无过错的，不承担赔偿责任；担保人有过错的，其承担的赔偿责任不应超过债务人不能清偿部分的三分之一。" }, role := .relatedProvision
         scopeNote := "不能以原层事实代替反担保关系的事实。" }]
     externalFacts := ["合同效力、实际承担赔偿、约定、金额及主张理由由外部认定。"] },
   fun f => (f.originalInvalid.and (f.paidCompensation.and (f.accordingToAgreement.and
     (f.counterInvalid.not.and (within f.paidFen f.requestedFen)))),
     f.counterInvalid, f.originalInvalid.and f.soleInvalidityGround)⟩

theorem established_spec (f : Facts) :
    ((rule.expected f).1 = .established ↔ f.originalInvalid = .established ∧
      f.paidCompensation = .established ∧ f.accordingToAgreement = .established ∧
      f.counterInvalid = .negated ∧ within f.paidFen f.requestedFen = .established) ∧
    ((rule.expected f).2.1 = .established ↔ f.counterInvalid = .established) ∧
    ((rule.expected f).2.2 = .established ↔ f.originalInvalid = .established ∧
      f.soleInvalidityGround = .established) := by
  simp only [rule, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, iff_self, true_and]

theorem negated_spec (f : Facts) :
    ((rule.expected f).1 = .negated ↔ f.originalInvalid = .negated ∨
      f.paidCompensation = .negated ∨ f.accordingToAgreement = .negated ∨
      f.counterInvalid = .established ∨ within f.paidFen f.requestedFen = .negated) ∧
    ((rule.expected f).2.1 = .negated ↔ f.counterInvalid = .negated) ∧
    ((rule.expected f).2.2 = .negated ↔ f.originalInvalid = .negated ∨
      f.soleInvalidityGround = .negated) := by
  simp only [rule, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, iff_self, true_and]

theorem pending_spec (f : Facts) :
    ((rule.expected f).1 = .undetermined ↔ (rule.expected f).1 ≠ .established ∧ (rule.expected f).1 ≠ .negated) ∧
    ((rule.expected f).2.1 = .undetermined ↔ (rule.expected f).2.1 ≠ .established ∧ (rule.expected f).2.1 ≠ .negated) ∧
    ((rule.expected f).2.2 = .undetermined ↔ (rule.expected f).2.2 ≠ .established ∧ (rule.expected f).2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨h _, h _, h _⟩

theorem within_some (a r : Nat) :
    (within (some a) (some r) = .established ↔ r ≤ a) ∧
    ((rule.expected ⟨.established, .established, .established,
      some a, some r, .negated, .undetermined⟩).1 = .established ↔ r ≤ a) := by
  by_cases h : r ≤ a <;> simp [rule, within, FactStatus.and, FactStatus.not, h]

theorem outside_some (a r : Nat) :
    (within (some a) (some r) = .negated ↔ a < r) ∧
    ((rule.expected ⟨.established, .established, .established,
      some a, some r, .negated, .undetermined⟩).1 = .negated ↔ a < r) := by
  by_cases h : r ≤ a <;> simp [rule, within, FactStatus.and, FactStatus.not, h] <;> omega

example : rule.expected ⟨.established, .established, .established,
    some 9000, some 6000, .negated, .established⟩ = (.established, .negated, .established) := by decide
example : rule.expected ⟨.established, .established, .established,
    some 9000, some 10000, .negated, .negated⟩ = (.negated, .negated, .negated) := by decide
example : rule.expected ⟨.established, .established, .established,
    some 9000, some 6000, .undetermined, .established⟩ = (.undetermined, .undetermined, .established) := by decide
example : rule.expected ⟨.established, .established, .established,
    some 9000, some 6000, .established, .negated⟩ = (.negated, .established, .negated) := by decide
theorem source_identity :
    rule.reading.source.provision.law = .registered "civil_code_security_interp" ∧
    rule.reading.source.provision.edition = "2020-12-25" ∧
    rule.reading.source.provision.article = .ordinary 19 ∧
    rule.reading.source.provision.paragraph = "1" := by decide


/-- 第一项待核的完整输入条件；不以结论本身作为前提。 -/
theorem request_pending_inputs (f : Facts) :
    (rule.expected f).1 = .undetermined ↔
      ¬ (f.originalInvalid = .established ∧ f.paidCompensation = .established ∧
        f.accordingToAgreement = .established ∧ f.counterInvalid = .negated ∧
        within f.paidFen f.requestedFen = .established) ∧
      ¬ (f.originalInvalid = .negated ∨ f.paidCompensation = .negated ∨
        f.accordingToAgreement = .negated ∨ f.counterInvalid = .established ∨
        within f.paidFen f.requestedFen = .negated) := by
  rw [(pending_spec f).1]
  simp only [ne_eq, (established_spec f).1, (negated_spec f).1]

/-- 金额缺失时，其他要件均成立仍待核；对任意已知金额成立。 -/
theorem missing_amount_pending (a r : Option Nat) (h : a = none ∨ r = none) :
    (rule.expected ⟨.established, .established, .established,
      a, r, .negated, .undetermined⟩).1 = .undetermined := by
  cases a <;> cases r <;> simp_all [rule, within, FactStatus.and, FactStatus.not]

/-- 逐条绑定辅助法源的法律、版本、条号及款号，保留次序。 -/
theorem supporting_source_identities :
    rule.reading.supporting.map (fun s =>
      (s.source.provision.law, s.source.provision.edition,
       s.source.provision.article, s.source.provision.paragraph)) =
    [(.registered "civil_code_security_interp", "2020-12-25", .ordinary 19, "2"),
     (.registered "civil_code_security_interp", "2020-12-25", .ordinary 17, "1"),
     (.registered "civil_code_security_interp", "2020-12-25", .ordinary 17, "2")] := by decide

/-- 仅录反担保关系的事实。主合同指反担保所保关系中经独立认定的主合同。
不能清偿额也在该关系中认定，与原担保的已赔偿额、请求额分开。 -/
@[legal_model] structure CounterFacts where
  thirdParty : FactStatus
  principalValid : FactStatus
  invalidPrincipalCausedInvalidity : FactStatus
  creditorFault : FactStatus
  counterProviderFault : FactStatus
  unableFen : Option Nat
  deriving Repr

/-- 依第十九条第二款转介，在已核定的第三人反担保关系中选择第十七条分支。
主合同无效本身不足以进入第二款，须确认它导致反担保合同无效。 -/
@[legal_model] def counterBasis : LegalModel (Facts → CounterFacts → Option LiabilityBasis) :=
  ⟨{ source := referralText
     methods := [.literal, .systematic]
     conclusion := "沿用反担保合同无效的转介判断，另核反担保所涉主合同、因果关系及相关过错。"
     scopeNote := "只选择第十七条明列的第三人担保情形。不选分支不等于免除责任。"
     supporting := [⟨rule.reading.source, .relatedProvision, "保留第一款按约请求的独立判断。"⟩] ++
       rule.reading.supporting.drop 1
     assumptions := ["沿用第二款按反担保无效转介的读法，不要求先满足第一款。",
       "主合同有效与其无效导致反担保无效两项同时记为成立时，留待复核。"]
     externalFacts := ["独立认定反担保所保关系、第三人身份、主合同效力及其与反担保无效的因果关系。",
       "反担保关系中的债权人、反担保人的过错和债务人不能清偿的部分分别核实。"] },
   fun f c =>
     if (rule.expected f).2.1 = .established ∧ c.thirdParty = .established then
       if c.principalValid = .established ∧ c.invalidPrincipalCausedInvalidity ≠ .established then
         match c.creditorFault, c.counterProviderFault with
         | .established, .established => some .mainValidBothFault
         | .negated, .established => some .mainValidGuarantorFault
         | .established, .negated => some .mainValidCreditorFault
         | _, _ => none
       else if c.principalValid = .negated ∧ c.invalidPrincipalCausedInvalidity = .established then
         match c.counterProviderFault with
         | .negated => some .mainInvalidNoFault
         | .established => some .mainInvalidGuarantorFault
         | .undetermined => none
       else none
     else none⟩

@[legal_model] structure CounterResult where
  article19 : FactStatus × FactStatus × FactStatus
  basis : Option LiabilityBasis
  ceilingFen : Option Nat
  deriving Repr, DecidableEq

/-- 两个不承担赔偿责任的分支无需等待金额。其余三项按独立查明的不能清偿额计算整分上限。 -/
@[legal_model] def counterInquiry : LegalModel (Facts → CounterFacts → CounterResult) :=
  ⟨{ counterBasis.reading with
     conclusion := "保留第十九条三项结果，并给出反担保人适用的第十七条分支及可确定的整分赔偿上限。"
     scopeNote := "只计算上限，不认定实付金额。无数值时须结合转介、分支和未明事实复核。" },
   fun f c =>
     let selected := counterBasis.expected f c
     let amount := match selected, c.unableFen with
       | some b, some u => some (capFen b u)
       | some .mainValidCreditorFault, none | some .mainInvalidNoFault, none => some 0
       | _, _ => none
     { article19 := rule.expected f
       basis := selected
       ceilingFen := amount }⟩

/-- 原模型恰有一份第十九条第二款的关联原文，分支选择与上限计算共用该款。 -/
theorem counter_referral_text :
    rule.supportingSource? ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 19, "2"⟩ =
      some referralText ∧
    counterBasis.reading.source = referralText ∧ counterInquiry.reading.source = referralText := by
  exact ⟨rfl, rfl, rfl⟩

theorem counter_sources :
    counterInquiry.provision =
      ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 19, "2"⟩ ∧
    counterInquiry.supporting.map (·.provision) =
      [rule.provision,
       ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 17, "1"⟩,
       ⟨.registered "civil_code_security_interp", "2020-12-25", .ordinary 17, "2"⟩] := by
  exact ⟨rfl, rfl⟩

/-- 原输出三态均保留。转介被否定或仍待核时，不能以零元填补。 -/
theorem counter_referral (f : Facts) (c : CounterFacts) :
    let q := counterInquiry.expected f c
    q.article19 = rule.expected f ∧ q.article19.2.1 = f.counterInvalid ∧
    (f.counterInvalid ≠ .established → q.basis = none ∧ q.ceilingFen = none) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  cases hu : c.unableFen <;> simp [counterInquiry, counterBasis, rule, h, hu]

/-- 直接从反担保关系中的事实刻画五个分支及未能选择分支的情形。 -/
theorem counter_branch_conditions (f : Facts) (c : CounterFacts) :
    let b := (counterInquiry.expected f c).basis
    let referred := f.counterInvalid = .established ∧ c.thirdParty = .established
    let valid := c.principalValid = .established ∧ c.invalidPrincipalCausedInvalidity ≠ .established
    let caused := c.principalValid = .negated ∧ c.invalidPrincipalCausedInvalidity = .established
    let both := referred ∧ valid ∧ c.creditorFault = .established ∧ c.counterProviderFault = .established
    let provider := referred ∧ valid ∧ c.creditorFault = .negated ∧ c.counterProviderFault = .established
    let creditor := referred ∧ valid ∧ c.creditorFault = .established ∧ c.counterProviderFault = .negated
    let noFault := referred ∧ caused ∧ c.counterProviderFault = .negated
    let fault := referred ∧ caused ∧ c.counterProviderFault = .established
    (b = some .mainValidBothFault ↔ both) ∧
    (b = some .mainValidGuarantorFault ↔ provider) ∧
    (b = some .mainValidCreditorFault ↔ creditor) ∧
    (b = some .mainInvalidNoFault ↔ noFault) ∧
    (b = some .mainInvalidGuarantorFault ↔ fault) ∧
    (b = none ↔ ¬ (both ∨ provider ∨ creditor ∨ noFault ∨ fault)) := by
  simp only [counterInquiry, counterBasis, rule]
  by_cases gate : f.counterInvalid = .established ∧ c.thirdParty = .established
  · by_cases valid : c.principalValid = .established ∧ c.invalidPrincipalCausedInvalidity ≠ .established
    · cases c.creditorFault <;> cases c.counterProviderFault <;> simp [gate, valid]
    · by_cases caused : c.principalValid = .negated ∧ c.invalidPrincipalCausedInvalidity = .established
      · cases c.counterProviderFault <;> simp [gate, caused]
      · simp [gate, valid, caused]
  · simp [gate]

/-- 缺金额与零上限不同。每项数值直接以该层不能清偿额和法定分数刻画。 -/
theorem counter_ceiling_conditions (f : Facts) (c : CounterFacts) (n : Nat) :
    let q := counterInquiry.expected f c
    let b := counterBasis.expected f c
    (q.ceilingFen = none ↔ b = none ∨
      (c.unableFen = none ∧ b ≠ some .mainValidCreditorFault ∧ b ≠ some .mainInvalidNoFault)) ∧
    (q.ceilingFen = some n ↔
      (b = some .mainValidBothFault ∧ ∃ u, c.unableFen = some u ∧ u / 2 = n) ∨
      (b = some .mainValidGuarantorFault ∧ c.unableFen = some n) ∨
      ((b = some .mainValidCreditorFault ∨ b = some .mainInvalidNoFault) ∧ 0 = n) ∨
      (b = some .mainInvalidGuarantorFault ∧ ∃ u, c.unableFen = some u ∧ u / 3 = n)) := by
  simp only [counterInquiry]
  cases counterBasis.expected f c with
  | none => cases c.unableFen <;> simp
  | some b => cases b <;> cases c.unableFen <;> simp [capFen]

/-- 已知不能清偿额时逐项复用原五分支计算，所得整分上限不超过该额。 -/
theorem counter_known_amount (f : Facts) (c : CounterFacts) (u : Nat) (hu : c.unableFen = some u) :
    let q := counterInquiry.expected f c
    q.ceilingFen = (counterBasis.expected f c).map (fun b => capFen b u) ∧
    ∀ n, q.ceilingFen = some n → n ≤ u := by
  simp only [counterInquiry, hu]
  cases counterBasis.expected f c with
  | none => simp
  | some b => simp [cap_le_unable]

/-- 固定反担保关系的事实及反担保无效状态，原担保的效力、已赔额、约定请求等均不改变上限。 -/
theorem counter_independent (f g : Facts) (c : CounterFacts) (h : f.counterInvalid = g.counterInvalid) :
    let x := counterInquiry.expected f c
    let y := counterInquiry.expected g c
    x.basis = y.basis ∧ x.ceilingFen = y.ceilingFen := by
  rcases f with ⟨_, _, _, _, _, x, _⟩
  rcases g with ⟨_, _, _, _, _, y, _⟩
  change x = y at h
  subst y
  exact ⟨rfl, rfl⟩

/-- 原担保已赔九千分、按约请求六千分。反担保关系另查明不能清偿七千零一分。 -/
theorem counter_examples :
    let f : Facts := ⟨.established, .established, .established, some 9000,
      some 6000, .established, .negated⟩
    let c : CounterFacts := ⟨.established, .established, .negated,
      .established, .established, some 7001⟩
    let caused := { c with principalValid := .negated, invalidPrincipalCausedInvalidity := .established }
    (counterInquiry.expected f c).ceilingFen = some 3500 ∧
    (counterInquiry.expected f { c with creditorFault := .negated }).ceilingFen = some 7001 ∧
    (counterInquiry.expected f { c with counterProviderFault := .negated, unableFen := none }).ceilingFen = some 0 ∧
    (counterInquiry.expected f { caused with counterProviderFault := .negated, unableFen := none }).ceilingFen = some 0 ∧
    (counterInquiry.expected f { caused with creditorFault := .undetermined }).ceilingFen = some 2333 ∧
    (counterInquiry.expected f { caused with invalidPrincipalCausedInvalidity := .undetermined }).basis = none ∧
    (counterInquiry.expected f { c with creditorFault := .undetermined }).basis = none ∧
    (counterInquiry.expected f { c with unableFen := none }).ceilingFen = none ∧
    (counterInquiry.expected f { c with unableFen := some 1 }).ceilingFen = some 0 ∧
    (counterInquiry.expected f { caused with unableFen := some 2 }).ceilingFen = some 0 ∧
    (counterInquiry.expected f { caused with unableFen := some 3 }).ceilingFen = some 1 ∧
    (counterInquiry.expected { f with counterInvalid := .undetermined } c).ceilingFen = none := by
  decide

end CnLaw.Semantics.SecurityGuarantee.CounterSecurity
