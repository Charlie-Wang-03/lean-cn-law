import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-! 解释（三）2020年修正本第24、25条；适用版本须外部核定。 -/
namespace CnLaw.Semantics.CompanyLaw.BeneficialInvestment
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值合取的独立真值表"]
def joint (xs : List FactStatus) : FactStatus :=
  if .negated ∈ xs then .negated else if .undetermined ∈ xs then .undetermined else .established
@[legal_auxiliary "三值合取的通用真值表证明"]
private theorem joint_spec (xs : List FactStatus) : FactStatus.all xs = joint xs := by
  unfold joint
  split
  · exact (FactStatus.all_eq_negated_iff xs).2 ⟨_, by assumption, rfl⟩
  · rename_i hn
    split
    · exact (FactStatus.all_eq_undetermined_iff xs).2 ⟨fun x hx h => hn (h ▸ hx), _, by assumption, rfl⟩
    · rename_i hu
      apply (FactStatus.all_eq_established_iff xs).2
      intro x hx
      cases x
      · rfl
      · exact (hn hx).elim
      · exact (hu hx).elim

@[legal_model] structure Relation where
  limitedCompany : FactStatus
  contract : FactStatus
  agreedContribution : FactStatus
  agreedBenefits : FactStatus
  nominee : FactStatus

@[legal_model] def contractValidity : LegalModel (Relation → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）", "2020-12-23", .ordinary 24, "1"⟩,
      "有限责任公司的实际出资人与名义出资人订立合同，约定由实际出资人出资并享有投资权益，以名义出资人为名义股东，实际出资人与名义股东对该合同效力发生争议的，如无法律规定的无效情形，人民法院应当认定该合同有效。"⟩
    "符合要件时认定合同有效。" "无效情形由外部认定；否定仅指本路径不成立。"
    (fun r dispute invalid => .all [r.limitedCompany, r.contract, r.agreedContribution, r.agreedBenefits, r.nominee, dispute, invalid.not])

@[legal_model] def internalRights : LegalModel (Relation → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）", "2020-12-23", .ordinary 24, "2"⟩,
      "前款规定的实际出资人与名义股东因投资权益的归属发生争议，实际出资人以其实际履行了出资义务为由向名义股东主张权利的，人民法院应予支持。名义股东以公司股东名册记载、公司登记机关登记为由否认实际出资人权利的，人民法院不予支持。"⟩
    "支持符合条件的内部权益请求。" "实际履行及请求由外部查明；不直接确认公司股东资格。"
    (fun r dispute paid claim => .all [r.limitedCompany, r.contract, r.agreedContribution, r.agreedBenefits, r.nominee, dispute, paid, claim])

@[legal_model] def registrationDefense : LegalModel (Relation → FactStatus → FactStatus) :=
  LegalModel.literal internalRights.reading.source
    "仅以名册或登记否认实际出资人权利的抗辩不予支持。" "抗辩理由与关系均须查明。"
    (fun r defense => .all [r.limitedCompany, r.contract, r.agreedContribution, r.agreedBenefits, r.nominee, defense])

@[legal_auxiliary "半数以上包括恰好一半"]
def insufficientConsent (total yes : Nat) : FactStatus :=
  if total = 0 ∨ total < yes then .undetermined
  else if 2 * yes < total then .established else .negated

@[legal_model] def registrationCondition : LegalModel (Relation → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）", "2020-12-23", .ordinary 24, "3"⟩,
      "实际出资人未经公司其他股东半数以上同意，请求公司变更股东、签发出资证明书、记载于股东名册、记载于公司章程并办理公司登记机关登记的，人民法院不予支持。"⟩
    "仅标记第二十四条第三款不予支持规则的条内条件是否齐备。" "不输出个案结论。股东范围、同意与知情未异议的证据须另查，达到人数门槛也不等于支持显名。"
    (fun r insufficient claim => .all [r.limitedCompany, r.contract, r.agreedContribution, r.agreedBenefits, r.nominee, insufficient, claim])

@[legal_model] def consentThreshold : LegalModel (Nat → Nat → FactStatus) :=
  LegalModel.literal registrationCondition.reading.source
    "以已核定的其他股东人数和同意人数判断是否未达半数以上。"
    "按含本数口径计票。人数为零或同意人数超过总人数时待核；其他股东范围须法学复核。"
    insufficientConsent

@[legal_model] def discretionaryReference : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）", "2020-12-23", .ordinary 25, "1"⟩,
      "名义股东将登记于其名下的股权转让、质押或者以其他方式处分，实际出资人以其对于股权享有实际权利为由，请求认定处分股权行为无效的，人民法院可以参照民法典第三百一十一条的规定处理。"⟩
    "符合情形时法院可以参照民法典第三百一十一条处理。" "仅判断可参照情形，不判断是否参照、善意取得或处分效力。"
    (fun nominee registered disposed claim => .all [nominee, registered, disposed, claim])

@[legal_model] def damages : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）", "2020-12-23", .ordinary 25, "2"⟩,
      "名义股东处分股权造成实际出资人损失，实际出资人请求名义股东承担赔偿责任的，人民法院应予支持。"⟩
    "符合条件时支持向名义股东的赔偿请求。" "损失、因果关系及赔偿数额另行认定。"
    (fun nominee disposed lossCaused claim => .all [nominee, disposed, lossCaused, claim])

theorem contract_spec (r : Relation) (d i : FactStatus) : contractValidity.expected r d i = joint [r.limitedCompany, r.contract, r.agreedContribution, r.agreedBenefits, r.nominee, d, i.not] := joint_spec _
theorem rights_spec (r : Relation) (d p c : FactStatus) : internalRights.expected r d p c = joint [r.limitedCompany, r.contract, r.agreedContribution, r.agreedBenefits, r.nominee, d, p, c] := joint_spec _
theorem defense_spec (r : Relation) (d : FactStatus) : registrationDefense.expected r d = joint [r.limitedCompany, r.contract, r.agreedContribution, r.agreedBenefits, r.nominee, d] := joint_spec _
theorem condition_spec (r : Relation) (i c : FactStatus) : registrationCondition.expected r i c = joint [r.limitedCompany, r.contract, r.agreedContribution, r.agreedBenefits, r.nominee, i, c] := joint_spec _
theorem reference_spec (n r d c : FactStatus) : discretionaryReference.expected n r d c = joint [n,r,d,c] := joint_spec _
theorem damages_spec (n d l c : FactStatus) : damages.expected n d l c = joint [n,d,l,c] := joint_spec _

theorem consent_boundary (total yes : Nat) (positive : 0 < total) (valid : yes ≤ total) :
    (consentThreshold.expected total yes = .established ↔ 2 * yes < total) ∧
    (consentThreshold.expected total yes = .negated ↔ total ≤ 2 * yes) := by
  simp [consentThreshold, LegalModel.literal, insufficientConsent, Nat.ne_of_gt positive, Nat.not_lt_of_ge valid]

/-- 仅用来检验把“半数以上”换成“过半数”会改变何种输入，不推定这种替代有法源。 -/
@[legal_auxiliary "严格过半的对照计算"]
def shortOfStrictMajority (total yes : Nat) : FactStatus :=
  if total = 0 ∨ total < yes then .undetermined
  else if 2 * yes ≤ total then .established else .negated

theorem consent_invalid (total yes : Nat) (bad : total = 0 ∨ total < yes) :
    consentThreshold.expected total yes = .undetermined ∧
      shortOfStrictMajority total yes = .undetermined := by
  simp [consentThreshold, LegalModel.literal, insufficientConsent, shortOfStrictMajority, bad]

theorem consent_disagreement (total yes : Nat) :
    consentThreshold.expected total yes ≠ shortOfStrictMajority total yes ↔
      0 < total ∧ 2 * yes = total := by
  change insufficientConsent total yes ≠ shortOfStrictMajority total yes ↔ _
  unfold insufficientConsent shortOfStrictMajority
  by_cases bad : total = 0 ∨ total < yes
  · rw [ite_eq_left bad, ite_eq_left bad]
    simp only [ne_eq, not_true_eq_false, false_iff]
    omega
  rw [ite_eq_right bad, ite_eq_right bad]
  by_cases lt : 2 * yes < total
  · rw [ite_eq_left lt, ite_eq_left (Nat.le_of_lt lt)]
    simp only [ne_eq, not_true_eq_false, false_iff]
    omega
  by_cases tie : 2 * yes = total
  · rw [ite_eq_right lt, ite_eq_left (Nat.le_of_eq tie)]
    exact iff_of_true (by decide) ⟨by omega, tie⟩
  rw [ite_eq_right lt, ite_eq_right (show ¬ 2 * yes ≤ total by omega)]
  simp only [ne_eq, not_true_eq_false, false_iff]
  omega

theorem consent_exact_half (yes : Nat) (positive : 0 < yes) :
    consentThreshold.expected (2 * yes) yes = .negated ∧
      shortOfStrictMajority (2 * yes) yes = .established := by
  have nz : 2 * yes ≠ 0 := by omega
  have valid : ¬ 2 * yes < yes := by omega
  simp [consentThreshold, LegalModel.literal, insufficientConsent, shortOfStrictMajority, nz, valid]

theorem counted_condition_spec (r : Relation) (total yes : Nat) (claim : FactStatus) :
    registrationCondition.expected r (consentThreshold.expected total yes) claim =
      joint [r.limitedCompany, r.contract, r.agreedContribution, r.agreedBenefits,
        r.nominee, insufficientConsent total yes, claim] := joint_spec _

/-- 并列保留条内条件与纪要第28项所涉事实的审查入口。只问证据，不由纪要创设裁判规则。
    majorityAware 要求有证据表明过半数其他股东知情，unopposed 指这些人未对实际行权提出异议。 -/
@[legal_auxiliary "显名请求的条内条件和另须核实的知情未异议证据"]
def registrationQuestions (r : Relation) (total yes : Nat)
    (claim majorityAware unopposed : FactStatus) : FactStatus × FactStatus :=
  (registrationCondition.expected r (consentThreshold.expected total yes) claim,
   FactStatus.all [r.limitedCompany, claim, majorityAware, unopposed])

theorem registration_questions_spec (r : Relation) (total yes : Nat)
    (claim majorityAware unopposed : FactStatus) :
    registrationQuestions r total yes claim majorityAware unopposed =
      (joint [r.limitedCompany, r.contract, r.agreedContribution, r.agreedBenefits,
        r.nominee, insufficientConsent total yes, claim],
       joint [r.limitedCompany, claim, majorityAware, unopposed]) := by
  unfold registrationQuestions
  rw [counted_condition_spec, joint_spec]

/-- 四名其他股东中一人同意。即使条内条件已命中，知情股东是否反对的证据仍独立保留。 -/
theorem one_of_four_evidence (unopposed : FactStatus) :
    registrationQuestions ⟨.established, .established, .established, .established, .established⟩
      4 1 .established .established unopposed = (.established, unopposed) := by
  cases unopposed <;> rfl

example : insufficientConsent 4 1 = .established ∧ insufficientConsent 4 2 = .negated ∧ insufficientConsent 4 3 = .negated ∧ insufficientConsent 0 0 = .undetermined := by decide
example : damages.expected .established .established .undetermined .established = .undetermined := by decide
example : contractValidity.expected ⟨.established,.established,.established,.established,.established⟩ .established .undetermined = .undetermined := by decide
example : internalRights.expected ⟨.established,.established,.established,.established,.established⟩ .established .established .established = .established ∧ registrationCondition.expected ⟨.established,.established,.established,.established,.established⟩ (insufficientConsent 4 1) .established = .established := by decide


theorem contractValidity_source_exact :
    contractValidity.reading.source.provision.law = .pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）" ∧
    contractValidity.reading.source.provision.edition = "2020-12-23" ∧
    contractValidity.reading.source.provision.article = .ordinary 24 ∧
    contractValidity.reading.source.provision.paragraph = "1" ∧
    contractValidity.reading.source.quotation = "有限责任公司的实际出资人与名义出资人订立合同，约定由实际出资人出资并享有投资权益，以名义出资人为名义股东，实际出资人与名义股东对该合同效力发生争议的，如无法律规定的无效情形，人民法院应当认定该合同有效。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem internalRights_source_exact :
    internalRights.reading.source.provision.law = .pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）" ∧
    internalRights.reading.source.provision.edition = "2020-12-23" ∧
    internalRights.reading.source.provision.article = .ordinary 24 ∧
    internalRights.reading.source.provision.paragraph = "2" ∧
    internalRights.reading.source.quotation = "前款规定的实际出资人与名义股东因投资权益的归属发生争议，实际出资人以其实际履行了出资义务为由向名义股东主张权利的，人民法院应予支持。名义股东以公司股东名册记载、公司登记机关登记为由否认实际出资人权利的，人民法院不予支持。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem registrationCondition_source_exact :
    registrationCondition.reading.source.provision.law = .pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）" ∧
    registrationCondition.reading.source.provision.edition = "2020-12-23" ∧
    registrationCondition.reading.source.provision.article = .ordinary 24 ∧
    registrationCondition.reading.source.provision.paragraph = "3" ∧
    registrationCondition.reading.source.quotation = "实际出资人未经公司其他股东半数以上同意，请求公司变更股东、签发出资证明书、记载于股东名册、记载于公司章程并办理公司登记机关登记的，人民法院不予支持。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem discretionaryReference_source_exact :
    discretionaryReference.reading.source.provision.law = .pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）" ∧
    discretionaryReference.reading.source.provision.edition = "2020-12-23" ∧
    discretionaryReference.reading.source.provision.article = .ordinary 25 ∧
    discretionaryReference.reading.source.provision.paragraph = "1" ∧
    discretionaryReference.reading.source.quotation = "名义股东将登记于其名下的股权转让、质押或者以其他方式处分，实际出资人以其对于股权享有实际权利为由，请求认定处分股权行为无效的，人民法院可以参照民法典第三百一十一条的规定处理。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem damages_source_exact :
    damages.reading.source.provision.law = .pending "company_law_interp3" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（三）" ∧
    damages.reading.source.provision.edition = "2020-12-23" ∧
    damages.reading.source.provision.article = .ordinary 25 ∧
    damages.reading.source.provision.paragraph = "2" ∧
    damages.reading.source.quotation = "名义股东处分股权造成实际出资人损失，实际出资人请求名义股东承担赔偿责任的，人民法院应予支持。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem defense_source_exact : registrationDefense.reading.source = internalRights.reading.source := by rfl

end CnLaw.Semantics.CompanyLaw.BeneficialInvestment
