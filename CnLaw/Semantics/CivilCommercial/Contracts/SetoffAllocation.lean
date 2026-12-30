import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Contracts.Payment
import CnLaw.Semantics.CivilCommercial.Contracts.DebtAllocation

namespace CnLaw.Semantics.ContractSetoffAllocation
open CnLaw CnLaw.Organization

@[legal_model] structure MultipleFacts where
  exercised : FactStatus
  multiple : FactStatus
  sameKind : FactStatus
  insufficient : FactStatus
  disputed : FactStatus

@[legal_model] structure ComponentsFacts where
  exercised : FactStatus
  includesComponents : FactStatus
  insufficient : FactStatus
  disputed : FactStatus

@[legal_model] def multipleRule : LegalModel (MultipleFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 56, "1"⟩
                 quotation := "行使抵销权的一方负担的数项债务种类相同，但是享有的债权不足以抵销全部债务，当事人因抵销的顺序发生争议的，人民法院可以参照民法典第五百六十条的规定处理。" }
     methods := [.literal]
     conclusion := "法院可以参照第五百六十条处理的特定情形。"
     scopeNote := "可以参照不等于必须参照；事实与效力另行认定。"
     externalFacts := ["抵销权行使、数项债务、同种、不足及顺序争议。"] },
   fun f => f.exercised.and (f.multiple.and (f.sameKind.and (f.insufficient.and f.disputed)))⟩

@[legal_model] def componentsRule : LegalModel (ComponentsFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 56, "2"⟩
                 quotation := "行使抵销权的一方享有的债权不足以抵销其负担的包括主债务、利息、实现债权的有关费用在内的全部债务，当事人因抵销的顺序发生争议的，人民法院可以参照民法典第五百六十一条的规定处理。" }
     methods := [.literal]
     conclusion := "法院可以参照第五百六十一条处理的特定情形。"
     scopeNote := "可以参照不等于必须参照；费用适格与金额另行认定。"
     externalFacts := ["抵销权行使、债务组成、不足及顺序争议。"] },
   fun f => f.exercised.and (f.includesComponents.and (f.insufficient.and f.disputed))⟩

@[legal_model] def combined : LegalModel (MultipleFacts → ComponentsFacts → FactStatus × FactStatus) :=
  ⟨{ source := multipleRule.reading.source
     methods := [.literal]
     conclusion := "分别判断两款可以参照的情形。"
     scopeNote := "两款可并存；法院选择参照与具体顺序须另行判断。"
     supporting := [{ source := componentsRule.reading.source, role := .relatedProvision,
                      scopeNote := "第二款是第二项输出的直接依据。" }]
     externalFacts := ["两组事实独立核实。"] },
   fun m c => (multipleRule.expected m, componentsRule.expected c)⟩

theorem combined_established (m : MultipleFacts) (c : ComponentsFacts) :
    ((combined.expected m c).1 = .established ↔ m.exercised = .established ∧
      m.multiple = .established ∧ m.sameKind = .established ∧ m.insufficient = .established ∧
      m.disputed = .established) ∧
    ((combined.expected m c).2 = .established ↔ c.exercised = .established ∧
      c.includesComponents = .established ∧ c.insufficient = .established ∧
      c.disputed = .established) := by
  simp only [combined, multipleRule, componentsRule, FactStatus.and_eq_established_iff,
    iff_self, true_and]

theorem combined_negated (m : MultipleFacts) (c : ComponentsFacts) :
    ((combined.expected m c).1 = .negated ↔ m.exercised = .negated ∨
      m.multiple = .negated ∨ m.sameKind = .negated ∨ m.insufficient = .negated ∨
      m.disputed = .negated) ∧
    ((combined.expected m c).2 = .negated ↔ c.exercised = .negated ∨
      c.includesComponents = .negated ∨ c.insufficient = .negated ∨ c.disputed = .negated) := by
  simp only [combined, multipleRule, componentsRule, FactStatus.and_eq_negated_iff,
    iff_self, true_and]

theorem combined_pending (m : MultipleFacts) (c : ComponentsFacts) :
    ((combined.expected m c).1 = .undetermined ↔
      (combined.expected m c).1 ≠ .established ∧ (combined.expected m c).1 ≠ .negated) ∧
    ((combined.expected m c).2 = .undetermined ↔
      (combined.expected m c).2 ≠ .established ∧ (combined.expected m c).2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔
      x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _⟩

/-- 第56条第1款有限两债桥接；空值表示留待处理，不表示抵销无效。 -/
@[legal_model] def multipleAllocation : LegalModel
    (MultipleFacts → FactStatus → Bool → ContractDebtAllocation.Instruction → Bool →
      ContractDebtAllocation.PriorityKey → ContractDebtAllocation.PriorityKey →
      Nat → Nat → Nat → Option ContractDebtAllocation.ExactAllocation) :=
  ⟨{ source := multipleRule.reading.source
     methods := [.literal]
     conclusion := "法院选择参照后，在已确认的有限两债情形下计算抵销分配。"
     scopeNote := "法院选择、指定和排序须外部确认；其他约定与超出范围情形留待处理。"
     supporting := [{ source := { provision := ⟨.registered "civil_code_contracts", "2020-05-28", .ordinary 560, "1"⟩,
                                    quotation := "债务人对同一债权人负担的数项债务种类相同，债务人的给付不足以清偿全部债务的，除当事人另有约定外，由债务人在清偿时指定其履行的债务。" }, role := .relatedProvision, scopeNote := "参照对象第一款。" },
       { source := { provision := ⟨.registered "civil_code_contracts", "2020-05-28", .ordinary 560, "2"⟩,
                                    quotation := "债务人未作指定的，应当优先履行已经到期的债务；数项债务均到期的，优先履行对债权人缺乏担保或者担保最少的债务；均无担保或者担保相等的，优先履行债务人负担较重的债务；负担相同的，按照债务到期的先后顺序履行；到期时间相同的，按照债务比例履行。" }, role := .relatedProvision, scopeNote := "未指定时的顺位；这里只计算两债均到期且排序已确认的部分。" }]
     externalFacts := ["法院选择参照、两债范围、约定及指定效力、余额与排序须外部确认。"] },
   fun f chosen ordinary instruction ranks a b p d₁ d₂ =>
     if multipleRule.expected f = .established ∧ chosen = .established then
       ContractDebtAllocation.allocationFor ordinary instruction ranks a b p d₁ d₂
     else none⟩

theorem multipleAllocation_supported_iff (f : MultipleFacts) (chosen : FactStatus)
    (ordinary : Bool) (i : ContractDebtAllocation.Instruction) (ranks : Bool)
    (a b : ContractDebtAllocation.PriorityKey) (p d₁ d₂ : Nat) :
    (multipleAllocation.expected f chosen ordinary i ranks a b p d₁ d₂).isSome = true ↔
      f.exercised = .established ∧ f.multiple = .established ∧ f.sameKind = .established ∧
      f.insufficient = .established ∧ f.disputed = .established ∧ chosen = .established ∧
      0 < p ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ p < d₁ + d₂ ∧ ordinary = true ∧
      (match i with
       | .designatedFirst => p ≤ d₁
       | .designatedSecond => p ≤ d₂
       | .unspecified => ranks = true
       | .otherAgreement | .unverified => False) := by
  by_cases h : multipleRule.expected f = .established ∧ chosen = .established
  · have hf : f.exercised = .established ∧ f.multiple = .established ∧ f.sameKind = .established ∧ f.insufficient = .established ∧ f.disputed = .established ∧ chosen = .established := by
      simpa [multipleRule, FactStatus.and_eq_established_iff, and_assoc] using h
    change (if multipleRule.expected f = .established ∧ chosen = .established then ContractDebtAllocation.allocationFor ordinary i ranks a b p d₁ d₂ else none).isSome = true ↔ _
    simp only [h]
    cases i <;> simp [ContractDebtAllocation.allocationFor_supported_iff, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1]
  · have hf : ¬ (f.exercised = .established ∧ f.multiple = .established ∧ f.sameKind = .established ∧ f.insufficient = .established ∧ f.disputed = .established ∧ chosen = .established) := by
      simpa [multipleRule, FactStatus.and_eq_established_iff, and_assoc] using h
    simp only [multipleAllocation, h, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hh
    exact hf ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1⟩

theorem multipleAllocation_bridge (f : MultipleFacts) (chosen : FactStatus)
    (ordinary : Bool) (i : ContractDebtAllocation.Instruction) (ranks : Bool)
    (a b : ContractDebtAllocation.PriorityKey) (p d₁ d₂ : Nat)
    (h : multipleRule.expected f = .established) (hc : chosen = .established) :
    multipleAllocation.expected f chosen ordinary i ranks a b p d₁ d₂ =
      ContractDebtAllocation.allocationFor ordinary i ranks a b p d₁ d₂ := by
  simp [multipleAllocation, h, hc]

theorem multipleAllocation_unconfirmed (f : MultipleFacts) (chosen : FactStatus)
    (ordinary : Bool) (i : ContractDebtAllocation.Instruction) (ranks : Bool)
    (a b : ContractDebtAllocation.PriorityKey) (p d₁ d₂ : Nat)
    (h : multipleRule.expected f ≠ .established ∨ chosen ≠ .established) :
    multipleAllocation.expected f chosen ordinary i ranks a b p d₁ d₂ = none := by
  have hn : ¬ (multipleRule.expected f = .established ∧ chosen = .established) := by
    intro hc
    cases h with
    | inl h => exact h hc.1
    | inr h => exact h hc.2
  simp [multipleAllocation, hn]

theorem multiple_designation_example :
    multipleAllocation.expected ⟨.established, .established, .established, .established, .established⟩
      .established true .designatedSecond false ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ 70 100 100 =
        some ⟨0, 70, 1, 0⟩ ∧
    multipleAllocation.expected ⟨.established, .established, .established, .established, .established⟩
      .established true .unspecified true ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ 70 100 100 =
        some ⟨70, 0, 1, 0⟩ := by decide

theorem multiple_boundaries_example :
    multipleAllocation.expected ⟨.established, .established, .established, .established, .established⟩
      .undetermined true .designatedSecond false ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ 70 100 100 = none ∧
    multipleAllocation.expected ⟨.established, .established, .established, .established, .established⟩
      .established true .designatedSecond false ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ 101 100 100 = none ∧
    multipleAllocation.expected ⟨.established, .established, .established, .established, .established⟩
      .established true .otherAgreement true ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ 70 100 100 = none := by decide

/-- 法院选择参照、没有另行约定及组成余额均需外部确认。 -/
@[legal_model] def componentAllocation : LegalModel
    (ComponentsFacts → FactStatus → FactStatus → Nat → ContractPayment.DebtAmounts →
      Option ContractPayment.DebtAmounts) :=
  ⟨{ source := componentsRule.reading.source
     methods := [.literal]
     conclusion := "在确认参照及无另行约定的不足额场景计算费用、利息及主债务抵充。"
     scopeNote := "零额、未核条件及其他约定均不返回计算结果。"
     supporting := [{ source := { provision := ⟨.registered "civil_code_contracts", "2020-05-28", .ordinary 561, "1"⟩,
                                                                quotation := "债务人在履行主债务外还应当支付利息和实现债权的有关费用，其给付不足以清偿全部债务的，除当事人另有约定外，应当按照下列顺序履行：" },
                      role := .relatedProvision, scopeNote := "参照对象的引导款；各项顺序见民法典第561条第（一）至（三）项。" }]
     externalFacts := ["法院选择、约定效力和各项合法余额。"] },
   fun f chosen ordinary p d =>
     if componentsRule.expected f = .established ∧ chosen = .established ∧
        ordinary = .established then ContractPayment.statutoryAllocation true p d else none⟩

theorem componentAllocation_spec (f : ComponentsFacts) (chosen ordinary : FactStatus)
    (p : Nat) (d paid : ContractPayment.DebtAmounts) :
    componentAllocation.expected f chosen ordinary p d = some paid ↔
      f.exercised = .established ∧ f.includesComponents = .established ∧
      f.insufficient = .established ∧ f.disputed = .established ∧
      chosen = .established ∧ ordinary = .established ∧ 0 < p ∧ p < d.totalFen ∧
      ContractPayment.allocate p d = paid := by
  simp [componentAllocation, componentsRule, FactStatus.and_eq_established_iff,
    ContractPayment.statutoryAllocation_iff, and_assoc]

theorem component_conservation (f : ComponentsFacts) (chosen ordinary : FactStatus)
    (p : Nat) (d paid : ContractPayment.DebtAmounts)
    (h : componentAllocation.expected f chosen ordinary p d = some paid) :
    paid.totalFen = p ∧
    paid.feesFen + (ContractPayment.remaining p d).feesFen = d.feesFen ∧
    paid.interestFen + (ContractPayment.remaining p d).interestFen = d.interestFen ∧
    paid.principalFen + (ContractPayment.remaining p d).principalFen = d.principalFen := by
  have hs := (componentAllocation_spec f chosen ordinary p d paid).1 h
  have heq : ContractPayment.allocate p d = paid := hs.2.2.2.2.2.2.2.2
  subst paid
  have ht := ContractPayment.allocation_total p d
  have hc := ContractPayment.component_conservation p d
  simp only [Nat.min_eq_left (Nat.le_of_lt hs.2.2.2.2.2.2.2.1)] at ht
  exact ⟨ht, hc⟩

example : componentAllocation.expected ⟨.established, .established, .established, .established⟩
    .established .established 70 ⟨10, 20, 100⟩ = some ⟨10, 20, 40⟩ := by decide
example : componentAllocation.expected ⟨.established, .established, .established, .established⟩
    .undetermined .established 70 ⟨10, 20, 100⟩ = none := by decide
example : combined.expected ⟨.established, .established, .undetermined, .established, .negated⟩
    ⟨.established, .established, .established, .established⟩ = (.negated, .established) := by decide

theorem source_locations :
    multipleRule.reading.source.provision.law = .registered "civil_code_contract_general_interp" ∧
    multipleRule.reading.source.provision.article = .ordinary 56 ∧
    multipleRule.reading.source.provision.paragraph = "1" ∧
    componentsRule.reading.source.provision.law = .registered "civil_code_contract_general_interp" ∧
    componentsRule.reading.source.provision.article = .ordinary 56 ∧
    componentsRule.reading.source.provision.paragraph = "2" := by decide

/-- 完整固定两款直接法源，含版本和原文。 -/
theorem direct_sources_exact :
    multipleRule.reading.source =
      { provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 56, "1"⟩
        quotation := "行使抵销权的一方负担的数项债务种类相同，但是享有的债权不足以抵销全部债务，当事人因抵销的顺序发生争议的，人民法院可以参照民法典第五百六十条的规定处理。" } ∧
    componentsRule.reading.source =
      { provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 56, "2"⟩
        quotation := "行使抵销权的一方享有的债权不足以抵销其负担的包括主债务、利息、实现债权的有关费用在内的全部债务，当事人因抵销的顺序发生争议的，人民法院可以参照民法典第五百六十一条的规定处理。" } := ⟨rfl, rfl⟩

/-- 两个计算路径分别绑定其对应的解释条款。 -/
theorem allocation_direct_sources :
    multipleAllocation.reading.source = multipleRule.reading.source ∧
    componentAllocation.reading.source = componentsRule.reading.source := ⟨rfl, rfl⟩

/-- 参照来源的完整记录：法律、版次、条款、原文、角色及对应路径。 -/
theorem multipleAllocation_supporting_exact :
    multipleAllocation.reading.supporting = [
      { source := { provision := ⟨.registered "civil_code_contracts", "2020-05-28", .ordinary 560, "1"⟩,
                      quotation := "债务人对同一债权人负担的数项债务种类相同，债务人的给付不足以清偿全部债务的，除当事人另有约定外，由债务人在清偿时指定其履行的债务。" }, role := .relatedProvision, scopeNote := "参照对象第一款。" },
       { source := { provision := ⟨.registered "civil_code_contracts", "2020-05-28", .ordinary 560, "2"⟩,
                      quotation := "债务人未作指定的，应当优先履行已经到期的债务；数项债务均到期的，优先履行对债权人缺乏担保或者担保最少的债务；均无担保或者担保相等的，优先履行债务人负担较重的债务；负担相同的，按照债务到期的先后顺序履行；到期时间相同的，按照债务比例履行。" }, role := .relatedProvision, scopeNote := "未指定时的顺位；这里只计算两债均到期且排序已确认的部分。" }] := rfl

theorem componentAllocation_supporting_exact :
    componentAllocation.reading.supporting = [
      { source := { provision := ⟨.registered "civil_code_contracts", "2020-05-28", .ordinary 561, "1"⟩,
                      quotation := "债务人在履行主债务外还应当支付利息和实现债权的有关费用，其给付不足以清偿全部债务的，除当事人另有约定外，应当按照下列顺序履行：" },
                      role := .relatedProvision, scopeNote := "参照对象的引导款；各项顺序见民法典第561条第（一）至（三）项。" }] := rfl

/-- 指定任一债务时的金额结论，排序输入不影响已确认的指定。 -/
theorem designated_results (f : MultipleFacts) (ranks : Bool)
    (a b : ContractDebtAllocation.PriorityKey) (p d₁ d₂ : Nat)
    (hf : multipleRule.expected f = .established)
    (hp : 0 < p) (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) (hsmall : p < d₁ + d₂) :
    (p ≤ d₁ → multipleAllocation.expected f .established true .designatedFirst ranks a b p d₁ d₂ =
      some ⟨p, 0, 1, 0⟩) ∧
    (p ≤ d₂ → multipleAllocation.expected f .established true .designatedSecond ranks a b p d₁ d₂ =
      some ⟨0, p, 1, 0⟩) := by
  constructor <;> intro h
  · simp [multipleAllocation, hf, ContractDebtAllocation.allocationFor,
      ContractDebtAllocation.route, ContractDebtAllocation.allocate, Nat.ne_of_gt hp,
      h₁, h₂, Nat.not_le_of_gt hsmall, h, Nat.min_eq_left h, Nat.sub_eq_zero_of_le (Nat.le_of_lt hsmall)]
  · simp [multipleAllocation, hf, ContractDebtAllocation.allocationFor,
      ContractDebtAllocation.route, ContractDebtAllocation.allocate, Nat.ne_of_gt hp,
      h₁, h₂, Nat.not_le_of_gt hsmall, h, Nat.min_eq_left h, Nat.sub_eq_zero_of_le (Nat.le_of_lt hsmall)]

/-- 不借用算法名称陈述计算结果；每个输入均受同一完整条件约束。 -/
theorem componentAllocation_result (f : ComponentsFacts) (chosen ordinary : FactStatus)
    (p : Nat) (d paid : ContractPayment.DebtAmounts) :
    componentAllocation.expected f chosen ordinary p d = some paid ↔
      f.exercised = .established ∧ f.includesComponents = .established ∧
      f.insufficient = .established ∧ f.disputed = .established ∧
      chosen = .established ∧ ordinary = .established ∧ 0 < p ∧ p < d.totalFen ∧
      paid = ⟨min p d.feesFen, min (p - d.feesFen) d.interestFen,
        min (p - d.feesFen - d.interestFen) d.principalFen⟩ := by
  simpa [ContractPayment.allocate, eq_comm] using componentAllocation_spec f chosen ordinary p d paid

end CnLaw.Semantics.ContractSetoffAllocation
