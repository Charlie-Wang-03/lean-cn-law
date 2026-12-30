import CnLaw.Kernel.LegalModel.Attributes

/-!
# 反不正当竞争法第二章：不正当竞争行为（第8条至第15条，2025 修订）

《中华人民共和国反不正当竞争法》（`cn_05_016`，2025 年修订，2025-10-15 施行）第8条、第9条、第10条、
第12条、第13条、第14条、第15条的语义模型。
每个模型只覆盖条文的一个义务、禁止或边界结构，三态取值采用强 Kleene 逻辑，具体边界由定理逐格锁定。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.Conducts

open CnLaw CnLaw.Organization

/-- 第8条第1款：经营者不得贿赂交易相对方工作人员、受交易相对方委托办理相关事务的单位或者个人以及利用职权或者影响力影响交易的单位或者个人的禁止边界。 -/
@[legal_model] def art8Bribery :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 8, "1"⟩,
       "经营者不得采用给予财物或者其他手段贿赂下列单位或者个人，以谋取交易机会或者竞争优势："⟩
     methods := [.literal]
     conclusion := "经营者（`operator`）采用给予财物或者其他手段贿赂第8条第1款所列单位或者个人，以谋取交易机会或者竞争优势（`bribesEnumeratedUnitOrPerson`）均确认时，违反第8条第1款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第8条第1款经营者贿赂交易相对方工作人员、受交易相对方委托办理相关事务的单位或者个人以及利用职权或者影响力影响交易的单位或者个人的禁止。经营者身份以及是否采用给予财物或者其他手段贿赂、是否以谋取交易机会或者竞争优势为目的作为外部事实提供；第8条第2款所列单位和个人不得收受贿赂、第8条第3款折扣佣金如实入账、第8条第4款工作人员贿赂归属规则不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "经营者",
       "采用给予财物或者其他手段贿赂交易相对方的工作人员、受交易相对方委托办理相关事务的单位或者个人、利用职权或者影响力影响交易的单位或者个人，以谋取交易机会或者竞争优势"
     ] },
   fun operator bribesEnumeratedUnitOrPerson =>
     operator.and bribesEnumeratedUnitOrPerson⟩

theorem art8_bribery_iff (operator bribesEnumeratedUnitOrPerson : FactStatus) :
    (art8Bribery.expected operator bribesEnumeratedUnitOrPerson) = .established ↔
      operator = .established ∧ bribesEnumeratedUnitOrPerson = .established := by
  cases operator <;> cases bribesEnumeratedUnitOrPerson <;> decide

theorem art8_bribery_negated_iff (operator bribesEnumeratedUnitOrPerson : FactStatus) :
    (art8Bribery.expected operator bribesEnumeratedUnitOrPerson) = .negated ↔
      operator = .negated ∨ bribesEnumeratedUnitOrPerson = .negated := by
  cases operator <;> cases bribesEnumeratedUnitOrPerson <;> decide

theorem art8_bribery_undetermined_iff (operator bribesEnumeratedUnitOrPerson : FactStatus) :
    (art8Bribery.expected operator bribesEnumeratedUnitOrPerson) = .undetermined ↔
      operator ≠ .negated ∧ bribesEnumeratedUnitOrPerson ≠ .negated ∧ (operator = .undetermined ∨ bribesEnumeratedUnitOrPerson = .undetermined) := by
  cases operator <;> cases bribesEnumeratedUnitOrPerson <;> decide

theorem art8_bribery_boundaries :
    art8Bribery.expected .established .established = .established ∧
    art8Bribery.expected .established .negated = .negated ∧
    art8Bribery.expected .negated .established = .negated ∧
    art8Bribery.expected .negated .negated = .negated := by
  decide

theorem art8_bribery_unknown_boundaries :
    art8Bribery.expected .established .undetermined = .undetermined ∧
    art8Bribery.expected .undetermined .established = .undetermined ∧
    art8Bribery.expected .negated .undetermined = .negated ∧
    art8Bribery.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第8条第2款：第8条第1款所列单位和个人不得收受贿赂的禁止边界。 -/
@[legal_model] def art8ReceivingBribe :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 8, "2"⟩,
       "前款规定的单位和个人不得收受贿赂。"⟩
     methods := [.literal]
     conclusion := "第8条第1款所列单位或者个人（`enumeratedUnitOrPerson`）收受贿赂（`receivesBribes`）均确认时，违反第8条第2款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第8条第2款第8条第1款所列单位和个人不得收受贿赂的禁止。主体是否属于第8条第1款所列单位或者个人以及是否收受贿赂作为外部事实提供；第8条第1款经营者行贿的禁止、第8条第3款折扣佣金如实入账、第8条第4款工作人员贿赂归属规则不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "属于第8条第1款所列单位或者个人",
       "收受贿赂"
     ] },
   fun enumeratedUnitOrPerson receivesBribes =>
     enumeratedUnitOrPerson.and receivesBribes⟩

theorem art8_receiving_iff (enumeratedUnitOrPerson receivesBribes : FactStatus) :
    (art8ReceivingBribe.expected enumeratedUnitOrPerson receivesBribes) = .established ↔
      enumeratedUnitOrPerson = .established ∧ receivesBribes = .established := by
  cases enumeratedUnitOrPerson <;> cases receivesBribes <;> decide

theorem art8_receiving_negated_iff (enumeratedUnitOrPerson receivesBribes : FactStatus) :
    (art8ReceivingBribe.expected enumeratedUnitOrPerson receivesBribes) = .negated ↔
      enumeratedUnitOrPerson = .negated ∨ receivesBribes = .negated := by
  cases enumeratedUnitOrPerson <;> cases receivesBribes <;> decide

theorem art8_receiving_undetermined_iff (enumeratedUnitOrPerson receivesBribes : FactStatus) :
    (art8ReceivingBribe.expected enumeratedUnitOrPerson receivesBribes) = .undetermined ↔
      enumeratedUnitOrPerson ≠ .negated ∧ receivesBribes ≠ .negated ∧ (enumeratedUnitOrPerson = .undetermined ∨ receivesBribes = .undetermined) := by
  cases enumeratedUnitOrPerson <;> cases receivesBribes <;> decide

theorem art8_receiving_boundaries :
    art8ReceivingBribe.expected .established .established = .established ∧
    art8ReceivingBribe.expected .established .negated = .negated ∧
    art8ReceivingBribe.expected .negated .established = .negated ∧
    art8ReceivingBribe.expected .negated .negated = .negated := by
  decide

theorem art8_receiving_unknown_boundaries :
    art8ReceivingBribe.expected .established .undetermined = .undetermined ∧
    art8ReceivingBribe.expected .undetermined .established = .undetermined ∧
    art8ReceivingBribe.expected .negated .undetermined = .negated ∧
    art8ReceivingBribe.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第8条第3款：向交易相对方支付折扣或者向中间人支付佣金时如实入账的义务与违反（首句“以明示方式”支付的许可路径不在本模型判断）。 -/
@[legal_model] structure Art8DiscountCommissionAccountingOutcome where
  /-- 向交易相对方支付折扣或者向中间人支付佣金时如实入账的义务成立（不论是否以明示方式支付）。 -/
  dutyApplies : FactStatus
  /-- 未将支付的折扣或者佣金如实入账。 -/
  violated : FactStatus

@[legal_model] def art8DiscountCommissionAccounting :
    LegalModel (FactStatus → FactStatus → Art8DiscountCommissionAccountingOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 8, "3"⟩,
       "经营者在交易活动中，可以以明示方式向交易相对方支付折扣，或者向中间人支付佣金。经营者向交易相对方支付折扣、向中间人支付佣金的，应当如实入账。接受折扣、佣金的经营者也应当如实入账。"⟩
     methods := [.literal]
     conclusion := "经营者向交易相对方支付折扣或者向中间人支付佣金（`paysDiscountOrCommission`，是否以明示方式在所不问）时，如实入账的义务（`dutyApplies`）成立；义务成立而未如实入账（`recordsTruthfullyInBooks` 明确否定）时违反（`violated`）成立；义务成立而是否如实入账未定时未定。首句“可以以明示方式”支付的许可路径不在本模型核验；已支付但未以明示方式支付，并不免除如实入账义务。"
     scopeNote := "只核第8条第3款经营者向交易相对方支付折扣、向中间人支付佣金时如实入账的义务。是否实际支付折扣或者佣金（是否以明示方式在所不问）、是否如实入账作为外部事实提供；首句“可以以明示方式”支付的许可路径不在本模型核验；接受折扣、佣金的经营者如实入账的义务由独立模型处理；第8条第1款经营者行贿、第8条第2款收受贿赂、第8条第4款工作人员贿赂归属规则不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "经营者向交易相对方支付折扣，或者向中间人支付佣金（是否以明示方式在所不问）",
       "将支付的折扣或者佣金如实入账"
     ] },
   fun paysDiscountOrCommission recordsTruthfullyInBooks =>
     { dutyApplies := paysDiscountOrCommission
       violated := paysDiscountOrCommission.and recordsTruthfullyInBooks.not }⟩

theorem art8_discount_duty_iff (paysDiscountOrCommission recordsTruthfullyInBooks : FactStatus) :
    (art8DiscountCommissionAccounting.expected paysDiscountOrCommission recordsTruthfullyInBooks).dutyApplies = .established ↔
      paysDiscountOrCommission = .established := by
  cases paysDiscountOrCommission <;> cases recordsTruthfullyInBooks <;> decide

theorem art8_discount_duty_negated_iff (paysDiscountOrCommission recordsTruthfullyInBooks : FactStatus) :
    (art8DiscountCommissionAccounting.expected paysDiscountOrCommission recordsTruthfullyInBooks).dutyApplies = .negated ↔
      paysDiscountOrCommission = .negated := by
  cases paysDiscountOrCommission <;> cases recordsTruthfullyInBooks <;> decide

theorem art8_discount_duty_undetermined_iff (paysDiscountOrCommission recordsTruthfullyInBooks : FactStatus) :
    (art8DiscountCommissionAccounting.expected paysDiscountOrCommission recordsTruthfullyInBooks).dutyApplies = .undetermined ↔
      paysDiscountOrCommission = .undetermined := by
  cases paysDiscountOrCommission <;> cases recordsTruthfullyInBooks <;> decide

theorem art8_discount_violation_iff (paysDiscountOrCommission recordsTruthfullyInBooks : FactStatus) :
    (art8DiscountCommissionAccounting.expected paysDiscountOrCommission recordsTruthfullyInBooks).violated = .established ↔
      paysDiscountOrCommission = .established ∧ recordsTruthfullyInBooks = .negated := by
  cases paysDiscountOrCommission <;> cases recordsTruthfullyInBooks <;> decide

theorem art8_discount_violation_negated_iff (paysDiscountOrCommission recordsTruthfullyInBooks : FactStatus) :
    (art8DiscountCommissionAccounting.expected paysDiscountOrCommission recordsTruthfullyInBooks).violated = .negated ↔
      paysDiscountOrCommission = .negated ∨ recordsTruthfullyInBooks = .established := by
  cases paysDiscountOrCommission <;> cases recordsTruthfullyInBooks <;> decide

theorem art8_discount_violation_undetermined_iff (paysDiscountOrCommission recordsTruthfullyInBooks : FactStatus) :
    (art8DiscountCommissionAccounting.expected paysDiscountOrCommission recordsTruthfullyInBooks).violated = .undetermined ↔
      paysDiscountOrCommission ≠ .negated ∧ recordsTruthfullyInBooks ≠ .established ∧
        (paysDiscountOrCommission = .undetermined ∨ recordsTruthfullyInBooks = .undetermined) := by
  cases paysDiscountOrCommission <;> cases recordsTruthfullyInBooks <;> decide

theorem art8_discount_boundaries :
    (art8DiscountCommissionAccounting.expected .established .negated).violated = .established ∧
    (art8DiscountCommissionAccounting.expected .established .established).violated = .negated ∧
    (art8DiscountCommissionAccounting.expected .established .established).dutyApplies = .established ∧
    (art8DiscountCommissionAccounting.expected .negated .negated).violated = .negated ∧
    (art8DiscountCommissionAccounting.expected .established .negated).dutyApplies = .established := by
  decide

theorem art8_discount_unknown_boundaries :
    (art8DiscountCommissionAccounting.expected .established .undetermined).violated = .undetermined ∧
    (art8DiscountCommissionAccounting.expected .undetermined .negated).violated = .undetermined ∧
    (art8DiscountCommissionAccounting.expected .undetermined .established).violated = .negated ∧
    (art8DiscountCommissionAccounting.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第8条第3款：接受折扣、佣金的经营者如实入账的义务与违反。 -/
@[legal_model] structure Art8ReceivedDiscountAccountingOutcome where
  /-- 接受折扣、佣金时如实入账的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未将接受的折扣、佣金如实入账。 -/
  violated : FactStatus

@[legal_model] def art8ReceivedDiscountAccounting :
    LegalModel (FactStatus → FactStatus → Art8ReceivedDiscountAccountingOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 8, "3"⟩,
       "经营者在交易活动中，可以以明示方式向交易相对方支付折扣，或者向中间人支付佣金。经营者向交易相对方支付折扣、向中间人支付佣金的，应当如实入账。接受折扣、佣金的经营者也应当如实入账。"⟩
     methods := [.literal]
     conclusion := "接受折扣、佣金（`receivesDiscountOrCommission`）时，如实入账的义务（`dutyApplies`）成立；义务成立而未如实入账（`recordsTruthfullyInBooks` 明确否定）时违反（`violated`）成立；义务成立而是否如实入账未定时未定。"
     scopeNote := "只核第8条第3款接受折扣、佣金的经营者如实入账的义务。是否接受折扣或者佣金、是否如实入账作为外部事实提供；支付折扣、佣金的经营者如实入账的义务由独立模型处理；第8条第1款经营者行贿、第8条第2款收受贿赂、第8条第4款工作人员贿赂归属规则不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "经营者接受折扣、佣金",
       "将接受的折扣、佣金如实入账"
     ] },
   fun receivesDiscountOrCommission recordsTruthfullyInBooks =>
     { dutyApplies := receivesDiscountOrCommission
       violated := receivesDiscountOrCommission.and recordsTruthfullyInBooks.not }⟩

theorem art8_received_discount_duty_iff (receivesDiscountOrCommission recordsTruthfullyInBooks : FactStatus) :
    (art8ReceivedDiscountAccounting.expected receivesDiscountOrCommission recordsTruthfullyInBooks).dutyApplies = .established ↔
      receivesDiscountOrCommission = .established := by
  cases receivesDiscountOrCommission <;> cases recordsTruthfullyInBooks <;> decide

theorem art8_received_discount_duty_negated_iff (receivesDiscountOrCommission recordsTruthfullyInBooks : FactStatus) :
    (art8ReceivedDiscountAccounting.expected receivesDiscountOrCommission recordsTruthfullyInBooks).dutyApplies = .negated ↔
      receivesDiscountOrCommission = .negated := by
  cases receivesDiscountOrCommission <;> cases recordsTruthfullyInBooks <;> decide

theorem art8_received_discount_duty_undetermined_iff (receivesDiscountOrCommission recordsTruthfullyInBooks : FactStatus) :
    (art8ReceivedDiscountAccounting.expected receivesDiscountOrCommission recordsTruthfullyInBooks).dutyApplies = .undetermined ↔
      receivesDiscountOrCommission = .undetermined := by
  cases receivesDiscountOrCommission <;> cases recordsTruthfullyInBooks <;> decide

theorem art8_received_discount_violation_iff (receivesDiscountOrCommission recordsTruthfullyInBooks : FactStatus) :
    (art8ReceivedDiscountAccounting.expected receivesDiscountOrCommission recordsTruthfullyInBooks).violated = .established ↔
      receivesDiscountOrCommission = .established ∧ recordsTruthfullyInBooks = .negated := by
  cases receivesDiscountOrCommission <;> cases recordsTruthfullyInBooks <;> decide

theorem art8_received_discount_violation_negated_iff (receivesDiscountOrCommission recordsTruthfullyInBooks : FactStatus) :
    (art8ReceivedDiscountAccounting.expected receivesDiscountOrCommission recordsTruthfullyInBooks).violated = .negated ↔
      receivesDiscountOrCommission = .negated ∨ recordsTruthfullyInBooks = .established := by
  cases receivesDiscountOrCommission <;> cases recordsTruthfullyInBooks <;> decide

theorem art8_received_discount_violation_undetermined_iff (receivesDiscountOrCommission recordsTruthfullyInBooks : FactStatus) :
    (art8ReceivedDiscountAccounting.expected receivesDiscountOrCommission recordsTruthfullyInBooks).violated = .undetermined ↔
      receivesDiscountOrCommission ≠ .negated ∧ recordsTruthfullyInBooks ≠ .established ∧
        (receivesDiscountOrCommission = .undetermined ∨ recordsTruthfullyInBooks = .undetermined) := by
  cases receivesDiscountOrCommission <;> cases recordsTruthfullyInBooks <;> decide

theorem art8_received_discount_boundaries :
    (art8ReceivedDiscountAccounting.expected .established .negated).violated = .established ∧
    (art8ReceivedDiscountAccounting.expected .established .established).violated = .negated ∧
    (art8ReceivedDiscountAccounting.expected .negated .negated).violated = .negated ∧
    (art8ReceivedDiscountAccounting.expected .established .negated).dutyApplies = .established := by
  decide

theorem art8_received_discount_unknown_boundaries :
    (art8ReceivedDiscountAccounting.expected .established .undetermined).violated = .undetermined ∧
    (art8ReceivedDiscountAccounting.expected .undetermined .negated).violated = .undetermined ∧
    (art8ReceivedDiscountAccounting.expected .undetermined .established).violated = .negated ∧
    (art8ReceivedDiscountAccounting.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第9条第1款：不得对商品作虚假或者引人误解的商业宣传的禁止边界。 -/
@[legal_model] def art9FalsePublicity :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 9, "1"⟩,
       "经营者不得对其商品的性能、功能、质量、销售状况、用户评价、曾获荣誉等作虚假或者引人误解的商业宣传，欺骗、误导消费者和其他经营者。"⟩
     methods := [.literal]
     conclusion := "经营者（`operator`）对其商品的性能、功能、质量、销售状况、用户评价、曾获荣誉等作虚假或者引人误解的商业宣传，欺骗、误导消费者和其他经营者（`makesFalseOrMisleadingPublicity`）均确认时，违反第9条第1款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第9条第1款经营者不得对商品作虚假或者引人误解的商业宣传的禁止。经营者身份以及是否作虚假或者引人误解的商业宣传、是否欺骗误导消费者和其他经营者作为外部事实提供；第9条第2款通过组织虚假交易、虚假评价等方式帮助其他经营者进行虚假宣传的禁止由独立模型处理；第8条商业贿赂、第12条商业诋毁不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "经营者",
       "对其商品的性能、功能、质量、销售状况、用户评价、曾获荣誉等作虚假或者引人误解的商业宣传，欺骗、误导消费者和其他经营者"
     ] },
   fun operator makesFalseOrMisleadingPublicity =>
     operator.and makesFalseOrMisleadingPublicity⟩

theorem art9_iff (operator makesFalseOrMisleadingPublicity : FactStatus) :
    (art9FalsePublicity.expected operator makesFalseOrMisleadingPublicity) = .established ↔
      operator = .established ∧ makesFalseOrMisleadingPublicity = .established := by
  cases operator <;> cases makesFalseOrMisleadingPublicity <;> decide

theorem art9_negated_iff (operator makesFalseOrMisleadingPublicity : FactStatus) :
    (art9FalsePublicity.expected operator makesFalseOrMisleadingPublicity) = .negated ↔
      operator = .negated ∨ makesFalseOrMisleadingPublicity = .negated := by
  cases operator <;> cases makesFalseOrMisleadingPublicity <;> decide

theorem art9_undetermined_iff (operator makesFalseOrMisleadingPublicity : FactStatus) :
    (art9FalsePublicity.expected operator makesFalseOrMisleadingPublicity) = .undetermined ↔
      operator ≠ .negated ∧ makesFalseOrMisleadingPublicity ≠ .negated ∧ (operator = .undetermined ∨ makesFalseOrMisleadingPublicity = .undetermined) := by
  cases operator <;> cases makesFalseOrMisleadingPublicity <;> decide

theorem art9_boundaries :
    art9FalsePublicity.expected .established .established = .established ∧
    art9FalsePublicity.expected .established .negated = .negated ∧
    art9FalsePublicity.expected .negated .established = .negated ∧
    art9FalsePublicity.expected .negated .negated = .negated := by
  decide

theorem art9_unknown_boundaries :
    art9FalsePublicity.expected .established .undetermined = .undetermined ∧
    art9FalsePublicity.expected .undetermined .established = .undetermined ∧
    art9FalsePublicity.expected .negated .undetermined = .negated ∧
    art9FalsePublicity.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第9条第2款：不得通过组织虚假交易、虚假评价等方式帮助其他经营者进行虚假宣传的禁止边界。 -/
@[legal_model] def art9IllicitAid :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 9, "2"⟩,
       "经营者不得通过组织虚假交易、虚假评价等方式，帮助其他经营者进行虚假或者引人误解的商业宣传。"⟩
     methods := [.literal]
     conclusion := "经营者（`operator`）通过组织虚假交易、虚假评价等方式，帮助其他经营者进行虚假或者引人误解的商业宣传（`helpsOthersViaFakeTransactionsOrReviews`）均确认时，违反第9条第2款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第9条第2款经营者不得通过组织虚假交易、虚假评价等方式帮助其他经营者进行虚假或者引人误解的商业宣传的禁止。经营者身份以及是否组织虚假交易、虚假评价或者以其他方式帮助其他经营者虚假宣传作为外部事实提供；第9条第1款经营者自身虚假宣传的禁止由独立模型处理；法律责任条款不在本模型展开。"
     externalFacts := [
       "经营者",
       "通过组织虚假交易、虚假评价等方式，帮助其他经营者进行虚假或者引人误解的商业宣传"
     ] },
   fun operator helpsOthersViaFakeTransactionsOrReviews =>
     operator.and helpsOthersViaFakeTransactionsOrReviews⟩

theorem art9_aid_iff (operator helpsOthersViaFakeTransactionsOrReviews : FactStatus) :
    (art9IllicitAid.expected operator helpsOthersViaFakeTransactionsOrReviews) = .established ↔
      operator = .established ∧ helpsOthersViaFakeTransactionsOrReviews = .established := by
  cases operator <;> cases helpsOthersViaFakeTransactionsOrReviews <;> decide

theorem art9_aid_negated_iff (operator helpsOthersViaFakeTransactionsOrReviews : FactStatus) :
    (art9IllicitAid.expected operator helpsOthersViaFakeTransactionsOrReviews) = .negated ↔
      operator = .negated ∨ helpsOthersViaFakeTransactionsOrReviews = .negated := by
  cases operator <;> cases helpsOthersViaFakeTransactionsOrReviews <;> decide

theorem art9_aid_undetermined_iff (operator helpsOthersViaFakeTransactionsOrReviews : FactStatus) :
    (art9IllicitAid.expected operator helpsOthersViaFakeTransactionsOrReviews) = .undetermined ↔
      operator ≠ .negated ∧ helpsOthersViaFakeTransactionsOrReviews ≠ .negated ∧ (operator = .undetermined ∨ helpsOthersViaFakeTransactionsOrReviews = .undetermined) := by
  cases operator <;> cases helpsOthersViaFakeTransactionsOrReviews <;> decide

theorem art9_aid_boundaries :
    art9IllicitAid.expected .established .established = .established ∧
    art9IllicitAid.expected .established .negated = .negated ∧
    art9IllicitAid.expected .negated .established = .negated ∧
    art9IllicitAid.expected .negated .negated = .negated := by
  decide

theorem art9_aid_unknown_boundaries :
    art9IllicitAid.expected .established .undetermined = .undetermined ∧
    art9IllicitAid.expected .undetermined .established = .undetermined ∧
    art9IllicitAid.expected .negated .undetermined = .negated ∧
    art9IllicitAid.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第10条第1款：经营者不得以盗窃、贿赂、欺诈、胁迫、电子侵入等不正当手段获取、披露、使用或者允许他人使用权利人商业秘密的禁止边界。 -/
@[legal_model] def art10TradeSecretInfringement :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 10, "1"⟩,
       "经营者不得实施下列侵犯商业秘密的行为：（一）以盗窃、贿赂、欺诈、胁迫、电子侵入或者其他不正当手段获取权利人的商业秘密；（二）披露、使用或者允许他人使用以前项手段获取的权利人的商业秘密；（三）违反保密义务或者违反权利人有关保守商业秘密的要求，披露、使用或者允许他人使用其所掌握的商业秘密；（四）教唆、引诱、帮助他人违反保密义务或者违反权利人有关保守商业秘密的要求，获取、披露、使用或者允许他人使用权利人的商业秘密。"⟩
     methods := [.literal]
     conclusion := "经营者（`operator`）实施第10条第1款所列以不正当手段获取商业秘密、披露使用或者允许他人使用以不正当手段获取的商业秘密、违反保密义务或者权利人保密要求披露使用或者允许他人使用其所掌握的商业秘密、教唆引诱帮助他人违反保密义务或者权利人保密要求获取披露使用或者允许他人使用商业秘密（`commitsEnumeratedTradeSecretInfringement`）均确认时，违反第10条第1款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第10条第1款经营者实施所列四项侵犯商业秘密行为的禁止。经营者身份以及是否实施四项行为之一作为外部事实提供；第10条第2款经营者以外的其他自然人、法人和非法人组织实施第1款所列违法行为的禁止、第10条第3款第三人明知或者应知仍获取披露使用或者允许他人使用商业秘密的禁止、第10条第4款商业秘密定义、第39条侵犯商业秘密的举证责任不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "经营者",
       "实施第10条第1款所列以不正当手段获取商业秘密、披露使用或者允许他人使用以不正当手段获取的商业秘密、违反保密义务或者权利人保密要求披露使用或者允许他人使用其所掌握的商业秘密、教唆引诱帮助他人违反保密义务或者权利人保密要求获取披露使用或者允许他人使用商业秘密的行为"
     ] },
   fun operator commitsEnumeratedTradeSecretInfringement =>
     operator.and commitsEnumeratedTradeSecretInfringement⟩

theorem art10_iff (operator commitsEnumeratedTradeSecretInfringement : FactStatus) :
    (art10TradeSecretInfringement.expected operator commitsEnumeratedTradeSecretInfringement) = .established ↔
      operator = .established ∧ commitsEnumeratedTradeSecretInfringement = .established := by
  cases operator <;> cases commitsEnumeratedTradeSecretInfringement <;> decide

theorem art10_negated_iff (operator commitsEnumeratedTradeSecretInfringement : FactStatus) :
    (art10TradeSecretInfringement.expected operator commitsEnumeratedTradeSecretInfringement) = .negated ↔
      operator = .negated ∨ commitsEnumeratedTradeSecretInfringement = .negated := by
  cases operator <;> cases commitsEnumeratedTradeSecretInfringement <;> decide

theorem art10_undetermined_iff (operator commitsEnumeratedTradeSecretInfringement : FactStatus) :
    (art10TradeSecretInfringement.expected operator commitsEnumeratedTradeSecretInfringement) = .undetermined ↔
      operator ≠ .negated ∧ commitsEnumeratedTradeSecretInfringement ≠ .negated ∧ (operator = .undetermined ∨ commitsEnumeratedTradeSecretInfringement = .undetermined) := by
  cases operator <;> cases commitsEnumeratedTradeSecretInfringement <;> decide

theorem art10_boundaries :
    art10TradeSecretInfringement.expected .established .established = .established ∧
    art10TradeSecretInfringement.expected .established .negated = .negated ∧
    art10TradeSecretInfringement.expected .negated .established = .negated ∧
    art10TradeSecretInfringement.expected .negated .negated = .negated := by
  decide

theorem art10_unknown_boundaries :
    art10TradeSecretInfringement.expected .established .undetermined = .undetermined ∧
    art10TradeSecretInfringement.expected .undetermined .established = .undetermined ∧
    art10TradeSecretInfringement.expected .negated .undetermined = .negated ∧
    art10TradeSecretInfringement.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第10条第2款：经营者以外的其他自然人、法人和非法人组织实施第1款所列违法行为视为侵犯商业秘密的禁止边界。 -/
@[legal_model] def art10NonOperatorInfringement :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 10, "2"⟩,
       "经营者以外的其他自然人、法人和非法人组织实施前款所列违法行为的，视为侵犯商业秘密。"⟩
     methods := [.literal]
     conclusion := "经营者以外的其他自然人、法人和非法人组织（`nonOperatorPersonOrEntity`）实施第10条第1款所列违法行为（`commitsParagraph1TradeSecretInfringement`）均确认时，视为侵犯商业秘密成立；任一明确否定时侵犯商业秘密否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第10条第2款经营者以外的其他自然人、法人和非法人组织实施第10条第1款所列违法行为视为侵犯商业秘密。主体是否属于经营者以外的其他自然人、法人和非法人组织以及是否实施第10条第1款所列违法行为作为外部事实提供；第10条第1款经营者侵犯商业秘密的禁止、第10条第3款第三人的侵犯商业秘密、第39条举证责任不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "经营者以外的其他自然人、法人和非法人组织",
       "实施第10条第1款所列违法行为"
     ] },
   fun nonOperatorPersonOrEntity commitsParagraph1TradeSecretInfringement =>
     nonOperatorPersonOrEntity.and commitsParagraph1TradeSecretInfringement⟩

theorem art10_nonoperator_iff (nonOperatorPersonOrEntity commitsParagraph1TradeSecretInfringement : FactStatus) :
    (art10NonOperatorInfringement.expected nonOperatorPersonOrEntity commitsParagraph1TradeSecretInfringement) = .established ↔
      nonOperatorPersonOrEntity = .established ∧ commitsParagraph1TradeSecretInfringement = .established := by
  cases nonOperatorPersonOrEntity <;> cases commitsParagraph1TradeSecretInfringement <;> decide

theorem art10_nonoperator_negated_iff (nonOperatorPersonOrEntity commitsParagraph1TradeSecretInfringement : FactStatus) :
    (art10NonOperatorInfringement.expected nonOperatorPersonOrEntity commitsParagraph1TradeSecretInfringement) = .negated ↔
      nonOperatorPersonOrEntity = .negated ∨ commitsParagraph1TradeSecretInfringement = .negated := by
  cases nonOperatorPersonOrEntity <;> cases commitsParagraph1TradeSecretInfringement <;> decide

theorem art10_nonoperator_undetermined_iff (nonOperatorPersonOrEntity commitsParagraph1TradeSecretInfringement : FactStatus) :
    (art10NonOperatorInfringement.expected nonOperatorPersonOrEntity commitsParagraph1TradeSecretInfringement) = .undetermined ↔
      nonOperatorPersonOrEntity ≠ .negated ∧ commitsParagraph1TradeSecretInfringement ≠ .negated ∧ (nonOperatorPersonOrEntity = .undetermined ∨ commitsParagraph1TradeSecretInfringement = .undetermined) := by
  cases nonOperatorPersonOrEntity <;> cases commitsParagraph1TradeSecretInfringement <;> decide

theorem art10_nonoperator_boundaries :
    art10NonOperatorInfringement.expected .established .established = .established ∧
    art10NonOperatorInfringement.expected .established .negated = .negated ∧
    art10NonOperatorInfringement.expected .negated .established = .negated ∧
    art10NonOperatorInfringement.expected .negated .negated = .negated := by
  decide

theorem art10_nonoperator_unknown_boundaries :
    art10NonOperatorInfringement.expected .established .undetermined = .undetermined ∧
    art10NonOperatorInfringement.expected .undetermined .established = .undetermined ∧
    art10NonOperatorInfringement.expected .negated .undetermined = .negated ∧
    art10NonOperatorInfringement.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第10条第3款：第三人明知或者应知他人实施第1款所列违法行为仍获取、披露、使用或者允许他人使用该商业秘密视为侵犯商业秘密的禁止边界。 -/
@[legal_model] def art10ThirdPartyInfringement :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 10, "3"⟩,
       "第三人明知或者应知商业秘密权利人的员工、前员工或者其他单位、个人实施本条第一款所列违法行为，仍获取、披露、使用或者允许他人使用该商业秘密的，视为侵犯商业秘密。"⟩
     methods := [.literal]
     conclusion := "第三人明知或者应知商业秘密权利人的员工、前员工或者其他单位、个人实施第10条第1款所列违法行为（`knowsOrShouldKnowOtherCommitsParagraph1Infringement`）仍获取、披露、使用或者允许他人使用该商业秘密（`stillObtainsDisclosesUsesOrPermitsUse`）均确认时，视为侵犯商业秘密成立；任一明确否定时侵犯商业秘密否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第10条第3款第三人明知或者应知商业秘密权利人的员工、前员工或者其他单位、个人实施第10条第1款所列违法行为仍获取、披露、使用或者允许他人使用该商业秘密视为侵犯商业秘密。第三人是否明知或者应知、是否实施第10条第1款所列违法行为、是否仍获取披露使用或者允许他人使用该商业秘密作为外部事实提供；第10条第1款经营者侵犯商业秘密的禁止、第10条第2款经营者以外的主体的侵犯商业秘密、第39条举证责任不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "第三人明知或者应知商业秘密权利人的员工、前员工或者其他单位、个人实施第10条第1款所列违法行为",
       "仍获取、披露、使用或者允许他人使用该商业秘密"
     ] },
   fun knowsOrShouldKnowOtherCommitsParagraph1Infringement stillObtainsDisclosesUsesOrPermitsUse =>
     knowsOrShouldKnowOtherCommitsParagraph1Infringement.and stillObtainsDisclosesUsesOrPermitsUse⟩

theorem art10_thirdparty_iff (knowsOrShouldKnowOtherCommitsParagraph1Infringement stillObtainsDisclosesUsesOrPermitsUse : FactStatus) :
    (art10ThirdPartyInfringement.expected knowsOrShouldKnowOtherCommitsParagraph1Infringement stillObtainsDisclosesUsesOrPermitsUse) = .established ↔
      knowsOrShouldKnowOtherCommitsParagraph1Infringement = .established ∧ stillObtainsDisclosesUsesOrPermitsUse = .established := by
  cases knowsOrShouldKnowOtherCommitsParagraph1Infringement <;> cases stillObtainsDisclosesUsesOrPermitsUse <;> decide

theorem art10_thirdparty_negated_iff (knowsOrShouldKnowOtherCommitsParagraph1Infringement stillObtainsDisclosesUsesOrPermitsUse : FactStatus) :
    (art10ThirdPartyInfringement.expected knowsOrShouldKnowOtherCommitsParagraph1Infringement stillObtainsDisclosesUsesOrPermitsUse) = .negated ↔
      knowsOrShouldKnowOtherCommitsParagraph1Infringement = .negated ∨ stillObtainsDisclosesUsesOrPermitsUse = .negated := by
  cases knowsOrShouldKnowOtherCommitsParagraph1Infringement <;> cases stillObtainsDisclosesUsesOrPermitsUse <;> decide

theorem art10_thirdparty_undetermined_iff (knowsOrShouldKnowOtherCommitsParagraph1Infringement stillObtainsDisclosesUsesOrPermitsUse : FactStatus) :
    (art10ThirdPartyInfringement.expected knowsOrShouldKnowOtherCommitsParagraph1Infringement stillObtainsDisclosesUsesOrPermitsUse) = .undetermined ↔
      knowsOrShouldKnowOtherCommitsParagraph1Infringement ≠ .negated ∧ stillObtainsDisclosesUsesOrPermitsUse ≠ .negated ∧ (knowsOrShouldKnowOtherCommitsParagraph1Infringement = .undetermined ∨ stillObtainsDisclosesUsesOrPermitsUse = .undetermined) := by
  cases knowsOrShouldKnowOtherCommitsParagraph1Infringement <;> cases stillObtainsDisclosesUsesOrPermitsUse <;> decide

theorem art10_thirdparty_boundaries :
    art10ThirdPartyInfringement.expected .established .established = .established ∧
    art10ThirdPartyInfringement.expected .established .negated = .negated ∧
    art10ThirdPartyInfringement.expected .negated .established = .negated ∧
    art10ThirdPartyInfringement.expected .negated .negated = .negated := by
  decide

theorem art10_thirdparty_unknown_boundaries :
    art10ThirdPartyInfringement.expected .established .undetermined = .undetermined ∧
    art10ThirdPartyInfringement.expected .undetermined .established = .undetermined ∧
    art10ThirdPartyInfringement.expected .negated .undetermined = .negated ∧
    art10ThirdPartyInfringement.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第12条：不得编造、传播或者指使他人编造、传播虚假信息或者误导性信息损害其他经营者商业信誉、商品声誉的禁止边界。 -/
@[legal_model] def art12CommercialDefamation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 12, "1"⟩,
       "经营者不得编造、传播或者指使他人编造、传播虚假信息或者误导性信息，损害其他经营者的商业信誉、商品声誉。"⟩
     methods := [.literal]
     conclusion := "经营者（`operator`）编造、传播或者指使他人编造、传播虚假信息或者误导性信息，损害其他经营者的商业信誉、商品声誉（`fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation`）均确认时，违反第12条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第12条经营者不得编造、传播或者指使他人编造、传播虚假信息或者误导性信息损害其他经营者商业信誉、商品声誉的禁止。经营者身份以及是否编造、传播或者指使他人编造、传播虚假信息或者误导性信息、是否损害其他经营者商业信誉或者商品声誉作为外部事实提供；第9条虚假或者引人误解的商业宣传不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "经营者",
       "编造、传播或者指使他人编造、传播虚假信息或者误导性信息，损害其他经营者的商业信誉、商品声誉"
     ] },
   fun operator fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation =>
     operator.and fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation⟩

theorem art12_iff (operator fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation : FactStatus) :
    (art12CommercialDefamation.expected operator fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation) = .established ↔
      operator = .established ∧ fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation = .established := by
  cases operator <;> cases fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation <;> decide

theorem art12_negated_iff (operator fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation : FactStatus) :
    (art12CommercialDefamation.expected operator fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation) = .negated ↔
      operator = .negated ∨ fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation = .negated := by
  cases operator <;> cases fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation <;> decide

theorem art12_undetermined_iff (operator fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation : FactStatus) :
    (art12CommercialDefamation.expected operator fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation) = .undetermined ↔
      operator ≠ .negated ∧ fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation ≠ .negated ∧ (operator = .undetermined ∨ fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation = .undetermined) := by
  cases operator <;> cases fabricatesOrSpreadsFalseOrMisleadingInfoDamagingReputation <;> decide

theorem art12_boundaries :
    art12CommercialDefamation.expected .established .established = .established ∧
    art12CommercialDefamation.expected .established .negated = .negated ∧
    art12CommercialDefamation.expected .negated .established = .negated ∧
    art12CommercialDefamation.expected .negated .negated = .negated := by
  decide

theorem art12_unknown_boundaries :
    art12CommercialDefamation.expected .established .undetermined = .undetermined ∧
    art12CommercialDefamation.expected .undetermined .established = .undetermined ∧
    art12CommercialDefamation.expected .negated .undetermined = .negated ∧
    art12CommercialDefamation.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第13条第2款：不得利用数据和算法、技术、平台规则等妨碍、破坏其他经营者合法提供的网络产品或者服务正常运行的禁止边界。 -/
@[legal_model] def art13NetworkObstruction :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 13, "2"⟩,
       "经营者不得利用数据和算法、技术、平台规则等，通过影响用户选择或者其他方式，实施下列妨碍、破坏其他经营者合法提供的网络产品或者服务正常运行的行为：（一）未经其他经营者同意，在其合法提供的网络产品或者服务中，插入链接、强制进行目标跳转；（二）误导、欺骗、强迫用户修改、关闭、卸载其他经营者合法提供的网络产品或者服务；（三）恶意对其他经营者合法提供的网络产品或者服务实施不兼容；（四）其他妨碍、破坏其他经营者合法提供的网络产品或者服务正常运行的行为。"⟩
     methods := [.literal]
     conclusion := "经营者（`operator`）利用数据和算法、技术、平台规则等，通过影响用户选择或者其他方式，实施第13条第2款所列妨碍、破坏其他经营者合法提供的网络产品或者服务正常运行的行为（`obstructsOthersNetworkProductsOrServices`）均确认时，违反第13条第2款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第13条第2款经营者不得利用数据和算法、技术、平台规则等妨碍、破坏其他经营者合法提供的网络产品或者服务正常运行的禁止。经营者身份以及是否利用数据和算法、技术、平台规则等、是否实施所列四项行为之一作为外部事实提供；第13条第1款网络经营者遵守本法各项规定的一般义务、第13条第3款不正当获取使用其他经营者合法持有数据的禁止、第13条第4款滥用平台规则的禁止不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "经营者",
       "利用数据和算法、技术、平台规则等，通过影响用户选择或者其他方式，实施第13条第2款所列妨碍、破坏其他经营者合法提供的网络产品或者服务正常运行的行为"
     ] },
   fun operator obstructsOthersNetworkProductsOrServices =>
     operator.and obstructsOthersNetworkProductsOrServices⟩

theorem art13_iff (operator obstructsOthersNetworkProductsOrServices : FactStatus) :
    (art13NetworkObstruction.expected operator obstructsOthersNetworkProductsOrServices) = .established ↔
      operator = .established ∧ obstructsOthersNetworkProductsOrServices = .established := by
  cases operator <;> cases obstructsOthersNetworkProductsOrServices <;> decide

theorem art13_negated_iff (operator obstructsOthersNetworkProductsOrServices : FactStatus) :
    (art13NetworkObstruction.expected operator obstructsOthersNetworkProductsOrServices) = .negated ↔
      operator = .negated ∨ obstructsOthersNetworkProductsOrServices = .negated := by
  cases operator <;> cases obstructsOthersNetworkProductsOrServices <;> decide

theorem art13_undetermined_iff (operator obstructsOthersNetworkProductsOrServices : FactStatus) :
    (art13NetworkObstruction.expected operator obstructsOthersNetworkProductsOrServices) = .undetermined ↔
      operator ≠ .negated ∧ obstructsOthersNetworkProductsOrServices ≠ .negated ∧ (operator = .undetermined ∨ obstructsOthersNetworkProductsOrServices = .undetermined) := by
  cases operator <;> cases obstructsOthersNetworkProductsOrServices <;> decide

theorem art13_boundaries :
    art13NetworkObstruction.expected .established .established = .established ∧
    art13NetworkObstruction.expected .established .negated = .negated ∧
    art13NetworkObstruction.expected .negated .established = .negated ∧
    art13NetworkObstruction.expected .negated .negated = .negated := by
  decide

theorem art13_unknown_boundaries :
    art13NetworkObstruction.expected .established .undetermined = .undetermined ∧
    art13NetworkObstruction.expected .undetermined .established = .undetermined ∧
    art13NetworkObstruction.expected .negated .undetermined = .negated ∧
    art13NetworkObstruction.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第13条第3款：不得以不正当方式获取、使用其他经营者合法持有数据的禁止边界。 -/
@[legal_model] def art13DataMisappropriation :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 13, "3"⟩,
       "经营者不得以欺诈、胁迫、避开或者破坏技术管理措施等不正当方式，获取、使用其他经营者合法持有的数据，损害其他经营者的合法权益，扰乱市场竞争秩序。"⟩
     methods := [.literal]
     conclusion := "经营者（`operator`）以欺诈、胁迫、避开或者破坏技术管理措施等不正当方式获取、使用其他经营者合法持有的数据，损害其他经营者的合法权益，扰乱市场竞争秩序（`obtainsOrUsesOthersDataByImproperMeans`）均确认时，违反第13条第3款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第13条第3款经营者不得以不正当方式获取、使用其他经营者合法持有数据的禁止。经营者身份以及是否以欺诈、胁迫、避开或者破坏技术管理措施等不正当方式获取或者使用数据、是否损害其他经营者合法权益并扰乱市场竞争秩序作为外部事实提供；第13条第2款妨碍破坏网络产品或者服务正常运行的禁止、第13条第4款滥用平台规则的禁止不在本模型展开；侵害个人信息权益、数据安全等法律的适用不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "经营者",
       "以欺诈、胁迫、避开或者破坏技术管理措施等不正当方式，获取、使用其他经营者合法持有的数据，损害其他经营者的合法权益，扰乱市场竞争秩序"
     ] },
   fun operator obtainsOrUsesOthersDataByImproperMeans =>
     operator.and obtainsOrUsesOthersDataByImproperMeans⟩

theorem art13_data_iff (operator obtainsOrUsesOthersDataByImproperMeans : FactStatus) :
    (art13DataMisappropriation.expected operator obtainsOrUsesOthersDataByImproperMeans) = .established ↔
      operator = .established ∧ obtainsOrUsesOthersDataByImproperMeans = .established := by
  cases operator <;> cases obtainsOrUsesOthersDataByImproperMeans <;> decide

theorem art13_data_negated_iff (operator obtainsOrUsesOthersDataByImproperMeans : FactStatus) :
    (art13DataMisappropriation.expected operator obtainsOrUsesOthersDataByImproperMeans) = .negated ↔
      operator = .negated ∨ obtainsOrUsesOthersDataByImproperMeans = .negated := by
  cases operator <;> cases obtainsOrUsesOthersDataByImproperMeans <;> decide

theorem art13_data_undetermined_iff (operator obtainsOrUsesOthersDataByImproperMeans : FactStatus) :
    (art13DataMisappropriation.expected operator obtainsOrUsesOthersDataByImproperMeans) = .undetermined ↔
      operator ≠ .negated ∧ obtainsOrUsesOthersDataByImproperMeans ≠ .negated ∧ (operator = .undetermined ∨ obtainsOrUsesOthersDataByImproperMeans = .undetermined) := by
  cases operator <;> cases obtainsOrUsesOthersDataByImproperMeans <;> decide

theorem art13_data_boundaries :
    art13DataMisappropriation.expected .established .established = .established ∧
    art13DataMisappropriation.expected .established .negated = .negated ∧
    art13DataMisappropriation.expected .negated .established = .negated ∧
    art13DataMisappropriation.expected .negated .negated = .negated := by
  decide

theorem art13_data_unknown_boundaries :
    art13DataMisappropriation.expected .established .undetermined = .undetermined ∧
    art13DataMisappropriation.expected .undetermined .established = .undetermined ∧
    art13DataMisappropriation.expected .negated .undetermined = .negated ∧
    art13DataMisappropriation.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第13条第4款：不得滥用平台规则对平台内其他经营者实施虚假交易、虚假评价或者恶意退货等行为的禁止边界。 -/
@[legal_model] def art13PlatformRuleAbuse :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 13, "4"⟩,
       "经营者不得滥用平台规则，直接或者指使他人对其他经营者实施虚假交易、虚假评价或者恶意退货等行为，损害其他经营者的合法权益，扰乱市场竞争秩序。"⟩
     methods := [.literal]
     conclusion := "经营者（`operator`）滥用平台规则，直接或者指使他人对其他经营者实施虚假交易、虚假评价或者恶意退货等行为，损害其他经营者的合法权益，扰乱市场竞争秩序（`abusesPlatformRulesForFakeTransactionsReviewsOrReturns`）均确认时，违反第13条第4款禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第13条第4款经营者不得滥用平台规则对平台内其他经营者实施虚假交易、虚假评价或者恶意退货等行为的禁止。经营者身份以及是否滥用平台规则、是否直接或者指使他人实施虚假交易虚假评价或者恶意退货等行为、是否损害其他经营者合法权益并扰乱市场竞争秩序作为外部事实提供；第13条第2款妨碍破坏网络产品或者服务正常运行的禁止、第13条第3款不正当获取使用数据的禁止、第21条平台经营者公平竞争管理义务不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "经营者",
       "滥用平台规则，直接或者指使他人对其他经营者实施虚假交易、虚假评价或者恶意退货等行为，损害其他经营者的合法权益，扰乱市场竞争秩序"
     ] },
   fun operator abusesPlatformRulesForFakeTransactionsReviewsOrReturns =>
     operator.and abusesPlatformRulesForFakeTransactionsReviewsOrReturns⟩

theorem art13_platform_iff (operator abusesPlatformRulesForFakeTransactionsReviewsOrReturns : FactStatus) :
    (art13PlatformRuleAbuse.expected operator abusesPlatformRulesForFakeTransactionsReviewsOrReturns) = .established ↔
      operator = .established ∧ abusesPlatformRulesForFakeTransactionsReviewsOrReturns = .established := by
  cases operator <;> cases abusesPlatformRulesForFakeTransactionsReviewsOrReturns <;> decide

theorem art13_platform_negated_iff (operator abusesPlatformRulesForFakeTransactionsReviewsOrReturns : FactStatus) :
    (art13PlatformRuleAbuse.expected operator abusesPlatformRulesForFakeTransactionsReviewsOrReturns) = .negated ↔
      operator = .negated ∨ abusesPlatformRulesForFakeTransactionsReviewsOrReturns = .negated := by
  cases operator <;> cases abusesPlatformRulesForFakeTransactionsReviewsOrReturns <;> decide

theorem art13_platform_undetermined_iff (operator abusesPlatformRulesForFakeTransactionsReviewsOrReturns : FactStatus) :
    (art13PlatformRuleAbuse.expected operator abusesPlatformRulesForFakeTransactionsReviewsOrReturns) = .undetermined ↔
      operator ≠ .negated ∧ abusesPlatformRulesForFakeTransactionsReviewsOrReturns ≠ .negated ∧ (operator = .undetermined ∨ abusesPlatformRulesForFakeTransactionsReviewsOrReturns = .undetermined) := by
  cases operator <;> cases abusesPlatformRulesForFakeTransactionsReviewsOrReturns <;> decide

theorem art13_platform_boundaries :
    art13PlatformRuleAbuse.expected .established .established = .established ∧
    art13PlatformRuleAbuse.expected .established .negated = .negated ∧
    art13PlatformRuleAbuse.expected .negated .established = .negated ∧
    art13PlatformRuleAbuse.expected .negated .negated = .negated := by
  decide

theorem art13_platform_unknown_boundaries :
    art13PlatformRuleAbuse.expected .established .undetermined = .undetermined ∧
    art13PlatformRuleAbuse.expected .undetermined .established = .undetermined ∧
    art13PlatformRuleAbuse.expected .negated .undetermined = .negated ∧
    art13PlatformRuleAbuse.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第14条：平台经营者不得强制或者变相强制平台内经营者以低于成本的价格销售商品的禁止边界。 -/
@[legal_model] def art14PlatformForcedLowPrice :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 14, "1"⟩,
       "平台经营者不得强制或者变相强制平台内经营者按照其定价规则，以低于成本的价格销售商品，扰乱市场竞争秩序。"⟩
     methods := [.literal]
     conclusion := "平台经营者（`platformOperator`）强制或者变相强制平台内经营者按照其定价规则，以低于成本的价格销售商品，扰乱市场竞争秩序（`forcesInPlatformOperatorsBelowCost`）均确认时，违反第14条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第14条平台经营者不得强制或者变相强制平台内经营者按照其定价规则以低于成本的价格销售商品的禁止。平台经营者身份以及是否强制或者变相强制、是否按照其定价规则以低于成本的价格销售商品、是否扰乱市场竞争秩序作为外部事实提供；第21条平台经营者公平竞争管理义务、第15条大型企业等经营者滥用优势地位不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "平台经营者",
       "强制或者变相强制平台内经营者按照其定价规则，以低于成本的价格销售商品，扰乱市场竞争秩序"
     ] },
   fun platformOperator forcesInPlatformOperatorsBelowCost =>
     platformOperator.and forcesInPlatformOperatorsBelowCost⟩

theorem art14_iff (platformOperator forcesInPlatformOperatorsBelowCost : FactStatus) :
    (art14PlatformForcedLowPrice.expected platformOperator forcesInPlatformOperatorsBelowCost) = .established ↔
      platformOperator = .established ∧ forcesInPlatformOperatorsBelowCost = .established := by
  cases platformOperator <;> cases forcesInPlatformOperatorsBelowCost <;> decide

theorem art14_negated_iff (platformOperator forcesInPlatformOperatorsBelowCost : FactStatus) :
    (art14PlatformForcedLowPrice.expected platformOperator forcesInPlatformOperatorsBelowCost) = .negated ↔
      platformOperator = .negated ∨ forcesInPlatformOperatorsBelowCost = .negated := by
  cases platformOperator <;> cases forcesInPlatformOperatorsBelowCost <;> decide

theorem art14_undetermined_iff (platformOperator forcesInPlatformOperatorsBelowCost : FactStatus) :
    (art14PlatformForcedLowPrice.expected platformOperator forcesInPlatformOperatorsBelowCost) = .undetermined ↔
      platformOperator ≠ .negated ∧ forcesInPlatformOperatorsBelowCost ≠ .negated ∧ (platformOperator = .undetermined ∨ forcesInPlatformOperatorsBelowCost = .undetermined) := by
  cases platformOperator <;> cases forcesInPlatformOperatorsBelowCost <;> decide

theorem art14_boundaries :
    art14PlatformForcedLowPrice.expected .established .established = .established ∧
    art14PlatformForcedLowPrice.expected .established .negated = .negated ∧
    art14PlatformForcedLowPrice.expected .negated .established = .negated ∧
    art14PlatformForcedLowPrice.expected .negated .negated = .negated := by
  decide

theorem art14_unknown_boundaries :
    art14PlatformForcedLowPrice.expected .established .undetermined = .undetermined ∧
    art14PlatformForcedLowPrice.expected .undetermined .established = .undetermined ∧
    art14PlatformForcedLowPrice.expected .negated .undetermined = .negated ∧
    art14PlatformForcedLowPrice.expected .undetermined .undetermined = .undetermined := by
  decide

/-- 第15条：大型企业等经营者不得滥用优势地位要求中小企业接受明显不合理交易条件或者拖欠账款的禁止边界。 -/
@[legal_model] def art15AbuseAdvantage :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 15, "1"⟩,
       "大型企业等经营者不得滥用自身资金、技术、交易渠道、行业影响力等方面的优势地位，要求中小企业接受明显不合理的付款期限、方式、条件和违约责任等交易条件，拖欠中小企业的货物、工程、服务等账款。"⟩
     methods := [.literal]
     conclusion := "大型企业等经营者（`largeEnterpriseOrOtherOperator`）滥用自身资金、技术、交易渠道、行业影响力等方面的优势地位，要求中小企业接受明显不合理的付款期限、方式、条件和违约责任等交易条件，拖欠中小企业的货物、工程、服务等账款（`abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments`）均确认时，违反第15条禁止成立；任一明确否定时违反否定；无明确否定而仍有未核实项时未定。"
     scopeNote := "只核第15条大型企业等经营者不得滥用自身资金、技术、交易渠道、行业影响力等方面的优势地位要求中小企业接受明显不合理交易条件或者拖欠中小企业账款。主体是否属于大型企业等经营者以及是否具有并滥用优势地位、是否要求明显不合理交易条件或者拖欠账款作为外部事实提供；第14条平台经营者强制低价、第21条平台经营者义务不在本模型展开；中小企业款项支付保障等其他法律法规的适用不在本模型展开；法律责任条款不在本模型展开。"
     externalFacts := [
       "大型企业等经营者",
       "滥用自身资金、技术、交易渠道、行业影响力等方面的优势地位，要求中小企业接受明显不合理的付款期限、方式、条件和违约责任等交易条件，拖欠中小企业的货物、工程、服务等账款"
     ] },
   fun largeEnterpriseOrOtherOperator abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments =>
     largeEnterpriseOrOtherOperator.and abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments⟩

theorem art15_iff (largeEnterpriseOrOtherOperator abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments : FactStatus) :
    (art15AbuseAdvantage.expected largeEnterpriseOrOtherOperator abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments) = .established ↔
      largeEnterpriseOrOtherOperator = .established ∧ abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments = .established := by
  cases largeEnterpriseOrOtherOperator <;> cases abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments <;> decide

theorem art15_negated_iff (largeEnterpriseOrOtherOperator abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments : FactStatus) :
    (art15AbuseAdvantage.expected largeEnterpriseOrOtherOperator abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments) = .negated ↔
      largeEnterpriseOrOtherOperator = .negated ∨ abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments = .negated := by
  cases largeEnterpriseOrOtherOperator <;> cases abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments <;> decide

theorem art15_undetermined_iff (largeEnterpriseOrOtherOperator abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments : FactStatus) :
    (art15AbuseAdvantage.expected largeEnterpriseOrOtherOperator abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments) = .undetermined ↔
      largeEnterpriseOrOtherOperator ≠ .negated ∧ abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments ≠ .negated ∧ (largeEnterpriseOrOtherOperator = .undetermined ∨ abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments = .undetermined) := by
  cases largeEnterpriseOrOtherOperator <;> cases abusesAdvantageDemandingUnreasonableTermsOrDefaultingPayments <;> decide

theorem art15_boundaries :
    art15AbuseAdvantage.expected .established .established = .established ∧
    art15AbuseAdvantage.expected .established .negated = .negated ∧
    art15AbuseAdvantage.expected .negated .established = .negated ∧
    art15AbuseAdvantage.expected .negated .negated = .negated := by
  decide

theorem art15_unknown_boundaries :
    art15AbuseAdvantage.expected .established .undetermined = .undetermined ∧
    art15AbuseAdvantage.expected .undetermined .established = .undetermined ∧
    art15AbuseAdvantage.expected .negated .undetermined = .negated ∧
    art15AbuseAdvantage.expected .undetermined .undetermined = .undetermined := by
  decide

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.Conducts
