import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 汇票保证责任、足额付款与清偿后的追索
《中华人民共和国票据法》（2004-08-28 修正施行）第49–52条。
https://fgw.sh.gov.cn/ys-hqjrfw-1.3.4.1-h5/20240821/cbe7d44a0c99404eb958661c944fb235.html

境内纸质汇票。默认已完成第45至48条保证行为效力核查，每次固定一名持票人、
一笔主债务和一名保证人。第51条按该汇票完整的保证人名册判断。其他抗辩、时效、追索保全及金额均另核。
-/

namespace CnLaw.Semantics.Bills.GuaranteeLiability
open CnLaw CnLaw.Organization

@[legal_source] def art49p1 : LawSource.SourceText :=
  .inEdition ⟨"cn_03_009", "2004-08-28"⟩ 49 "1"
    "保证人对合法取得汇票的持票人所享有的汇票权利，承担保证责任。但是，被保证人的债务因汇票记载事项欠缺而无效的除外。"

@[legal_source] def art50p1 : LawSource.SourceText :=
  .inEdition ⟨"cn_03_009", "2004-08-28"⟩ 50 "1"
    "被保证的汇票，保证人应当与被保证人对持票人承担连带责任。汇票到期后得不到付款的，持票人有权向保证人请求付款，保证人应当足额付款。"

@[legal_source] def art51p1 : LawSource.SourceText :=
  .inEdition ⟨"cn_03_009", "2004-08-28"⟩ 51 "1"
    "保证人为二人以上的，保证人之间承担连带责任。"

@[legal_source] def art52p1 : LawSource.SourceText :=
  .inEdition ⟨"cn_03_009", "2004-08-28"⟩ 52 "1"
    "保证人清偿汇票债务后，可以行使持票人对被保证人及其前手的追索权。"

@[legal_model] def liability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art49p1
     methods := [.literal]
     conclusion := "合法取得且不属于第49条但书时，保证人就持票人的汇票权利承担保证责任。"
     scopeNote := "仅欠缺记载或仅有其他无效原因，不自动适用形式欠缺但书。"
     externalFacts := ["持票人合法取得该汇票、被保证人的债务是否因记载事项欠缺而无效。"] },
   fun acquired invalidForOmission => acquired.and invalidForOmission.not⟩

theorem guarantee_iff (a i : FactStatus) :
    (liability.expected a i = .established ↔ a = .established ∧ i = .negated) ∧
    (liability.expected a i = .negated ↔ a = .negated ∨ i = .established) := by
  cases a <;> cases i <;> decide

theorem guarantee_pending :
    liability.expected .established .undetermined = .undetermined ∧
    liability.expected .undetermined .established = .negated := by decide

/-- 依次返回对持票人的连带责任、持票人请求付款权、已提出该请求时的足额付款义务。 -/
@[legal_model] def collection : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art50p1
     methods := [.literal, .systematic]
     conclusion := "连带责任成立不等于已发生到期不付。请求权和请求后的足额付款义务分列。"
     scopeNote := "按第49条核定保证责任。第三项指依据该请求产生的义务，不判定迟延或执行金额。"
     externalFacts := ["第49条两项事实、汇票到期后未获付款、持票人已向保证人请求付款。"] },
   fun acquired invalidForOmission unpaid requested =>
     let owed := liability.expected acquired invalidForOmission
     let claim := owed.and unpaid
     (owed, claim, claim.and requested)⟩

theorem demand_iff (a i u r : FactStatus) :
    (collection.expected a i u r).1 = liability.expected a i ∧
    ((collection.expected a i u r).2.1 = .established ↔
      (a = .established ∧ i = .negated) ∧ u = .established) ∧
    ((collection.expected a i u r).2.1 = .negated ↔
      (a = .negated ∨ i = .established) ∨ u = .negated) := by
  simp [collection, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    (guarantee_iff a i).1, (guarantee_iff a i).2]

theorem payment_iff (a i u r : FactStatus) :
    ((collection.expected a i u r).2.2 = .established ↔
      ((a = .established ∧ i = .negated) ∧ u = .established) ∧ r = .established) ∧
    ((collection.expected a i u r).2.2 = .negated ↔
      ((a = .negated ∨ i = .established) ∨ u = .negated) ∨ r = .negated) := by
  simp [collection, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    (guarantee_iff a i).1, (guarantee_iff a i).2]

theorem request_missing :
    collection.expected .established .negated .established .undetermined =
      (.established, .established, .undetermined) ∧
    collection.expected .established .negated .negated .established =
      (.established, .negated, .negated) := by decide

/-- 同一保证人有多次记载不增加保证人数。名册不完整时传 none。 -/
@[legal_model] def joint : LegalModel (Option (List Nat) → Option Bool) :=
  ⟨{ source := art51p1
     methods := [.literal]
     conclusion := "同一汇票有至少两名不同保证人时，保证人之间承担连带责任。"
     scopeNote := "只判保证人之间的关系，单一保证人仍可能与被保证人对外连带。"
     externalFacts := ["同一汇票的完整有效保证人名册，每人对应唯一编号。"] },
   fun roster => roster.map fun ids => ids.any fun x => ids.any fun y => decide (x ≠ y)⟩

theorem joint_iff (ids : List Nat) :
    joint.expected (some ids) = some true ↔ ∃ x ∈ ids, ∃ y ∈ ids, x ≠ y := by
  simp [joint]

theorem joint_none_iff (roster : Option (List Nat)) :
    joint.expected roster = none ↔ roster = none := by
  cases roster <;> simp [joint]

theorem duplicate_identity (x : Nat) :
    joint.expected (some [x, x]) = some false ∧ joint.expected none = none := by
  simp [joint]

@[legal_model] def reimbursement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art52p1
     methods := [.literal]
     conclusion := "清偿后可行使持票人对被保证人及其前手的追索权。"
     scopeNote := "限持票人对该对象原有的可行使追索权，不扩张至任意签章人。"
     externalFacts := ["该保证人已清偿汇票债务、对象是被保证人、对象是该被保证人的前手。"] },
   fun paid principal predecessor => paid.and (principal.or predecessor)⟩

theorem recourse_iff (p d e : FactStatus) :
    (reimbursement.expected p d e = .established ↔
      p = .established ∧ (d = .established ∨ e = .established)) ∧
    (reimbursement.expected p d e = .negated ↔
      p = .negated ∨ (d = .negated ∧ e = .negated)) := by
  cases p <;> cases d <;> cases e <;> decide

theorem not_paid (d e : FactStatus) :
    reimbursement.expected .negated d e = .negated := rfl

/-! ## 逐款核验

下列枚举区分同款中的规范分量。逐字匹配抽取记录后，再用对应原文解码。
这些投影核对文本覆盖，具体事实如何改变结论由上面的函数和定理约束。 -/

@[legal_model, legal_non_action] inductive Clause where
  | guarantee
  | externalLiability
  | demand
  | fullPayment
  | multipleGuarantors
  | recourse
  deriving DecidableEq, Repr

@[legal_model] def guaranteeText : LegalModel (List Clause) :=
  art49p1.literalModel "保证人对合法取得汇票的持票人所享有的汇票权利，承担保证责任。但是，被保证人的债务因汇票记载事项欠缺而无效的除外"
    "仅核第49条第1款中本分量的文本对应。" [.guarantee]

@[legal_model] def guaranteeMap : LegalModel.EnumerationMapping guaranteeText :=
  guaranteeText.mapSingleExplicit "保证人对合法取得汇票的持票人所享有的汇票权利，承担保证责任。但是，被保证人的债务因汇票记载事项欠缺而无效的除外" [.guarantee]

@[norm_projection] def guaranteeProjection : LegalModel.EnumerationProjection guaranteeText :=
  guaranteeMap.statement .duty "保证人"
    (decode := guaranteeMap.decodeExact
      "对合法取得汇票的持票人所享有的汇票权利承担保证责任"
      "保证人对合法取得汇票的持票人所享有的汇票权利，承担保证责任。但是，被保证人的债务因汇票记载事项欠缺而无效的除外")
    (prerequisites := ["持票人合法取得汇票"])
    (exceptions := ["被保证人的债务因汇票记载事项欠缺而无效"])

@[legal_model] def externalLiabilityText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ 50 "1"
    "被保证的汇票，保证人应当与被保证人对持票人承担连带责任。").literalModel "被保证的汇票，保证人应当与被保证人对持票人承担连带责任"
    "仅核第50条第1款中本分量的文本对应。" [.externalLiability]

@[legal_model] def externalLiabilityMap : LegalModel.EnumerationMapping externalLiabilityText :=
  externalLiabilityText.mapSingleExplicit "被保证的汇票，保证人应当与被保证人对持票人承担连带责任" [.externalLiability]

@[norm_projection] def externalLiabilityProjection : LegalModel.EnumerationProjection externalLiabilityText :=
  externalLiabilityMap.statement .duty "保证人"
    (decode := externalLiabilityMap.decodeExact
      "与被保证人对持票人承担连带责任"
      "被保证的汇票，保证人应当与被保证人对持票人承担连带责任")
    (prerequisites := ["汇票被保证"])

@[legal_model] def demandText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ 50 "1"
    "汇票到期后得不到付款的，持票人有权向保证人请求付款").literalModel "汇票到期后得不到付款的，持票人有权向保证人请求付款"
    "仅核第50条第1款中本分量的文本对应。" [.demand]

@[legal_model] def demandMap : LegalModel.EnumerationMapping demandText :=
  demandText.mapSingleExplicit "汇票到期后得不到付款的，持票人有权向保证人请求付款" [.demand]

@[norm_projection] def demandProjection : LegalModel.EnumerationProjection demandText :=
  demandMap.statement .right "持票人"
    (decode := demandMap.decodeExact
      "向保证人请求付款"
      "汇票到期后得不到付款的，持票人有权向保证人请求付款")
    (prerequisites := ["汇票到期后得不到付款"])
    (proceduralTiming := some "汇票到期后")

@[legal_model] def fullPaymentText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ 50 "1"
    "保证人应当足额付款。").literalModel "保证人应当足额付款"
    "仅核第50条第1款中本分量的文本对应。" [.fullPayment]

@[legal_model] def fullPaymentMap : LegalModel.EnumerationMapping fullPaymentText :=
  fullPaymentText.mapSingleExplicit "保证人应当足额付款" [.fullPayment]

@[norm_projection] def fullPaymentProjection : LegalModel.EnumerationProjection fullPaymentText :=
  fullPaymentMap.statement .duty "保证人"
    (decode := fullPaymentMap.decodeExact
      "足额付款"
      "保证人应当足额付款")
    (prerequisites := ["持票人请求付款"])
    (quantityConstraint := some "足额")

@[legal_model] def multipleGuarantorsText : LegalModel (List Clause) :=
  art51p1.literalModel "保证人为二人以上的，保证人之间承担连带责任"
    "仅核第51条第1款中本分量的文本对应。" [.multipleGuarantors]

@[legal_model] def multipleGuarantorsMap : LegalModel.EnumerationMapping multipleGuarantorsText :=
  multipleGuarantorsText.mapSingleExplicit "保证人为二人以上的，保证人之间承担连带责任" [.multipleGuarantors]

@[norm_projection] def multipleGuarantorsProjection : LegalModel.EnumerationProjection multipleGuarantorsText :=
  multipleGuarantorsMap.statement .duty "保证人（二人以上）"
    (decode := multipleGuarantorsMap.decodeExact
      "保证人之间承担连带责任"
      "保证人为二人以上的，保证人之间承担连带责任")
    (prerequisites := ["保证人为二人以上"])

@[legal_model] def recourseText : LegalModel (List Clause) :=
  art52p1.literalModel "保证人清偿汇票债务后，可以行使持票人对被保证人及其前手的追索权"
    "仅核第52条第1款中本分量的文本对应。" [.recourse]

@[legal_model] def recourseMap : LegalModel.EnumerationMapping recourseText :=
  recourseText.mapSingleExplicit "保证人清偿汇票债务后，可以行使持票人对被保证人及其前手的追索权" [.recourse]

@[norm_projection] def recourseProjection : LegalModel.EnumerationProjection recourseText :=
  recourseMap.statement .permission "保证人"
    (decode := recourseMap.decodeExact
      "行使持票人对被保证人及其前手的追索权"
      "保证人清偿汇票债务后，可以行使持票人对被保证人及其前手的追索权")
    (prerequisites := ["保证人清偿汇票债务后"])
    (proceduralTiming := some "清偿汇票债务后")

end CnLaw.Semantics.Bills.GuaranteeLiability
