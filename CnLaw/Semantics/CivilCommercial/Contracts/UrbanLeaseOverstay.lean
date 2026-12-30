import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.InvalidConsequences

/-! 法释〔2009〕11号经法释〔2020〕17号修正，第十三条；适用及时间效力须外部核定。 -/
namespace CnLaw.Semantics.CivilCommercial.UrbanLeaseOverstay
open CnLaw Organization FactStatus

@[legal_model] structure Facts where
  applicable : FactStatus
  invalid : FactStatus
  expired : FactStatus
  terminated : FactStatus
  duty : FactStatus
  overdue : FactStatus
  claim : FactStatus

/-- 否定仅表示该条支持条件未成立，而非其他请求权不存在。 -/
@[legal_model] def rule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "urban_house_lease_interp"
       "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释",
       "2021-01-01", 13, "1"⟩,
       "房屋租赁合同无效、履行期限届满或者解除，出租人请求负有腾房义务的次承租人支付逾期腾房占有使用费的，人民法院应予支持。"⟩
     methods := [.literal]
     conclusion := "三种事件之一成立且其余条件具备时支持该请求。"
     scopeNote := "适用范围及时间效力另核；未具备条件不排除其他请求。"
     externalFacts := ["适用范围和时间效力", "合同无效、期限届满或解除", "腾房义务、逾期、出租人请求"] },
   fun f => (((f.applicable.and ((f.invalid.or f.expired).or f.terminated)).and f.duty).and f.overdue).and f.claim⟩

theorem rule_established (f : Facts) :
  rule.expected f = .established ↔
    f.applicable = .established ∧
    (f.invalid = .established ∨ f.expired = .established ∨ f.terminated = .established) ∧
    f.duty = .established ∧ f.overdue = .established ∧ f.claim = .established := by
  simp only [rule, and_eq_established_iff, or_eq_established_iff]
  simp only [and_assoc, or_assoc]

theorem rule_negated (f : Facts) :
  rule.expected f = .negated ↔
    f.applicable = .negated ∨
    (f.invalid = .negated ∧ f.expired = .negated ∧ f.terminated = .negated) ∨
    f.duty = .negated ∨ f.overdue = .negated ∨ f.claim = .negated := by
  simp only [rule, and_eq_negated_iff, or_eq_negated_iff]
  simp only [and_assoc, or_assoc]

theorem rule_undetermined (f : Facts) :
  rule.expected f = .undetermined ↔
    ¬ (f.applicable = .established ∧
      (f.invalid = .established ∨ f.expired = .established ∨ f.terminated = .established) ∧
      f.duty = .established ∧ f.overdue = .established ∧ f.claim = .established) ∧
    ¬ (f.applicable = .negated ∨
      (f.invalid = .negated ∧ f.expired = .negated ∧ f.terminated = .negated) ∨
      f.duty = .negated ∨ f.overdue = .negated ∨ f.claim = .negated) := by
  rw [← rule_established, ← rule_negated]
  cases h : rule.expected f <;> simp

/-- 法源身份、版次、条款位置与引文共同固定；不替代官方语料核验。 -/
theorem source_text_exact :
    rule.reading.source =
      ⟨⟨.pending "urban_house_lease_interp"
        "最高人民法院关于审理城镇房屋租赁合同纠纷案件具体应用法律若干问题的解释",
        "2021-01-01", .ordinary 13, "1"⟩,
        "房屋租赁合同无效、履行期限届满或者解除，出租人请求负有腾房义务的次承租人支付逾期腾房占有使用费的，人民法院应予支持。"⟩ := rfl

example : rule.expected ⟨.established, .undetermined, .negated, .established,
  .established, .established, .established⟩ = .established := rfl
example : rule.expected ⟨.established, .negated, .negated, .established,
  .established, .negated, .established⟩ = .negated := rfl
example : rule.expected ⟨.established, .negated, .negated, .established,
  .undetermined, .established, .established⟩ = .undetermined := rfl
end CnLaw.Semantics.CivilCommercial.UrbanLeaseOverstay
