import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2025〕12号第八条。事实与个案适用性由外部认定。 -/
namespace CnLaw.Semantics.LaborDisputes.StatutoryExtension
open CnLaw CnLaw.Organization

/-- 三路径为同一合同和判断时点已综合核定的法律事实，不是身份标签。 -/
@[legal_model] structure Facts where
  applies : FactStatus
  originalExpiry : FactStatus
  protection42 : FactStatus
  service17 : FactStatus
  union19 : FactStatus

/-- 两项输出只评价第八条的续延和该条限定的未订书面合同情形。 -/
@[legal_model] def rule : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 8, "1"⟩
                 quotation := "劳动合同期满，有下列情形之一的，人民法院认定劳动合同期限依法自动续延，不属于用人单位未订立书面劳动合同的情形：\n\n（一）劳动合同法第四十二条规定的用人单位不得解除劳动合同的；\n\n（二）劳动合同法实施条例第十七条规定的服务期尚未到期的；\n\n（三）工会法第十九条规定的任期未届满的。" }
     methods := [.literal]
     conclusion := "依法自动续延，并不属于本条所称未订立书面劳动合同的情形。"
     scopeNote := "仅评价本条所列依据；结束时点及其他请求另行核定。"
     externalFacts := ["同一合同、判断时点、适用性、原期限届满及三项完整法定事由。",
       "服务期另有约定的内容与效力；工会职务、任期及法定例外；工伤终止的特别规定。"] },
   fun f =>
     let result := f.applies.and (f.originalExpiry.and
       (f.protection42.or (f.service17.or f.union19)))
     (result, result)⟩

theorem established_spec (f : Facts) :
    ((rule.expected f).1 = .established ↔ f.applies = .established ∧
      f.originalExpiry = .established ∧ (f.protection42 = .established ∨
      f.service17 = .established ∨ f.union19 = .established)) ∧
    ((rule.expected f).2 = .established ↔ f.applies = .established ∧
      f.originalExpiry = .established ∧ (f.protection42 = .established ∨
      f.service17 = .established ∨ f.union19 = .established)) := by
  simp [rule, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem negated_spec (f : Facts) :
    ((rule.expected f).1 = .negated ↔ f.applies = .negated ∨
      f.originalExpiry = .negated ∨ (f.protection42 = .negated ∧
      f.service17 = .negated ∧ f.union19 = .negated)) ∧
    ((rule.expected f).2 = .negated ↔ f.applies = .negated ∨
      f.originalExpiry = .negated ∨ (f.protection42 = .negated ∧
      f.service17 = .negated ∧ f.union19 = .negated)) := by
  simp [rule, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem pending_spec (f : Facts) :
    ((rule.expected f).1 = .undetermined ↔ (rule.expected f).1 ≠ .established ∧
      (rule.expected f).1 ≠ .negated) ∧
    ((rule.expected f).2 = .undetermined ↔ (rule.expected f).2 ≠ .established ∧
      (rule.expected f).2 ≠ .negated) := by
  have h (s : FactStatus) : s = .undetermined ↔ s ≠ .established ∧ s ≠ .negated := by
    cases s <;> decide
  exact ⟨h _, h _⟩

example : rule.expected ⟨.established, .established, .established, .undetermined, .negated⟩ =
    (.established, .established) := by decide
example : rule.expected ⟨.established, .established, .negated, .negated, .undetermined⟩ =
    (.undetermined, .undetermined) := by decide
example : rule.expected ⟨.established, .established, .negated, .negated, .negated⟩ =
    (.negated, .negated) := by decide
example : rule.expected ⟨.established, .established, .negated, .established, .negated⟩ =
    (.established, .established) := by decide
example : rule.expected ⟨.established, .established, .negated, .negated, .established⟩ =
    (.established, .established) := by decide

theorem source_exact :
    rule.reading.source.provision.law = .registered "labor_dispute_interp2" ∧
    rule.reading.source.provision.edition = "2025-07-31" ∧
    rule.reading.source.provision.article = .ordinary 8 ∧
    rule.reading.source.provision.paragraph = "1" := by decide

end CnLaw.Semantics.LaborDisputes.StatutoryExtension
