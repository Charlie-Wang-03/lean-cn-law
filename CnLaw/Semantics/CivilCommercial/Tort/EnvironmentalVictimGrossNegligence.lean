import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 第25条重大过失减责与第17条第2款第三人抗辩的区别。
最高人民法院生态环境侵权责任司法解释，2026年7月27日修正，8月15日施行。
事实、具体裁量与时际适用须独立核定。 -/
namespace CnLaw.Semantics.Tort.EnvironmentalVictimGrossNegligence
open CnLaw CnLaw.Organization

/-- 两项分别是减责裁量前提、第三人抗辩不支持的前提。 -/
@[legal_model] structure Assessment where
  reductionBasis : FactStatus
  rejectThirdPartyDefence : FactStatus

@[legal_model] def assessment : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Assessment) :=
  ⟨{ source := { provision := ⟨.registered "ecological_tort_interp", "2026-07-27", .ordinary 25, "1"⟩
                 quotation := "被侵权人对同一污染环境、破坏生态行为造成损害的发生或者扩大有重大过失，侵权人请求减轻责任的，人民法院可以予以支持。" }
     methods := [.literal, .systematic]
     conclusion := "同一行为致损，发生或扩大有重大过失且侵权人请求减责时，可以支持；仅以第三人过错致损主张免责或减责不予支持。"
     scopeNote := "仅判断各自条款的依据；允许裁量并非必然支持，不决定其他依据、比例、程序或个案时际适用。"
     supporting := [{ source := { provision := ⟨.registered "ecological_tort_interp", "2026-07-27", .ordinary 17, "2"⟩
                                  quotation := "侵权人以损害是由第三人过错造成的为由，主张不承担责任或者减轻责任的，人民法院不予支持。" }
                      role := .relatedProvision
                      scopeNote := "仅针对以第三人过错为由的免责或减责主张。" }]
     assumptions := ["三值逻辑保留未核事实；第三人抗辩与被侵权人过失可同时存在。"]
     externalFacts := ["同一生态环境侵权行为造成的损害", "被侵权人对发生及扩大的重大过失", "侵权人减责请求", "第三人过错致损抗辩及免责或减责主张"] },
   fun same occurrence enlargement request third claim =>
     ⟨same.and (request.and (occurrence.or enlargement)), third.and claim⟩⟩

theorem assessment_spec (s o e r t c : FactStatus) :
    ((assessment.expected s o e r t c).reductionBasis = .established ↔
      s = .established ∧ r = .established ∧ (o = .established ∨ e = .established)) ∧
    ((assessment.expected s o e r t c).reductionBasis = .negated ↔
      s = .negated ∨ r = .negated ∨ (o = .negated ∧ e = .negated)) ∧
    ((assessment.expected s o e r t c).rejectThirdPartyDefence = .established ↔
      t = .established ∧ c = .established) ∧
    ((assessment.expected s o e r t c).rejectThirdPartyDefence = .negated ↔
      t = .negated ∨ c = .negated) := by
  cases s <;> cases o <;> cases e <;> cases r <;> cases t <;> cases c <;> decide

/-- 成立、否定之外保持待核；与成立及否定的完整要件共同刻画全体输入。 -/
theorem assessment_pending (s o e r t c : FactStatus) :
    ((assessment.expected s o e r t c).reductionBasis = .undetermined ↔
      (assessment.expected s o e r t c).reductionBasis ≠ .established ∧
      (assessment.expected s o e r t c).reductionBasis ≠ .negated) ∧
    ((assessment.expected s o e r t c).rejectThirdPartyDefence = .undetermined ↔
      (assessment.expected s o e r t c).rejectThirdPartyDefence ≠ .established ∧
      (assessment.expected s o e r t c).rejectThirdPartyDefence ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔
      x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _⟩

example : assessment.expected .established .negated .established .established .established .established =
    ⟨.established, .established⟩ := by rfl
example : (assessment.expected .established .undetermined .negated .established .negated .established).reductionBasis =
    .undetermined := by decide
example : (assessment.expected .undetermined .established .negated .established .negated .established).reductionBasis =
    .undetermined := by decide
example : (assessment.expected .established .established .negated .negated .negated .established).reductionBasis =
    .negated := by decide

theorem exact_sources :
    assessment.reading.source =
      { provision := ⟨.registered "ecological_tort_interp", "2026-07-27", .ordinary 25, "1"⟩
        quotation := "被侵权人对同一污染环境、破坏生态行为造成损害的发生或者扩大有重大过失，侵权人请求减轻责任的，人民法院可以予以支持。" } ∧
    assessment.supporting =
      [{ provision := ⟨.registered "ecological_tort_interp", "2026-07-27", .ordinary 17, "2"⟩
         quotation := "侵权人以损害是由第三人过错造成的为由，主张不承担责任或者减轻责任的，人民法院不予支持。" }] := by constructor <;> rfl
end CnLaw.Semantics.Tort.EnvironmentalVictimGrossNegligence
