import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2016〕1号第26条，法释〔2020〕19号修正，2021-01-01施行。 -/
namespace CnLaw.Semantics.PatentCessationPublicInterest
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  infringement : FactStatus
  request : FactStatus
  nationalInterest : FactStatus
  publicInterest : FactStatus
  courtChoosesAlternative : FactStatus

/-- 分量依次表示支持停止、判付合理费用的条件性依据。 -/
@[legal_model] def rule : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）", "2020-12-23", .ordinary 26, "1"⟩
                 quotation := "被告构成对专利权的侵犯，权利人请求判令其停止侵权行为的，人民法院应予支持，但基于国家利益、公共利益的考量，人民法院可以不判令被告停止被诉行为，而判令其支付相应的合理费用。" }
     methods := [.literal]
     conclusion := "侵权和请求成立时支持停止；有国家利益或公共利益考量且法院选择替代时，不判停止并判付相应合理费用。"
     scopeNote := "法院选择与公益事实均由外部认定；本条以外的例外、费用数额和其他责任未决定。"
     externalFacts := ["侵权、请求、国家利益、公共利益及法院裁量选择。"] },
   fun f =>
     let scope := f.infringement.and f.request
     let alternative := (f.nationalInterest.or f.publicInterest).and f.courtChoosesAlternative
     (scope.and alternative.not, scope.and alternative)⟩

theorem components (f : Facts) :
    ((rule.expected f).1 = .established ↔
      f.infringement = .established ∧ f.request = .established ∧
      ((f.nationalInterest = .negated ∧ f.publicInterest = .negated) ∨
        f.courtChoosesAlternative = .negated)) ∧
    ((rule.expected f).2 = .established ↔
      f.infringement = .established ∧ f.request = .established ∧
      (f.nationalInterest = .established ∨ f.publicInterest = .established) ∧
      f.courtChoosesAlternative = .established) := by
  simp only [rule, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.or_eq_established_iff, and_assoc, iff_self, true_and]

/-- Every returned pair, including pending statuses, is fixed in order. -/
theorem output_pair (f : Facts) (stop fee : FactStatus) :
    rule.expected f = (stop, fee) ↔
      (rule.expected f).1 = stop ∧ (rule.expected f).2 = fee := by
  cases h : rule.expected f with
  | mk a b => simp

theorem negated_components (f : Facts) :
    ((rule.expected f).1 = .negated ↔
      f.infringement = .negated ∨ f.request = .negated ∨
      ((f.nationalInterest = .established ∨ f.publicInterest = .established) ∧
        f.courtChoosesAlternative = .established)) ∧
    ((rule.expected f).2 = .negated ↔
      f.infringement = .negated ∨ f.request = .negated ∨
      (f.nationalInterest = .negated ∧ f.publicInterest = .negated) ∨
      f.courtChoosesAlternative = .negated) := by
  simp only [rule, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.or_eq_established_iff, or_assoc, iff_self, true_and]

theorem undetermined_components (f : Facts) :
    ((rule.expected f).1 = .undetermined ↔
      (rule.expected f).1 ≠ .established ∧ (rule.expected f).1 ≠ .negated) ∧
    ((rule.expected f).2 = .undetermined ↔
      (rule.expected f).2 ≠ .established ∧ (rule.expected f).2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔
      x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _⟩

theorem public_interest_without_choice :
    rule.expected ⟨.established, .established, .negated, .established, .negated⟩ =
    (.established, .negated) := by decide

theorem no_infringement :
    rule.expected ⟨.negated, .established, .established, .negated, .established⟩ =
    (.negated, .negated) := by decide

theorem ordinary : rule.expected ⟨.established, .established, .negated, .negated, .negated⟩ =
    (.established, .negated) := by decide

theorem alternative : rule.expected ⟨.established, .established, .negated, .established, .established⟩ =
    (.negated, .established) := by decide

theorem choice_pending : rule.expected ⟨.established, .established, .negated, .established, .undetermined⟩ =
    (.undetermined, .undetermined) := by decide

theorem interest_pending : rule.expected ⟨.established, .established, .negated, .undetermined, .established⟩ =
    (.undetermined, .undetermined) := by decide

theorem no_request : rule.expected ⟨.established, .negated, .established, .negated, .established⟩ =
    (.negated, .negated) := by decide

theorem source_exact :
    rule.reading.source.provision.law = .pending "patent_infringement_interpretation_2" "最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）" ∧
    rule.reading.source.provision.edition = "2020-12-23" ∧
    rule.reading.source.provision.article = .ordinary 26 ∧
    rule.reading.source.provision.paragraph = "1" ∧
    rule.reading.source.quotation = "被告构成对专利权的侵犯，权利人请求判令其停止侵权行为的，人民法院应予支持，但基于国家利益、公共利益的考量，人民法院可以不判令被告停止被诉行为，而判令其支付相应的合理费用。" := by repeat constructor

theorem source_mismatch :
    rule.reading.source.provision.article ≠ .ordinary 25 ∧
    rule.reading.source.provision.article ≠ .ordinary 27 ∧
    rule.reading.source.provision.paragraph ≠ "2" ∧
    rule.reading.source.provision.edition ≠ "2016-01-25" ∧
    rule.reading.source.provision.law ≠ .registered "cn_03_003" := by decide

end CnLaw.Semantics.PatentCessationPublicInterest
