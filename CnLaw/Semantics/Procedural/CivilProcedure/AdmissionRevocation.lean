import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
namespace CnLaw.Semantics.CivilProcedure.AdmissionRevocation
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  direct : FactStatus
  silence : FactStatus
  explained : FactStatus
  questioned : FactStatus
  unclear : FactStatus
  qualified : FactStatus
  judicialFinding : FactStatus
  excluded : FactStatus
  inconsistent : FactStatus
  withdrawal : FactStatus
  beforeClose : FactStatus
  consent : FactStatus
  coercion : FactStatus
  mistake : FactStatus
  deemedApplicable : FactStatus

@[legal_model] def model : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 9, "1"⟩
                 quotation := "有下列情形之一，当事人在法庭辩论终结前撤销自认的，人民法院应当准许：
（一）经对方当事人同意的；
（二）自认是在受胁迫或者重大误解情况下作出的。" }
     methods := [.literal]
     conclusion := "分别计算形成、排除、不予确认、第九条局部条件及一种结合排除的候选结果。"
     scopeNote := "拟制自认能否撤销由外部判断；第五项为结合第八条排除的候选解释，并非已确定的法律结论。"
     supporting := [{ source := { provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 3, "1"⟩, quotation := "在诉讼过程中，一方当事人陈述的于己不利的事实，或者对于己不利的事实明确表示承认的，另一方当事人无需举证证明。" }, role := .relatedProvision, scopeNote := "相关条款。" },
       { source := { provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 3, "2"⟩, quotation := "在证据交换、询问、调查过程中，或者在起诉状、答辩状、代理词等书面材料中，当事人明确承认于己不利的事实的，适用前款规定。" }, role := .relatedProvision, scopeNote := "相关条款。" },
       { source := { provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 4, "1"⟩, quotation := "一方当事人对于另一方当事人主张的于己不利的事实既不承认也不否认，经审判人员说明并询问后，其仍然不明确表示肯定或者否定的，视为对该事实的承认。" }, role := .relatedProvision, scopeNote := "相关条款。" },
       { source := { provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 7, "1"⟩, quotation := "一方当事人对于另一方当事人主张的于己不利的事实有所限制或者附加条件予以承认的，由人民法院综合案件情况决定是否构成自认。" }, role := .relatedProvision, scopeNote := "相关条款。" },
       { source := { provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 8, "1"⟩, quotation := "《最高人民法院关于适用〈中华人民共和国民事诉讼法〉的解释》第九十六条第一款规定的事实，不适用有关自认的规定。" }, role := .relatedProvision, scopeNote := "相关条款。" },
       { source := { provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 8, "2"⟩, quotation := "自认的事实与已经查明的事实不符的，人民法院不予确认。" }, role := .relatedProvision, scopeNote := "相关条款。" },
       { source := { provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 9, "2"⟩, quotation := "人民法院准许当事人撤销自认的，应当作出口头或者书面裁定。" }, role := .relatedProvision, scopeNote := "相关条款。" }]
     externalFacts := ["自认形成、事实认定、法院裁量、撤销、时间及法定事由。"] },
   fun f =>
     let deemed := f.silence.and (f.explained.and (f.questioned.and f.unclear))
     let qualified := f.qualified.and f.judicialFinding
     let formed := f.direct.or (deemed.or qualified)
     let revocable := f.direct.or ((deemed.and f.deemedApplicable).or qualified)
     let localWithdrawal := revocable.and (f.withdrawal.and (f.beforeClose.and (f.consent.or (f.coercion.or f.mistake))))
     (formed, f.excluded, formed.and f.inconsistent, localWithdrawal,
       localWithdrawal.and f.excluded.not)⟩


/-- Exact source identity, edition, position and quotation; pending is not registration. -/
theorem primary_source_exact :
    model.reading.source = ({ provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 9, "1"⟩, quotation := "有下列情形之一，当事人在法庭辩论终结前撤销自认的，人民法院应当准许：
（一）经对方当事人同意的；
（二）自认是在受胁迫或者重大误解情况下作出的。" } : LawSource.SourceText) := by rfl

theorem support_art3_first_exact :
    model.reading.supporting[0].source = ({ provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 3, "1"⟩, quotation := "在诉讼过程中，一方当事人陈述的于己不利的事实，或者对于己不利的事实明确表示承认的，另一方当事人无需举证证明。" } : LawSource.SourceText) := by rfl

theorem support_art3_second_exact :
    model.reading.supporting[1].source = ({ provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 3, "2"⟩, quotation := "在证据交换、询问、调查过程中，或者在起诉状、答辩状、代理词等书面材料中，当事人明确承认于己不利的事实的，适用前款规定。" } : LawSource.SourceText) := by rfl

theorem support_art4_first_exact :
    model.reading.supporting[2].source = ({ provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 4, "1"⟩, quotation := "一方当事人对于另一方当事人主张的于己不利的事实既不承认也不否认，经审判人员说明并询问后，其仍然不明确表示肯定或者否定的，视为对该事实的承认。" } : LawSource.SourceText) := by rfl

theorem support_art7_first_exact :
    model.reading.supporting[3].source = ({ provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 7, "1"⟩, quotation := "一方当事人对于另一方当事人主张的于己不利的事实有所限制或者附加条件予以承认的，由人民法院综合案件情况决定是否构成自认。" } : LawSource.SourceText) := by rfl

theorem support_art8_first_exact :
    model.reading.supporting[4].source = ({ provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 8, "1"⟩, quotation := "《最高人民法院关于适用〈中华人民共和国民事诉讼法〉的解释》第九十六条第一款规定的事实，不适用有关自认的规定。" } : LawSource.SourceText) := by rfl

theorem support_art8_second_exact :
    model.reading.supporting[5].source = ({ provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 8, "2"⟩, quotation := "自认的事实与已经查明的事实不符的，人民法院不予确认。" } : LawSource.SourceText) := by rfl

theorem support_art9_second_exact :
    model.reading.supporting[6].source = ({ provision := ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2019-10-14", .ordinary 9, "2"⟩, quotation := "人民法院准许当事人撤销自认的，应当作出口头或者书面裁定。" } : LawSource.SourceText) := by rfl

/-- Every input remains admissible: these equations describe all three outcomes. -/
theorem formation_all_statuses (f : Facts) :
    (model.expected f).1 = f.direct.or
      ((f.silence.and (f.explained.and (f.questioned.and f.unclear))).or
        (f.qualified.and f.judicialFinding)) := by rfl

theorem exclusion_all_statuses (f : Facts) :
    (model.expected f).2.1 = f.excluded := by rfl

theorem inconsistency_all_statuses (f : Facts) :
    (model.expected f).2.2.1 =
      (f.direct.or ((f.silence.and (f.explained.and (f.questioned.and f.unclear))).or
        (f.qualified.and f.judicialFinding))).and f.inconsistent := by rfl

theorem local_withdrawal_all_statuses (f : Facts) :
    (model.expected f).2.2.2.1 =
      (f.direct.or (((f.silence.and (f.explained.and (f.questioned.and f.unclear))).and
        f.deemedApplicable).or (f.qualified.and f.judicialFinding))).and
      (f.withdrawal.and (f.beforeClose.and (f.consent.or (f.coercion.or f.mistake)))) := by rfl

theorem combined_all_statuses (f : Facts) :
    (model.expected f).2.2.2.2 =
      ((f.direct.or (((f.silence.and (f.explained.and (f.questioned.and f.unclear))).and
        f.deemedApplicable).or (f.qualified.and f.judicialFinding))).and
      (f.withdrawal.and (f.beforeClose.and (f.consent.or (f.coercion.or f.mistake))))).and
      f.excluded.not := by rfl

theorem formation_spec (f : Facts) :
    (model.expected f).1 = .established ↔
      f.direct = .established ∨
      (f.silence = .established ∧ f.explained = .established ∧
       f.questioned = .established ∧ f.unclear = .established) ∨
      (f.qualified = .established ∧ f.judicialFinding = .established) := by
  simp [model, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem exclusion_spec (f : Facts) :
    (model.expected f).2.1 = .established ↔ f.excluded = .established := by rfl

theorem inconsistency_spec (f : Facts) :
    (model.expected f).2.2.1 = .established ↔
      (f.direct = .established ∨
       (f.silence = .established ∧ f.explained = .established ∧ f.questioned = .established ∧ f.unclear = .established) ∨
       (f.qualified = .established ∧ f.judicialFinding = .established)) ∧ f.inconsistent = .established := by
  simp [model, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem local_withdrawal_spec (f : Facts) :
    (model.expected f).2.2.2.1 = .established ↔
      (f.direct = .established ∨
       ((f.silence = .established ∧ f.explained = .established ∧ f.questioned = .established ∧ f.unclear = .established) ∧ f.deemedApplicable = .established) ∨
       (f.qualified = .established ∧ f.judicialFinding = .established)) ∧
      f.withdrawal = .established ∧ f.beforeClose = .established ∧
      (f.consent = .established ∨ f.coercion = .established ∨ f.mistake = .established) := by
  simp [model, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, and_assoc]

theorem combined_established_spec (f : Facts) :
    (model.expected f).2.2.2.2 = .established ↔
      (model.expected f).2.2.2.1 = .established ∧ f.excluded = .negated := by
  cases h : f.excluded <;>
    simp [model, FactStatus.and_eq_established_iff, FactStatus.not, h]

theorem combined_when_excluded (f : Facts) (h : f.excluded = .established) :
    (model.expected f).2.2.2.2 = .negated := by
  change ((model.expected f).2.2.2.1).and f.excluded.not = .negated
  rw [h]
  cases (model.expected f).2.2.2.1 <;> rfl

theorem combined_when_not_excluded (f : Facts) (h : f.excluded = .negated) :
    (model.expected f).2.2.2.2 = (model.expected f).2.2.2.1 := by
  change ((model.expected f).2.2.2.1).and f.excluded.not = (model.expected f).2.2.2.1
  rw [h]
  cases (model.expected f).2.2.2.1 <;> rfl

theorem combined_when_exclusion_unknown (f : Facts)
    (h : f.excluded = .undetermined)
    (localEstablished : (model.expected f).2.2.2.1 = .established) :
    (model.expected f).2.2.2.2 = .undetermined := by
  change ((model.expected f).2.2.2.1).and f.excluded.not = .undetermined
  rw [h, localEstablished]
  rfl

example : (model.expected ⟨.negated, .established, .established, .negated, .established,
 .negated, .undetermined, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .undetermined⟩).1 = .negated := by decide
example : (model.expected ⟨.established, .negated, .negated, .negated, .negated,
 .negated, .undetermined, .negated, .negated, .established, .established, .established, .negated, .negated, .undetermined⟩).2.2.2.1 = .established := by decide
-- A live pending exclusion remains pending when the local conditions are established.
example : (model.expected ⟨.established, .negated, .negated, .negated, .negated,
 .negated, .undetermined, .undetermined, .negated, .established, .established,
 .established, .negated, .negated, .undetermined⟩).2.2.2.2 = .undetermined := by decide

end CnLaw.Semantics.CivilProcedure.AdmissionRevocation
