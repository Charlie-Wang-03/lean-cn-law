import CnLaw.Semantics.Procedural.CivilProcedure.DocumentProduction
/-! 第95条（2019年修正，2020年5月1日起施行），与第48条比较。
https://www.court.gov.cn/zixun/xiangqing/212721.html -/
namespace CnLaw.Semantics.CivilProcedure.GeneralEvidenceRefusal
open CnLaw CnLaw.Organization
open CnLaw.Semantics.CivilProcedure.DocumentProduction

/-- 同一证据、控制人、待证事实；举证责任和不利内容主张属于同一当事人。 -/
@[legal_model] structure Facts where
  control : FactStatus
  refusal : FactStatus
  goodCause : FactStatus
  burden : FactStatus
  adverseClaim : FactStatus

@[legal_model] def generalInference : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 95, "1"⟩,
      "一方当事人控制证据无正当理由拒不提交，对待证事实负有举证责任的当事人主张该证据的内容不利于控制人的，人民法院可以认定该主张成立。"⟩
     methods := [.literal]
     conclusion := "法院可以认定负担人关于证据内容不利于控制人的主张成立。"
     scopeNote := "权限不等于必须或已经认定；拒绝不等于单纯尚未提交；不判断最终胜败。"
     assumptions := ["各字段均关于同一证据、控制人、待证事实及负担人的同一主张。"]
     externalFacts := ["控制、拒交、正当理由、举证责任和不利内容主张。"] },
   fun f => f.control.and (f.refusal.and (f.goodCause.not.and (f.burden.and f.adverseClaim)))⟩

@[legal_model] def compared : LegalModel (Facts → Conduct → FactStatus × (FactStatus × FactStatus)) :=
  ⟨{ source := generalInference.reading.source
     methods := [.literal, .systematic]
     conclusion := "依次输出第95条不利内容主张、第48条第一款书证内容、第二款待证事实认定权限。"
     scopeNote := "第48条适用于其书证场景；权限并非强制认定；两组输入各自核定。"
     supporting := [
       { source := inference.reading.source, role := .relatedProvision, scopeNote := "第48条第一款的书证内容认定。" },
       .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 48, "2"⟩,
       "控制书证的当事人存在《最高人民法院关于适用〈中华人民共和国民事诉讼法〉的解释》第一百一十三条规定情形的，人民法院可以认定对方当事人主张以该书证证明的事实为真实。"⟩ "第二款事实认定。",
       .related ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 113, "1"⟩,
       "持有书证的当事人以妨碍对方当事人使用为目的，毁灭有关书证或者实施其他致使书证不能使用行为的，人民法院可以依照民事诉讼法第一百一十四条规定，对其处以罚款、拘留。"⟩ "第二款所指情形；处罚不在本模型计算。"]
     assumptions := ["两组输入独立；同一证据须由调用方核定。"]
     externalFacts := ["一般证据及书证各项要件。"] },
   fun f d => (generalInference.expected f, inference.expected d)⟩

theorem compared_components (f : Facts) (d : Conduct) :
    ((compared.expected f d).1 = .established ↔ f.control = .established ∧ f.refusal = .established ∧ f.goodCause = .negated ∧ f.burden = .established ∧ f.adverseClaim = .established) ∧
    ((compared.expected f d).1 = .negated ↔ f.control = .negated ∨ f.refusal = .negated ∨ f.goodCause = .established ∨ f.burden = .negated ∨ f.adverseClaim = .negated) ∧
    ((compared.expected f d).2.1 = .established ↔ d.controls = .established ∧ d.refused = .established ∧ d.goodCause = .negated ∧ d.contentClaim = .established) ∧
    ((compared.expected f d).2.1 = .negated ↔ d.controls = .negated ∨ d.refused = .negated ∨ d.goodCause = .established ∨ d.contentClaim = .negated) ∧
    ((compared.expected f d).2.2 = .established ↔ d.controls = .established ∧ d.holds = .established ∧ d.obstructionPurpose = .established ∧ (d.destroyed = .established ∨ d.otherActMakingUnusable = .established) ∧ d.factClaim = .established) ∧
    ((compared.expected f d).2.2 = .negated ↔ d.controls = .negated ∨ d.holds = .negated ∨ d.obstructionPurpose = .negated ∨ (d.destroyed = .negated ∧ d.otherActMakingUnusable = .negated) ∨ d.factClaim = .negated) := by
  simp [compared, generalInference, inference, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem pending_cause : generalInference.expected ⟨.established, .established, .undetermined, .established, .established⟩ = .undetermined := by decide
theorem pending_burden : generalInference.expected ⟨.established, .established, .negated, .undetermined, .established⟩ = .undetermined := by decide
theorem cause_change : generalInference.expected ⟨.established, .established, .established, .established, .established⟩ = .negated ∧ generalInference.expected ⟨.established, .established, .negated, .established, .established⟩ = .established := by decide

theorem source_location : generalInference.reading.source.provision.law = .pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定" ∧ generalInference.reading.source.provision.article = .ordinary 95 ∧ generalInference.reading.source.provision.paragraph = "1" := by decide

theorem source_text_and_mismatch :
    generalInference.reading.source.quotation = "一方当事人控制证据无正当理由拒不提交，对待证事实负有举证责任的当事人主张该证据的内容不利于控制人的，人民法院可以认定该主张成立。" ∧
    generalInference.reading.source.provision.edition = "2020-05-01" ∧
    generalInference.reading.source.provision.article ≠ .ordinary 94 ∧
    generalInference.reading.source.provision.article ≠ .ordinary 96 ∧
    generalInference.reading.source.provision.paragraph ≠ "2" ∧
    generalInference.reading.source.provision.law ≠ .registered "cn_07_001" := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> decide

theorem no_adverse_claim : generalInference.expected ⟨.established, .established, .negated, .established, .negated⟩ = .negated := by decide

theorem different_targets : compared.expected
    ⟨.established, .established, .negated, .undetermined, .established⟩
    ⟨.established, .established, .negated, .established, .established, .negated, .negated, .negated, .established⟩ =
    (.undetermined, (.established, .negated)) := by decide


theorem supporting_locations :
    (compared.reading.supporting.map (fun x => x.source.provision)) =
      [⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 48, "1"⟩,
       ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 48, "2"⟩,
       ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 113, "1"⟩] := by rfl

end CnLaw.Semantics.CivilProcedure.GeneralEvidenceRefusal
