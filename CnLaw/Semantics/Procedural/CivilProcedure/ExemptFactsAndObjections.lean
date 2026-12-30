import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-! 证据规定（2019修正）第10、57、58、97条，2020-05-01施行。
https://www.court.gov.cn/zixun/xiangqing/212721.html
民诉法解释（2022修正）第93条，2022-04-10施行。
https://www.court.gov.cn/fabu/xiangqing/353651.html
同一诉讼和事实；评价由外部给出，文本路径并列，不裁断适用关系。 -/
namespace CnLaw.Semantics.CivilProcedure.ExemptFactsAndObjections
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  natural : FactStatus
  known : FactStatus
  statutory : FactStatus
  experience : FactStatus
  arbitration : FactStatus
  judgment : FactStatus
  basic : FactStatus
  notarized : FactStatus
  rebut : FactStatus
  overturn : FactStatus

@[legal_model] def exemption : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨.literal ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 10, "1"⟩,
    "下列事实，当事人无须举证证明：\n\n（一）自然规律以及定理、定律；\n\n（二）众所周知的事实；\n\n（三）根据法律规定推定的事实；\n\n（四）根据已知的事实和日常生活经验法则推定出的另一事实；\n\n（五）已为仲裁机构的生效裁决所确认的事实；\n\n（六）已为人民法院发生法律效力的裁判所确认的基本事实；\n\n（七）已为有效公证文书所证明的事实。"⟩
    "并列计算证据规定第10条与民诉法解释第93条的免证路径。"
    "每个类别指向同一事实，生效和确认等要件须外部核定；不判定两个文本的适用优先关系。"
    (supporting := [
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 10, "2"⟩, "前款第二项至第五项事实，当事人有相反证据足以反驳的除外；第六项、第七项事实，当事人有相反证据足以推翻的除外。"⟩ "第10条反证例外。",
      .related ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 93, "1"⟩, "下列事实，当事人无须举证证明：\n\n(一)自然规律以及定理、定律；\n\n(二)众所周知的事实；\n\n(三)根据法律规定推定的事实；\n\n(四)根据已知的事实和日常生活经验法则推定出的另一事实；\n\n(五)已为人民法院发生法律效力的裁判所确认的事实；\n\n(六)已为仲裁机构生效裁决所确认的事实；\n\n(七)已为有效公证文书所证明的事实。"⟩ "第93条类别。",
      .related ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 93, "2"⟩, "前款第二项至第四项规定的事实，当事人有相反证据足以反驳的除外；第五项至第七项规定的事实，当事人有相反证据足以推翻的除外。"⟩ "第93条反证例外。"])
    (externalFacts := ["各类别和裁判基本事实身份、反驳及推翻强度分别由外部评价。"]),
   fun f =>
    (FactStatus.any [f.natural, (FactStatus.any [f.known, f.statutory, f.experience, f.arbitration]).and f.rebut.not,
      (FactStatus.any [f.judgment.and f.basic, f.notarized]).and f.overturn.not],
     FactStatus.any [f.natural, (FactStatus.any [f.known, f.statutory, f.experience]).and f.rebut.not,
      (FactStatus.any [f.judgment, f.arbitration, f.notarized]).and f.overturn.not])⟩

@[legal_model] structure ProcedureFacts where
  exchange : FactStatus
  unopposed : FactStatus
  opposedEvidence : FactStatus
  received : FactStatus
  needRebuttal : FactStatus
  evidence : FactStatus
  undisputed : FactStatus

@[legal_model] def procedure : LegalModel (ProcedureFacts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨.literal ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 57, "2"⟩,
    "在证据交换的过程中，审判人员对当事人无异议的事实、证据应当记录在卷；对有异议的证据，按照需要证明的事实分类记录在卷，并记载异议的理由。通过证据交换，确定双方当事人争议的主要问题。"⟩
    "输出无异议记录、有异议证据分类并记录理由、再次交换、第97条第1款一般阐明理由义务条件及第2款省略许可。"
    "各项为条文条件而非履行状态；第97条两款并列，不裁定其解释关系；不由异议推知反证强度。"
    (supporting := [
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 58, "1"⟩, "当事人收到对方的证据后有反驳证据需要提交的，人民法院应当再次组织证据交换。"⟩ "再次交换。",
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 97, "1"⟩, "人民法院应当在裁判文书中阐明证据是否采纳的理由。"⟩ "阐明理由。",
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 97, "2"⟩, "对当事人无争议的证据，是否采纳的理由可以不在裁判文书中表述。"⟩ "无争议时可省略。"])
    (externalFacts := ["交换、无异议对象、有异议证据、收证、反驳提交需要、证据和无争议状态。"]),
   fun p => (p.exchange.and p.unopposed, p.exchange.and p.opposedEvidence,
     p.received.and p.needRebuttal, p.evidence,
     p.evidence.and p.undisputed)⟩

@[legal_model] def combined : LegalModel (Facts → ProcedureFacts → (FactStatus × FactStatus) × (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus)) :=
  ⟨{ source := exemption.reading.source, methods := [.literal],
     conclusion := "分别输出两条文本免证路径和五项证据程序条件。",
     scopeNote := "事实与程序独立核定，不自动决定事实真假及两解释的适用关系。",
     supporting := exemption.reading.supporting ++ [.related procedure.reading.source "第57条第2款。"] ++ procedure.reading.supporting,
     externalFacts := ["各免证类别、反证强度与程序事实独立核定。"] },
   fun f p => (exemption.expected f, procedure.expected p)⟩

 theorem combined_components (f : Facts) (p : ProcedureFacts) :
    (combined.expected f p).1 = exemption.expected f ∧
    (combined.expected f p).2.1 = p.exchange.and p.unopposed ∧
    (combined.expected f p).2.2.1 = p.exchange.and p.opposedEvidence ∧
    (combined.expected f p).2.2.2.1 = p.received.and p.needRebuttal ∧
    (combined.expected f p).2.2.2.2.1 = p.evidence ∧
    (combined.expected f p).2.2.2.2.2 = p.evidence.and p.undisputed := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

 theorem exemption_components (f : Facts) :
    ((exemption.expected f).1 = .established ↔
      f.natural = .established ∨
      ((f.known = .established ∨ f.statutory = .established ∨ f.experience = .established ∨ f.arbitration = .established) ∧ f.rebut = .negated) ∨
      (((f.judgment = .established ∧ f.basic = .established) ∨ f.notarized = .established) ∧ f.overturn = .negated)) ∧
    ((exemption.expected f).2 = .established ↔
      f.natural = .established ∨
      ((f.known = .established ∨ f.statutory = .established ∨ f.experience = .established) ∧ f.rebut = .negated) ∨
      ((f.judgment = .established ∨ f.arbitration = .established ∨ f.notarized = .established) ∧ f.overturn = .negated)) := by
  simp [exemption, FactStatus.any, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

/-- 否定表示各免证路径均被排除；待核不等于否定。 -/
theorem exemption_negated_components (f : Facts) :
    ((exemption.expected f).1 = .negated ↔
      f.natural = .negated ∧
      ((f.known = .negated ∧ f.statutory = .negated ∧ f.experience = .negated ∧ f.arbitration = .negated) ∨ f.rebut = .established) ∧
      (((f.judgment = .negated ∨ f.basic = .negated) ∧ f.notarized = .negated) ∨ f.overturn = .established)) ∧
    ((exemption.expected f).2 = .negated ↔
      f.natural = .negated ∧
      ((f.known = .negated ∧ f.statutory = .negated ∧ f.experience = .negated) ∨ f.rebut = .established) ∧
      ((f.judgment = .negated ∧ f.arbitration = .negated ∧ f.notarized = .negated) ∨ f.overturn = .established)) := by
  simp [exemption, FactStatus.any, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

example : exemption.expected ⟨.negated, .undetermined, .negated, .negated, .negated,
 .negated, .negated, .negated, .negated, .negated⟩ = (.undetermined, .undetermined) := by decide

 theorem procedure_components (f : Facts) (p : ProcedureFacts) :
    ((combined.expected f p).2.1 = .established ↔ p.exchange = .established ∧ p.unopposed = .established) ∧
    ((combined.expected f p).2.2.1 = .established ↔ p.exchange = .established ∧ p.opposedEvidence = .established) ∧
    ((combined.expected f p).2.2.2.1 = .established ↔ p.received = .established ∧ p.needRebuttal = .established) ∧
    ((combined.expected f p).2.2.2.2.1 = .established ↔ p.evidence = .established) ∧
    ((combined.expected f p).2.2.2.2.2 = .established ↔ p.evidence = .established ∧ p.undisputed = .established) := by
  simp [combined, procedure, FactStatus.and_eq_established_iff]

/-- Complete input characterization; undetermined is not negated. -/
theorem procedure_record_unopposed_negative_and_pending (p : ProcedureFacts) :
    ((procedure.expected p).1 = .negated ↔
      p.exchange = .negated ∨ p.unopposed = .negated) ∧
    ((procedure.expected p).1 = .undetermined ↔
      (p.exchange = .undetermined ∧ p.unopposed ≠ .negated) ∨
      (p.unopposed = .undetermined ∧ p.exchange ≠ .negated)) := by
  cases ha : p.exchange <;> cases hb : p.unopposed <;>
    simp [procedure, FactStatus.and, ha, hb]

/-- Complete input characterization; undetermined is not negated. -/
theorem procedure_record_opposed_negative_and_pending (p : ProcedureFacts) :
    ((procedure.expected p).2.1 = .negated ↔
      p.exchange = .negated ∨ p.opposedEvidence = .negated) ∧
    ((procedure.expected p).2.1 = .undetermined ↔
      (p.exchange = .undetermined ∧ p.opposedEvidence ≠ .negated) ∨
      (p.opposedEvidence = .undetermined ∧ p.exchange ≠ .negated)) := by
  cases ha : p.exchange <;> cases hb : p.opposedEvidence <;>
    simp [procedure, FactStatus.and, ha, hb]

/-- Complete input characterization; undetermined is not negated. -/
theorem procedure_repeat_exchange_negative_and_pending (p : ProcedureFacts) :
    ((procedure.expected p).2.2.1 = .negated ↔
      p.received = .negated ∨ p.needRebuttal = .negated) ∧
    ((procedure.expected p).2.2.1 = .undetermined ↔
      (p.received = .undetermined ∧ p.needRebuttal ≠ .negated) ∨
      (p.needRebuttal = .undetermined ∧ p.received ≠ .negated)) := by
  cases ha : p.received <;> cases hb : p.needRebuttal <;>
    simp [procedure, FactStatus.and, ha, hb]

/-- Complete input characterization; undetermined is not negated. -/
theorem procedure_explain_negative_and_pending (p : ProcedureFacts) :
    ((procedure.expected p).2.2.2.1 = .negated ↔ p.evidence = .negated) ∧
    ((procedure.expected p).2.2.2.1 = .undetermined ↔ p.evidence = .undetermined) := by
  simp [procedure]

/-- Complete input characterization; undetermined is not negated. -/
theorem procedure_omit_negative_and_pending (p : ProcedureFacts) :
    ((procedure.expected p).2.2.2.2 = .negated ↔
      p.evidence = .negated ∨ p.undisputed = .negated) ∧
    ((procedure.expected p).2.2.2.2 = .undetermined ↔
      (p.evidence = .undetermined ∧ p.undisputed ≠ .negated) ∨
      (p.undisputed = .undetermined ∧ p.evidence ≠ .negated)) := by
  cases ha : p.evidence <;> cases hb : p.undisputed <;>
    simp [procedure, FactStatus.and, ha, hb]

-- record_unopposed: changing exchange is observable in the actual procedure output.
example : (procedure.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩).1 = .established ∧
    (procedure.expected ⟨.negated, .established, .established, .established, .established, .established, .established⟩).1 = .negated ∧
    (procedure.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established⟩).1 = .undetermined := by decide

-- record_unopposed: changing unopposed is observable in the actual procedure output.
example : (procedure.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩).1 = .established ∧
    (procedure.expected ⟨.established, .negated, .established, .established, .established, .established, .established⟩).1 = .negated ∧
    (procedure.expected ⟨.established, .undetermined, .established, .established, .established, .established, .established⟩).1 = .undetermined := by decide

-- record_opposed: changing exchange is observable in the actual procedure output.
example : (procedure.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩).2.1 = .established ∧
    (procedure.expected ⟨.negated, .established, .established, .established, .established, .established, .established⟩).2.1 = .negated ∧
    (procedure.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established⟩).2.1 = .undetermined := by decide

-- record_opposed: changing opposedEvidence is observable in the actual procedure output.
example : (procedure.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩).2.1 = .established ∧
    (procedure.expected ⟨.established, .established, .negated, .established, .established, .established, .established⟩).2.1 = .negated ∧
    (procedure.expected ⟨.established, .established, .undetermined, .established, .established, .established, .established⟩).2.1 = .undetermined := by decide

-- repeat_exchange: changing received is observable in the actual procedure output.
example : (procedure.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩).2.2.1 = .established ∧
    (procedure.expected ⟨.established, .established, .established, .negated, .established, .established, .established⟩).2.2.1 = .negated ∧
    (procedure.expected ⟨.established, .established, .established, .undetermined, .established, .established, .established⟩).2.2.1 = .undetermined := by decide

-- repeat_exchange: changing needRebuttal is observable in the actual procedure output.
example : (procedure.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩).2.2.1 = .established ∧
    (procedure.expected ⟨.established, .established, .established, .established, .negated, .established, .established⟩).2.2.1 = .negated ∧
    (procedure.expected ⟨.established, .established, .established, .established, .undetermined, .established, .established⟩).2.2.1 = .undetermined := by decide

-- The general duty condition follows evidence, independent of dispute status.
example : (procedure.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩).2.2.2.1 = .established ∧
    (procedure.expected ⟨.established, .established, .established, .established, .established, .negated, .established⟩).2.2.2.1 = .negated ∧
    (procedure.expected ⟨.established, .established, .established, .established, .established, .undetermined, .established⟩).2.2.2.1 = .undetermined := by decide

-- omit: changing evidence is observable in the actual procedure output.
example : (procedure.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩).2.2.2.2 = .established ∧
    (procedure.expected ⟨.established, .established, .established, .established, .established, .negated, .established⟩).2.2.2.2 = .negated ∧
    (procedure.expected ⟨.established, .established, .established, .established, .established, .undetermined, .established⟩).2.2.2.2 = .undetermined := by decide

-- omit: changing undisputed is observable in the actual procedure output.
example : (procedure.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩).2.2.2.2 = .established ∧
    (procedure.expected ⟨.established, .established, .established, .established, .established, .established, .negated⟩).2.2.2.2 = .negated ∧
    (procedure.expected ⟨.established, .established, .established, .established, .established, .established, .undetermined⟩).2.2.2.2 = .undetermined := by decide

-- A negated input dominates an undetermined input; unknown is not false.
example : (procedure.expected ⟨.undetermined, .negated, .established, .established,
 .established, .established, .undetermined⟩).1 = .negated ∧
 (procedure.expected ⟨.undetermined, .established, .established, .established,
 .established, .established, .undetermined⟩).1 = .undetermined := by decide
-- The general duty remains established when dispute is pending; the permission
-- remains pending. Absence of evidence negates both conditions.
example : (procedure.expected ⟨.established, .established, .established, .established,
 .established, .established, .undetermined⟩).2.2.2 = (.established, .undetermined) ∧
 (procedure.expected ⟨.established, .established, .established, .established,
 .established, .negated, .undetermined⟩).2.2.2 = (.negated, .negated) := by decide

theorem source_positions :
  exemption.reading.source.provision = ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 10, "1"⟩ ∧
  exemption.reading.supporting.map (fun x => x.source.provision) = [
    ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 10, "2"⟩,
    ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 93, "1"⟩,
    ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 93, "2"⟩] ∧
  procedure.reading.source.provision = ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 57, "2"⟩ ∧
  procedure.reading.supporting.map (fun x => x.source.provision) = [
    ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 58, "1"⟩,
    ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 97, "1"⟩,
    ⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 97, "2"⟩] := by decide

example : exemption.expected ⟨.negated, .negated, .negated, .negated, .negated,
 .established, .undetermined, .negated, .negated, .negated⟩ = (.undetermined, .established) := by decide
example : exemption.expected ⟨.established, .negated, .negated, .negated, .negated,
 .negated, .negated, .negated, .established, .established⟩ = (.established, .established) := by decide
example : exemption.expected ⟨.negated, .negated, .negated, .negated, .established,
 .negated, .negated, .established, .established, .negated⟩ = (.established, .established) := by decide

example : exemption.expected ⟨.negated, .negated, .negated, .negated, .established,
 .negated, .undetermined, .negated, .established, .undetermined⟩ = (.negated, .undetermined) := by decide
example : procedure.expected ⟨.established, .negated, .established, .established,
 .established, .established, .established⟩ = (.negated, .established, .established, .established, .established) := by decide
end CnLaw.Semantics.CivilProcedure.ExemptFactsAndObjections
