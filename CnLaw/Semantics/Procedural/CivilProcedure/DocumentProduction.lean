import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 同一书证的提出命令及妨碍证明
最高人民法院关于民事诉讼证据的若干规定（2019 年修正）第 45–48 条，2020-05-01 施行。
https://www.court.gov.cn/zixun/xiangqing/212721.html
最高人民法院关于适用《中华人民共和国民事诉讼法》的解释（2022 年修正）第 112、113 条，
2022-04-10 施行。https://ipc.court.gov.cn/zh-cn/news/view-6228.html
两版均适用的场景。区分申请要件、审查、提交义务及可供法院选择的认定对象。
-/
namespace CnLaw.Semantics.CivilProcedure.DocumentProduction
open CnLaw CnLaw.Organization

/-- 申请时点和举证期届满瞬间使用同一时间轴，缺失不推为逾期。 -/
@[legal_model] def beforeExpiry : Option Nat → Option Nat → FactStatus
  | some t, some e => FactStatus.ofBool (decide (t < e))
  | _, _ => .undetermined

@[legal_model] structure Request where
  burden : FactStatus
  written : FactStatus
  filed : Option Nat
  expiry : Option Nat
  name : FactStatus
  contents : FactStatus
  fact : FactStatus
  importance : FactStatus
  basisOfControl : FactStatus
  reasons : FactStatus

@[legal_model] def filing : LegalModel (Request → FactStatus → FactStatus × FactStatus) :=
  ⟨.literal ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定",
      "2020-05-01", .ordinary 45, "1"⟩,
      "当事人根据《最高人民法院关于适用〈中华人民共和国民事诉讼法〉的解释》第一百一十二条的规定申请人民法院责令对方当事人提交书证的，申请书应当载明所申请提交的书证名称或者内容、需要以该书证证明的事实及事实的重要性、对方当事人控制该书证的根据以及应当提交该书证的理由。"⟩
    "分别核对第112条书面申请条件与第45条申请书记载事项。"
    "仅检查本次申请，不推断补正、失权或是否发令。"
    (supporting := [.related ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
      "2022-04-10", .ordinary 112, "1"⟩,
      "书证在对方当事人控制之下的，承担举证证明责任的当事人可以在举证期限届满前书面申请人民法院责令对方当事人提交。"⟩ "申请人、书面方式、控制与时限。"])
    (externalFacts := ["举证责任、控制、书面形式、两个时点及逐项记载情况。"]),
   fun r control =>
    (FactStatus.all [r.burden, control, r.written, beforeExpiry r.filed r.expiry],
     FactStatus.all [r.name.or r.contents, r.fact, r.importance, r.basisOfControl, r.reasons])⟩

theorem timing (t e : Option Nat) :
    (beforeExpiry t e = .established ↔ ∃ a b, t = some a ∧ e = some b ∧ a < b) ∧
    (beforeExpiry t e = .negated ↔ ∃ a b, t = some a ∧ e = some b ∧ b ≤ a) ∧
    (beforeExpiry t e = .undetermined ↔ t = none ∨ e = none) := by
  cases t <;> cases e <;> simp [beforeExpiry, FactStatus.ofBool] <;> split <;> simp_all

theorem filing_iff (r : Request) (c : FactStatus) :
    ((filing.expected r c).1 = .established ↔ r.burden = .established ∧
      c = .established ∧ r.written = .established ∧ beforeExpiry r.filed r.expiry = .established) ∧
    ((filing.expected r c).1 = .negated ↔ r.burden = .negated ∨
      c = .negated ∨ r.written = .negated ∨ beforeExpiry r.filed r.expiry = .negated) ∧
    ((filing.expected r c).2 = .established ↔
      (r.name = .established ∨ r.contents = .established) ∧ r.fact = .established ∧
      r.importance = .established ∧ r.basisOfControl = .established ∧ r.reasons = .established) ∧
    ((filing.expected r c).2 = .negated ↔
      (r.name = .negated ∧ r.contents = .negated) ∨ r.fact = .negated ∨
      r.importance = .negated ∨ r.basisOfControl = .negated ∨ r.reasons = .negated) := by
  simp [filing, FactStatus.all, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

@[legal_model] structure Document where
  citedByController : FactStatus
  forOpponent : FactStatus
  statutoryAccess : FactStatus
  ledger : FactStatus
  originalVoucher : FactStatus
  otherCourtGround : FactStatus

@[legal_model] def listed (d : Document) : FactStatus :=
  FactStatus.any [d.citedByController, d.forOpponent, d.statutoryAccess, d.ledger,
    d.originalVoucher, d.otherCourtGround]

@[legal_model] structure Secrecy where
  stateSecret : FactStatus
  businessSecret : FactStatus
  partyPrivacy : FactStatus
  thirdPartyPrivacy : FactStatus
  statutoryDuty : FactStatus

@[legal_model] def production : LegalModel
    (Document → FactStatus → FactStatus → Secrecy → FactStatus × FactStatus) :=
  ⟨.literal ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定",
      "2020-05-01", .ordinary 47, "1"⟩,
      "下列情形，控制书证的当事人应当提交书证：\n\n（一）控制书证的当事人在诉讼中曾经引用过的书证；\n\n（二）为对方当事人的利益制作的书证；\n\n（三）对方当事人依照法律规定有权查阅、获取的书证；\n\n（四）账簿、记账原始凭证；\n\n（五）人民法院认为应当提交书证的其他情形。"⟩
    "控制方应交所列书证，提交后另查是否禁止公开质证。"
    "保密不免除提交，未触发本款禁令也不推出必须公开。"
    (supporting := [.related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定",
      "2020-05-01", .ordinary 47, "2"⟩,
      "前款所列书证，涉及国家秘密、商业秘密、当事人或第三人的隐私，或者存在法律规定应当保密的情形的，提交后不得公开质证。"⟩ "提交后的保密限制。"])
    (externalFacts := ["控制、五项归类（含法院对其他情形的判断）、实际提交及保密事由。"]),
   fun d control submitted s =>
    (control.and (listed d), FactStatus.all [listed d, submitted,
      FactStatus.any [s.stateSecret, s.businessSecret, s.partyPrivacy, s.thirdPartyPrivacy,
        s.statutoryDuty]])⟩

theorem listed_iff (d : Document) :
    (listed d = .established ↔ d.citedByController = .established ∨ d.forOpponent = .established ∨
      d.statutoryAccess = .established ∨ d.ledger = .established ∨
      d.originalVoucher = .established ∨ d.otherCourtGround = .established) ∧
    (listed d = .negated ↔ d.citedByController = .negated ∧ d.forOpponent = .negated ∧
      d.statutoryAccess = .negated ∧ d.ledger = .negated ∧
      d.originalVoucher = .negated ∧ d.otherCourtGround = .negated) := by
  simp [listed, FactStatus.any, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem production_iff (d : Document) (c submitted : FactStatus) (s : Secrecy) :
    ((production.expected d c submitted s).1 = .established ↔
      c = .established ∧ listed d = .established) ∧
    ((production.expected d c submitted s).1 = .negated ↔
      c = .negated ∨ listed d = .negated) ∧
    ((production.expected d c submitted s).2 = .established ↔
      listed d = .established ∧ submitted = .established ∧
      (s.stateSecret = .established ∨ s.businessSecret = .established ∨
       s.partyPrivacy = .established ∨ s.thirdPartyPrivacy = .established ∨
       s.statutoryDuty = .established)) ∧
    ((production.expected d c submitted s).2 = .negated ↔
      listed d = .negated ∨ submitted = .negated ∨
      (s.stateSecret = .negated ∧ s.businessSecret = .negated ∧
       s.partyPrivacy = .negated ∧ s.thirdPartyPrivacy = .negated ∧
       s.statutoryDuty = .negated)) := by
  simp [production, FactStatus.all, FactStatus.any, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem private_ledger (d : Document) (s : Secrecy) (h : d.ledger = .established)
    (p : s.thirdPartyPrivacy = .established) :
    production.expected d .established .established s = (.established, .established) := by
  apply Prod.ext
  · exact (production_iff ..).1.mpr ⟨rfl, (listed_iff d).1.mpr (by simp [h])⟩
  · exact (production_iff ..).2.2.1.mpr ⟨(listed_iff d).1.mpr (by simp [h]), rfl, by simp [p]⟩

/-- 否认控制只触发综合判断。控制事实由法院另查，不取否认的反值。 -/
@[legal_model] def procedure : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨.literal ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定",
      "2020-05-01", .ordinary 46, "1"⟩,
      "人民法院对当事人提交书证的申请进行审查时，应当听取对方当事人的意见，必要时可以要求双方当事人提供证据、进行辩论。"⟩
    "审查时须听取对方意见；否认控制时须综合判断；必要时可要求双方举证、辩论。"
    "三项分别是两项义务及一项权限，不表示程序已经履行。"
    (supporting := [.related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定",
      "2020-05-01", .ordinary 45, "2"⟩,
      "对方当事人否认控制书证的，人民法院应当根据法律规定、习惯等因素，结合案件的事实、证据，对于书证是否在对方当事人控制之下的事实作出综合判断。"⟩ "否认控制的处理。"])
    (externalFacts := ["是否正在审查、对方是否否认控制及进一步举证辩论的必要性。"]),
   fun reviewing denial need => (reviewing, reviewing.and denial, reviewing.and need)⟩

theorem procedure_iff (r denial need : FactStatus) :
    (procedure.expected r denial need).1 = r ∧
    ((procedure.expected r denial need).2.1 = .established ↔
      r = .established ∧ denial = .established) ∧
    ((procedure.expected r denial need).2.1 = .negated ↔
      r = .negated ∨ denial = .negated) ∧
    ((procedure.expected r denial need).2.2 = .established ↔
      r = .established ∧ need = .established) ∧
    ((procedure.expected r denial need).2.2 = .negated ↔
      r = .negated ∨ need = .negated) := by
  simp [procedure, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

/-- 实质审查阶段。申请时限、书面记载另查，不将欠缺记载直接拟制为法定驳回事由。 -/
@[legal_model] structure Review where
  document : Document
  clear : FactStatus
  necessary : FactStatus
  material : FactStatus
  controlled : FactStatus
  /-- 除五项以外的申请理由经审查有无依据，无其他争点且已核实时取肯定。 -/
  remainingSupport : FactStatus

@[legal_model] def bar (r : Review) : FactStatus :=
  (FactStatus.all [r.clear, r.necessary, r.material, r.controlled, listed r.document]).not

@[legal_model] structure Disposition where
  refuseUnderParaTwo : FactStatus
  orderByRuling : FactStatus
  notifyApplicant : FactStatus
  applicantBearsCost : FactStatus

@[legal_model] def review : LegalModel (Review → FactStatus → Disposition) :=
  ⟨.literal ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定",
      "2020-05-01", .ordinary 46, "3"⟩,
      "当事人申请理由成立的，人民法院应当作出裁定，责令对方当事人提交书证；理由不成立的，通知申请人。"⟩
    "五项障碍任一成立即不准许；连同其余理由审查，成立裁定责令提交，否则通知。"
    "费用仅指依成立的申请提交该书证实际产生的费用。待核时不直接通知理由不成立。"
    (supporting := [.related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定",
      "2020-05-01", .ordinary 46, "2"⟩,
      "当事人申请提交的书证不明确、书证对于待证事实的证明无必要、待证事实对于裁判结果无实质性影响、书证未在对方当事人控制之下或者不符合本规定第四十七条情形的，人民法院不予准许。"⟩ "五项不予准许事由。",
      .related production.reading.source "书证列举范围。",
      .related ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
      "2022-04-10", .ordinary 112, "2"⟩,
      "申请理由成立的，人民法院应当责令对方当事人提交，因提交书证所产生的费用，由申请人负担。对方当事人无正当理由拒不提交的，人民法院可以认定申请人所主张的书证内容为真实。"⟩ "首句支持责令提交和申请人负担费用。次句的拒交后果在第48条第1款下另行判断。"])
    (externalFacts := ["明确性、证明必要性、实质影响、控制及书证类别、其余理由的支持情况、提交是否发生费用。"]),
   fun r cost =>
     let grounds := (bar r).not.and r.remainingSupport
     ⟨bar r, grounds, grounds.not, grounds.and cost⟩⟩

theorem bar_iff (r : Review) :
    (bar r = .established ↔ r.clear = .negated ∨ r.necessary = .negated ∨
      r.material = .negated ∨ r.controlled = .negated ∨ listed r.document = .negated) ∧
    (bar r = .negated ↔ r.clear = .established ∧ r.necessary = .established ∧
      r.material = .established ∧ r.controlled = .established ∧ listed r.document = .established) := by
  simp [bar, FactStatus.all, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem disposition_iff (r : Review) (cost : FactStatus) :
    (review.expected r cost).refuseUnderParaTwo = bar r ∧
    ((review.expected r cost).orderByRuling = .established ↔
      bar r = .negated ∧ r.remainingSupport = .established) ∧
    ((review.expected r cost).orderByRuling = .negated ↔
      bar r = .established ∨ r.remainingSupport = .negated) ∧
    ((review.expected r cost).notifyApplicant = .established ↔
      bar r = .established ∨ r.remainingSupport = .negated) ∧
    ((review.expected r cost).notifyApplicant = .negated ↔
      bar r = .negated ∧ r.remainingSupport = .established) ∧
    ((review.expected r cost).applicantBearsCost = .established ↔
      (bar r = .negated ∧ r.remainingSupport = .established) ∧ cost = .established) ∧
    ((review.expected r cost).applicantBearsCost = .negated ↔
      (bar r = .established ∨ r.remainingSupport = .negated) ∨ cost = .negated) := by
  simp [review, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem disputed_control (d : Document) (h : d.ledger = .established)
    (need cost : FactStatus) :
    (procedure.expected .established .established need).2.1 = .established ∧
    ∀ c : FactStatus,
      let r : Review := ⟨d, .established, .established, .established, c, .established⟩
      (review.expected r cost).orderByRuling = c ∧
      (review.expected r cost).notifyApplicant = c.not := by
  have l := (listed_iff d).1.mpr (by simp [h])
  refine ⟨rfl, ?_⟩
  intro c
  cases c <;> simp [review, bar, l, FactStatus.all] <;> decide

/-- 同一控制人、同一书证。分别记录对方提出的内容主张和以该书证证明的事实主张。 -/
@[legal_model] structure Conduct where
  controls : FactStatus
  refused : FactStatus
  goodCause : FactStatus
  contentClaim : FactStatus
  holds : FactStatus
  obstructionPurpose : FactStatus
  destroyed : FactStatus
  otherActMakingUnusable : FactStatus
  factClaim : FactStatus

@[legal_model] def inference : LegalModel (Conduct → FactStatus × FactStatus) :=
  ⟨.literal ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定",
      "2020-05-01", .ordinary 48, "1"⟩,
      "控制书证的当事人无正当理由拒不提交书证的，人民法院可以认定对方当事人所主张的书证内容为真实。"⟩
    "无正当理由拒交可认定所主张的书证内容；有特定目的且实施妨碍行为可认定所主张的待证事实。"
    "只判断两种认定权限。拒交指对已有提交要求的拒绝，不从尚未提交直接推导。"
    (supporting := [.related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定",
      "2020-05-01", .ordinary 48, "2"⟩,
      "控制书证的当事人存在《最高人民法院关于适用〈中华人民共和国民事诉讼法〉的解释》第一百一十三条规定情形的，人民法院可以认定对方当事人主张以该书证证明的事实为真实。"⟩ "第二款指向待证事实。",
      .related ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释",
      "2022-04-10", .ordinary 113, "1"⟩,
      "持有书证的当事人以妨碍对方当事人使用为目的，毁灭有关书证或者实施其他致使书证不能使用行为的，人民法院可以依照民事诉讼法第一百一十四条规定，对其处以罚款、拘留。"⟩ "持有、妨碍目的及行为；处罚另核。"])
    (externalFacts := ["控制与持有、拒交及正当理由、妨碍目的、毁灭或其他致不能使用行为、对方各项主张。"]),
   fun a =>
    (FactStatus.all [a.controls, a.refused, a.goodCause.not, a.contentClaim],
     FactStatus.all [a.controls, a.holds, a.obstructionPurpose,
       a.destroyed.or a.otherActMakingUnusable, a.factClaim])⟩

theorem inference_iff (a : Conduct) :
    ((inference.expected a).1 = .established ↔ a.controls = .established ∧
      a.refused = .established ∧ a.goodCause = .negated ∧ a.contentClaim = .established) ∧
    ((inference.expected a).1 = .negated ↔ a.controls = .negated ∨
      a.refused = .negated ∨ a.goodCause = .established ∨ a.contentClaim = .negated) ∧
    ((inference.expected a).2 = .established ↔ a.controls = .established ∧
      a.holds = .established ∧ a.obstructionPurpose = .established ∧
      (a.destroyed = .established ∨ a.otherActMakingUnusable = .established) ∧
      a.factClaim = .established) ∧
    ((inference.expected a).2 = .negated ↔ a.controls = .negated ∨
      a.holds = .negated ∨ a.obstructionPurpose = .negated ∨
      (a.destroyed = .negated ∧ a.otherActMakingUnusable = .negated) ∨
      a.factClaim = .negated) := by
  simp [inference, FactStatus.all, FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 不能把拒交分支复制给待证事实，也不能反向复制。 -/
theorem independent_targets (cause purpose : FactStatus) :
    inference.expected ⟨.established, .established, cause, .established, .established,
      purpose, .negated, .established, .established⟩ = (cause.not, purpose) := by
  cases cause <;> cases purpose <;> decide

theorem no_single_inference :
    ¬ ∃ f : Conduct → FactStatus, ∀ a, inference.expected a = (f a, f a) := by
  rintro ⟨f, h⟩
  have eq := independent_targets .negated .negated
  rw [h] at eq
  exact absurd ((congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq)) (by decide)

/-- 从及时书面申请到拒交的同一账簿。后段另给拒交事实，不由应当发令推断已经执行。 -/
theorem ledger_path (t e : Nat) (early : t < e) (cause : FactStatus) :
    let d : Document := ⟨.negated, .negated, .negated, .established, .negated, .undetermined⟩
    let r : Request := ⟨.established, .established, some t, some e, .negated, .established,
      .established, .established, .established, .established⟩
    filing.expected r .established = (.established, .established) ∧
    (review.expected ⟨d, .established, .established, .established, .established,
      .established⟩ .negated).orderByRuling = .established ∧
    inference.expected ⟨.established, .established, cause, .established, .established,
      .undetermined, .negated, .negated, .established⟩ = (cause.not, .negated) := by
  have ht := (timing (some t) (some e)).1.mpr ⟨t, e, rfl, rfl, early⟩
  refine ⟨?_, rfl, ?_⟩
  · simp only [filing, ht]
    rfl
  · cases cause <;> decide

end CnLaw.Semantics.CivilProcedure.DocumentProduction
