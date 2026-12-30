import CnLaw.Semantics.CivilCommercial.Bankruptcy.PetitionReview

/-! 法释〔2011〕22号，2011-08-29通过，2011-09-26施行。
https://www.court.gov.cn/shenpan/xiangqing/3272.html
仅刻画指定认定路径；事实与证据证明力均由外部核定。 -/
namespace CnLaw.Semantics.Bankruptcy.InsolvencyCriteria
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  lawful : FactStatus
  due : FactStatus
  incomplete : FactStatus
  reportShowsShortfall : FactStatus
  contraryEvidenceSufficient : FactStatus
  bookGreater : FactStatus
  seriousCashShortage : FactStatus
  unrealizable : FactStatus
  otherFirstCause : FactStatus
  firstCausation : FactStatus
  representativeMissing : FactStatus
  noManager : FactStatus
  secondInability : FactStatus
  courtExecution : FactStatus
  executionInability : FactStatus
  longLosses : FactStatus
  turnaroundDifficult : FactStatus
  fourthInability : FactStatus
  otherLossOfCapacity : FactStatus

@[legal_model] def overdue : LegalModel (Facts → FactStatus) :=
 ⟨{ source := ⟨⟨.pending "bankruptcy_interp1" "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（一）", "2011-08-29", 2, "1"⟩,
      "第二条 下列情形同时存在的，人民法院应当认定债务人不能清偿到期债务：（一）债权债务关系依法成立；（二）债务履行期限已经届满；（三）债务人未完全清偿债务。"⟩
    methods := [.literal]
    conclusion := "三个条件同时成立时认定不能清偿到期债务。"
    scopeNote := "只判断本条路径，不判所有其他债务。" },
  fun f => f.lawful.and (f.due.and f.incomplete)⟩

@[legal_model] def insufficiency : LegalModel (Facts → FactStatus) :=
 ⟨{ source := ⟨⟨.pending "bankruptcy_interp1" "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（一）", "2011-08-29", 3, "1"⟩,
      "第三条 债务人的资产负债表，或者审计报告、资产评估报告等显示其全部资产不足以偿付全部负债的，人民法院应当认定债务人资产不足以清偿全部债务，但有相反证据足以证明债务人资产能够偿付全部负债的除外。"⟩
    methods := [.literal]
    conclusion := "报告显示不足且没有足够相反证据时，本条认定资产不足。"
    scopeNote := "反证证明力外部核定；排除该路径不等于排除其他证据。" },
  fun f => f.reportShowsShortfall.and f.contraryEvidenceSufficient.not⟩

@[legal_model] def inability : LegalModel (Facts → FactStatus) :=
 ⟨{ source := ⟨⟨.pending "bankruptcy_interp1" "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（一）", "2011-08-29", 4, "1"⟩,
      "第四条 债务人账面资产虽大于负债，但存在下列情形之一的，人民法院应当认定其明显缺乏清偿能力：（一）因资金严重不足或者财产不能变现等原因，无法清偿债务；（二）法定代表人下落不明且无其他人员负责管理财产,无法清偿债务；（三）经人民法院强制执行,无法清偿债务；（四）长期亏损且经营扭亏困难,无法清偿债务;（五）导致债务人丧失清偿能力的其他情形。"⟩
    methods := [.literal]
    conclusion := "账面资产大于负债时五种情形择一可认定明显缺乏清偿能力。"
    scopeNote := "第一项因果、各项无法清偿和其他情形均独立核定；范围外不作反向认定。" },
  fun f => f.bookGreater.and
    (((f.seriousCashShortage.or (f.unrealizable.or f.otherFirstCause)).and f.firstCausation).or
      ((f.representativeMissing.and (f.noManager.and f.secondInability)).or
      ((f.courtExecution.and f.executionInability).or
      ((f.longLosses.and (f.turnaroundDifficult.and f.fourthInability)).or f.otherLossOfCapacity))))⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus) :=
 ⟨{ source := overdue.reading.source
    methods := [.systematic]
    supporting := [⟨insufficiency.reading.source, .relatedProvision, "报告及相反证据。"⟩,
      ⟨inability.reading.source, .relatedProvision, "账面资产较大时的五类认定。"⟩,
      ⟨CnLaw.Semantics.Bankruptcy.PetitionReview.cause.reading.source, .relatedProvision, "主法的破产原因组合。"⟩]
    conclusion := "依次返回到期债务、报告不足路径、明显缺乏清偿能力路径及组合原因。"
    scopeNote := "组合原因仅为两条解释路径的充分模型，否定不排除其他路径，不判断受理。" },
  fun f => (overdue.expected f, insufficiency.expected f, inability.expected f,
    CnLaw.Semantics.Bankruptcy.PetitionReview.cause.expected (overdue.expected f)
      (insufficiency.expected f) (inability.expected f))⟩

theorem combined_components (f : Facts) :
    (combined.expected f).1 = overdue.expected f ∧
    (combined.expected f).2.1 = insufficiency.expected f ∧
    (combined.expected f).2.2.1 = inability.expected f ∧
    (combined.expected f).2.2.2 = CnLaw.Semantics.Bankruptcy.PetitionReview.cause.expected
      (overdue.expected f) (insufficiency.expected f) (inability.expected f) := by
  exact ⟨rfl, rfl, rfl, rfl⟩


theorem established_conditions (f : Facts) :
    ((combined.expected f).1 = .established ↔
      f.lawful = .established ∧ f.due = .established ∧ f.incomplete = .established) ∧
    ((combined.expected f).2.1 = .established ↔
      f.reportShowsShortfall = .established ∧ f.contraryEvidenceSufficient = .negated) ∧
    ((combined.expected f).2.2.1 = .established ↔
      f.bookGreater = .established ∧
      (((f.seriousCashShortage = .established ∨ f.unrealizable = .established ∨
          f.otherFirstCause = .established) ∧ f.firstCausation = .established) ∨
       (f.representativeMissing = .established ∧ f.noManager = .established ∧ f.secondInability = .established) ∨
       (f.courtExecution = .established ∧ f.executionInability = .established) ∨
       (f.longLosses = .established ∧ f.turnaroundDifficult = .established ∧ f.fourthInability = .established) ∨
        f.otherLossOfCapacity = .established)) ∧
    ((combined.expected f).2.2.2 = .established ↔
      overdue.expected f = .established ∧
      (insufficiency.expected f = .established ∨ inability.expected f = .established)) := by
  simp only [combined, overdue, insufficiency, inability,
    CnLaw.Semantics.Bankruptcy.PetitionReview.cause_iff,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, and_assoc, iff_self, true_and]



/-- 组合输出直接由全部事实刻画；适用于每组三态输入。 -/
theorem combined_established_from_facts (f : Facts) :
    (combined.expected f).2.2.2 = .established ↔
      (f.lawful = .established ∧ f.due = .established ∧ f.incomplete = .established) ∧
      ((f.reportShowsShortfall = .established ∧ f.contraryEvidenceSufficient = .negated) ∨
       (f.bookGreater = .established ∧
        (((f.seriousCashShortage = .established ∨ f.unrealizable = .established ∨ f.otherFirstCause = .established) ∧ f.firstCausation = .established) ∨
         (f.representativeMissing = .established ∧ f.noManager = .established ∧ f.secondInability = .established) ∨
         (f.courtExecution = .established ∧ f.executionInability = .established) ∨
         (f.longLosses = .established ∧ f.turnaroundDifficult = .established ∧ f.fourthInability = .established) ∨
         f.otherLossOfCapacity = .established))) := by
  simpa only [overdue, insufficiency, inability, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff, and_assoc] using (established_conditions f).2.2.2

/-- 否定支路的完整条件。 -/
theorem negated_conditions (f : Facts) :
    (overdue.expected f = .negated ↔
      f.lawful = .negated ∨ f.due = .negated ∨ f.incomplete = .negated) ∧
    (insufficiency.expected f = .negated ↔
      f.reportShowsShortfall = .negated ∨ f.contraryEvidenceSufficient = .established) ∧
    (inability.expected f = .negated ↔
      f.bookGreater = .negated ∨
      (((f.seriousCashShortage = .negated ∧ f.unrealizable = .negated ∧
         f.otherFirstCause = .negated) ∨ f.firstCausation = .negated) ∧
       (f.representativeMissing = .negated ∨ f.noManager = .negated ∨ f.secondInability = .negated) ∧
       (f.courtExecution = .negated ∨ f.executionInability = .negated) ∧
       (f.longLosses = .negated ∨ f.turnaroundDifficult = .negated ∨ f.fourthInability = .negated) ∧
       f.otherLossOfCapacity = .negated)) ∧
    ((combined.expected f).2.2.2 = .negated ↔
      overdue.expected f = .negated ∨
      (insufficiency.expected f = .negated ∧ inability.expected f = .negated)) := by
  simp only [combined, overdue, insufficiency, inability,
    CnLaw.Semantics.Bankruptcy.PetitionReview.cause,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, or_assoc, iff_self, true_and]

/-- 实际输出待核，当且仅当其成立与否定条件均不满足。 -/
theorem undetermined_conditions (f : Facts) :
    ((combined.expected f).1 = .undetermined ↔
      ¬ (f.lawful = .established ∧ f.due = .established ∧ f.incomplete = .established) ∧
      ¬ (f.lawful = .negated ∨ f.due = .negated ∨ f.incomplete = .negated)) ∧
    ((combined.expected f).2.1 = .undetermined ↔
      ¬ (f.reportShowsShortfall = .established ∧ f.contraryEvidenceSufficient = .negated) ∧
      ¬ (f.reportShowsShortfall = .negated ∨ f.contraryEvidenceSufficient = .established)) ∧
    ((combined.expected f).2.2.1 = .undetermined ↔
      ¬ (f.bookGreater = .established ∧
        (((f.seriousCashShortage = .established ∨ f.unrealizable = .established ∨ f.otherFirstCause = .established) ∧ f.firstCausation = .established) ∨
         (f.representativeMissing = .established ∧ f.noManager = .established ∧ f.secondInability = .established) ∨
         (f.courtExecution = .established ∧ f.executionInability = .established) ∨
         (f.longLosses = .established ∧ f.turnaroundDifficult = .established ∧ f.fourthInability = .established) ∨ f.otherLossOfCapacity = .established)) ∧
      ¬ (f.bookGreater = .negated ∨
        (((f.seriousCashShortage = .negated ∧ f.unrealizable = .negated ∧ f.otherFirstCause = .negated) ∨ f.firstCausation = .negated) ∧
         (f.representativeMissing = .negated ∨ f.noManager = .negated ∨ f.secondInability = .negated) ∧
         (f.courtExecution = .negated ∨ f.executionInability = .negated) ∧
         (f.longLosses = .negated ∨ f.turnaroundDifficult = .negated ∨ f.fourthInability = .negated) ∧ f.otherLossOfCapacity = .negated))) ∧
    ((combined.expected f).2.2.2 = .undetermined ↔
      ¬ (overdue.expected f = .established ∧ (insufficiency.expected f = .established ∨ inability.expected f = .established)) ∧
      ¬ (overdue.expected f = .negated ∨ (insufficiency.expected f = .negated ∧ inability.expected f = .negated))) := by
  have h (s : FactStatus) : s = .undetermined ↔ s ≠ .established ∧ s ≠ .negated := by
    cases s <;> decide
  have e := established_conditions f
  have n := negated_conditions f
  change ((combined.expected f).1 = .negated ↔ _) ∧
    ((combined.expected f).2.1 = .negated ↔ _) ∧
    ((combined.expected f).2.2.1 = .negated ↔ _) ∧ _ at n
  simp only [h, ne_eq, e.1, e.2.1, e.2.2.1, e.2.2.2,
    n.1, n.2.1, n.2.2.1, n.2.2.2]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- 仅判断所述抗辩是否触发不予支持，不判断其他抗辩或受理。 -/
@[legal_model] def jointObjection : LegalModel (FactStatus → FactStatus → FactStatus) :=
 ⟨{ source := ⟨⟨.pending "bankruptcy_interp1" "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（一）", "2011-08-29", 1, "2"⟩,
      "相关当事人以对债务人的债务负有连带责任的人未丧失清偿能力为由，主张债务人不具备破产原因的，人民法院应不予支持。"⟩
    methods := [.literal]
    conclusion := "所述理由的抗辩不予支持。"
    scopeNote := "分别核定连带责任人未丧失清偿能力与以此理由提出抗辩；否定仅排除此路径。" },
  fun solvent objection => solvent.and objection⟩

theorem joint_objection_conditions (solvent objection : FactStatus) :
    (jointObjection.expected solvent objection = .established ↔ solvent = .established ∧ objection = .established) ∧
    (jointObjection.expected solvent objection = .negated ↔ solvent = .negated ∨ objection = .negated) ∧
    (jointObjection.expected solvent objection = .undetermined ↔
      ¬ (solvent = .established ∧ objection = .established) ∧ ¬ (solvent = .negated ∨ objection = .negated)) := by
  cases solvent <;> cases objection <;> decide

/-- 公告文本保留条号后的不换行空格、标点与条项序号，去除段落之间的排版空白。 -/
theorem source_texts :
    overdue.reading.source.quotation = "第二条 下列情形同时存在的，人民法院应当认定债务人不能清偿到期债务：（一）债权债务关系依法成立；（二）债务履行期限已经届满；（三）债务人未完全清偿债务。" ∧
    insufficiency.reading.source.quotation = "第三条 债务人的资产负债表，或者审计报告、资产评估报告等显示其全部资产不足以偿付全部负债的，人民法院应当认定债务人资产不足以清偿全部债务，但有相反证据足以证明债务人资产能够偿付全部负债的除外。" ∧
    inability.reading.source.quotation = "第四条 债务人账面资产虽大于负债，但存在下列情形之一的，人民法院应当认定其明显缺乏清偿能力：（一）因资金严重不足或者财产不能变现等原因，无法清偿债务；（二）法定代表人下落不明且无其他人员负责管理财产,无法清偿债务；（三）经人民法院强制执行,无法清偿债务；（四）长期亏损且经营扭亏困难,无法清偿债务;（五）导致债务人丧失清偿能力的其他情形。" := by exact ⟨rfl, rfl, rfl⟩

theorem source_locations :
  overdue.reading.source.provision.law = .pending "bankruptcy_interp1" "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（一）" ∧
  overdue.reading.source.provision.article = .ordinary 2 ∧
  overdue.reading.source.provision.paragraph = "1" ∧
  insufficiency.reading.source.provision.article = .ordinary 3 ∧
  insufficiency.reading.source.provision.paragraph = "1" ∧
  inability.reading.source.provision.article = .ordinary 4 ∧
  inability.reading.source.provision.paragraph = "1" ∧
  overdue.reading.source.provision.edition = "2011-08-29" := by decide


/-- 四个独立规则的来源身份、版本及条款，不依赖其他规则的来源。 -/
theorem each_source_identity :
    (overdue.reading.source.provision.law = .pending "bankruptcy_interp1" "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（一）" ∧ overdue.reading.source.provision.edition = "2011-08-29" ∧ overdue.reading.source.provision.article = .ordinary 2 ∧ overdue.reading.source.provision.paragraph = "1") ∧
    (insufficiency.reading.source.provision.law = .pending "bankruptcy_interp1" "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（一）" ∧ insufficiency.reading.source.provision.edition = "2011-08-29" ∧ insufficiency.reading.source.provision.article = .ordinary 3 ∧ insufficiency.reading.source.provision.paragraph = "1") ∧
    (inability.reading.source.provision.law = .pending "bankruptcy_interp1" "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（一）" ∧ inability.reading.source.provision.edition = "2011-08-29" ∧ inability.reading.source.provision.article = .ordinary 4 ∧ inability.reading.source.provision.paragraph = "1") ∧
    (jointObjection.reading.source.provision.law = .pending "bankruptcy_interp1" "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（一）" ∧ jointObjection.reading.source.provision.edition = "2011-08-29" ∧ jointObjection.reading.source.provision.article = .ordinary 1 ∧ jointObjection.reading.source.provision.paragraph = "2") := by decide

/-- 第一条第二款的原文与抗辩模型直接绑定。 -/
theorem joint_objection_source_text :
    jointObjection.reading.source.quotation = "相关当事人以对债务人的债务负有连带责任的人未丧失清偿能力为由，主张债务人不具备破产原因的，人民法院应不予支持。" := by rfl

theorem source_mismatches :
    overdue.reading.source.provision.law ≠ .registered "cn_03_020" ∧
    overdue.reading.source.provision.article ≠ .ordinary 1 ∧
    insufficiency.reading.source.provision.article ≠ .ordinary 2 ∧
    inability.reading.source.provision.article ≠ .ordinary 3 ∧
    inability.reading.source.provision.paragraph ≠ "2" ∧
    inability.reading.source.provision.edition ≠ "2020-12-23" := by decide

theorem unknown_counterevidence (f : Facts)
    (h : f.reportShowsShortfall = .established)
    (u : f.contraryEvidenceSufficient = .undetermined) :
    insufficiency.expected f = .undetermined := by
  simp [insufficiency, h, u, FactStatus.not, FactStatus.established_and]

theorem absent_causation (f : Facts)
    (h : f.bookGreater = .established)
    (hc : f.firstCausation = .negated)
    (r : f.representativeMissing = .negated)
    (e : f.courtExecution = .negated)
    (l : f.longLosses = .negated)
    (o : f.otherLossOfCapacity = .negated) :
    inability.expected f = .negated := by
  cases a : f.seriousCashShortage <;> cases b : f.unrealizable <;>
    cases c : f.otherFirstCause <;>
    simp [inability, h, hc, r, e, l, o, a, b, c, FactStatus.and, FactStatus.or]


-- 每个列举分支均有其他支路被排除的可达见证。
example : let f : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    inability.expected { f with bookGreater := .established, seriousCashShortage := .established, firstCausation := .established } = .established := by decide

example : let f : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    inability.expected { f with bookGreater := .established, unrealizable := .established, firstCausation := .established } = .established := by decide

example : let f : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    inability.expected { f with bookGreater := .established, otherFirstCause := .established, firstCausation := .established } = .established := by decide

example : let f : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    inability.expected { f with bookGreater := .established, representativeMissing := .established, noManager := .established, secondInability := .established } = .established := by decide

example : let f : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    inability.expected { f with bookGreater := .established, courtExecution := .established, executionInability := .established } = .established := by decide

example : let f : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    inability.expected { f with bookGreater := .established, longLosses := .established, turnaroundDifficult := .established, fourthInability := .established } = .established := by decide

example : let f : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    inability.expected { f with bookGreater := .established, otherLossOfCapacity := .established } = .established := by decide

example : let f : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    let g := { f with lawful := .established, due := .established, incomplete := .established, bookGreater := .established, courtExecution := .established, executionInability := .undetermined }
    (combined.expected g).2.2.2 = .undetermined ∧
    jointObjection.expected .established .established = .established := by decide

example : let f : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩
    let g := { f with lawful := .established, due := .established, incomplete := .established, bookGreater := .established, courtExecution := .established, executionInability := .established }
    (combined.expected g).2.2.2 = .established ∧
    jointObjection.expected .established .established = .established := by decide

end CnLaw.Semantics.Bankruptcy.InsolvencyCriteria
