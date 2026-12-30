import CnLaw.Kernel.LegalModel.Attributes

/-! 最高人民法院民诉解释（2022修正）第30至33条；事实和其他规范须另行认定。 -/
namespace CnLaw.Semantics.Procedural.CivilProcedure.AgreementJurisdiction
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  determinable : FactStatus
  agreed : Nat → FactStatus
  connected : Nat → FactStatus
  courts : List Nat
  operatorConsumerForm : FactStatus
  noNotice : FactStatus
  claim : FactStatus
  domicileClause : FactStatus
  moved : FactStatus
  differentAgreement : FactStatus
  transferred : FactStatus
  unaware : FactStatus
  transferDifferent : FactStatus
  consent : FactStatus

/-- Evaluate distinct court identifiers in the supplied complete list. -/
@[legal_auxiliary "Finite enumeration of court pairs"]
def pairStatus (f : Facts) (a b : Nat) : FactStatus :=
  if a = b then .negated else
    (f.agreed a).and ((f.connected a).and ((f.agreed b).and (f.connected b)))

@[legal_auxiliary "Aggregate individually evaluated court pairs"]
def multiple (f : Facts) : FactStatus :=
  FactStatus.any (f.courts.flatMap (fun a => f.courts.map (pairStatus f a)))

@[legal_model] def determination : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 30, "1"⟩,
       "根据管辖协议，起诉时能够确定管辖法院的，从其约定；不能确定的，依照民事诉讼法的相关规定确定管辖。"⟩
     methods := [.literal]
     conclusion := "分别标示从约定及依法确定管辖。"
     scopeNote := "能否确定在起诉时判断；其他效力条件另核。"
     externalFacts := ["起诉时能否根据协议确定法院。"] },
   fun f => (f.determinable, f.determinable.not)⟩

@[legal_model] def choice : LegalModel (Facts → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 30, "2"⟩,
       "管辖协议约定两个以上与争议有实际联系的地点的人民法院管辖，原告可以向其中一个人民法院起诉。"⟩
     methods := [.literal]
     conclusion := "逐个标示可供原告选择的法院。"
     scopeNote := "逐一判断集合中不同法院的约定与实际联系；集合完整性及事实由外部认定。"
     externalFacts := ["完整法院集合；各法院的约定及实际联系。"] },
   fun f c => if c ∈ f.courts then (multiple f).and ((f.agreed c).and (f.connected c)) else .negated⟩

@[legal_model] def consumer : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 31, "1"⟩,
       "经营者使用格式条款与消费者订立管辖协议，未采取合理方式提请消费者注意，消费者主张管辖协议无效的，人民法院应予支持。"⟩
     methods := [.literal]
     conclusion := "应支持消费者所提无效主张。"
     scopeNote := "未触发不排除其他无效事由；合理方式由外部认定。"
     externalFacts := ["主体与格式协议、提示方式和无效主张。"] },
   fun f => f.operatorConsumerForm.and (f.noNotice.and f.claim)⟩

@[legal_model] def domicile : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 32, "1"⟩,
       "管辖协议约定由一方当事人住所地人民法院管辖，协议签订后当事人住所地变更的，由签订管辖协议时的住所地人民法院管辖，但当事人另有约定的除外。"⟩
     methods := [.literal]
     conclusion := "分别标示签约时住所地规则和另有约定的例外。"
     scopeNote := "另约内容及可适用性另核；不推定迁移后住所地。"
     externalFacts := ["住所地条款、迁移及另有约定。"] },
   fun f => let scope := f.domicileClause.and f.moved
     (scope.and f.differentAgreement.not, scope.and f.differentAgreement)⟩

@[legal_model] def transfer : LegalModel (Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 33, "1"⟩,
       "合同转让的，合同的管辖协议对合同受让人有效，但转让时受让人不知道有管辖协议，或者转让协议另有约定且原合同相对人同意的除外。"⟩
     methods := [.literal]
     conclusion := "分别标示默认效力和两个独立例外。"
     scopeNote := "合同转让及协议本身可适用须外部认定；不把债权单独让与等同合同转让。"
     externalFacts := ["合同转让、转让时知情、转让协议另约及原相对人同意。"] },
   fun f => let second := f.transferDifferent.and f.consent
     (f.transferred.and (f.unaware.or second).not,
      f.transferred.and f.unaware, f.transferred.and second)⟩

theorem determination_spec (f : Facts) :
    determination.expected f = (f.determinable, f.determinable.not) := rfl

theorem choice_spec (f : Facts) (c : Nat) :
    choice.expected f c = .established ↔ c ∈ f.courts ∧ multiple f = .established ∧
      f.agreed c = .established ∧ f.connected c = .established := by
  by_cases h : c ∈ f.courts <;> simp [choice, h, FactStatus.and_eq_established_iff]

theorem pair_established (f : Facts) (a b : Nat) :
    pairStatus f a b = .established ↔ a ≠ b ∧
      f.agreed a = .established ∧ f.connected a = .established ∧
      f.agreed b = .established ∧ f.connected b = .established := by
  by_cases h : a = b <;> simp [pairStatus, h, FactStatus.and_eq_established_iff]

theorem pair_negated (f : Facts) (a b : Nat) :
    pairStatus f a b = .negated ↔ a = b ∨ f.agreed a = .negated ∨
      f.connected a = .negated ∨ f.agreed b = .negated ∨ f.connected b = .negated := by
  by_cases h : a = b <;> simp [pairStatus, h, FactStatus.and_eq_negated_iff]

theorem multiple_established (f : Facts) :
    multiple f = .established ↔ ∃ a ∈ f.courts, ∃ b ∈ f.courts,
      a ≠ b ∧ f.agreed a = .established ∧ f.connected a = .established ∧
      f.agreed b = .established ∧ f.connected b = .established := by
  simp [multiple, FactStatus.any_eq_established_iff, pair_established]

theorem multiple_negated (f : Facts) :
    multiple f = .negated ↔ ∀ a ∈ f.courts, ∀ b ∈ f.courts,
      pairStatus f a b = .negated := by
  simp only [multiple, FactStatus.any_eq_negated_iff, List.mem_flatMap, List.mem_map]
  constructor
  · intro h a ha b hb
    exact h _ ⟨a, ha, b, hb, rfl⟩
  · intro h x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact h a ha b hb

theorem multiple_undetermined (f : Facts) :
    multiple f = .undetermined ↔
      (∀ a ∈ f.courts, ∀ b ∈ f.courts, pairStatus f a b ≠ .established) ∧
      (∃ a ∈ f.courts, ∃ b ∈ f.courts, pairStatus f a b = .undetermined) := by
  rw [multiple, FactStatus.any_eq_undetermined_iff]
  constructor
  · rintro ⟨h, x, hx, hu⟩
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp hm
    rw [← eq] at hu
    exact ⟨fun c hc d hd => h _ (List.mem_flatMap.mpr
      ⟨c, hc, List.mem_map.mpr ⟨d, hd, rfl⟩⟩), a, ha, b, hb, hu⟩
  · rintro ⟨h, a, ha, b, hb, hu⟩
    refine ⟨?_, pairStatus f a b, List.mem_flatMap.mpr
      ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩, hu⟩
    intro x hx
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨d, hd, eq⟩ := List.mem_map.mp hm
    subst x
    exact h c hc d hd

/-- Two distinct courts are individually checked, and either one can be selected. -/
theorem two_courts (f : Facts) (a b : Nat) (ha : a ∈ f.courts)
    (hb : b ∈ f.courts) (hne : a ≠ b)
    (aa : f.agreed a = .established) (ca : f.connected a = .established)
    (ab : f.agreed b = .established) (cb : f.connected b = .established) :
    choice.expected f a = .established ∧ choice.expected f b = .established := by
  have hm : multiple f = .established := multiple_established f |>.2
    ⟨a, ha, b, hb, hne, aa, ca, ab, cb⟩
  exact ⟨(choice_spec f a).2 ⟨ha, hm, aa, ca⟩,
    (choice_spec f b).2 ⟨hb, hm, ab, cb⟩⟩

theorem consumer_spec (f : Facts) : consumer.expected f = .established ↔
    f.operatorConsumerForm = .established ∧ f.noNotice = .established ∧
      f.claim = .established := by
  simp [consumer, FactStatus.and_eq_established_iff]

theorem domicile_spec (f : Facts) :
    (domicile.expected f).1 = .established ↔ f.domicileClause = .established ∧
      f.moved = .established ∧ f.differentAgreement = .negated := by
  simp [domicile, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, and_assoc]

theorem domicile_exception_spec (f : Facts) :
    (domicile.expected f).2 = .established ↔ f.domicileClause = .established ∧
      f.moved = .established ∧ f.differentAgreement = .established := by
  simp [domicile, FactStatus.and_eq_established_iff, and_assoc]

theorem transfer_default_spec (f : Facts) :
    (transfer.expected f).1 = .established ↔ f.transferred = .established ∧
      f.unaware = .negated ∧ (f.transferDifferent = .negated ∨ f.consent = .negated) := by
  simp [transfer, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem transfer_unaware_spec (f : Facts) :
    (transfer.expected f).2.1 = .established ↔ f.transferred = .established ∧
      f.unaware = .established := by simp [transfer, FactStatus.and_eq_established_iff]

theorem transfer_agreement_spec (f : Facts) :
    (transfer.expected f).2.2 = .established ↔ f.transferred = .established ∧
      f.transferDifferent = .established ∧ f.consent = .established := by
  simp [transfer, FactStatus.and_eq_established_iff]


theorem choice_negated (f : Facts) (c : Nat) :
    choice.expected f c = .negated ↔ c ∉ f.courts ∨ multiple f = .negated ∨
      f.agreed c = .negated ∨ f.connected c = .negated := by
  by_cases h : c ∈ f.courts <;> simp [choice, h, FactStatus.and_eq_negated_iff]

theorem consumer_negated (f : Facts) : consumer.expected f = .negated ↔
    f.operatorConsumerForm = .negated ∨ f.noNotice = .negated ∨ f.claim = .negated := by
  simp [consumer, FactStatus.and_eq_negated_iff]

theorem domicile_negated (f : Facts) : (domicile.expected f).1 = .negated ↔
    f.domicileClause = .negated ∨ f.moved = .negated ∨ f.differentAgreement = .established := by
  simp [domicile, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, or_assoc]

theorem domicile_exception_negated (f : Facts) : (domicile.expected f).2 = .negated ↔
    f.domicileClause = .negated ∨ f.moved = .negated ∨ f.differentAgreement = .negated := by
  simp [domicile, FactStatus.and_eq_negated_iff, or_assoc]

theorem transfer_default_negated (f : Facts) : (transfer.expected f).1 = .negated ↔
    f.transferred = .negated ∨ f.unaware = .established ∨
      (f.transferDifferent = .established ∧ f.consent = .established) := by
  simp [transfer, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]

theorem transfer_unaware_negated (f : Facts) : (transfer.expected f).2.1 = .negated ↔
    f.transferred = .negated ∨ f.unaware = .negated := by
  simp [transfer, FactStatus.and_eq_negated_iff]

theorem transfer_agreement_negated (f : Facts) : (transfer.expected f).2.2 = .negated ↔
    f.transferred = .negated ∨ f.transferDifferent = .negated ∨ f.consent = .negated := by
  simp [transfer, FactStatus.and_eq_negated_iff]

@[legal_auxiliary "Generic three-valued status equivalence used in branch proofs"]
theorem undetermined_iff (s : FactStatus) : s = .undetermined ↔
    s ≠ .established ∧ s ≠ .negated := by cases s <;> decide


theorem pair_undetermined (f : Facts) (a b : Nat) :
    pairStatus f a b = .undetermined ↔
      ¬ (a ≠ b ∧ f.agreed a = .established ∧ f.connected a = .established ∧
        f.agreed b = .established ∧ f.connected b = .established) ∧
      ¬ (a = b ∨ f.agreed a = .negated ∨ f.connected a = .negated ∨
        f.agreed b = .negated ∨ f.connected b = .negated) := by
  simp only [undetermined_iff, ne_eq, pair_established, pair_negated]

theorem choice_undetermined (f : Facts) (c : Nat) : choice.expected f c = .undetermined ↔
    ¬ (c ∈ f.courts ∧ multiple f = .established ∧ f.agreed c = .established ∧ f.connected c = .established) ∧
    ¬ (c ∉ f.courts ∨ multiple f = .negated ∨ f.agreed c = .negated ∨ f.connected c = .negated) := by
  simp only [undetermined_iff, ne_eq, choice_spec f c, choice_negated f c]

theorem consumer_undetermined (f : Facts) : consumer.expected f = .undetermined ↔
    ¬ (f.operatorConsumerForm = .established ∧ f.noNotice = .established ∧ f.claim = .established) ∧
    ¬ (f.operatorConsumerForm = .negated ∨ f.noNotice = .negated ∨ f.claim = .negated) := by
  simp only [undetermined_iff, ne_eq, consumer_spec f, consumer_negated f]

theorem domicile_undetermined (f : Facts) : (domicile.expected f).1 = .undetermined ↔
    ¬ (f.domicileClause = .established ∧ f.moved = .established ∧ f.differentAgreement = .negated) ∧
    ¬ (f.domicileClause = .negated ∨ f.moved = .negated ∨ f.differentAgreement = .established) := by
  simp only [undetermined_iff, ne_eq, domicile_spec f, domicile_negated f]

theorem domicile_exception_undetermined (f : Facts) : (domicile.expected f).2 = .undetermined ↔
    ¬ (f.domicileClause = .established ∧ f.moved = .established ∧ f.differentAgreement = .established) ∧
    ¬ (f.domicileClause = .negated ∨ f.moved = .negated ∨ f.differentAgreement = .negated) := by
  simp only [undetermined_iff, ne_eq, domicile_exception_spec f, domicile_exception_negated f]

theorem transfer_default_undetermined (f : Facts) : (transfer.expected f).1 = .undetermined ↔
    ¬ (f.transferred = .established ∧ f.unaware = .negated ∧ (f.transferDifferent = .negated ∨ f.consent = .negated)) ∧
    ¬ (f.transferred = .negated ∨ f.unaware = .established ∨ (f.transferDifferent = .established ∧ f.consent = .established)) := by
  simp only [undetermined_iff, ne_eq, transfer_default_spec f, transfer_default_negated f]

theorem transfer_unaware_undetermined (f : Facts) : (transfer.expected f).2.1 = .undetermined ↔
    ¬ (f.transferred = .established ∧ f.unaware = .established) ∧
    ¬ (f.transferred = .negated ∨ f.unaware = .negated) := by
  simp only [undetermined_iff, ne_eq, transfer_unaware_spec f, transfer_unaware_negated f]

theorem transfer_agreement_undetermined (f : Facts) : (transfer.expected f).2.2 = .undetermined ↔
    ¬ (f.transferred = .established ∧ f.transferDifferent = .established ∧ f.consent = .established) ∧
    ¬ (f.transferred = .negated ∨ f.transferDifferent = .negated ∨ f.consent = .negated) := by
  simp only [undetermined_iff, ne_eq, transfer_agreement_spec f, transfer_agreement_negated f]

example (f : Facts) (h : f.operatorConsumerForm = .established)
    (n : f.noNotice = .undetermined) (c : f.claim = .negated) :
    consumer.expected f = .negated := by simp [consumer, h, n, c, FactStatus.and]

example (f : Facts) (t : f.transferred = .established) (u : f.unaware = .negated)
    (a : f.transferDifferent = .established) (c : f.consent = .negated) :
    transfer.expected f = (.established, .negated, .negated) := by
  simp [transfer, t, u, a, c, FactStatus.and, FactStatus.or, FactStatus.not]

example (f : Facts) (t : f.transferred = .established) (u : f.unaware = .established)
    (a : f.transferDifferent = .undetermined) (c : f.consent = .undetermined) :
    (transfer.expected f).1 = .negated ∧ (transfer.expected f).2.1 = .established := by
  simp [transfer, t, u, a, c, FactStatus.and, FactStatus.or, FactStatus.not]

theorem source_locations :
    determination.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧
    determination.reading.source.provision.article = .ordinary 30 ∧
    determination.reading.source.provision.paragraph = "1" ∧
    choice.reading.source.provision.article = .ordinary 30 ∧
    choice.reading.source.provision.paragraph = "2" ∧
    consumer.reading.source.provision.article = .ordinary 31 ∧
    domicile.reading.source.provision.article = .ordinary 32 ∧
    transfer.reading.source.provision.article = .ordinary 33 ∧
    transfer.reading.source.provision.paragraph = "1" := by decide

theorem determination_source_exact : determination.reading.source =
    ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 30, "1"⟩,
       "根据管辖协议，起诉时能够确定管辖法院的，从其约定；不能确定的，依照民事诉讼法的相关规定确定管辖。"⟩ := rfl

theorem choice_source_exact : choice.reading.source =
    ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 30, "2"⟩,
       "管辖协议约定两个以上与争议有实际联系的地点的人民法院管辖，原告可以向其中一个人民法院起诉。"⟩ := rfl

theorem consumer_source_exact : consumer.reading.source =
    ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 31, "1"⟩,
       "经营者使用格式条款与消费者订立管辖协议，未采取合理方式提请消费者注意，消费者主张管辖协议无效的，人民法院应予支持。"⟩ := rfl

theorem domicile_source_exact : domicile.reading.source =
    ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 32, "1"⟩,
       "管辖协议约定由一方当事人住所地人民法院管辖，协议签订后当事人住所地变更的，由签订管辖协议时的住所地人民法院管辖，但当事人另有约定的除外。"⟩ := rfl

theorem transfer_source_exact : transfer.reading.source =
    ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 33, "1"⟩,
       "合同转让的，合同的管辖协议对合同受让人有效，但转让时受让人不知道有管辖协议，或者转让协议另有约定且原合同相对人同意的除外。"⟩ := rfl


end CnLaw.Semantics.Procedural.CivilProcedure.AgreementJurisdiction
