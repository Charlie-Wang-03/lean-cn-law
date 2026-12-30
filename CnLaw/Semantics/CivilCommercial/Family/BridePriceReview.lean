import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Family.BridePriceRules

/-!
# 涉彩礼纠纷中父母共同诉讼与返还裁量

《最高人民法院关于审理涉彩礼纠纷案件适用法律若干问题的规定》法释〔2024〕1号，
2023-11-13 通过，2024-02-01 施行。原文见 corpus/bride_price_rules.md。
第7条时间效力及案件适用性另核。以下针对已提出的习俗彩礼返还请求，排除另论的借婚姻索财。
-/

namespace CnLaw.Semantics.BridePriceReview

open CnLaw CnLaw.Organization CnLaw.Semantics.BridePriceRules

/-- 对每位拟列入的己方父母分别核实行为。第一项为给付方共同原告，第二项为接收方共同被告。 -/
@[legal_model] def parentRoles : LegalModel
    (SuitKind → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "bride_price_rules", "2023-11-13", .ordinary 4, "1"⟩,
       "婚约财产纠纷中，婚约一方及其实际给付彩礼的父母可以作为共同原告；婚约另一方及其实际接收彩礼的父母可以作为共同被告。"⟩
     methods := [.literal, .systematic]
     conclusion := "婚约财产案分侧考察实际给付和实际接收。离婚诉讼仍限夫妻双方。"
     scopeNote := "只问父母能否与己方当事人共同诉讼，不推出必须参加、独立诉权或实体责任。"
     supporting := [⟨⟨⟨.registered "bride_price_rules", "2023-11-13", .ordinary 4, "2"⟩,
       "离婚纠纷中，一方提出返还彩礼诉讼请求的，当事人仍为夫妻双方。"⟩,
       .relatedProvision, "离婚纠纷排除父母作为共同当事人。"⟩]
     externalFacts := ["案由、亲子关系和逐人实际给付、接收事实。"] },
   fun suit paid received =>
     match suit with
     | .engagementProperty => (paid, received)
     | .divorceAction => (.negated, .negated)⟩

theorem parent_roles_exact (s : SuitKind) (p r : FactStatus) :
    parentRoles.expected s p r =
      if s = .divorceAction then (.negated, .negated) else (p, r) := by
  cases s <;> rfl

theorem parent_roles_agree (s : SuitKind) (p r : Bool) :
    parentRoles.expected s (.ofBool p) (.ofBool r) =
      (.ofBool (parentsCanBeCoParties s p), .ofBool (parentsCanBeCoParties s r)) := by
  cases s <;> rfl

/-- 共同生活与时间较短分开查明。离婚一项表示已满足离婚时这一条件。 -/
@[legal_model] structure Circumstances where
  registered : FactStatus
  livedTogether : FactStatus
  divorce : FactStatus
  shortDuration : FactStatus
  excessive : FactStatus

/-- 三个分量分别表示第5条但书可综合确定、第6条应综合确定、第5条一般不支持。
不存在用否定上述某一分量代表裁判驳回的约定。 -/
@[legal_model] structure Review where
  mayAssess : FactStatus
  mustAssess : FactStatus
  generalRule : FactStatus
  deriving DecidableEq, Repr

@[legal_source] def articleSix : LawSource.SourceText :=
  ⟨⟨.registered "bride_price_rules", "2023-11-13", .ordinary 6, "1"⟩,
       "双方未办理结婚登记但已共同生活，一方请求返还按照习俗给付的彩礼的，人民法院应当根据彩礼实际使用及嫁妆情况，综合考虑共同生活及孕育情况、双方过错等事实，结合当地习俗，确定是否返还以及返还的具体比例。"⟩

@[legal_model] def review : LegalModel (Circumstances → Review) :=
  ⟨{ source := ⟨⟨.registered "bride_price_rules", "2023-11-13", .ordinary 5, "1"⟩,
       "双方已办理结婚登记且共同生活，离婚时一方请求返还按照习俗给付的彩礼的，人民法院一般不予支持。但是，如果共同生活时间较短且彩礼数额过高的，人民法院可以根据彩礼实际使用及嫁妆情况，综合考虑彩礼数额、共同生活及孕育情况、双方过错等事实，结合当地习俗，确定是否返还以及返还的具体比例。"⟩
     methods := [.literal, .systematic]
     conclusion := "登记且共同生活，在离婚时区分短且过高的例外与一般规则。未登记但共同生活则应综合确定。"
     scopeNote := "仅报告第5、6条各自的根据。另有婚前给付导致生活困难等事由的，须并查婚姻家庭编解释（一）第5条。"
     supporting := [⟨articleSix,
       .relatedProvision, "无登记时没有较短和过高的双重要件。"⟩]
     assumptions := ["一般规则分量指本条但书条件被排除，不代表绝对禁止返还。"]
     externalFacts := ["是否登记、共同生活、离婚、共同生活时间是否较短、彩礼是否过高均待个案查明。"] },
   fun c =>
     let base := c.registered.and (c.livedTogether.and c.divorce)
     let exception := c.shortDuration.and c.excessive
     ⟨base.and exception, c.registered.not.and c.livedTogether, base.and exception.not⟩⟩

/-- 三态的独立规格。肯定和否定条件均不成立时恰为待核。 -/
@[legal_auxiliary "通用三值结果规格，与具体法律无关。"]
def exactStatus (v : FactStatus) (yes no : Prop) : Prop :=
  (v = .established ↔ yes) ∧ (v = .negated ↔ no) ∧
    (v = .undetermined ↔ ¬ yes ∧ ¬ no)

@[legal_auxiliary "任意三值命题由肯定和否定两条等价式推出第三种状态。"]
private theorem status_of_iff {v : FactStatus} {yes no : Prop}
    (hy : v = .established ↔ yes) (hn : v = .negated ↔ no) :
    exactStatus v yes no := by
  refine ⟨hy, hn, ?_⟩
  rw [← hy, ← hn]
  cases v <;> decide

theorem may_assess_exact (c : Circumstances) :
    exactStatus (review.expected c).mayAssess
      ((c.registered = .established ∧ c.livedTogether = .established ∧ c.divorce = .established) ∧
        c.shortDuration = .established ∧ c.excessive = .established)
      ((c.registered = .negated ∨ c.livedTogether = .negated ∨ c.divorce = .negated) ∨
        c.shortDuration = .negated ∨ c.excessive = .negated) := by
  apply status_of_iff <;>
    simp only [review, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem must_assess_exact (c : Circumstances) :
    exactStatus (review.expected c).mustAssess
      (c.registered = .negated ∧ c.livedTogether = .established)
      (c.registered = .established ∨ c.livedTogether = .negated) := by
  apply status_of_iff <;>
    simp only [review, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
      FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem general_rule_exact (c : Circumstances) :
    exactStatus (review.expected c).generalRule
      ((c.registered = .established ∧ c.livedTogether = .established ∧ c.divorce = .established) ∧
        (c.shortDuration = .negated ∨ c.excessive = .negated))
      ((c.registered = .negated ∨ c.livedTogether = .negated ∨ c.divorce = .negated) ∨
        (c.shortDuration = .established ∧ c.excessive = .established)) := by
  apply status_of_iff <;>
    simp only [review, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
      FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

/-- 同一旧输出不能唯一恢复审查强度。任意未登记共同生活案均与登记但书案构成对照。 -/
theorem disposition_loses_modality (d s e : Bool) :
    decideReturn ⟨.customBridePrice, true, true, true, false, true, true⟩ =
      decideReturn ⟨.customBridePrice, false, true, d, false, s, e⟩ ∧
    review.expected ⟨.established, .established, .established, .established, .established⟩ =
      ⟨.established, .negated, .negated⟩ ∧
    review.expected ⟨.negated, .established, .ofBool d, .ofBool s, .ofBool e⟩ =
      ⟨.negated, .established, .negated⟩ := by
  cases d <;> cases s <;> cases e <;> decide

/-- 对照旧模型的习俗彩礼分支。保留登记后困难事由优先的既有处理，未登记时不附加该限制。 -/
theorem discretion_agrees (r l d h s e : Bool) :
    let v := review.expected ⟨.ofBool r, .ofBool l, .ofBool d, .ofBool s, .ofBool e⟩
    decideReturn ⟨.customBridePrice, r, l, d, h, s, e⟩ = .discretionaryWhetherAndProportion ↔
      (v.mayAssess = .established ∧ h = false) ∨ v.mustAssess = .established := by
  cases r <;> cases l <;> cases d <;> cases h <;> cases s <;> cases e <;> decide

/-- 各字段表示是否已考量相应事项。例如查明无孕育并予考虑，孕育项即为肯定。 -/
@[legal_model] structure Consideration where
  localDisposableIncomePerCapita : FactStatus
  payerHouseholdEconomy : FactStatus
  localCustom : FactStatus
  actualUse : FactStatus
  dowry : FactStatus
  amount : FactStatus
  sharedLife : FactStatus
  pregnancyAndChildbearing : FactStatus
  faultOfBoth : FactStatus

/-- 明列事项的考量记录，分开检查数额过高认定和两条返还路径。 -/
@[legal_model] structure Coverage where
  excessInquiry : FactStatus
  registeredAssessment : FactStatus
  unregisteredAssessment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def coverage : LegalModel (Consideration → Coverage) :=
  ⟨{ source := ⟨⟨.registered "bride_price_rules", "2023-11-13", .ordinary 5, "2"⟩,
       "人民法院认定彩礼数额是否过高，应当综合考虑彩礼给付方所在地居民人均可支配收入、给付方家庭经济情况以及当地习俗等因素。"⟩
     methods := [.literal, .systematic]
     conclusion := "过高认定区分给付方所在地居民人均可支配收入、给付方家庭经济情况和当地习俗。两种返还裁量中仅第5条单列彩礼数额。"
     scopeNote := "只检查各阶段明列事项是否均已考虑。列举开放，未单列不等于不得考虑。记录不全不自动否定请求。"
     supporting := [⟨review.reading.source, .relatedProvision, "第5条第1款但书的裁量事项。"⟩,
       ⟨articleSix,
       .relatedProvision, "第6条的裁量事项。"⟩]
     assumptions := ["按当前审查事项分别传入记录，同名因素不推定已在另一阶段考量。"]
     externalFacts := ["各项是否实际纳入考量，不以事项本身存在与否替代。"] },
   fun f =>
     let common := FactStatus.all [f.actualUse, f.dowry, f.sharedLife, f.pregnancyAndChildbearing,
       f.faultOfBoth, f.localCustom]
     ⟨FactStatus.all [f.localDisposableIncomePerCapita, f.payerHouseholdEconomy, f.localCustom],
       f.amount.and common, common⟩⟩

@[legal_auxiliary "将内核列表合取的两个等价式合并为三态规格。"]
private theorem all_status (xs : List FactStatus) :
    exactStatus (FactStatus.all xs) (∀ x ∈ xs, x = .established) (∃ x ∈ xs, x = .negated) :=
  status_of_iff (FactStatus.all_eq_established_iff xs) (FactStatus.all_eq_negated_iff xs)

theorem excess_inquiry_exact (f : Consideration) :
    let xs := [f.localDisposableIncomePerCapita, f.payerHouseholdEconomy, f.localCustom]
    exactStatus (coverage.expected f).excessInquiry
      (∀ x ∈ xs, x = .established) (∃ x ∈ xs, x = .negated) := by
  exact all_status _

theorem registered_factors_exact (f : Consideration) :
    let xs := [f.amount, f.actualUse, f.dowry, f.sharedLife, f.pregnancyAndChildbearing,
      f.faultOfBoth, f.localCustom]
    exactStatus (coverage.expected f).registeredAssessment
      (∀ x ∈ xs, x = .established) (∃ x ∈ xs, x = .negated) := by
  intro xs
  exact all_status xs

theorem unregistered_factors_exact (f : Consideration) :
    let xs := [f.actualUse, f.dowry, f.sharedLife, f.pregnancyAndChildbearing,
      f.faultOfBoth, f.localCustom]
    exactStatus (coverage.expected f).unregisteredAssessment
      (∀ x ∈ xs, x = .established) (∃ x ∈ xs, x = .negated) := by
  exact all_status _

/-- 共同事项均已考量时，把数额一项也强加给第6条，会令否定或待核错误传递。 -/
theorem amount_cannot_be_required_by_both (a : FactStatus) (ha : a ≠ .established)
    (income economy : FactStatus) :
    let v := coverage.expected ⟨income, economy, .established, .established, .established,
      a, .established, .established, .established⟩
    v.registeredAssessment = a ∧ v.unregisteredAssessment = .established ∧
      v.registeredAssessment ≠ v.unregisteredAssessment := by
  cases a <;> first | contradiction | exact ⟨rfl, rfl, ha⟩

/-- 第4条第1款的案由与两组共同诉讼资格。各组保留婚约当事人、父母行为和诉讼地位的配对。 -/
@[legal_model, legal_non_action] inductive JoinderElement where
  | engagementProperty
  | payerWithPayingParentsAsPlaintiffs
  | recipientWithReceivingParentsAsDefendants
  deriving DecidableEq

@[legal_model] def joinderElements : LegalModel (List JoinderElement) :=
  parentRoles.withExpected
    [.engagementProperty, .payerWithPayingParentsAsPlaintiffs, .recipientWithReceivingParentsAsDefendants]
    "婚约财产纠纷中，给付侧可列共同原告，接收侧可列共同被告。两侧父母各须有相应实际行为。"

@[legal_model] def joinderTerms : LegalModel.EnumerationMapping joinderElements :=
  .ofAtoms [
    ("婚约财产纠纷中，", .engagementProperty),
    ("婚约一方及其实际给付彩礼的父母可以作为共同原告；", .payerWithPayingParentsAsPlaintiffs),
    ("婚约另一方及其实际接收彩礼的父母可以作为共同被告。", .recipientWithReceivingParentsAsDefendants)]

/-- 第5条两款的条件、规则强度、考量事项及裁量对象。共同生活的门槛与考量记录分列。 -/
@[legal_model, legal_non_action] inductive AssessmentElement where
  | registration | sharedLifeCondition | customaryClaimAtDivorce | generalNonSupport
  | shortDuration | excessiveAmount | discretionaryAssessment
  | actualUse | dowry | amount | sharedLifeFactor | pregnancyAndChildbearing | faultOfBoth | localCustom
  | whetherToReturn | proportion
  | excessInquiry | mandatoryConsideration | localDisposableIncomePerCapita | payerHouseholdEconomy
  deriving DecidableEq

@[legal_model] def registeredElements : LegalModel (List AssessmentElement) :=
  review.withExpected
    [.registration, .sharedLifeCondition, .customaryClaimAtDivorce, .generalNonSupport,
     .shortDuration, .excessiveAmount, .discretionaryAssessment,
     .actualUse, .dowry, .amount, .sharedLifeFactor, .pregnancyAndChildbearing, .faultOfBoth,
     .localCustom, .whetherToReturn, .proportion]
    "登记共同生活后离婚时的返还请求一般不支持。较短且过高时可综合考量明列事项等，判断是否返还及比例。"
    "共同生活既是前提也是考量事项。明列事项不封闭，裁量对象不预设裁量结果。"

@[legal_model] def registeredTerms : LegalModel.EnumerationMapping registeredElements :=
  .ofAtoms [
    ("双方已办理结婚登记", .registration), ("且共同生活，", .sharedLifeCondition),
    ("离婚时一方请求返还按照习俗给付的彩礼的，", .customaryClaimAtDivorce),
    ("人民法院一般不予支持。", .generalNonSupport),
    ("但是，如果共同生活时间较短", .shortDuration), ("且彩礼数额过高的，", .excessiveAmount),
    ("人民法院可以根据", .discretionaryAssessment),
    ("彩礼实际使用", .actualUse), ("及嫁妆情况，", .dowry), ("综合考虑彩礼数额、", .amount),
    ("共同生活及", .sharedLifeFactor), ("孕育情况、", .pregnancyAndChildbearing),
    ("双方过错等事实，", .faultOfBoth), ("结合当地习俗，", .localCustom),
    ("确定是否返还", .whetherToReturn), ("以及返还的具体比例。", .proportion)]

@[legal_model] def excessElements : LegalModel (List AssessmentElement) :=
  coverage.withExpected
    [.excessInquiry, .mandatoryConsideration, .localDisposableIncomePerCapita,
     .payerHouseholdEconomy, .localCustom]
    "判断彩礼数额是否过高时应综合考虑给付方所在地居民人均可支配收入、给付方家庭经济情况及当地习俗等。"

@[legal_model] def excessTerms : LegalModel.EnumerationMapping excessElements :=
  .ofAtoms [
    ("人民法院认定彩礼数额是否过高，", .excessInquiry), ("应当综合考虑", .mandatoryConsideration),
    ("彩礼给付方所在地居民人均可支配收入、", .localDisposableIncomePerCapita),
    ("给付方家庭经济情况", .payerHouseholdEconomy), ("以及当地习俗等因素。", .localCustom)]

/-- 按第4条第1款两组资格的原文顺序取证，恰好对应婚约财产案输出的两侧。 -/
theorem mapped_roles_exact (paid received : FactStatus) :
    let roles := parentRoles.expected .engagementProperty paid received
    (joinderElements.expected.filterMap fun
      | .engagementProperty => none
      | .payerWithPayingParentsAsPlaintiffs => some paid
      | .recipientWithReceivingParentsAsDefendants => some received) = [roles.1, roles.2] := by
  rfl

/-- 只提取考量事项。原文先列使用、嫁妆，再列数额，模型先检查数额。两种次序对三态结果一致。 -/
theorem mapped_factors_exact (f : Consideration) :
    let record : AssessmentElement → Option FactStatus
      | .actualUse => some f.actualUse
      | .dowry => some f.dowry
      | .amount => some f.amount
      | .sharedLifeFactor => some f.sharedLife
      | .pregnancyAndChildbearing => some f.pregnancyAndChildbearing
      | .faultOfBoth => some f.faultOfBoth
      | .localCustom => some f.localCustom
      | .localDisposableIncomePerCapita => some f.localDisposableIncomePerCapita
      | .payerHouseholdEconomy => some f.payerHouseholdEconomy
      | _ => none
    FactStatus.all (registeredElements.expected.filterMap record) =
      (coverage.expected f).registeredAssessment ∧
    FactStatus.all (excessElements.expected.filterMap record) =
      (coverage.expected f).excessInquiry := by
  have reorder (a b c d : FactStatus) :
      a.and (b.and (c.and d)) = c.and (a.and (b.and d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  exact ⟨reorder f.actualUse f.dowry f.amount
    (FactStatus.all [f.sharedLife, f.pregnancyAndChildbearing, f.faultOfBoth, f.localCustom]), rfl⟩

open CnLaw.LawSource in

/-- 法释〔2024〕1号。逐位置核对三组模型的主引及关联依据，首项为主引。 -/
theorem reading_provisions_exact (i : Nat) :
    let cite := fun (n : Nat) (p : String) =>
      (⟨.registered "bride_price_rules", "2023-11-13", .ordinary n, p⟩ : Provision)
    let refs := fun (r : CnLaw.Interpretation.Reading SourceText) =>
      (r.source.provision :: r.supporting.map (fun s => s.source.provision))[i]?
    refs parentRoles.reading = [cite 4 "1", cite 4 "2"][i]? ∧
    refs review.reading = [cite 5 "1", cite 6 "1"][i]? ∧
    refs coverage.reading = [cite 5 "2", cite 5 "1", cite 6 "1"][i]? ∧
    refs joinderElements.reading = refs parentRoles.reading ∧
    refs registeredElements.reading = refs review.reading ∧
    refs excessElements.reading = refs coverage.reading := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · rfl
  · rfl
  · rfl

end CnLaw.Semantics.BridePriceReview
