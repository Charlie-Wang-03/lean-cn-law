import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》危害税收征管罪与《法释〔2024〕4号》定罪量刑模型

主法源：《中华人民共和国刑法》（2023-12-29 刑法修正案（十二）修正，2024-03-01 施行，`cn_08_001`）
第201条、第204条、第205条、第205条之一、第206条、第207条、第208条、第212条。
配套司法解释：《最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释》
（`法释〔2024〕4号`，2024-03-20 施行，待登记标识 `fashi_2024_4`）。

阅读导航与共用计算口径：
1. **金额与比例**：全部金额统一以整数“分”（`Nat`，`1 元 = 100 分`）精确计量；百分比比较统一采用整数交叉相乘（如 `10%` 写作 `payableFen ≤ 10 * evadedFen` 并附加 `0 < payableFen` 零基数守卫），不引入浮点数或向下截断除法。
2. **第201条逃税双门槛阶梯与不予追责门禁**：联读《刑法》第201条第1、3、4款与`法释〔2024〕4号`第1至3条，核验10万元/10%与50万元/30%双门槛、公安机关立案前补缴滞纳金并履行行政处罚的不予追责条件、五年内二次以上行政处罚除外边界，以及未依法下达追缴通知的前置阻断。
3. **第204条、第205条、第205条之一发票与退税犯罪**：建模第204条第2款缴税后骗取退税的“已缴部分按逃税、超出部分按骗取出口退税”精确拆分；建模第205条四种虚开行为方式、三档税额阶梯及`法释〔2024〕4号`第10条第2款“不以骗抵税款为目的且未因抵扣造成税款被骗损失”的出罪与他罪分流；建模第205条之一虚开普通发票两档量刑。
4. **第212条“先税后罚”财产执行顺位**：证明在可执行财产不足时税务机关追缴严格优先于罚金、没收财产执行，且三部分之和恒等于可执行财产总额。
5. **第205至208条法定刑双重倒挂形式化核验**：校准`法释〔2024〕4号`第11、14、15、16条入罪与“数量较大/数额较大”阈值，在基础入罪区间全称证明“下游单纯购买法定最高刑（60个月）重于上游伪造/出售（36个月）”与“购买后增加虚开或出售行为反使法定最高刑由60个月降至36个月”，并对比`法释〔2024〕4号`第16条第3款的局部竞合修补与残留倒挂。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.TaxInvoices
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的确证等价，供各罪名分项触发条件化简"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的确证等价，供除外条款与出罪条件化简"]
private theorem negative (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 一、第201条逃税罪双门槛阶梯与第4款不予追究刑事责任门禁 -/

/-- 第201条第1款纳税人逃税罪的两档法定刑阶梯。 -/
@[legal_model, legal_non_action] inductive TaxEvasionTier where
  | basic
  | huge
  deriving DecidableEq, Repr

@[legal_model] def taxEvasionTiers : LegalModel (List TaxEvasionTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 201, "1"⟩,
        "纳税人采取欺骗、隐瞒手段进行虚假纳税申报或者不申报，逃避缴纳税款数额较大并且占应纳税额百分之十以上的，处三年以下有期徒刑或者拘役，并处罚金；数额巨大并且占应纳税额百分之三十以上的，处三年以上七年以下有期徒刑，并处罚金。"⟩
     methods := [.literal]
     conclusion := "纳税人逃税按数额与占应纳税额比例双重要件划分为基本档与数额巨大档。"
     scopeNote := "仅列明第201条第1款两档法定刑条件，具体数额标准结合司法解释核定。" },
   [.basic, .huge]⟩

@[legal_model] def taxEvasionTierTerms : LegalModel.EnumerationMapping taxEvasionTiers where
  entries := [
    ("逃避缴纳税款数额较大并且占应纳税额百分之十以上", [.basic]),
    ("数额巨大并且占应纳税额百分之三十以上", [.huge])]

/-- 纳税人逃税案情：区分纳税人身份、欺骗隐瞒虚假申报与不申报手段，以及按分计量的逃税额与应纳税额。 -/
@[legal_model] structure TaxEvasionFacts where
  taxpayer : FactStatus
  deceptiveFalseReturn : FactStatus
  nonFiling : FactStatus
  evadedFen : Nat
  payableFen : Nat

/-- 第201条第1款结合《法释〔2024〕4号》第1、2条的纳税人逃税定罪与档位判定。
应纳税额为0时不满足百分比分母前提，按不构成百分比要件处理。 -/
@[legal_model] def taxEvasionLadder :
    LegalModel (TaxEvasionFacts → FactStatus × Option TaxEvasionTier) :=
  ⟨{ source := taxEvasionTiers.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 201, "3"⟩,
        "对多次实施前两款行为，未经处理的，按照累计数额计算。"⟩,
        .relatedProvision, "未经处理的多次逃税按累计数额进入本款数额比较。"⟩,
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 1, "1"⟩,
        "纳税人进行虚假纳税申报，具有下列情形之一的，应当认定为刑法第二百零一条第一款规定的“欺骗、隐瞒手段”："⟩,
        .authoritativeInterpretation, "界定虚假纳税申报中的欺骗、隐瞒手段。"⟩,
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 2, "1"⟩,
        "纳税人逃避缴纳税款十万元以上、五十万元以上的，应当分别认定为刑法第二百零一条第一款规定的“数额较大”、“数额巨大”。"⟩,
        .authoritativeInterpretation, "确立10万元（10,000,000分）与50万元（50,000,000分）两档数额下限。"⟩]
     conclusion := "须具备法定逃税手段、应纳税额大于0，且同时满足10万元与10%方入基本档；同时满足50万元与30%方升入第二档。"
     scopeNote := "仅评价纳税人第1款构成要件，未扣减第4款行政补救出罪事由；非纳税人身份返回未决。"
     assumptions := ["金额统一以整数分表示，1元=100分，10万元=10_000_000分，50万元=50_000_000分。"]
     externalFacts := ["纳税人主体资格、欺骗隐瞒手段或不申报事实、依法核定的逃税总额及对应纳税年度应纳税额。"] },
   fun f =>
     if f.taxpayer = .established then
       let conduct := f.deceptiveFalseReturn.or f.nonFiling
       let meetsBasic := decide (0 < f.payableFen ∧ 10_000_000 ≤ f.evadedFen ∧ f.payableFen ≤ 10 * f.evadedFen)
       let meetsHuge := decide (50_000_000 ≤ f.evadedFen ∧ 3 * f.payableFen ≤ 10 * f.evadedFen)
       let convicted := conduct.and (FactStatus.ofBool meetsBasic)
       if convicted = .established then
         (.established, if meetsHuge then some .huge else some .basic)
       else
         (convicted, none)
     else
       (.undetermined, none)⟩

/-- 第201条第1款各档有期徒刑法定最高月数（3年=36个月，7年=84个月）。 -/
@[legal_model] def taxEvasionMaxMonths : LegalModel (TaxEvasionTier → Nat) :=
  ⟨{ source := taxEvasionTiers.reading.source
     methods := [.literal]
     conclusion := "基本档有期徒刑上限为36个月（三年），数额巨大且达30%档有期徒刑上限为84个月（七年）。"
     scopeNote := "仅提取第201条第1款有期徒刑月数上限，并处罚金另计。"
     assumptions := ["1年折算为12个月。"] },
   fun
   | .basic => 36
   | .huge => 84⟩

theorem taxEvasion_basic_iff (f : TaxEvasionFacts) :
    taxEvasionLadder.expected f = (.established, some .basic) ↔
      f.taxpayer = .established ∧
      (f.deceptiveFalseReturn = .established ∨ f.nonFiling = .established) ∧
      0 < f.payableFen ∧
      10_000_000 ≤ f.evadedFen ∧
      f.payableFen ≤ 10 * f.evadedFen ∧
      ¬(50_000_000 ≤ f.evadedFen ∧ 3 * f.payableFen ≤ 10 * f.evadedFen) := by
  unfold taxEvasionLadder
  dsimp only
  split
  · rename_i ht
    split
    · rename_i hconv
      simp only [FactStatus.and_eq_established_iff, either] at hconv
      rcases hconv with ⟨hc, hmb⟩
      have mb : 0 < f.payableFen ∧ 10_000_000 ≤ f.evadedFen ∧ f.payableFen ≤ 10 * f.evadedFen := by
        by_cases h : 0 < f.payableFen ∧ 10_000_000 ≤ f.evadedFen ∧ f.payableFen ≤ 10 * f.evadedFen
        · exact h
        · simp [decide_eq_false h, FactStatus.ofBool] at hmb
      split
      · rename_i hmh
        have mh : 50_000_000 ≤ f.evadedFen ∧ 3 * f.payableFen ≤ 10 * f.evadedFen := of_decide_eq_true hmh
        simp [mh]
      · rename_i hmh
        have mh : ¬(50_000_000 ≤ f.evadedFen ∧ 3 * f.payableFen ≤ 10 * f.evadedFen) :=
          fun h => hmh (decide_eq_true h)
        simp [ht, hc, mb, mh]
    · rename_i hconv
      constructor
      · intro h; exact absurd (Prod.mk.inj h).2 (by decide)
      · intro ⟨_, hc, h1, h2, h3, _⟩
        exfalso
        apply hconv
        have hce : (f.deceptiveFalseReturn.or f.nonFiling) = .established := (either _ _).mpr hc
        have hbe : FactStatus.ofBool (decide (0 < f.payableFen ∧ 10_000_000 ≤ f.evadedFen ∧ f.payableFen ≤ 10 * f.evadedFen)) = .established := by
          have hb : 0 < f.payableFen ∧ 10_000_000 ≤ f.evadedFen ∧ f.payableFen ≤ 10 * f.evadedFen := ⟨h1, h2, h3⟩
          simp [hb, FactStatus.ofBool]
        exact (FactStatus.and_eq_established_iff _ _).mpr ⟨hce, hbe⟩
  · rename_i ht
    simp [ht]

theorem taxEvasion_huge_iff (f : TaxEvasionFacts) :
    taxEvasionLadder.expected f = (.established, some .huge) ↔
      f.taxpayer = .established ∧
      (f.deceptiveFalseReturn = .established ∨ f.nonFiling = .established) ∧
      0 < f.payableFen ∧
      50_000_000 ≤ f.evadedFen ∧
      3 * f.payableFen ≤ 10 * f.evadedFen := by
  unfold taxEvasionLadder
  dsimp only
  split
  · rename_i ht
    split
    · rename_i hconv
      simp only [FactStatus.and_eq_established_iff, either] at hconv
      rcases hconv with ⟨hc, hmb⟩
      have mb : 0 < f.payableFen ∧ 10_000_000 ≤ f.evadedFen ∧ f.payableFen ≤ 10 * f.evadedFen := by
        by_cases h : 0 < f.payableFen ∧ 10_000_000 ≤ f.evadedFen ∧ f.payableFen ≤ 10 * f.evadedFen
        · exact h
        · simp [decide_eq_false h, FactStatus.ofBool] at hmb
      split
      · rename_i hmh
        have mh : 50_000_000 ≤ f.evadedFen ∧ 3 * f.payableFen ≤ 10 * f.evadedFen := of_decide_eq_true hmh
        simp [ht, hc, mb.1, mh]
      · rename_i hmh
        have mh : ¬(50_000_000 ≤ f.evadedFen ∧ 3 * f.payableFen ≤ 10 * f.evadedFen) :=
          fun h => hmh (decide_eq_true h)
        constructor
        · intro h; exact absurd (Prod.mk.inj h).2 (by decide)
        · intro ⟨_, _, _, h1, h2⟩; exact False.elim (mh ⟨h1, h2⟩)
    · rename_i hconv
      constructor
      · intro h; exact absurd (Prod.mk.inj h).2 (by decide)
      · intro ⟨_, hc, hp, he, h3⟩
        exfalso
        apply hconv
        have hce : (f.deceptiveFalseReturn.or f.nonFiling) = .established := (either _ _).mpr hc
        have hbe : FactStatus.ofBool (decide (0 < f.payableFen ∧ 10_000_000 ≤ f.evadedFen ∧ f.payableFen ≤ 10 * f.evadedFen)) = .established := by
          have hb : 0 < f.payableFen ∧ 10_000_000 ≤ f.evadedFen ∧ f.payableFen ≤ 10 * f.evadedFen := ⟨hp, by omega, by omega⟩
          simp [hb, FactStatus.ofBool]
        exact (FactStatus.and_eq_established_iff _ _).mpr ⟨hce, hbe⟩
  · rename_i ht
    simp [ht]

/-- 零应纳税额守卫：应纳税额为0分时不能跨越百分比门槛入罪；非确定纳税人主体保持未决。 -/
theorem taxEvasion_zero_payable_and_subject_guard (f : TaxEvasionFacts) :
    (f.payableFen = 0 → (taxEvasionLadder.expected f).1 ≠ .established ∧ (taxEvasionLadder.expected f).2 = none) ∧
    (f.taxpayer ≠ .established → taxEvasionLadder.expected f = (.undetermined, none)) := by
  constructor
  · intro hz
    unfold taxEvasionLadder
    dsimp only
    by_cases ht : f.taxpayer = .established
    · simp only [ht, hz, Nat.lt_irrefl, false_and, decide_false, FactStatus.ofBool, ↓reduceIte]
      have hneg : ∀ x : FactStatus, x.and .negated = .negated := by intro x; cases x <;> rfl
      simp [hneg]
    · simp [ht]
  · intro hnt
    simp [taxEvasionLadder, hnt]

/-- 逃税数额±1分与占应纳税额比例±1个基点（0.01%）边界核验，以及“数额巨大但比例不足30%”留置基本档性质。 -/
theorem taxEvasion_fen_and_basis_point_boundaries :
    let mkFact := fun (evaded payable : Nat) =>
      TaxEvasionFacts.mk .established .established .negated evaded payable
    -- 10万元门槛±1分（应纳税额50万元，占比约20%）：99,999.99元不构成，100,000.00元入基本档
    taxEvasionLadder.expected (mkFact 9_999_999 50_000_000) = (.negated, none) ∧
    taxEvasionLadder.expected (mkFact 10_000_000 50_000_000) = (.established, some .basic) ∧
    -- 50万元门槛±1分（应纳税额100万元，占比约50%）：499,999.99元留基本档，500,000.00元升巨大档
    taxEvasionLadder.expected (mkFact 49_999_999 100_000_000) = (.established, some .basic) ∧
    taxEvasionLadder.expected (mkFact 50_000_000 100_000_000) = (.established, some .huge) ∧
    -- 10%比例门槛±1基点（应纳税额1000万元）：9.99%（99.9万元）不入罪，10.00%（100万元）入基本档
    taxEvasionLadder.expected (mkFact 99_900_000 1_000_000_000) = (.negated, none) ∧
    taxEvasionLadder.expected (mkFact 100_000_000 1_000_000_000) = (.established, some .basic) ∧
    -- 30%比例门槛±1基点（应纳税额1000万元）：29.99%（299.9万元）留基本档，30.00%（300万元）升巨大档
    taxEvasionLadder.expected (mkFact 299_900_000 1_000_000_000) = (.established, some .basic) ∧
    taxEvasionLadder.expected (mkFact 300_000_000 1_000_000_000) = (.established, some .huge) ∧
    -- 不申报单独触发与两档法定最高刑（36个月 vs 84个月）
    taxEvasionLadder.expected ⟨.established, .negated, .established, 10_000_000, 100_000_000⟩ =
      (.established, some .basic) ∧
    taxEvasionMaxMonths.expected .basic = 36 ∧
    taxEvasionMaxMonths.expected .huge = 84 := by
  decide

/-- 第201条第4款与《法释〔2024〕4号》第3条不予追究刑事责任的核验事实。 -/
@[legal_model] structure TaxEvasionImmunityFacts where
  taxpayer : FactStatus
  beforePoliceFiling : FactStatus
  recoveryNoticeIssued : FactStatus
  paidBackTaxInTime : FactStatus
  paidLateFeeInTime : FactStatus
  fulfilledAdminPenalty : FactStatus
  priorCriminalWithin5Years : FactStatus
  priorAdminPenaltiesWithin5Years : Option Nat

/-- 第201条第4款结合《法释〔2024〕4号》第3条第1款：公安机关立案前经追缴通知补缴税款、滞纳金并全部履行行政处罚决定的出罪门禁。 -/
@[legal_model] def taxEvasionCureImmunity :
    LegalModel (TaxEvasionImmunityFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 201, "4"⟩,
        "有第一款行为，经税务机关依法下达追缴通知后，补缴应纳税款，缴纳滞纳金，已受行政处罚的，不予追究刑事责任；但是，五年内因逃避缴纳税款受过刑事处罚或者被税务机关给予二次以上行政处罚的除外。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 3, "1"⟩,
        "纳税人有刑法第二百零一条第一款规定的逃避缴纳税款行为，在公安机关立案前，经税务机关依法下达追缴通知后，在规定的期限或者批准延缓、分期缴纳的期限内足额补缴应纳税款，缴纳滞纳金，并全部履行税务机关作出的行政处罚决定的，不予追究刑事责任。但是，五年内因逃避缴纳税款受过刑事处罚或者被税务机关给予二次以上行政处罚的除外。"⟩,
        .authoritativeInterpretation, "明确时点须在公安机关立案前，且须在规定或批准期限内足额补缴并全部履行行政处罚决定。"⟩]
     conclusion := "公安机关立案前经追缴通知按期足额补缴税款、滞纳金并履行行政处罚，且五年内无逃税刑罚、逃税行政处罚不满2次的，不予追究刑事责任。"
     scopeNote := "仅适用第1款纳税人；扣缴义务人不直接援引第4款。立案后补缴不触发本款法定阻却，另依第21条裁量。"
     externalFacts := ["纳税人身份、公安机关立案时点、追缴通知下达、税款及滞纳金补缴、行政处罚履行及前五年逃税受罚记录。"] },
   fun c =>
     if c.taxpayer = .established then
       let underTwoAdmin := match c.priorAdminPenaltiesWithin5Years with
         | none => .undetermined
         | some count => FactStatus.ofBool (decide (count < 2))
       FactStatus.all [
         c.beforePoliceFiling,
         c.recoveryNoticeIssued,
         c.paidBackTaxInTime,
         c.paidLateFeeInTime,
         c.fulfilledAdminPenalty,
         c.priorCriminalWithin5Years.not,
         underTwoAdmin]
     else
       .undetermined⟩

/-- 《法释〔2024〕4号》第3条第2款：税务机关没有依法下达追缴通知时，依法不予追究刑事责任的前置阻断规则。 -/
@[legal_model] def taxEvasionMissingNoticeBar :
    LegalModel (TaxEvasionImmunityFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
        "2024-03-20", 3, "2"⟩,
        "纳税人有逃避缴纳税款行为，税务机关没有依法下达追缴通知的，依法不予追究刑事责任。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨taxEvasionCureImmunity.reading.source, .relatedProvision, "衔接刑法第201条第4款行政追缴前置程序。"⟩]
     conclusion := "对纳税人逃避缴纳税款行为，税务机关未依法下达追缴通知的，直接阻断刑事追责。"
     scopeNote := "仅核验追缴通知缺失所致程序阻断，不免除税务机关后续依法追缴税款的行政职责。"
     externalFacts := ["纳税人身份及税务机关是否依法下达追缴通知。"] },
   fun c =>
     if c.taxpayer = .established then c.recoveryNoticeIssued.not else .undetermined⟩

theorem taxEvasion_cure_immunity_iff (c : TaxEvasionImmunityFacts) :
    taxEvasionCureImmunity.expected c = .established ↔
      c.taxpayer = .established ∧
      c.beforePoliceFiling = .established ∧
      c.recoveryNoticeIssued = .established ∧
      c.paidBackTaxInTime = .established ∧
      c.paidLateFeeInTime = .established ∧
      c.fulfilledAdminPenalty = .established ∧
      c.priorCriminalWithin5Years = .negated ∧
      ∃ k : Nat, c.priorAdminPenaltiesWithin5Years = some k ∧ k < 2 := by
  unfold taxEvasionCureImmunity
  dsimp only
  by_cases ht : c.taxpayer = .established
  · simp only [ht, ↓reduceIte, FactStatus.all, FactStatus.and_eq_established_iff, negative, true_and]
    cases hcount : c.priorAdminPenaltiesWithin5Years with
    | none =>
      simp
    | some k =>
      by_cases hk : k < 2
      · simp [FactStatus.ofBool, hk]
      · simp [FactStatus.ofBool, hk]
  · simp [ht]

/-- 《法释〔2024〕4号》第3条第2款“未依法下达追缴通知”独立阻断路径的全称刻画、无关补救事实不变性与反例见证定理：
1. 对任意事实记录 `c`，当纳税人身份已确认（`c.taxpayer = .established`）时，`taxEvasionMissingNoticeBar.expected c` 恒等于 `c.recoveryNoticeIssued.not`（未下达→`.established`、已下达→`.negated`、待查→`.undetermined`）；
2. 对任意非已确认纳税人记录（`c.taxpayer ≠ .established`，包括 `.negated` 与 `.undetermined`），输出一律保持 `.undetermined`；
3. 只改变补税事实 `paidBackTaxInTime`（或改变立案前时点、滞纳金、行政处罚履行、五年内刑罚及行政处罚次数等任意第3条第1款补救要件）均不影响 `taxEvasionMissingNoticeBar` 的结果；
4. 在未补税（`paidBackTaxInTime = .negated`）等第1款补救要件被否定的记录上切换 `recoveryNoticeIssued` 为 `.established`／`.negated`／`.undetermined`，分别返回 `.negated`／`.established`／`.undetermined`，严格拒绝为第3条第2款误加 `paidBackTaxInTime` 前提的实现。 -/
theorem taxEvasion_missingNoticeBar_characterization (c : TaxEvasionImmunityFacts) :
    (c.taxpayer = .established →
      taxEvasionMissingNoticeBar.expected c = c.recoveryNoticeIssued.not) ∧
    (c.taxpayer ≠ .established →
      taxEvasionMissingNoticeBar.expected c = .undetermined) ∧
    (∀ paid : FactStatus,
      taxEvasionMissingNoticeBar.expected { c with paidBackTaxInTime := paid } =
        taxEvasionMissingNoticeBar.expected c) ∧
    (∀ paid late pen beforeFiling priorCrim priorAdmin,
      taxEvasionMissingNoticeBar.expected
        { c with
          paidBackTaxInTime := paid
          paidLateFeeInTime := late
          fulfilledAdminPenalty := pen
          beforePoliceFiling := beforeFiling
          priorCriminalWithin5Years := priorCrim
          priorAdminPenaltiesWithin5Years := priorAdmin } =
      taxEvasionMissingNoticeBar.expected c) ∧
    -- 仅将补税事实置为否定并切换追缴通知 1 / 0 / ?，拒绝附加 paidBackTaxInTime 前提的实现
    (let unpaidOnly : TaxEvasionImmunityFacts := {
       c with
       taxpayer := .established
       paidBackTaxInTime := .negated
     }
     taxEvasionMissingNoticeBar.expected { unpaidOnly with recoveryNoticeIssued := .established } = .negated ∧
     taxEvasionMissingNoticeBar.expected { unpaidOnly with recoveryNoticeIssued := .negated } = .established ∧
     taxEvasionMissingNoticeBar.expected { unpaidOnly with recoveryNoticeIssued := .undetermined } = .undetermined) ∧
    -- 第1款补救要件全部否定且存在前科/二次以上行政处罚时，未通知阻断仍仅取决于追缴通知 1 / 0 / ?
    (let noCureAtAll : TaxEvasionImmunityFacts := {
       c with
       taxpayer := .established
       beforePoliceFiling := .negated
       paidBackTaxInTime := .negated
       paidLateFeeInTime := .negated
       fulfilledAdminPenalty := .negated
       priorCriminalWithin5Years := .established
       priorAdminPenaltiesWithin5Years := some 2
     }
     taxEvasionMissingNoticeBar.expected { noCureAtAll with recoveryNoticeIssued := .established } = .negated ∧
     taxEvasionMissingNoticeBar.expected { noCureAtAll with recoveryNoticeIssued := .negated } = .established ∧
     taxEvasionMissingNoticeBar.expected { noCureAtAll with recoveryNoticeIssued := .undetermined } = .undetermined) ∧
    -- 其余主体（非纳税人或纳税人身份待查）恒保持未定
    taxEvasionMissingNoticeBar.expected { c with taxpayer := .negated } = .undetermined ∧
    taxEvasionMissingNoticeBar.expected { c with taxpayer := .undetermined } = .undetermined := by
  refine ⟨?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · intro ht
    simp [taxEvasionMissingNoticeBar, ht]
  · intro hnt
    simp [taxEvasionMissingNoticeBar, hnt]
  · intro paid
    cases h : c.taxpayer <;> simp [taxEvasionMissingNoticeBar, h]
  · intro paid late pen beforeFiling priorCrim priorAdmin
    cases h : c.taxpayer <;> simp [taxEvasionMissingNoticeBar, h]

/-- 核验五年内1次与2次行政处罚边界、公安机关立案前后边界，以及未下达追缴通知的前置阻断。 -/
theorem taxEvasion_immunity_boundaries :
    let base := TaxEvasionImmunityFacts.mk .established .established .established
      .established .established .established .negated (some 1)
    -- 五年内0次、1次行政处罚仍享不予追责，2次即落入“二次以上”除外条款被否定，次数未明则待定
    taxEvasionCureImmunity.expected { base with priorAdminPenaltiesWithin5Years := some 0 } = .established ∧
    taxEvasionCureImmunity.expected base = .established ∧
    taxEvasionCureImmunity.expected { base with priorAdminPenaltiesWithin5Years := some 2 } = .negated ∧
    taxEvasionCureImmunity.expected { base with priorAdminPenaltiesWithin5Years := none } = .undetermined ∧
    -- 公安机关立案后才补缴，不触发第201条第4款法定出罪；五年内受过逃税刑罚亦否定出罪
    taxEvasionCureImmunity.expected { base with beforePoliceFiling := .negated } = .negated ∧
    taxEvasionCureImmunity.expected { base with priorCriminalWithin5Years := .established } = .negated ∧
    -- 税务机关未依法下达追缴通知时，依《法释〔2024〕4号》第3条第2款不予追究刑事责任
    taxEvasionMissingNoticeBar.expected { base with recoveryNoticeIssued := .negated } = .established ∧
    taxEvasionMissingNoticeBar.expected base = .negated ∧
    taxEvasionMissingNoticeBar.expected { base with taxpayer := .negated } = .undetermined := by
  decide

/-! ## 二、第204条骗取出口退税双罪拆分、第205条虚开专票与《法释〔2024〕4号》第10条第2款出罪、第205条之一虚开普票 -/

/-- 第204条第1款骗取出口退税罪的三档量刑阶梯。 -/
@[legal_model, legal_non_action] inductive ExportRefundFraudTier where
  | large
  | hugeOrSerious
  | especiallyHugeOrSerious
  deriving DecidableEq, Repr

@[legal_model] def exportRefundFraudTiers : LegalModel (List ExportRefundFraudTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 204, "1"⟩,
        "以假报出口或者其他欺骗手段，骗取国家出口退税款，数额较大的，处五年以下有期徒刑或者拘役，并处骗取税款一倍以上五倍以下罚金；数额巨大或者有其他严重情节的，处五年以上十年以下有期徒刑，并处骗取税款一倍以上五倍以下罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处骗取税款一倍以上五倍以下罚金或者没收财产。"⟩
     methods := [.literal]
     conclusion := "骗取出口退税罪按数额较大、数额巨大或有其他严重情节、数额特别巨大或有其他特别严重情节分设三档。"
     scopeNote := "仅列明第204条第1款三档区间，数额标准由《法释〔2024〕4号》第8条确定。" },
   [.large, .hugeOrSerious, .especiallyHugeOrSerious]⟩

@[legal_model] def exportRefundFraudTierTerms : LegalModel.EnumerationMapping exportRefundFraudTiers where
  entries := [
    ("数额较大", [.large]),
    ("数额巨大或者有其他严重情节", [.hugeOrSerious]),
    ("数额特别巨大或者有其他特别严重情节", [.especiallyHugeOrSerious])]

/-- 第204条第1款结合《法释〔2024〕4号》第8条第1款（10万/50万/500万元）的骗取出口退税罪档位判定。 -/
@[legal_model] def exportRefundFraudEvaluation :
    LegalModel (FactStatus → Nat → FactStatus → FactStatus → FactStatus × Option ExportRefundFraudTier) :=
  ⟨{ source := exportRefundFraudTiers.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 8, "1"⟩,
        "骗取国家出口退税款数额十万元以上、五十万元以上、五百万元以上的，应当分别认定为刑法第二百零四条第一款规定的“数额较大”、“数额巨大”、“数额特别巨大”。"⟩,
        .authoritativeInterpretation, "确立10万元、50万元、500万元三档退税欺诈数额阈值。"⟩]
     conclusion := "假报出口或其他欺骗手段成立且骗取退税款达10万元（10,000,000分）以上入罪；达50万元或有其他严重情节升二档；达500万元或有其他特别严重情节升三档。"
     scopeNote := "其他严重或特别严重情节仍以已达基本入罪数额或该款法定情节（均要求30万/300万元以上）为前提；未达10万元时不构成既遂入罪。"
     assumptions := ["10万元=10_000_000分，50万元=50_000_000分，500万元=50_000_000*10=500_000_000分。"]
     externalFacts := ["假报出口或其他欺骗手段、骗取出口退税数额及其他严重/特别严重情节认定。"] },
   fun deceptive fraudFen otherSerious otherEspeciallySerious =>
     let meetsLarge := decide (10_000_000 ≤ fraudFen)
     let convicted := deceptive.and (FactStatus.ofBool meetsLarge)
     if convicted = .established then
       if decide (500_000_000 ≤ fraudFen) || (otherEspeciallySerious == .established) then
         (.established, some .especiallyHugeOrSerious)
       else if decide (50_000_000 ≤ fraudFen) || (otherSerious == .established) then
         (.established, some .hugeOrSerious)
       else
         (.established, some .large)
     else
       (convicted, none)⟩

/-- 第204条第2款纳税人缴纳税款后骗取出口退税的数额拆分结果。 -/
@[legal_model] structure ExportDualChargeSplit where
  taxEvasionPortionFen : Nat
  exportFraudExcessFen : Nat
  deriving DecidableEq, Repr

/-- 第204条第2款：已缴税款限度内按第201条逃税罪评价，超过所缴税款部分按第204条第1款骗取出口退税罪评价。 -/
@[legal_model] def splitExportRefundByPaidTax :
    LegalModel (Nat → Nat → ExportDualChargeSplit) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 204, "2"⟩,
        "纳税人缴纳税款后，采取前款规定的欺骗方法，骗取所缴纳的税款的，依照本法第二百零一条的规定定罪处罚；骗取税款超过所缴纳的税款部分，依照前款的规定处罚。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨taxEvasionTiers.reading.source, .relatedProvision, "骗取所缴纳税款部分转引第201条定罪处罚。"⟩,
       ⟨exportRefundFraudTiers.reading.source, .relatedProvision, "超过所缴纳税款部分适用第204条第1款处罚。"⟩]
     conclusion := "所骗取退税总额拆分为不超过实缴税款的逃税评价部分（min）与超出实缴税款的骗取出口退税评价部分（差额）。"
     scopeNote := "仅作两罪数额基数拆分；是否分别构成犯罪仍须各自代入第201条双门槛与第204条第1款数额门槛检验。"
     assumptions := ["实缴税款与骗取退税款均按同一业务口径以整数分核定。"]
     externalFacts := ["纳税人实际已缴纳税款分值与采取欺骗手段骗取退税总分值。"] },
   fun paidTaxFen refundObtainedFen =>
     ⟨min refundObtainedFen paidTaxFen, refundObtainedFen - paidTaxFen⟩⟩

/-- 第204条第2款双罪联评：对拆分后的已缴部分检验第201条第1款，对超出部分检验第204条第1款。 -/
@[legal_model] def evaluateExportDualCharge :
    LegalModel (FactStatus → FactStatus → Nat → Nat → Nat → FactStatus → FactStatus →
      (FactStatus × Option TaxEvasionTier) × (FactStatus × Option ExportRefundFraudTier)) :=
  ⟨{ source := splitExportRefundByPaidTax.reading.source
     methods := [.systematic]
     supporting := [
       ⟨taxEvasionTiers.reading.source, .relatedProvision, "已缴税款部分适用第201条阶梯。"⟩,
       ⟨exportRefundFraudTiers.reading.source, .relatedProvision, "超出已缴税款部分适用第204条第1款阶梯。"⟩]
     conclusion := "当已缴部分达第201条双门槛且超出部分达第204条10万元门槛时，两罪构成要件同时成立。"
     scopeNote := "数罪并罚的具体刑期合并另依刑法第69条计算。"
     externalFacts := ["纳税人身份、假报出口等欺骗手段、已缴税款、应纳税总额、骗取退税总额及加重情节。"] },
   fun taxpayer deceptive paidTaxFen payableFen refundObtainedFen otherSerious otherEspeciallySerious =>
     let s := splitExportRefundByPaidTax.expected paidTaxFen refundObtainedFen
     let evasionRes := taxEvasionLadder.expected
       ⟨taxpayer, deceptive, .negated, s.taxEvasionPortionFen, payableFen⟩
     let fraudRes := exportRefundFraudEvaluation.expected
       deceptive s.exportFraudExcessFen otherSerious otherEspeciallySerious
     (evasionRes, fraudRes)⟩

theorem exportDualCharge_conservation_and_no_excess (paidTaxFen refundObtainedFen : Nat) :
    let s := splitExportRefundByPaidTax.expected paidTaxFen refundObtainedFen
    s.taxEvasionPortionFen + s.exportFraudExcessFen = refundObtainedFen ∧
    s.taxEvasionPortionFen ≤ paidTaxFen ∧
    (s.exportFraudExcessFen = 0 ↔ refundObtainedFen ≤ paidTaxFen) ∧
    (paidTaxFen < refundObtainedFen →
      s.taxEvasionPortionFen = paidTaxFen ∧
      s.exportFraudExcessFen = refundObtainedFen - paidTaxFen) := by
  simp only [splitExportRefundByPaidTax]
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro hlt
  exact ⟨Nat.min_eq_right (Nat.le_of_lt hlt), trivial⟩

theorem exportRefund_and_dualCharge_boundaries :
    -- 第204条第1款三档±1分边界（10万/50万/500万元）与情节升档
    exportRefundFraudEvaluation.expected .established 9_999_999 .negated .negated = (.negated, none) ∧
    exportRefundFraudEvaluation.expected .established 10_000_000 .negated .negated = (.established, some .large) ∧
    exportRefundFraudEvaluation.expected .established 49_999_999 .negated .negated = (.established, some .large) ∧
    exportRefundFraudEvaluation.expected .established 50_000_000 .negated .negated = (.established, some .hugeOrSerious) ∧
    exportRefundFraudEvaluation.expected .established 30_000_000 .established .negated = (.established, some .hugeOrSerious) ∧
    exportRefundFraudEvaluation.expected .established 499_999_999 .negated .negated = (.established, some .hugeOrSerious) ∧
    exportRefundFraudEvaluation.expected .established 500_000_000 .negated .negated = (.established, some .especiallyHugeOrSerious) ∧
    exportRefundFraudEvaluation.expected .established 300_000_000 .negated .established = (.established, some .especiallyHugeOrSerious) ∧
    -- 第204条第2款：实缴21万（应纳税100万），骗退30万 → 严格分账为21万与9万（不超10万），排斥错分(20万, 10万)
    splitExportRefundByPaidTax.expected 21_000_000 30_000_000 = ⟨21_000_000, 9_000_000⟩ ∧
    splitExportRefundByPaidTax.expected 21_000_000 30_000_000 ≠ ⟨20_000_000, 10_000_000⟩ ∧
    evaluateExportDualCharge.expected .established .established 21_000_000 100_000_000 30_000_000 .negated .negated =
      ((.established, some .basic), (.negated, none)) ∧
    -- 实缴20万（应纳税100万，占比20%），骗退25万（超出5万<10万）→ 仅构成逃税基本档，超出部分不构成骗取出口退税罪
    evaluateExportDualCharge.expected .established .established 20_000_000 100_000_000 25_000_000 .negated .negated =
      ((.established, some .basic), (.negated, none)) ∧
    -- 实缴20万（应纳税100万），骗退30万（超出10万≥10万）→ 同时构成第201条逃税罪与第204条第1款骗取出口退税罪
    evaluateExportDualCharge.expected .established .established 20_000_000 100_000_000 30_000_000 .negated .negated =
      ((.established, some .basic), (.established, some .large)) := by
  decide

/-- 第205条第3款明列的四种虚开增值税专用发票（或用于骗取出口退税、抵扣税款发票）行为方式。 -/
@[legal_model, legal_non_action] inductive VatFalseIssueModality where
  | forOthers
  | forSelf
  | haveOthersForSelf
  | introduceOthers
  deriving DecidableEq, Repr

@[legal_model] def vatFalseIssueModalities : LegalModel (List VatFalseIssueModality) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 205, "3"⟩,
        "虚开增值税专用发票或者虚开用于骗取出口退税、抵扣税款的其他发票，是指有为他人虚开、为自己虚开、让他人为自己虚开、介绍他人虚开行为之一的。"⟩
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 10, "1"⟩,
        "具有下列情形之一的，应当认定为刑法第二百零五条第一款规定的“虚开增值税专用发票或者虚开用于骗取出口退税、抵扣税款的其他发票”："⟩,
        .authoritativeInterpretation, "司法解释结合无实际业务、超额开具、虚构主体及篡改电子信息等细化虚开客观情形。"⟩]
     conclusion := "为他人虚开、为自己虚开、让他人为自己虚开、介绍他人虚开四类方式任一成立即满足虚开行为方式要件。"
     scopeNote := "行为方式成立不当然等于构成本罪，仍须结合《法释〔2024〕4号》第10条第2款目的与税款损失出罪条款核验。" },
   [.forOthers, .forSelf, .haveOthersForSelf, .introduceOthers]⟩

@[legal_model] def vatFalseIssueModalityTerms : LegalModel.EnumerationMapping vatFalseIssueModalities where
  entries := [
    ("为他人虚开", [.forOthers]),
    ("为自己虚开", [.forSelf]),
    ("让他人为自己虚开", [.haveOthersForSelf]),
    ("介绍他人虚开", [.introduceOthers])]

/-- 第205条第1款虚开增值税专用发票罪的三档法定刑阶梯。 -/
@[legal_model, legal_non_action] inductive VatFalseIssueTier where
  | basic
  | largeOrSerious
  | hugeOrEspeciallySerious
  deriving DecidableEq, Repr

@[legal_model] def vatFalseIssueTiers : LegalModel (List VatFalseIssueTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 205, "1"⟩,
        "虚开增值税专用发票或者虚开用于骗取出口退税、抵扣税款的其他发票的，处三年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；虚开的税款数额较大或者有其他严重情节的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；虚开的税款数额巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产。"⟩
     methods := [.literal]
     conclusion := "第205条第1款分设基本档（三年以下）、数额较大或有其他严重情节档（三至十年）、数额巨大或有其他特别严重情节档（十年以上或无期）。"
     scopeNote := "具体入罪与升档税款数额（10万/50万/500万元）依《法释〔2024〕4号》第11条第1款执行。" },
   [.basic, .largeOrSerious, .hugeOrEspeciallySerious]⟩

@[legal_model] def vatFalseIssueTierTerms : LegalModel.EnumerationMapping vatFalseIssueTiers where
  entries := [
    ("处三年以下有期徒刑或者拘役", [.basic]),
    ("虚开的税款数额较大或者有其他严重情节", [.largeOrSerious]),
    ("虚开的税款数额巨大或者有其他特别严重情节", [.hugeOrEspeciallySerious])]

/-- 第205条第1款各档有期徒刑上限月数（第三档含无期徒刑，故有期徒刑封顶记为 `none`）。 -/
@[legal_model] def vatFalseIssueFixedTermMaxMonths :
    LegalModel (VatFalseIssueTier → Option Nat) :=
  ⟨{ source := vatFalseIssueTiers.reading.source
     methods := [.literal]
     conclusion := "第一档最高36个月（3年），第二档最高120个月（10年），第三档最高可至无期徒刑。"
     scopeNote := "仅表示自由刑上限，不含并处罚金或没收财产。"
     assumptions := ["1年折算12个月；可判无期徒刑时单一有期徒刑月数上限记为none。"] },
   fun
   | .basic => some 36
   | .largeOrSerious => some 120
   | .hugeOrEspeciallySerious => none⟩

/-- 第205条结合《法释〔2024〕4号》第10条、第11条的核验事实。 -/
@[legal_model] structure VatFalseIssueFacts where
  modality : VatFalseIssueModality → FactStatus
  taxAmountFen : Nat
  otherSerious : FactStatus
  otherEspeciallySerious : FactStatus
  purposeToDefraudTaxDeduction : FactStatus
  causedTaxDeductionLoss : FactStatus
  otherCrimeConstituted : FactStatus

/-- 《法释〔2024〕4号》第10条第2款实质出罪与他罪分流：
首项返回“不以本罪（第205条）论处”是否成立，次项返回出罪后“依法以其他犯罪追究刑事责任”是否触发。 -/
@[legal_model] def vatFalseIssueSubstantiveCarveOut :
    LegalModel (VatFalseIssueFacts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
        "2024-03-20", 10, "2"⟩,
        "为虚增业绩、融资、贷款等不以骗抵税款为目的，没有因抵扣造成税款被骗损失的，不以本罪论处，构成其他犯罪的，依法以其他犯罪追究刑事责任。"⟩
     methods := [.literal, .purposive, .systematic]
     supporting := [⟨vatFalseIssueTiers.reading.source, .relatedProvision, "限缩刑法第205条虚开专票罪的法益侵害范围。"⟩]
     conclusion := "不以骗抵税款为目的且未因抵扣造成税款被骗损失两项同时满足时，排除第205条定罪；若同时构成其他犯罪则分流至其他罪名追责。"
     scopeNote := "凡具有骗抵税款目的，或虽无该目的但实际因抵扣造成税款被骗损失的，均不适用本款出罪。"
     externalFacts := ["开票主观目的是否为骗抵税款、是否因抵扣造成国家税款被骗损失、是否符合虚开普通发票或金融诈骗等他罪要件。"] },
   fun f =>
     let carvedOut := f.purposeToDefraudTaxDeduction.not.and f.causedTaxDeductionLoss.not
     (carvedOut, carvedOut.and f.otherCrimeConstituted)⟩

/-- 第205条结合《法释〔2024〕4号》第10条第2款、第11条第1款（10万/50万/500万元）的综合定罪量刑模型。 -/
@[legal_model] def vatFalseIssueEvaluation :
    LegalModel (VatFalseIssueFacts → FactStatus × Option VatFalseIssueTier) :=
  ⟨{ source := vatFalseIssueTiers.reading.source
     methods := [.literal, .systematic, .purposive]
     supporting := [
       ⟨vatFalseIssueModalities.reading.source, .relatedProvision, "核验四种法定虚开行为方式。"⟩,
       ⟨vatFalseIssueSubstantiveCarveOut.reading.source, .authoritativeInterpretation, "排除不以骗抵税款为目的且无抵扣税款损失的情形。"⟩,
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 11, "1"⟩,
        "虚开增值税专用发票、用于骗取出口退税、抵扣税款的其他发票，税款数额在十万元以上的，应当依照刑法第二百零五条的规定定罪处罚；虚开税款数额在五十万元以上、五百万元以上的，应当分别认定为刑法第二百零五条第一款规定的“数额较大”、“数额巨大”。"⟩,
        .authoritativeInterpretation, "确立10万元入罪、50万元数额较大、500万元数额巨大的三档税款标准。"⟩]
     conclusion := "至少具备一种虚开方式、税款达10万元以上，且不属于第10条第2款出罪情形（即具有骗抵目的或已造成抵扣税款被骗损失）时构成本罪，并按10万/50万/500万元及严重情节分档。"
     scopeNote := "当目的与损失其一未明且另一为否定时，出罪条件未决，本罪定性保持未决。"
     assumptions := ["10万元=10_000_000分，50万元=50_000_000分，500万元=500_000_000分。"]
     externalFacts := ["四种虚开方式、虚开税款分值、严重/特别严重情节、骗抵目的及抵扣税款被骗损失。"] },
   fun f =>
     let anyModality := (f.modality .forOthers).or
       ((f.modality .forSelf).or ((f.modality .haveOthersForSelf).or (f.modality .introduceOthers)))
     let notCarvedOut := (vatFalseIssueSubstantiveCarveOut.expected f).1.not
     let meetsThreshold := FactStatus.ofBool (decide (10_000_000 ≤ f.taxAmountFen))
     let convicted := FactStatus.all [anyModality, notCarvedOut, meetsThreshold]
     if convicted = .established then
       if decide (500_000_000 ≤ f.taxAmountFen) || (f.otherEspeciallySerious == .established) then
         (.established, some .hugeOrEspeciallySerious)
       else if decide (50_000_000 ≤ f.taxAmountFen) || (f.otherSerious == .established) then
         (.established, some .largeOrSerious)
       else
         (.established, some .basic)
     else
       (convicted, none)⟩

theorem vatFalseIssue_carveOut_iff (f : VatFalseIssueFacts) :
    (vatFalseIssueSubstantiveCarveOut.expected f).1 = .established ↔
      f.purposeToDefraudTaxDeduction = .negated ∧ f.causedTaxDeductionLoss = .negated := by
  simp [vatFalseIssueSubstantiveCarveOut, FactStatus.and_eq_established_iff, negative]

/-- 满足《法释〔2024〕4号》第10条第2款实质出罪条件时，无论虚开税额多高（如1000万元），均不以第205条定罪，且按是否构成他罪分流。 -/
theorem vatFalseIssue_carveOut_excludes_art205 (f : VatFalseIssueFacts)
    (hp : f.purposeToDefraudTaxDeduction = .negated)
    (hl : f.causedTaxDeductionLoss = .negated) :
    (vatFalseIssueEvaluation.expected f).1 = .negated ∧
    (vatFalseIssueEvaluation.expected f).2 = none ∧
    (vatFalseIssueSubstantiveCarveOut.expected f).2 = f.otherCrimeConstituted := by
  unfold vatFalseIssueEvaluation vatFalseIssueSubstantiveCarveOut
  simp only [hp, hl, FactStatus.not, FactStatus.and_established, FactStatus.established_and]
  have hneg : ∀ a b : FactStatus, FactStatus.all [a, .negated, b] = .negated := by
    intro a b; cases a <;> cases b <;> rfl
  rw [hneg]
  simp

theorem vatFalseIssue_convicted_iff (f : VatFalseIssueFacts) :
    (vatFalseIssueEvaluation.expected f).1 = .established ↔
      (∃ m ∈ vatFalseIssueModalities.expected, f.modality m = .established) ∧
      (f.purposeToDefraudTaxDeduction = .established ∨ f.causedTaxDeductionLoss = .established) ∧
      10_000_000 ≤ f.taxAmountFen := by
  unfold vatFalseIssueEvaluation vatFalseIssueSubstantiveCarveOut vatFalseIssueModalities
  dsimp only
  have hdeMorgan : (f.purposeToDefraudTaxDeduction.not.and f.causedTaxDeductionLoss.not).not = .established ↔
      (f.purposeToDefraudTaxDeduction = .established ∨ f.causedTaxDeductionLoss = .established) := by
    cases f.purposeToDefraudTaxDeduction <;> cases f.causedTaxDeductionLoss <;> decide
  by_cases hcond : ((f.modality .forOthers).or
      ((f.modality .forSelf).or ((f.modality .haveOthersForSelf).or (f.modality .introduceOthers)))) = .established ∧
      (f.purposeToDefraudTaxDeduction.not.and f.causedTaxDeductionLoss.not).not = .established ∧
      10_000_000 ≤ f.taxAmountFen
  · rcases hcond with ⟨hm, hc, ht⟩
    have hconv : FactStatus.all [
        (f.modality .forOthers).or ((f.modality .forSelf).or ((f.modality .haveOthersForSelf).or (f.modality .introduceOthers))),
        (f.purposeToDefraudTaxDeduction.not.and f.causedTaxDeductionLoss.not).not,
        FactStatus.ofBool (decide (10_000_000 ≤ f.taxAmountFen))] = .established := by
      simp [FactStatus.all, hm, hc, decide_eq_true ht, FactStatus.ofBool, FactStatus.and_established]
    simp only [hconv, ↓reduceIte]
    have hm' : ∃ m ∈ [VatFalseIssueModality.forOthers, .forSelf, .haveOthersForSelf, .introduceOthers],
        f.modality m = .established := by
      simp only [either] at hm
      simp [hm]
    have hc' := hdeMorgan.mp hc
    constructor
    · intro _; exact ⟨hm', hc', ht⟩
    · intro _
      split <;> simp
      split <;> simp
  · have hconvNe : FactStatus.all [
        (f.modality .forOthers).or ((f.modality .forSelf).or ((f.modality .haveOthersForSelf).or (f.modality .introduceOthers))),
        (f.purposeToDefraudTaxDeduction.not.and f.causedTaxDeductionLoss.not).not,
        FactStatus.ofBool (decide (10_000_000 ≤ f.taxAmountFen))] ≠ .established := by
      intro h
      simp only [FactStatus.all, FactStatus.and_eq_established_iff] at h
      rcases h with ⟨hm, hc, ht, _⟩
      have ht' : 10_000_000 ≤ f.taxAmountFen := by
        by_cases hle : 10_000_000 ≤ f.taxAmountFen
        · exact hle
        · simp [decide_eq_false hle, FactStatus.ofBool] at ht
      exact hcond ⟨hm, hc, ht'⟩
    simp only [hconvNe, ↓reduceIte]
    constructor
    · intro h; exact False.elim h
    · intro ⟨hm', hc', ht'⟩
      have hm : ((f.modality .forOthers).or
          ((f.modality .forSelf).or ((f.modality .haveOthersForSelf).or (f.modality .introduceOthers)))) = .established := by
        simp only [either]
        simpa using hm'
      exact False.elim (hcond ⟨hm, hdeMorgan.mpr hc', ht'⟩)

theorem vatFalseIssue_tier_boundaries :
    let modIntro : VatFalseIssueModality → FactStatus := fun
      | .introduceOthers => .established
      | _ => .negated
    let mkVat := fun (tax : Nat) (s es : FactStatus) =>
      VatFalseIssueFacts.mk modIntro tax s es .established .negated .negated
    -- 10万、50万、500万元±1分边界及情节升档
    vatFalseIssueEvaluation.expected (mkVat 9_999_999 .negated .negated) = (.negated, none) ∧
    vatFalseIssueEvaluation.expected (mkVat 10_000_000 .negated .negated) = (.established, some .basic) ∧
    vatFalseIssueEvaluation.expected (mkVat 49_999_999 .negated .negated) = (.established, some .basic) ∧
    vatFalseIssueEvaluation.expected (mkVat 50_000_000 .negated .negated) = (.established, some .largeOrSerious) ∧
    vatFalseIssueEvaluation.expected (mkVat 30_000_000 .established .negated) = (.established, some .largeOrSerious) ∧
    vatFalseIssueEvaluation.expected (mkVat 499_999_999 .negated .negated) = (.established, some .largeOrSerious) ∧
    vatFalseIssueEvaluation.expected (mkVat 500_000_000 .negated .negated) = (.established, some .hugeOrEspeciallySerious) ∧
    vatFalseIssueEvaluation.expected (mkVat 300_000_000 .negated .established) = (.established, some .hugeOrEspeciallySerious) ∧
    -- 虽不以骗抵为目的但实际因抵扣造成税款损失（50万元），不能出罪，仍构成第205条第二档
    vatFalseIssueEvaluation.expected ⟨modIntro, 50_000_000, .negated, .negated, .negated, .established, .negated⟩ =
      (.established, some .largeOrSerious) ∧
    vatFalseIssueFixedTermMaxMonths.expected .basic = some 36 ∧
    vatFalseIssueFixedTermMaxMonths.expected .largeOrSerious = some 120 ∧
    vatFalseIssueFixedTermMaxMonths.expected .hugeOrEspeciallySerious = none := by
  decide

/-- 第205条之一（`(.inserted 205 1)`）虚开发票罪的两档法定刑阶梯。 -/
@[legal_model, legal_non_action] inductive OrdinaryInvoiceTier where
  | serious
  | especiallySerious
  deriving DecidableEq, Repr

@[legal_model] def ordinaryInvoiceTiers : LegalModel (List OrdinaryInvoiceTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", (.inserted 205 1), "1"⟩,
        "虚开本法第二百零五条规定以外的其他发票，情节严重的，处二年以下有期徒刑、拘役或者管制，并处罚金；情节特别严重的，处二年以上七年以下有期徒刑，并处罚金。"⟩
     methods := [.literal]
     conclusion := "虚开普通发票分设情节严重（二年以下）与情节特别严重（二年以上七年以下）两档。"
     scopeNote := "适用于刑法第205条规定以外的其他发票，入罪及升档标准依《法释〔2024〕4号》第13条执行。" },
   [.serious, .especiallySerious]⟩

@[legal_model] def ordinaryInvoiceTierTerms : LegalModel.EnumerationMapping ordinaryInvoiceTiers where
  entries := [
    ("情节严重", [.serious]),
    ("情节特别严重", [.especiallySerious])]

/-- 第205条之一结合《法释〔2024〕4号》第13条的虚开普通发票核验事实。 -/
@[legal_model] structure OrdinaryInvoiceFacts where
  falseIssuedOtherInvoice : FactStatus
  sheetCount : Nat
  faceAmountFen : Nat
  priorPenaltyWithin5Years : FactStatus

/-- 第205条之一第1款结合《法释〔2024〕4号》第13条第1、2款的定罪与档位判定。 -/
@[legal_model] def ordinaryInvoiceEvaluation :
    LegalModel (OrdinaryInvoiceFacts → FactStatus × Option OrdinaryInvoiceTier) :=
  ⟨{ source := ordinaryInvoiceTiers.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 13, "1"⟩,
        "具有下列情形之一的，应当认定为刑法第二百零五条之一第一款规定的“情节严重”："⟩,
        .authoritativeInterpretation, "第1款规定票面金额50万元以上、100份且30万元以上、五年内受罚达标准60%以上三类入罪门槛。"⟩,
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 13, "2"⟩,
        "具有下列情形之一的，应当认定为刑法第二百零五条之一第一款规定的“情节特别严重”："⟩,
        .authoritativeInterpretation, "第2款规定票面金额250万元以上、500份且150万元以上、五年内受罚达标准60%以上三类升档门槛。"⟩]
     conclusion := "虚开第205条以外其他发票达到第13条第1款标准入情节严重档（最高24个月），达到第2款标准升入情节特别严重档（24至84个月）。"
     scopeNote := "五年内受罚分支未核定（undetermined）且普通数额未达标时，保持未决。"
     assumptions := ["50万元的60%=30万元（30_000_000分），30万元的60%=18万元（18_000_000分）；250万元的60%=150万元（150_000_000分），150万元的60%=90万元（90_000_000分）。"]
     externalFacts := ["虚开第205条以外发票事实、虚开份数、票面总金额分值及五年内虚开发票刑事或二次以上行政处罚记录。"] },
   fun f =>
     let directSerious := FactStatus.ofBool
       (decide (50_000_000 ≤ f.faceAmountFen ∨ (100 ≤ f.sheetCount ∧ 30_000_000 ≤ f.faceAmountFen)))
     let recidSerious := f.priorPenaltyWithin5Years.and
       (FactStatus.ofBool (decide (30_000_000 ≤ f.faceAmountFen ∨ (100 ≤ f.sheetCount ∧ 18_000_000 ≤ f.faceAmountFen))))
     let directEsp := FactStatus.ofBool
       (decide (250_000_000 ≤ f.faceAmountFen ∨ (500 ≤ f.sheetCount ∧ 150_000_000 ≤ f.faceAmountFen)))
     let recidEsp := f.priorPenaltyWithin5Years.and
       (FactStatus.ofBool (decide (150_000_000 ≤ f.faceAmountFen ∨ (500 ≤ f.sheetCount ∧ 90_000_000 ≤ f.faceAmountFen))))
     let isSerious := f.falseIssuedOtherInvoice.and (directSerious.or recidSerious)
     let isEsp := f.falseIssuedOtherInvoice.and (directEsp.or recidEsp)
     if isEsp = .established then
       (.established, some .especiallySerious)
     else if isSerious = .established then
       (.established, some .serious)
     else
       (isSerious, none)⟩

/-- 第205条之一第1款两档有期徒刑区间（起刑月数，最高月数）：情节严重 `0..24` 个月，情节特别严重 `24..84` 个月（2—7年）。 -/
@[legal_model] def ordinaryInvoiceTermRangeMonths :
    LegalModel (OrdinaryInvoiceTier → Nat × Nat) :=
  ⟨{ source := ordinaryInvoiceTiers.reading.source
     methods := [.literal]
     conclusion := "情节严重档处二年以下有期徒刑（上限24个月），情节特别严重档处二年以上七年以下有期徒刑（24至84个月）。"
     scopeNote := "第一档包含拘役或者管制，下限以0个月标记自由刑下界，有期徒刑一般起刑另依总则第45条。"
     assumptions := ["1年折算12个月。"] },
   fun
   | .serious => (0, 24)
   | .especiallySerious => (24, 84)⟩

theorem ordinaryInvoice_especiallySerious_iff (f : OrdinaryInvoiceFacts) :
    ordinaryInvoiceEvaluation.expected f = (.established, some .especiallySerious) ↔
      f.falseIssuedOtherInvoice = .established ∧
      (250_000_000 ≤ f.faceAmountFen ∨
       (500 ≤ f.sheetCount ∧ 150_000_000 ≤ f.faceAmountFen) ∨
       (f.priorPenaltyWithin5Years = .established ∧
        (150_000_000 ≤ f.faceAmountFen ∨ (500 ≤ f.sheetCount ∧ 90_000_000 ≤ f.faceAmountFen)))) := by
  unfold ordinaryInvoiceEvaluation
  dsimp only
  have hboole : ∀ p : Prop, [Decidable p] → (FactStatus.ofBool (decide p) = .established ↔ p) := by
    intro p _; by_cases hp : p <;> simp [hp, FactStatus.ofBool]
  split
  · rename_i he
    simp only [FactStatus.and_eq_established_iff, either, hboole] at he
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rcases he with ⟨hf, (h1 | h2) | ⟨hp, hr⟩⟩
    · exact ⟨hf, Or.inl h1⟩
    · exact ⟨hf, Or.inr (Or.inl h2)⟩
    · exact ⟨hf, Or.inr (Or.inr ⟨hp, hr⟩)⟩
  · rename_i hne
    constructor
    · intro h
      split at h <;> exact absurd (Prod.mk.inj h).2 (by decide)
    · intro hrhs
      exfalso
      apply hne
      simp only [FactStatus.and_eq_established_iff, either, hboole]
      rcases hrhs with ⟨hf, h1 | h2 | ⟨hp, h3⟩⟩
      · exact ⟨hf, Or.inl (Or.inl h1)⟩
      · exact ⟨hf, Or.inl (Or.inr h2)⟩
      · exact ⟨hf, Or.inr ⟨hp, h3⟩⟩

theorem ordinaryInvoice_all_thresholds_boundaries :
    let eval := fun (sheets amount : Nat) (recid : FactStatus) =>
      ordinaryInvoiceEvaluation.expected ⟨.established, sheets, amount, recid⟩
    -- 情节严重：50万元、100份且30万元、五年内受罚60%（30万元 / 100份且18万元）边界
    eval 10 49_999_999 .negated = (.negated, none) ∧
    eval 10 50_000_000 .negated = (.established, some .serious) ∧
    eval 99 30_000_000 .negated = (.negated, none) ∧
    eval 100 29_999_999 .negated = (.negated, none) ∧
    eval 100 30_000_000 .negated = (.established, some .serious) ∧
    eval 10 29_999_999 .established = (.negated, none) ∧
    eval 10 30_000_000 .established = (.established, some .serious) ∧
    eval 99 18_000_000 .established = (.negated, none) ∧
    eval 100 17_999_999 .established = (.negated, none) ∧
    eval 100 18_000_000 .established = (.established, some .serious) ∧
    -- 情节特别严重（2—7年）：250万元、500份且150万元、五年内受罚60%（150万元 / 500份且90万元）边界
    eval 10 249_999_999 .negated = (.established, some .serious) ∧
    eval 10 250_000_000 .negated = (.established, some .especiallySerious) ∧
    eval 499 150_000_000 .negated = (.established, some .serious) ∧
    eval 500 149_999_999 .negated = (.established, some .serious) ∧
    eval 500 150_000_000 .negated = (.established, some .especiallySerious) ∧
    eval 10 149_999_999 .established = (.established, some .serious) ∧
    eval 10 150_000_000 .established = (.established, some .especiallySerious) ∧
    eval 499 90_000_000 .established = (.established, some .serious) ∧
    eval 500 89_999_999 .established = (.established, some .serious) ∧
    eval 500 90_000_000 .established = (.established, some .especiallySerious) ∧
    ordinaryInvoiceTermRangeMonths.expected .serious = (0, 24) ∧
    ordinaryInvoiceTermRangeMonths.expected .especiallySerious = (24, 84) := by
  decide

/-! ## 三、第212条“先税后罚”涉案财产清偿顺位与整数分守恒 -/

/-- 第212条先由税务机关追缴、后由司法机关执行财产刑的三分项清偿结果。 -/
@[legal_model] structure EstatePriorityAllocation where
  taxPaidFen : Nat
  fineExecutedFen : Nat
  remainingEstateFen : Nat
  deriving DecidableEq, Repr

/-- 第212条“先税后罚”财产分配模型：在可执行财产总额内，税务机关追缴额优先受偿，余值方供罚金、没收财产执行。 -/
@[legal_model] def allocateTaxBeforePenalty :
    LegalModel (FactStatus → Nat → Nat → Nat → Option EstatePriorityAllocation) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 212, "1"⟩,
        "犯本节第二百零一条至第二百零五条规定之罪，被判处罚金、没收财产的，在执行前，应当先由税务机关追缴税款和所骗取的出口退税款。"⟩
     methods := [.literal, .systematic]
     conclusion := "犯第201条至第205条之罪被判处罚金、没收财产的，可执行财产须先满足税务机关追缴请求，仅在足额追缴后的剩余财产限度内执行罚金与没收财产。"
     scopeNote := "先顺位请求额涵盖税务机关依法追缴的税款、所骗取的出口退税款（及税务机关依法一并征收的滞纳金）；适用范围未确证时返回none。"
     assumptions := ["全部财产与请求额均以整数分（Nat）计量。"]
     externalFacts := ["是否属第201条至第205条之罪且被判处罚金或没收财产、可供执行财产总分值、税务机关追缴总分值及生效裁判确定的财产刑执行分值。"] },
   fun eligible availableAssetsFen taxClaimFen fineClaimFen =>
     if eligible = .established then
       let taxPaid := min availableAssetsFen taxClaimFen
       let afterTax := availableAssetsFen - taxPaid
       let fineExecuted := min afterTax fineClaimFen
       let remaining := afterTax - fineExecuted
       some ⟨taxPaid, fineExecuted, remaining⟩
     else
       none⟩

/-- 第212条整数分精确守恒与单项封顶定理：`taxPaid + fineExecuted + remainingEstate = availableAssets`。 -/
theorem art212_estate_conservation (availableAssetsFen taxClaimFen fineClaimFen : Nat)
    (res : EstatePriorityAllocation)
    (h : allocateTaxBeforePenalty.expected .established availableAssetsFen taxClaimFen fineClaimFen = some res) :
    res.taxPaidFen + res.fineExecutedFen + res.remainingEstateFen = availableAssetsFen ∧
    res.taxPaidFen ≤ taxClaimFen ∧
    res.fineExecutedFen ≤ fineClaimFen := by
  simp only [allocateTaxBeforePenalty, ↓reduceIte, Option.some.injEq] at h
  subst h
  dsimp only
  omega

/-- 第212条严格顺位定理：财产不足追缴税款时罚金执行额恒为0；任何正数罚金执行必以税款100%追缴完毕为前提。 -/
theorem art212_strict_tax_priority (availableAssetsFen taxClaimFen fineClaimFen : Nat) :
    (availableAssetsFen ≤ taxClaimFen →
      allocateTaxBeforePenalty.expected .established availableAssetsFen taxClaimFen fineClaimFen =
        some ⟨availableAssetsFen, 0, 0⟩) ∧
    (∀ res : EstatePriorityAllocation,
      allocateTaxBeforePenalty.expected .established availableAssetsFen taxClaimFen fineClaimFen = some res →
      (0 < res.fineExecutedFen → res.taxPaidFen = taxClaimFen) ∧
      (0 < res.remainingEstateFen → res.taxPaidFen = taxClaimFen ∧ res.fineExecutedFen = fineClaimFen)) ∧
    (∀ s : FactStatus, s ≠ .established →
      allocateTaxBeforePenalty.expected s availableAssetsFen taxClaimFen fineClaimFen = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    simp only [allocateTaxBeforePenalty, ↓reduceIte, Option.some.injEq, EstatePriorityAllocation.mk.injEq]
    omega
  · intro res h
    simp only [allocateTaxBeforePenalty, ↓reduceIte, Option.some.injEq] at h
    subst h
    dsimp only
    omega
  · intro s hs
    simp [allocateTaxBeforePenalty, hs]

/-! ## 四、第205、206、207、208条 × 《法释〔2024〕4号》第11、14—16条双重法定刑倒挂核验（#448 第5项） -/

/-- 第206条第1款伪造、出售伪造的增值税专用发票罪三档量刑阶梯。 -/
@[legal_model, legal_non_action] inductive VatForgingTier where
  | basic
  | largeOrSerious
  | hugeOrEspeciallySerious
  deriving DecidableEq, Repr

@[legal_model] def vatForgingTiers : LegalModel (List VatForgingTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 206, "1"⟩,
        "伪造或者出售伪造的增值税专用发票的，处三年以下有期徒刑、拘役或者管制，并处二万元以上二十万元以下罚金；数量较大或者有其他严重情节的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数量巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产。"⟩
     methods := [.literal]
     conclusion := "伪造或出售伪造的增值税专用发票分设基本档（三年以下）、数量较大或有其他严重情节档（三至十年）、数量巨大或有其他特别严重情节档（十年以上或无期）。"
     scopeNote := "入罪及数量较大、数量巨大标准由《法释〔2024〕4号》第14条统一规定。" },
   [.basic, .largeOrSerious, .hugeOrEspeciallySerious]⟩

@[legal_model] def vatForgingTierTerms : LegalModel.EnumerationMapping vatForgingTiers where
  entries := [
    ("处三年以下有期徒刑、拘役或者管制", [.basic]),
    ("数量较大或者有其他严重情节", [.largeOrSerious]),
    ("数量巨大或者有其他特别严重情节", [.hugeOrEspeciallySerious])]

/-- 增值税专用发票涉案数量、票面税额、违法所得及加重情节公共核验结构。 -/
@[legal_model] structure VatInvoiceQuantities where
  sheetCount : Nat
  faceTaxFen : Nat
  illegalGainFen : Nat
  otherSerious : FactStatus
  otherEspeciallySerious : FactStatus

/-- 第206条第1款结合《法释〔2024〕4号》第14条第1、2、4款的定罪与量刑档位判定。 -/
@[legal_model] def vatForgingEvaluation :
    LegalModel (FactStatus → VatInvoiceQuantities → FactStatus × Option VatForgingTier) :=
  ⟨{ source := vatForgingTiers.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 14, "1"⟩,
        "伪造或者出售伪造的增值税专用发票，具有下列情形之一的，应当依照刑法第二百零六条的规定定罪处罚："⟩,
        .authoritativeInterpretation, "第1款确立票面税额10万元以上、10份以上且票面税额6万元以上、违法所得1万元以上三项择一入罪门槛。"⟩,
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 14, "2"⟩,
        "伪造或者出售伪造的增值税专用发票票面税额五十万元以上的，或者五十份以上且票面税额三十万元以上的，应当认定为刑法第二百零六条第一款规定的“数量较大”。"⟩,
        .authoritativeInterpretation, "第2款确立50万元或50份且30万元的“数量较大”升档门槛。"⟩,
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 14, "4"⟩,
        "伪造或者出售伪造的增值税专用发票票面税额五百万元以上的，或者五百份以上且票面税额三百万元以上的，应当认定为刑法第二百零六条第一款规定的“数量巨大”。"⟩,
        .authoritativeInterpretation, "第4款确立500万元或500份且300万元的“数量巨大”升档门槛。"⟩]
     conclusion := "伪造或出售伪造专票满足第14条第1款任一情形入罪（基本档上限36个月），满足第2/3款升二档（上限120个月），满足第4/5款升三档（120个月以上至无期）。"
     scopeNote := "第14条第3款、第5款前科与高额违法所得加重情形通过 `otherSerious` / `otherEspeciallySerious` 输入。"
     assumptions := ["10万元=10_000_000分，6万元=6_000_000分，1万元=1_000_000分，30万元=30_000_000分，50万元=50_000_000分，300万元=300_000_000分，500万元=500_000_000分。"]
     externalFacts := ["伪造或出售伪造专票行为、发票份数、票面税额、违法所得及前科加重情节。"] },
   fun act q =>
     let meetsFiling := decide
       (10_000_000 ≤ q.faceTaxFen ∨ (10 ≤ q.sheetCount ∧ 6_000_000 ≤ q.faceTaxFen) ∨ 1_000_000 ≤ q.illegalGainFen)
     let convicted := act.and (FactStatus.ofBool meetsFiling)
     if convicted = .established then
       if decide (500_000_000 ≤ q.faceTaxFen ∨ (500 ≤ q.sheetCount ∧ 300_000_000 ≤ q.faceTaxFen)) ||
          (q.otherEspeciallySerious == .established) then
         (.established, some .hugeOrEspeciallySerious)
       else if decide (50_000_000 ≤ q.faceTaxFen ∨ (50 ≤ q.sheetCount ∧ 30_000_000 ≤ q.faceTaxFen)) ||
               (q.otherSerious == .established) then
         (.established, some .largeOrSerious)
       else
         (.established, some .basic)
     else
       (convicted, none)⟩

/-- 第206条第1款各档有期徒刑最高月数（基本档36个月，较大档120个月，巨大档含无期徒刑记为 `none`）。 -/
@[legal_model] def vatForgingFixedTermMaxMonths :
    LegalModel (VatForgingTier → Option Nat) :=
  ⟨{ source := vatForgingTiers.reading.source
     methods := [.literal]
     conclusion := "第206条第1款基本档有期徒刑最高36个月（3年），数量较大档最高120个月（10年），数量巨大档可至无期徒刑。"
     scopeNote := "仅提取有期徒刑月数上限。"
     assumptions := ["1年折算12个月。"] },
   fun
   | .basic => some 36
   | .largeOrSerious => some 120
   | .hugeOrEspeciallySerious => none⟩

/-- 第207条第1款非法出售增值税专用发票罪三档量刑阶梯。 -/
@[legal_model, legal_non_action] inductive VatIllegalSaleTier where
  | basic
  | large
  | huge
  deriving DecidableEq, Repr

@[legal_model] def vatIllegalSaleTiers : LegalModel (List VatIllegalSaleTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 207, "1"⟩,
        "非法出售增值税专用发票的，处三年以下有期徒刑、拘役或者管制，并处二万元以上二十万元以下罚金；数量较大的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数量巨大的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产。"⟩
     methods := [.literal]
     conclusion := "非法出售真增值税专用发票分设基本档（三年以下）、数量较大档（三至十年）、数量巨大档（十年以上或无期）。"
     scopeNote := "定罪量刑数量标准依《法释〔2024〕4号》第15条准用第14条。" },
   [.basic, .large, .huge]⟩

@[legal_model] def vatIllegalSaleTierTerms : LegalModel.EnumerationMapping vatIllegalSaleTiers where
  entries := [
    ("处三年以下有期徒刑、拘役或者管制", [.basic]),
    ("数量较大", [.large]),
    ("数量巨大", [.huge])]

/-- 第207条第1款结合《法释〔2024〕4号》第15条（准用第14条）的非法出售增值税专用发票定罪量刑模型。 -/
@[legal_model] def vatIllegalSaleEvaluation :
    LegalModel (FactStatus → VatInvoiceQuantities → FactStatus × Option VatIllegalSaleTier) :=
  ⟨{ source := vatIllegalSaleTiers.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 15, "1"⟩,
        "非法出售增值税专用发票的，依照本解释第十四条的定罪量刑标准定罪处罚。"⟩,
        .authoritativeInterpretation, "明文规定非法出售专票完全适用第14条的入罪与升档标准。"⟩]
     conclusion := "非法出售专票按第14条同一套份数、票面税额与违法所得标准定罪分档，基本档上限亦为36个月。"
     scopeNote := "准用第14条全部三档标准（含第14条第3、5款对应严重/特别严重升档条件）。"
     externalFacts := ["非法出售增值税专用发票行为、份数、票面税额、违法所得及前科加重情节。"] },
   fun act q =>
     match vatForgingEvaluation.expected act q with
     | (st, none) => (st, none)
     | (st, some .basic) => (st, some .basic)
     | (st, some .largeOrSerious) => (st, some .large)
     | (st, some .hugeOrEspeciallySerious) => (st, some .huge)⟩

/-- 第207条第1款各档有期徒刑最高月数（36个月 / 120个月 / 无期 `none`）。 -/
@[legal_model] def vatIllegalSaleFixedTermMaxMonths :
    LegalModel (VatIllegalSaleTier → Option Nat) :=
  ⟨{ source := vatIllegalSaleTiers.reading.source
     methods := [.literal]
     conclusion := "第207条第1款基本档有期徒刑最高36个月（3年），数量较大档最高120个月（10年），数量巨大档可至无期徒刑。"
     scopeNote := "仅提取有期徒刑月数上限。"
     assumptions := ["1年折算12个月。"] },
   fun
   | .basic => some 36
   | .large => some 120
   | .huge => none⟩

theorem vatForging_and_illegalSale_boundaries :
    let eval206 := fun (s tax gain : Nat) (ser esp : FactStatus) =>
      vatForgingEvaluation.expected .established ⟨s, tax, gain, ser, esp⟩
    let eval207 := fun (s tax gain : Nat) =>
      vatIllegalSaleEvaluation.expected .established ⟨s, tax, gain, .negated, .negated⟩
    -- 第14条第1款三项入罪边界：10万元税额、10份且6万元税额、1万元违法所得
    eval206 5 9_999_999 999_999 .negated .negated = (.negated, none) ∧
    eval206 5 10_000_000 0 .negated .negated = (.established, some .basic) ∧
    eval206 9 6_000_000 0 .negated .negated = (.negated, none) ∧
    eval206 10 5_999_999 0 .negated .negated = (.negated, none) ∧
    eval206 10 6_000_000 0 .negated .negated = (.established, some .basic) ∧
    eval206 1 0 1_000_000 .negated .negated = (.established, some .basic) ∧
    -- 第14条第2款“数量较大”边界：50万元税额、50份且30万元税额及其他严重情节
    eval206 20 49_999_999 0 .negated .negated = (.established, some .basic) ∧
    eval206 20 50_000_000 0 .negated .negated = (.established, some .largeOrSerious) ∧
    eval206 49 30_000_000 0 .negated .negated = (.established, some .basic) ∧
    eval206 50 29_999_999 0 .negated .negated = (.established, some .basic) ∧
    eval206 50 30_000_000 0 .negated .negated = (.established, some .largeOrSerious) ∧
    eval206 10 10_000_000 0 .established .negated = (.established, some .largeOrSerious) ∧
    -- 第14条第4款“数量巨大”边界：500万元税额、500份且300万元税额及其他特别严重情节
    eval206 100 499_999_999 0 .negated .negated = (.established, some .largeOrSerious) ∧
    eval206 100 500_000_000 0 .negated .negated = (.established, some .hugeOrEspeciallySerious) ∧
    eval206 499 300_000_000 0 .negated .negated = (.established, some .largeOrSerious) ∧
    eval206 500 299_999_999 0 .negated .negated = (.established, some .largeOrSerious) ∧
    eval206 500 300_000_000 0 .negated .negated = (.established, some .hugeOrEspeciallySerious) ∧
    eval206 10 10_000_000 0 .negated .established = (.established, some .hugeOrEspeciallySerious) ∧
    -- 第207条准用一致性与上限月数核对
    eval207 5 9_999_999 0 = (.negated, none) ∧
    eval207 20 20_000_000 0 = (.established, some .basic) ∧
    eval207 50 30_000_000 0 = (.established, some .large) ∧
    eval207 500 300_000_000 0 = (.established, some .huge) ∧
    vatForgingFixedTermMaxMonths.expected .basic = some 36 ∧
    vatForgingFixedTermMaxMonths.expected .largeOrSerious = some 120 ∧
    vatForgingFixedTermMaxMonths.expected .hugeOrEspeciallySerious = none ∧
    vatIllegalSaleFixedTermMaxMonths.expected .basic = some 36 ∧
    vatIllegalSaleFixedTermMaxMonths.expected .large = some 120 ∧
    vatIllegalSaleFixedTermMaxMonths.expected .huge = none := by
  and_intros <;> decide

/-- 第206条第1款结合《法释〔2024〕4号》第14条第1款的入罪充要条件。 -/
theorem vatForging_convicted_iff (act : FactStatus) (q : VatInvoiceQuantities) :
    (vatForgingEvaluation.expected act q).1 = .established ↔
      act = .established ∧
      (10_000_000 ≤ q.faceTaxFen ∨
       (10 ≤ q.sheetCount ∧ 6_000_000 ≤ q.faceTaxFen) ∨
       1_000_000 ≤ q.illegalGainFen) := by
  unfold vatForgingEvaluation
  dsimp only
  split
  · rename_i hc
    simp only [FactStatus.and_eq_established_iff] at hc
    rcases hc with ⟨ha, hf⟩
    have hf' : 10_000_000 ≤ q.faceTaxFen ∨ (10 ≤ q.sheetCount ∧ 6_000_000 ≤ q.faceTaxFen) ∨ 1_000_000 ≤ q.illegalGainFen := by
      by_cases h : 10_000_000 ≤ q.faceTaxFen ∨ (10 ≤ q.sheetCount ∧ 6_000_000 ≤ q.faceTaxFen) ∨ 1_000_000 ≤ q.illegalGainFen
      · exact h
      · simp [decide_eq_false h, FactStatus.ofBool] at hf
    constructor
    · intro _; exact ⟨ha, hf'⟩
    · intro _
      split
      · rfl
      · split <;> rfl
  · rename_i hnc
    constructor
    · intro h; exact absurd h hnc
    · intro ⟨ha, hf'⟩
      exfalso
      apply hnc
      simp [ha, decide_eq_true hf', FactStatus.ofBool, FactStatus.and]

/-- 第207条与第206条定罪及有期徒刑上限完全同步定理（依《法释〔2024〕4号》第15条）。 -/
theorem art207_mirrors_art206_thresholds_and_ceilings (act : FactStatus) (q : VatInvoiceQuantities) :
    (vatIllegalSaleEvaluation.expected act q).1 = (vatForgingEvaluation.expected act q).1 ∧
    ((vatIllegalSaleEvaluation.expected act q).2.bind vatIllegalSaleFixedTermMaxMonths.expected) =
      ((vatForgingEvaluation.expected act q).2.bind vatForgingFixedTermMaxMonths.expected) := by
  unfold vatIllegalSaleEvaluation
  dsimp only
  cases h : vatForgingEvaluation.expected act q with
  | mk st tier =>
    cases tier with
    | none => exact ⟨rfl, rfl⟩
    | some t => cases t <;> exact ⟨rfl, rfl⟩

/-- 第207条第1款结合《法释〔2024〕4号》第15条、第14条第1款的非法出售专票入罪充要条件。 -/
theorem vatIllegalSale_convicted_iff (act : FactStatus) (q : VatInvoiceQuantities) :
    (vatIllegalSaleEvaluation.expected act q).1 = .established ↔
      act = .established ∧
      (10_000_000 ≤ q.faceTaxFen ∨
       (10 ≤ q.sheetCount ∧ 6_000_000 ≤ q.faceTaxFen) ∨
       1_000_000 ≤ q.illegalGainFen) := by
  rw [(art207_mirrors_art206_thresholds_and_ceilings act q).1]
  exact vatForging_convicted_iff act q

/-- 第208条购买对象类别：非法购买真增值税专用发票，或购买伪造的增值税专用发票。 -/
@[legal_model, legal_non_action] inductive PurchasedVatKind where
  | genuine
  | forged
  deriving DecidableEq, Repr

@[legal_model] def purchasedVatKinds : LegalModel (List PurchasedVatKind) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 208, "1"⟩,
        "非法购买增值税专用发票或者购买伪造的增值税专用发票的，处五年以下有期徒刑或者拘役，并处或者单处二万元以上二十万元以下罚金。"⟩
     methods := [.literal]
     conclusion := "第208条第1款并列规制非法购买真增值税专用发票与购买伪造的增值税专用发票两类行为。"
     scopeNote := "两类购买行为在第208条第1款下共用五年以下有期徒刑或者拘役的单一量刑幅度。" },
   [.genuine, .forged]⟩

@[legal_model] def purchasedVatKindTerms : LegalModel.EnumerationMapping purchasedVatKinds where
  entries := [
    ("非法购买增值税专用发票", [.genuine]),
    ("购买伪造的增值税专用发票", [.forged])]

/-- 第208条第2款购买后的后续犯罪行为类别：又虚开，或者又出售。 -/
@[legal_model, legal_non_action] inductive PostPurchaseAct where
  | falseIssue
  | resell
  deriving DecidableEq, Repr

@[legal_model] def postPurchaseActs : LegalModel (List PostPurchaseAct) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 208, "2"⟩,
        "非法购买增值税专用发票或者购买伪造的增值税专用发票又虚开或者出售的，分别依照本法第二百零五条、第二百零六条、第二百零七条的规定定罪处罚。"⟩
     methods := [.literal]
     conclusion := "购买后又实施虚开或者出售的，分别转引第205条（虚开）、第206条（出售伪造专票）或第207条（非法出售真专票）定罪处罚。"
     scopeNote := "仅列明第208条第2款明示的两种后续转化行为。" },
   [.falseIssue, .resell]⟩

@[legal_model] def postPurchaseActTerms : LegalModel.EnumerationMapping postPurchaseActs where
  entries := [
    ("虚开", [.falseIssue]),
    ("出售", [.resell])]

/-- 第208条第1款结合《法释〔2024〕4号》第16条第1款（票面税额20万元以上，或20份以上且票面税额10万元以上）的单纯购买定罪与法定最高月数（60个月）。 -/
@[legal_model] def vatPurchaseConvictionAndMaxMonths :
    LegalModel (FactStatus → VatInvoiceQuantities → FactStatus × Option Nat) :=
  ⟨{ source := purchasedVatKinds.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 16, "1"⟩,
        "非法购买增值税专用发票或者购买伪造的增值税专用发票票面税额二十万元以上的，或者二十份以上且票面税额十万元以上的，应当依照刑法第二百零八条第一款的规定定罪处罚。"⟩,
        .authoritativeInterpretation, "确立第208条第1款票面税额20万元或20份且票面税额10万元的入罪门槛。"⟩]
     conclusion := "达到第16条第1款入罪标准时构成第208条第1款之罪，该款不设分档，有期徒刑法定最高刑恒为60个月（五年）。"
     scopeNote := "仅评价单纯购买情形；有后续虚开或出售行为时另查第208条第2款与《法释〔2024〕4号》第16条第3款。"
     assumptions := ["20万元=20_000_000分，10万元=10_000_000分，5年=60个月。"]
     externalFacts := ["非法购买真专票或购买伪造专票事实、发票份数及票面税额总分值。"] },
   fun purchased q =>
     let meetsFiling := decide (20_000_000 ≤ q.faceTaxFen ∨ (20 ≤ q.sheetCount ∧ 10_000_000 ≤ q.faceTaxFen))
     let convicted := purchased.and (FactStatus.ofBool meetsFiling)
     if convicted = .established then (.established, some 60) else (convicted, none)⟩

/-- 第208条第2款母法文义转致下的有期徒刑上限月数（购买事实与骗抵虚开/出售事实均已确证时）：
- 无后续行为（`none`）：适用第208条第1款（60个月）；
- 又虚开（`some .falseIssue`）：转引第205条第1款（结合《法释〔2024〕4号》第11条第1、5款，基础档36个月）；
- 购买伪造专票又出售（`.forged, some .resell`）：转引第206条第1款（基础档36个月）；
- 购买真专票又出售（`.genuine, some .resell`）：转引第207条第1款（基础档36个月）。 -/
@[legal_model] def vatPostPurchaseStatutoryMaxMonths :
    LegalModel (PurchasedVatKind → Option PostPurchaseAct → VatInvoiceQuantities → Option Nat) :=
  ⟨{ source := postPurchaseActs.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨purchasedVatKinds.reading.source, .relatedProvision, "无后续行为时适用第208条第1款5年（60个月）上限。"⟩,
       ⟨vatFalseIssueTiers.reading.source, .relatedProvision, "又虚开的转引第205条第1款量刑档位。"⟩,
       ⟨vatForgingTiers.reading.source, .relatedProvision, "购买伪造专票又出售的转引第206条第1款量刑档位。"⟩,
       ⟨vatIllegalSaleTiers.reading.source, .relatedProvision, "非法购买真专票又出售的转引第207条第1款量刑档位。"⟩,
       ⟨⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
          "2024-03-20", 11, "5"⟩,
        "以伪造的增值税专用发票进行虚开，达到本条规定标准的，应当以虚开增值税专用发票罪追究刑事责任。"⟩,
        .authoritativeInterpretation, "确认以伪造专票进行虚开同样归入第205条虚开增值税专用发票罪评价。"⟩]
     conclusion := "按第208条第2款文义‘分别依照第205、206、207条定罪处罚’，后续虚开或出售行为使罪名与法定刑整体切换至转引条文对应档位。"
     scopeNote := "仅对已达购买入罪标准且后续虚开（具骗抵目的）或出售已既遂的同一批发票比较有期徒刑法定最高月数。"
     externalFacts := ["购买发票真伪种类、是否存在后续虚开或出售行为，以及同一批发票的份数、票面税额、违法所得与加重情节。"] },
   fun kind postAct q =>
     match (vatPurchaseConvictionAndMaxMonths.expected .established q).2 with
     | none => none
     | some purchaseMax =>
       match postAct with
       | none => some purchaseMax
       | some .falseIssue =>
         let modAny : VatFalseIssueModality → FactStatus := fun _ => .established
         let vatFacts : VatFalseIssueFacts :=
           ⟨modAny, q.faceTaxFen, q.otherSerious, q.otherEspeciallySerious, .established, .negated, .negated⟩
         (vatFalseIssueEvaluation.expected vatFacts).2.bind vatFalseIssueFixedTermMaxMonths.expected
       | some .resell =>
         match kind with
         | .forged =>
           (vatForgingEvaluation.expected .established q).2.bind vatForgingFixedTermMaxMonths.expected
         | .genuine =>
           (vatIllegalSaleEvaluation.expected .established q).2.bind vatIllegalSaleFixedTermMaxMonths.expected⟩

/-- 《法释〔2024〕4号》第16条第3款部分竞合修补后的有期徒刑上限对比模型：
对“非法购买真专票用于骗取抵扣税款”明定择一重处（`max 60 36 = 60`），但前半句对“购买伪造专票又出售”仍明文规定以出售伪造专票罪（第206条）定罪处罚。 -/
@[legal_model] def vatPostPurchaseFashi2024MaxMonths :
    LegalModel (PurchasedVatKind → Option PostPurchaseAct → VatInvoiceQuantities → Option Nat) :=
  ⟨{ source := ⟨⟨.pending "fashi_2024_4" "最高人民法院、最高人民检察院关于办理危害税收征管刑事案件适用法律若干问题的解释",
        "2024-03-20", 16, "3"⟩,
        "购买伪造的增值税专用发票又出售的，以出售伪造的增值税专用发票罪定罪处罚；非法购买增值税专用发票用于骗取抵扣税款或者骗取出口退税款，同时构成非法购买增值税专用发票罪与虚开增值税专用发票罪、骗取出口退税罪的，依照处罚较重的规定定罪处罚。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨postPurchaseActs.reading.source, .relatedProvision, "细化刑法第208条第2款不同分支的罪名适用关系。"⟩]
     conclusion := "非法购买真专票用于骗抵税款同时构成购买罪与虚开罪的从一重处断（保留60个月下限保护）；但购买伪造专票又出售仍直接按第206条定罪处罚，在基础档维持36个月上限。"
     scopeNote := "对比《法释〔2024〕4号》第16条第3款前后两分句的不同处断规则。"
     externalFacts := ["所购专票真伪、后续系骗抵虚开抑或转售，以及涉案份数与票面税额。"] },
   fun kind postAct q =>
     match kind, postAct with
     | .genuine, some .falseIssue =>
       match (vatPurchaseConvictionAndMaxMonths.expected .established q).2,
             vatPostPurchaseStatutoryMaxMonths.expected .genuine (some .falseIssue) q with
       | some mBuy, some mIssue => some (max mBuy mIssue)
       | some _, none => none
       | none, _ => none
     | _, _ => vatPostPurchaseStatutoryMaxMonths.expected kind postAct q⟩

theorem vatPurchase_filing_boundaries :
    let eval208 := fun (s tax : Nat) =>
      vatPurchaseConvictionAndMaxMonths.expected .established ⟨s, tax, 0, .negated, .negated⟩
    eval208 10 19_999_999 = (.negated, none) ∧
    eval208 10 20_000_000 = (.established, some 60) ∧
    eval208 19 10_000_000 = (.negated, none) ∧
    eval208 20 9_999_999 = (.negated, none) ∧
    eval208 20 10_000_000 = (.established, some 60) ∧
    -- 升入“数额较大”（100万元）后，《法释〔2024〕4号》第16条第3款从一重按第205条第二档（120个月）处断
    vatPostPurchaseFashi2024MaxMonths.expected .genuine (some .falseIssue)
      ⟨20, 100_000_000, 0, .negated, .negated⟩ = some 120 ∧
    vatPostPurchaseStatutoryMaxMonths.expected .forged none
      ⟨10, 19_999_999, 0, .negated, .negated⟩ = none := by
  decide

/-- **法定刑倒挂定理一（下游购买重于上游伪造/出售）**：
对满足《法释〔2024〕4号》第16条第1款购买入罪标准、且未达第14条第2款“数量较大”及严重情节标准的**任意**涉案数量与税额 `q`（如25份、票面税额20万元），
上游伪造或出售伪造专票（第206条第1款）与非法出售真专票（第207条第1款）均落入基本档（法定最高刑 **36个月**），
而下游单纯购买同一批专票（第208条第1款）法定最高刑恒为 **60个月**，下游反比上游高出整整24个月（2年）。 -/
theorem noHiding_downstream_buyer_exceeds_upstream_forger_and_seller
    (q : VatInvoiceQuantities)
    (hBuyFiling : 20_000_000 ≤ q.faceTaxFen ∨ (20 ≤ q.sheetCount ∧ 10_000_000 ≤ q.faceTaxFen))
    (hBelowLargeTax : q.faceTaxFen < 50_000_000)
    (hBelowLargeSheets : q.sheetCount < 50 ∨ q.faceTaxFen < 30_000_000)
    (hNoSerious : q.otherSerious = .negated)
    (hNoEsp : q.otherEspeciallySerious = .negated) :
    ∃ (mForge mSell mBuy : Nat),
      (vatForgingEvaluation.expected .established q).2.bind vatForgingFixedTermMaxMonths.expected = some mForge ∧
      (vatIllegalSaleEvaluation.expected .established q).2.bind vatIllegalSaleFixedTermMaxMonths.expected = some mSell ∧
      (vatPurchaseConvictionAndMaxMonths.expected .established q).2 = some mBuy ∧
      mForge = 36 ∧ mSell = 36 ∧ mBuy = 60 ∧ mForge < mBuy ∧ mSell < mBuy := by
  have hForgeFiling : 10_000_000 ≤ q.faceTaxFen ∨ (10 ≤ q.sheetCount ∧ 6_000_000 ≤ q.faceTaxFen) ∨ 1_000_000 ≤ q.illegalGainFen := by
    omega
  have hNotHuge : ¬(500_000_000 ≤ q.faceTaxFen ∨ (500 ≤ q.sheetCount ∧ 300_000_000 ≤ q.faceTaxFen)) := by
    omega
  have hNotLarge : ¬(50_000_000 ≤ q.faceTaxFen ∨ (50 ≤ q.sheetCount ∧ 30_000_000 ≤ q.faceTaxFen)) := by
    omega
  refine ⟨36, 36, 60, ?_, ?_, ?_, rfl, rfl, rfl, by decide, by decide⟩
  · unfold vatForgingEvaluation vatForgingFixedTermMaxMonths
    simp [decide_eq_true hForgeFiling, decide_eq_false hNotHuge, decide_eq_false hNotLarge,
      hNoSerious, hNoEsp, FactStatus.ofBool, FactStatus.and_established]
  · rw [(art207_mirrors_art206_thresholds_and_ceilings .established q).2]
    unfold vatForgingEvaluation vatForgingFixedTermMaxMonths
    simp [decide_eq_true hForgeFiling, decide_eq_false hNotHuge, decide_eq_false hNotLarge,
      hNoSerious, hNoEsp, FactStatus.ofBool, FactStatus.and_established]
  · unfold vatPurchaseConvictionAndMaxMonths
    simp [decide_eq_true hBuyFiling, FactStatus.ofBool, FactStatus.and_established]

/-- **法定刑倒挂定理二（增加后续虚开或出售犯罪行为反降法定最高刑）**：
在同一基础入罪区间内，对**任意**所购专票真伪种类 `kind`（真票或伪造票）及**任意**后续行为 `act`（又虚开或又出售），
依第208条第2款转致第205条、第206条或第207条后，有期徒刑法定最高刑均由单纯购买时的 **60个月** 严格降至 **36个月**；
且即便适用《法释〔2024〕4号》第16条第3款，购买伪造专票后又出售（`.forged, some .resell`）的法定最高刑仍从 **60个月** 降至 **36个月**。 -/
theorem noHiding_added_act_drops_statutory_max_from_60_to_36
    (kind : PurchasedVatKind) (act : PostPurchaseAct) (q : VatInvoiceQuantities)
    (hBuyFiling : 20_000_000 ≤ q.faceTaxFen ∨ (20 ≤ q.sheetCount ∧ 10_000_000 ≤ q.faceTaxFen))
    (hBelowLargeTax : q.faceTaxFen < 50_000_000)
    (hBelowLargeSheets : q.sheetCount < 50 ∨ q.faceTaxFen < 30_000_000)
    (hNoSerious : q.otherSerious = .negated)
    (hNoEsp : q.otherEspeciallySerious = .negated) :
    vatPostPurchaseStatutoryMaxMonths.expected kind none q = some 60 ∧
    vatPostPurchaseStatutoryMaxMonths.expected kind (some act) q = some 36 ∧
    vatPostPurchaseFashi2024MaxMonths.expected .genuine (some .falseIssue) q = some 60 ∧
    vatPostPurchaseFashi2024MaxMonths.expected .forged (some .resell) q = some 36 := by
  have h10 : 10_000_000 ≤ q.faceTaxFen := by omega
  have hNot50 : ¬(50_000_000 ≤ q.faceTaxFen) := by omega
  have hNot500 : ¬(500_000_000 ≤ q.faceTaxFen) := by omega
  obtain ⟨_, _, _, hForge36, hSell36, hBuy60, rfl, rfl, rfl, _, _⟩ :=
    noHiding_downstream_buyer_exceeds_upstream_forger_and_seller q
      hBuyFiling hBelowLargeTax hBelowLargeSheets hNoSerious hNoEsp
  have hFalse36 :
      vatPostPurchaseStatutoryMaxMonths.expected kind (some .falseIssue) q = some 36 := by
    unfold vatPostPurchaseStatutoryMaxMonths
    dsimp only
    rw [hBuy60]
    dsimp only
    unfold vatFalseIssueEvaluation vatFalseIssueSubstantiveCarveOut vatFalseIssueFixedTermMaxMonths
    dsimp only
    rw [decide_eq_true h10, decide_eq_false hNot500, decide_eq_false hNot50]
    simp [hNoSerious, hNoEsp, FactStatus.ofBool, FactStatus.not, FactStatus.or, FactStatus.all,
      FactStatus.and_established]
  have hFalseGenuine36 :
      vatPostPurchaseStatutoryMaxMonths.expected .genuine (some .falseIssue) q = some 36 := by
    unfold vatPostPurchaseStatutoryMaxMonths
    dsimp only
    rw [hBuy60]
    dsimp only
    unfold vatFalseIssueEvaluation vatFalseIssueSubstantiveCarveOut vatFalseIssueFixedTermMaxMonths
    dsimp only
    rw [decide_eq_true h10, decide_eq_false hNot500, decide_eq_false hNot50]
    simp [hNoSerious, hNoEsp, FactStatus.ofBool, FactStatus.not, FactStatus.or, FactStatus.all,
      FactStatus.and_established]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold vatPostPurchaseStatutoryMaxMonths
    dsimp only
    rw [hBuy60]
  · cases act with
    | falseIssue => exact hFalse36
    | resell =>
      unfold vatPostPurchaseStatutoryMaxMonths
      dsimp only
      rw [hBuy60]
      dsimp only
      cases kind with
      | forged => exact hForge36
      | genuine => exact hSell36
  · unfold vatPostPurchaseFashi2024MaxMonths
    dsimp only
    rw [hBuy60, hFalseGenuine36]
    rfl
  · unfold vatPostPurchaseFashi2024MaxMonths vatPostPurchaseStatutoryMaxMonths
    dsimp only
    rw [hBuy60]
    dsimp only
    exact hForge36

-- 法源条号与款号定位回归，防止主引或辅引在同节相邻条款间发生漂移。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun t =>
        (t.provision.article, t.provision.paragraph)
    [taxEvasionTiers.reading,
     taxEvasionLadder.reading,
     taxEvasionMaxMonths.reading,
     taxEvasionCureImmunity.reading,
     taxEvasionMissingNoticeBar.reading,
     exportRefundFraudTiers.reading,
     exportRefundFraudEvaluation.reading,
     splitExportRefundByPaidTax.reading,
     evaluateExportDualCharge.reading,
     vatFalseIssueModalities.reading,
     vatFalseIssueTiers.reading,
     vatFalseIssueFixedTermMaxMonths.reading,
     vatFalseIssueSubstantiveCarveOut.reading,
     vatFalseIssueEvaluation.reading,
     ordinaryInvoiceTiers.reading,
     ordinaryInvoiceEvaluation.reading,
     ordinaryInvoiceTermRangeMonths.reading,
     allocateTaxBeforePenalty.reading,
     vatForgingTiers.reading,
     vatForgingEvaluation.reading,
     vatForgingFixedTermMaxMonths.reading,
     vatIllegalSaleTiers.reading,
     vatIllegalSaleEvaluation.reading,
     vatIllegalSaleFixedTermMaxMonths.reading,
     purchasedVatKinds.reading,
     postPurchaseActs.reading,
     vatPurchaseConvictionAndMaxMonths.reading,
     vatPostPurchaseStatutoryMaxMonths.reading,
     vatPostPurchaseFashi2024MaxMonths.reading].map positions =
    [[(201, "1")],
     [(201, "1"), (201, "3"), (1, "1"), (2, "1")],
     [(201, "1")],
     [(201, "4"), (3, "1")],
     [(3, "2"), (201, "4")],
     [(204, "1")],
     [(204, "1"), (8, "1")],
     [(204, "2"), (201, "1"), (204, "1")],
     [(204, "2"), (201, "1"), (204, "1")],
     [(205, "3"), (10, "1")],
     [(205, "1")],
     [(205, "1")],
     [(10, "2"), (205, "1")],
     [(205, "1"), (205, "3"), (10, "2"), (11, "1")],
     [(.inserted 205 1, "1")],
     [(.inserted 205 1, "1"), (13, "1"), (13, "2")],
     [(.inserted 205 1, "1")],
     [(212, "1")],
     [(206, "1")],
     [(206, "1"), (14, "1"), (14, "2"), (14, "4")],
     [(206, "1")],
     [(207, "1")],
     [(207, "1"), (15, "1")],
     [(207, "1")],
     [(208, "1")],
     [(208, "2")],
     [(208, "1"), (16, "1")],
     [(208, "2"), (208, "1"), (205, "1"), (206, "1"), (207, "1"), (11, "5")],
     [(16, "3"), (208, "2")]] := rfl

end CnLaw.Semantics.Criminal.GeneralProvisions.TaxInvoices
