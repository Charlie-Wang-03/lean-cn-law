import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《反不正当竞争法》混淆行为与有奖销售禁止情形

本文件逐条核对 2025-06-27 修订、自 2025-10-15 施行的《中华人民共和国反不正当竞争法》（`cn_05_016`）第7条与第11条：

- 第7条第1款：经营者不得实施四类混淆行为，引人误认为是他人商品或者与他人存在特定联系；
- 第7条第2款：擅自将他人注册商标、未注册的驰名商标作为企业名称中的字号使用，或者将他人商品名称、企业名称、注册商标、未注册的驰名商标等设置为搜索关键词，引人误认的，属于前款规定的混淆行为；
- 第7条第3款：经营者不得帮助他人实施混淆行为；
- 第11条：有奖销售不得存在的四类情形。

本文件只模型化条文禁止行为要件的三态分派；要件事实由外部提供，
不判断经营者身份、竞争关系以及“有一定影响”“引人误认”等评价性概念。
行政责任（第23条、第27条）不在本专题范围。
-/

open CnLaw CnLaw.Organization

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.ConfusionAndPrizes

/-- 第11条第（四）项抽奖式有奖销售最高奖金额上限的数值摘录，单位万元。 -/
@[legal_auxiliary "第11条第（四）项抽奖式有奖销售最高奖金额上限的数值摘录（单位：万元）"]
def art11MaxPrizeCap : Nat := 5

/-! ## 第7条：混淆行为与帮助 -/

/-- 第7条第1款：四类混淆行为之一成立且“引人误认”成立时，构成混淆行为。 -/
@[legal_model] def art7Confusion :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 7, "1"⟩,
       "经营者不得实施下列混淆行为，引人误认为是他人商品或者与他人存在特定联系："⟩
     methods := [.literal]
     conclusion := "经营者实施第7条第1款所列四类混淆行为之一，且引人误认为是他人商品或者与他人存在特定联系的，构成第7条第1款的混淆行为。"
     scopeNote := "只核第7条第1款混淆行为的要件组合：四类行为任一成立且“引人误认”成立才构成；四类行为各自的“擅自使用”“有一定影响”等评价性要件作为外部事实提供，本模型不判断。第7条第2款的拟制情形与第3款的帮助行为另由 art7Deemed、art7Helping 模型给出；行政责任不在本专题范围。"
     externalFacts := [
       "经营者擅自使用与他人有一定影响的商品名称、包装、装潢等相同或者近似的标识的事实",
       "经营者擅自使用他人有一定影响的名称（包括简称、字号等）、姓名（包括笔名、艺名、网名、译名等）的事实",
       "经营者擅自使用他人有一定影响的域名主体部分、网站名称、网页、新媒体账号名称、应用程序名称或者图标等的事实",
       "经营者实施其他足以引人误认为是他人商品或者与他人存在特定联系的混淆行为的事实",
       "经营者的行为引人误认为是他人商品或者与他人存在特定联系的事实"
     ] },
   fun item1 item2 item3 item4 misleading =>
     misleading.and (((item1.or item2).or item3).or item4)⟩

theorem art7_confusion_iff (item1 item2 item3 item4 misleading : FactStatus) :
    (art7Confusion.expected item1 item2 item3 item4 misleading) = .established ↔
      misleading = .established ∧
        (item1 = .established ∨ item2 = .established ∨ item3 = .established ∨
          item4 = .established) := by
  cases item1 <;> cases item2 <;> cases item3 <;> cases item4 <;> cases misleading <;> decide

theorem art7_confusion_negated_iff (item1 item2 item3 item4 misleading : FactStatus) :
    (art7Confusion.expected item1 item2 item3 item4 misleading) = .negated ↔
      misleading = .negated ∨
        (item1 = .negated ∧ item2 = .negated ∧ item3 = .negated ∧ item4 = .negated) := by
  cases item1 <;> cases item2 <;> cases item3 <;> cases item4 <;> cases misleading <;> decide

theorem art7_confusion_undetermined_iff (item1 item2 item3 item4 misleading : FactStatus) :
    (art7Confusion.expected item1 item2 item3 item4 misleading) = .undetermined ↔
      misleading ≠ .negated ∧
        ¬(item1 = .negated ∧ item2 = .negated ∧ item3 = .negated ∧ item4 = .negated) ∧
        (misleading = .undetermined ∨
          (item1 ≠ .established ∧ item2 ≠ .established ∧ item3 ≠ .established ∧
            item4 ≠ .established)) := by
  cases item1 <;> cases item2 <;> cases item3 <;> cases item4 <;> cases misleading <;> decide

theorem art7_confusion_boundaries :
    (art7Confusion.expected .established .negated .negated .negated .established) = .established ∧
    (art7Confusion.expected .established .negated .negated .negated .negated) = .negated ∧
    (art7Confusion.expected .negated .negated .negated .negated .undetermined) = .negated ∧
    (art7Confusion.expected .negated .negated .negated .established .undetermined) = .undetermined := by
  decide

theorem art7_confusion_unknown_boundaries :
    (art7Confusion.expected .undetermined .negated .negated .negated .established) = .undetermined ∧
    (art7Confusion.expected .established .undetermined .negated .negated .established) = .established ∧
    (art7Confusion.expected .undetermined .negated .negated .negated .negated) = .negated ∧
    (art7Confusion.expected .established .established .established .established .negated) = .negated := by
  decide

/-- 第7条第2款：字号使用或搜索关键词两种拟制情形之一成立且“引人误认”成立时，属于前款规定的混淆行为。 -/
@[legal_model] def art7Deemed :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 7, "2"⟩,
       "擅自将他人注册商标、未注册的驰名商标作为企业名称中的字号使用，或者将他人商品名称、企业名称（包括简称、字号等）、注册商标、未注册的驰名商标等设置为搜索关键词，引人误认为是他人商品或者与他人存在特定联系的，属于前款规定的混淆行为。"⟩
     methods := [.literal]
     conclusion := "擅自将他人注册商标、未注册的驰名商标作为企业名称中的字号使用，或者将他人商品名称、企业名称（包括简称、字号等）、注册商标、未注册的驰名商标等设置为搜索关键词，引人误认为他人商品或者与他人存在特定联系的，属于第7条第1款规定的混淆行为。"
     scopeNote := "只核第7条第2款拟制混淆行为：两种情形（字号使用、搜索关键词）任一成立且“引人误认”成立即可；商标是否注册、是否驰名等属性作为外部事实提供。行政责任不在本专题范围。"
     externalFacts := [
       "经营者擅自将他人注册商标、未注册的驰名商标作为企业名称中的字号使用的事实",
       "经营者将他人商品名称、企业名称（包括简称、字号等）、注册商标、未注册的驰名商标等设置为搜索关键词的事实",
       "经营者的行为引人误认为是他人商品或者与他人存在特定联系的事实"
     ] },
   fun tradeNameUse keywords misleading =>
     misleading.and (tradeNameUse.or keywords)⟩

theorem art7_deemed_iff (tradeNameUse keywords misleading : FactStatus) :
    (art7Deemed.expected tradeNameUse keywords misleading) = .established ↔
      misleading = .established ∧ (tradeNameUse = .established ∨ keywords = .established) := by
  cases tradeNameUse <;> cases keywords <;> cases misleading <;> decide

theorem art7_deemed_negated_iff (tradeNameUse keywords misleading : FactStatus) :
    (art7Deemed.expected tradeNameUse keywords misleading) = .negated ↔
      misleading = .negated ∨ (tradeNameUse = .negated ∧ keywords = .negated) := by
  cases tradeNameUse <;> cases keywords <;> cases misleading <;> decide

theorem art7_deemed_undetermined_iff (tradeNameUse keywords misleading : FactStatus) :
    (art7Deemed.expected tradeNameUse keywords misleading) = .undetermined ↔
      misleading ≠ .negated ∧ ¬(tradeNameUse = .negated ∧ keywords = .negated) ∧
        (misleading = .undetermined ∨
          (tradeNameUse ≠ .established ∧ keywords ≠ .established)) := by
  cases tradeNameUse <;> cases keywords <;> cases misleading <;> decide

theorem art7_deemed_boundaries :
    (art7Deemed.expected .established .negated .established) = .established ∧
    (art7Deemed.expected .negated .negated .established) = .negated ∧
    (art7Deemed.expected .negated .negated .undetermined) = .negated ∧
    (art7Deemed.expected .established .negated .undetermined) = .undetermined := by
  decide

theorem art7_deemed_unknown_boundaries :
    (art7Deemed.expected .undetermined .negated .established) = .undetermined ∧
    (art7Deemed.expected .established .undetermined .negated) = .negated ∧
    (art7Deemed.expected .established .undetermined .established) = .established := by
  decide

/-- 第7条第3款：帮助他人实施混淆行为，以他人实施混淆行为与帮助行为均成立为要件。 -/
@[legal_model] def art7Helping : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 7, "3"⟩,
       "经营者不得帮助他人实施混淆行为。"⟩
     methods := [.literal]
     conclusion := "被帮助的他人实施混淆行为成立且经营者实施帮助行为的，构成第7条第3款的帮助他人实施混淆行为。"
     scopeNote := "只核第7条第3款帮助行为：被帮助的混淆行为成立（可按 art7Confusion 或 art7Deemed 的结论提供）且帮助行为成立才构成；帮助的具体方式（提供场地、工具、技术、网络服务等）与主观明知作为外部事实提供，本模型不展开。行政责任不在本专题范围。"
     externalFacts := [
       "被帮助的他人实施本法第七条规定的混淆行为的事实",
       "经营者帮助他人实施混淆行为的事实"
     ] },
   fun helping targetConfusion => helping.and targetConfusion⟩

theorem art7_helping_iff (helping targetConfusion : FactStatus) :
    (art7Helping.expected helping targetConfusion) = .established ↔
      helping = .established ∧ targetConfusion = .established := by
  cases helping <;> cases targetConfusion <;> decide

theorem art7_helping_negated_iff (helping targetConfusion : FactStatus) :
    (art7Helping.expected helping targetConfusion) = .negated ↔
      helping = .negated ∨ targetConfusion = .negated := by
  cases helping <;> cases targetConfusion <;> decide

theorem art7_helping_undetermined_iff (helping targetConfusion : FactStatus) :
    (art7Helping.expected helping targetConfusion) = .undetermined ↔
      helping ≠ .negated ∧ targetConfusion ≠ .negated ∧
        (helping = .undetermined ∨ targetConfusion = .undetermined) := by
  cases helping <;> cases targetConfusion <;> decide

theorem art7_helping_boundaries :
    (art7Helping.expected .established .established) = .established ∧
    (art7Helping.expected .established .negated) = .negated ∧
    (art7Helping.expected .negated .established) = .negated ∧
    (art7Helping.expected .undetermined .established) = .undetermined := by
  decide

theorem art7_helping_unknown_boundaries :
    (art7Helping.expected .established .undetermined) = .undetermined ∧
    (art7Helping.expected .undetermined .negated) = .negated ∧
    (art7Helping.expected .negated .negated) = .negated := by
  decide

/-! ## 第11条：有奖销售禁止情形 -/

/-- 第11条：有奖销售四类禁止情形任一成立即违反第11条。 -/
@[legal_model] def art11PrizeSales :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_016", "2025-10-15", 11, "1"⟩,
       "经营者进行有奖销售不得存在下列情形："⟩
     methods := [.literal]
     conclusion := "有奖销售存在第11条所列四类情形之一的，违反第11条。"
     scopeNote := "只核第11条四类禁止情形的择一成立：信息不明确影响兑奖、开始后无正当理由变更、欺骗方式（谎称有奖或故意让内定人员中奖）、抽奖式最高奖金额超过五万元。是否属于“有奖销售”“抽奖式”以及最高奖金额是否超过五万元作为外部事实提供；本模型不计算奖励金额。行政责任不在本专题范围。"
     externalFacts := [
       "所设奖的种类、兑奖条件、奖金金额或者奖品等有奖销售信息不明确，影响兑奖的事实",
       "有奖销售活动开始后，无正当理由变更所设奖的种类、兑奖条件、奖金金额或者奖品等有奖销售信息的事实",
       "采用谎称有奖或者故意让内定人员中奖等欺骗方式进行有奖销售的事实",
       "抽奖式的有奖销售，最高奖的金额超过五万元的事实"
     ] },
   fun unclear changed deceptive overCap =>
     ((unclear.or changed).or deceptive).or overCap⟩

theorem art11_prize_sales_iff (unclear changed deceptive overCap : FactStatus) :
    (art11PrizeSales.expected unclear changed deceptive overCap) = .established ↔
      unclear = .established ∨ changed = .established ∨ deceptive = .established ∨
        overCap = .established := by
  cases unclear <;> cases changed <;> cases deceptive <;> cases overCap <;> decide

theorem art11_prize_sales_negated_iff (unclear changed deceptive overCap : FactStatus) :
    (art11PrizeSales.expected unclear changed deceptive overCap) = .negated ↔
      unclear = .negated ∧ changed = .negated ∧ deceptive = .negated ∧ overCap = .negated := by
  cases unclear <;> cases changed <;> cases deceptive <;> cases overCap <;> decide

theorem art11_prize_sales_undetermined_iff (unclear changed deceptive overCap : FactStatus) :
    (art11PrizeSales.expected unclear changed deceptive overCap) = .undetermined ↔
      unclear ≠ .established ∧ changed ≠ .established ∧ deceptive ≠ .established ∧
        overCap ≠ .established ∧
        (unclear = .undetermined ∨ changed = .undetermined ∨ deceptive = .undetermined ∨
          overCap = .undetermined) := by
  cases unclear <;> cases changed <;> cases deceptive <;> cases overCap <;> decide

theorem art11_prize_sales_boundaries :
    (art11PrizeSales.expected .established .negated .negated .negated) = .established ∧
    (art11PrizeSales.expected .negated .negated .negated .negated) = .negated ∧
    (art11PrizeSales.expected .undetermined .established .negated .negated) = .established ∧
    (art11PrizeSales.expected .negated .negated .negated .undetermined) = .undetermined := by
  decide

theorem art11_prize_sales_unknown_boundaries :
    (art11PrizeSales.expected .undetermined .negated .negated .negated) = .undetermined ∧
    (art11PrizeSales.expected .established .undetermined .negated .negated) = .established ∧
    (art11PrizeSales.expected .negated .negated .undetermined .negated) = .undetermined := by
  decide

/-! ## 数值锁定定理：与对应 LegalModel 的取值绑定 -/

theorem art11_max_prize_cap_literal :
    art11MaxPrizeCap = 5 ∧
      art11PrizeSales.expected .negated .negated .negated .established = .established := by
  decide

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.ConfusionAndPrizes
