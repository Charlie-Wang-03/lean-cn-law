import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》生产、销售伪劣商品罪阶梯量刑、竞合分流与零销售金额罚金归零分析

1. 主法依据：《中华人民共和国刑法》（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）
   第三章第一节第140、145、146、147、148、149、150条。
2. 配套解释与追诉标准：
   - 《最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释》
     （法释〔2001〕10号，2001-04-10 施行，`fashi_2001_10`）第1、2、6、7条；
   - 《最高人民检察院、公安部关于公安机关管辖的刑事案件立案追诉标准的规定（一）》
     （公通字〔2008〕36号，2008-06-25 发布施行，`gongtongzi_2008_36`）第16条。
3. 建模口径与边界：
   - 金额统一以整数“分”（`Nat`，`1 元 = 100 分`）精确表示，比例罚金（`50%–200%`）以交叉相乘整数不等式核验，零浮点近似。
   - 按反隐藏冲突原则如实呈现第145至148条在单纯生产尚未销售（`salesFen = 0`）却已满足法定具体危险或实害结果时，字面以“销售金额”为唯一基数的比例罚金区间退化为 `[0, 0]` 的现象，并给出消除归零且兼容既有正销售金额区间的反事实修法补丁证明。
   - 三值事实 `FactStatus` 仅对所列法定要件求值，不替代司法机关的证据采信与自由裁量。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.CounterfeitGoods

open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的充要条件，供各条要件证明化简"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 一、第140条：生产、销售伪劣产品罪四类行为、四档销售金额阶梯、未遂折算与比例罚金 -/

/-- 第140条明列的四类伪劣产品行为方式。 -/
@[legal_model, legal_non_action] inductive CounterfeitAct where
  | adulteration
  | fakeAsGenuine
  | inferiorAsGood
  | substandardAsQualified
  deriving DecidableEq, Repr

@[legal_model] def counterfeitActs : LegalModel (List CounterfeitAct) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 140, "1"⟩,
        "生产者、销售者在产品中掺杂、掺假，以假充真，以次充好或者以不合格产品冒充合格产品，销售金额五万元以上不满二十万元的，处二年以下有期徒刑或者拘役，并处或者单处销售金额百分之五十以上二倍以下罚金；销售金额二十万元以上不满五十万元的，处二年以上七年以下有期徒刑，并处销售金额百分之五十以上二倍以下罚金；销售金额五十万元以上不满二百万元的，处七年以上有期徒刑，并处销售金额百分之五十以上二倍以下罚金；销售金额二百万元以上的，处十五年有期徒刑或者无期徒刑，并处销售金额百分之五十以上二倍以下罚金或者没收财产。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi_2001_10" "最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释",
          "2001-04-10", 1, "1"⟩,
        "刑法第一百四十条规定的“在产品中掺杂、掺假”，是指在产品中掺入杂质或者异物，致使产品质量不符合国家法律、法规或者产品明示质量标准规定的质量要求，降低、失去应有使用性能的行为。"⟩,
        .authoritativeInterpretation, "掺杂、掺假的司法解释界定。"⟩,
       ⟨⟨⟨.pending "fashi_2001_10" "最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释",
          "2001-04-10", 1, "2"⟩,
        "刑法第一百四十条规定的“以假充真”，是指以不具有某种使用性能的产品冒充具有该种使用性能的产品的行为。"⟩,
        .authoritativeInterpretation, "以假充真的司法解释界定。"⟩,
       ⟨⟨⟨.pending "fashi_2001_10" "最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释",
          "2001-04-10", 1, "3"⟩,
        "刑法第一百四十条规定的“以次充好”，是指以低等级、低档次产品冒充高等级、高档次产品，或者以残次、废旧零配件组合、拼装后冒充正品或者新产品的行为。"⟩,
        .authoritativeInterpretation, "以次充好的司法解释界定。"⟩,
       ⟨⟨⟨.pending "fashi_2001_10" "最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释",
          "2001-04-10", 1, "4"⟩,
        "刑法第一百四十条规定的“不合格产品”，是指不符合《中华人民共和国产品质量法》第二十六条第二款规定的质量要求的产品。"⟩,
        .authoritativeInterpretation, "不合格产品的司法解释界定。"⟩]
     conclusion := "掺杂掺假、以假充真、以次充好、以不合格产品冒充合格产品四类行为择一即可满足第140条行为方式要件。"
     scopeNote := "仅枚举法定四类行为方式，产品质量技术鉴定结论由外部核定。" },
   [.adulteration, .fakeAsGenuine, .inferiorAsGood, .substandardAsQualified]⟩

@[legal_model] def counterfeitActsTerms : LegalModel.EnumerationMapping counterfeitActs :=
  { entries := [
      ("掺杂、掺假", [.adulteration]),
      ("以假充真", [.fakeAsGenuine]),
      ("以次充好", [.inferiorAsGood]),
      ("以不合格产品冒充合格产品", [.substandardAsQualified])] }

/-- 第140条既遂销售金额的四档法定刑区间（单位换算：`5万元 = 5_000_000 分`，`20万元 = 20_000_000 分`，
`50万元 = 50_000_000 分`，`200万元 = 200_000_000 分`）。不满五万元由 `Option` 的 `none` 表示。 -/
@[legal_model, legal_non_action] inductive Art140SalesTier where
  | tier50kTo200k
  | tier200kTo500k
  | tier500kTo2m
  | tier2mOrMore
  deriving DecidableEq, Repr

@[legal_model] def art140SalesTiers : LegalModel (List Art140SalesTier) :=
  ⟨{ source := counterfeitActs.reading.source
     methods := [.literal]
     conclusion := "按五万元、二十万元、五十万元、二百万元四个临界点划分为四档，“以上”含本数，“不满”不含本数。"
     scopeNote := "仅列达到五万元既遂门槛后的四档区间，未达五万元时在档位选择函数中返回 none。" },
   [.tier50kTo200k, .tier200kTo500k, .tier500kTo2m, .tier2mOrMore]⟩

@[legal_model] def art140SalesTiersTerms : LegalModel.EnumerationMapping art140SalesTiers :=
  { entries := [
      ("销售金额五万元以上不满二十万元", [.tier50kTo200k]),
      ("销售金额二十万元以上不满五十万元", [.tier200kTo500k]),
      ("销售金额五十万元以上不满二百万元", [.tier500kTo2m]),
      ("销售金额二百万元以上", [.tier2mOrMore])] }

/-- 按以“分”计的销售金额核定第140条既遂量刑档位。 -/
@[legal_model] def art140TierOfSales : LegalModel (Nat → Option Art140SalesTier) :=
  ⟨{ source := counterfeitActs.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi_2001_10" "最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释",
          "2001-04-10", 2, "1"⟩,
        "刑法第一百四十条、第一百四十九条规定的“销售金额”，是指生产者、销售者出售伪劣产品后所得和应得的全部违法收入。"⟩,
        .authoritativeInterpretation, "销售金额包含出售后所得和应得的全部违法收入。"⟩,
       ⟨⟨⟨.pending "fashi_2001_10" "最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释",
          "2001-04-10", 2, "4"⟩,
        "多次实施生产、销售伪劣产品行为，未经处理的，伪劣产品的销售金额或者货值金额累计计算。"⟩,
        .authoritativeInterpretation, "未经处理的多次行为累计计算销售金额。"⟩]
     conclusion := "销售金额满5,000,000分进入第一档，满20,000,000分进入第二档，满50,000,000分进入第三档，满200,000,000分进入第四档；不满5,000,000分不构成第140条既遂档位。"
     scopeNote := "输入为依法核定并换算为分的销售金额（1元=100分）。"
     assumptions := ["以人民币分（Nat）表示精确金额，消除小数舍入误差。"]
     externalFacts := ["出售伪劣产品后所得及应得的全部违法收入数额。"] },
   fun salesFen =>
     if salesFen < 5_000_000 then none
     else if salesFen < 20_000_000 then some .tier50kTo200k
     else if salesFen < 50_000_000 then some .tier200kTo500k
     else if salesFen < 200_000_000 then some .tier500kTo2m
     else some .tier2mOrMore⟩

@[legal_auxiliary "第140条销售金额档位的单调序数编码，仅供证明档位随销售金额单调递增"]
def art140TierRank : Option Art140SalesTier → Nat
  | none => 0
  | some .tier50kTo200k => 1
  | some .tier200kTo500k => 2
  | some .tier500kTo2m => 3
  | some .tier2mOrMore => 4

theorem art140_tier_none_iff (salesFen : Nat) :
    art140TierOfSales.expected salesFen = none ↔ salesFen < 5_000_000 := by
  simp only [art140TierOfSales]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem art140_tier1_iff (salesFen : Nat) :
    art140TierOfSales.expected salesFen = some .tier50kTo200k ↔
      5_000_000 ≤ salesFen ∧ salesFen < 20_000_000 := by
  simp only [art140TierOfSales]
  by_cases h1 : salesFen < 5_000_000 <;>
    by_cases h2 : salesFen < 20_000_000 <;>
    by_cases h3 : salesFen < 50_000_000 <;>
    by_cases h4 : salesFen < 200_000_000 <;>
    simp [h1, h2, h3, h4] <;> omega

theorem art140_tier2_iff (salesFen : Nat) :
    art140TierOfSales.expected salesFen = some .tier200kTo500k ↔
      20_000_000 ≤ salesFen ∧ salesFen < 50_000_000 := by
  simp only [art140TierOfSales]
  by_cases h1 : salesFen < 5_000_000 <;>
    by_cases h2 : salesFen < 20_000_000 <;>
    by_cases h3 : salesFen < 50_000_000 <;>
    by_cases h4 : salesFen < 200_000_000 <;>
    simp [h1, h2, h3, h4] <;> omega

theorem art140_tier3_iff (salesFen : Nat) :
    art140TierOfSales.expected salesFen = some .tier500kTo2m ↔
      50_000_000 ≤ salesFen ∧ salesFen < 200_000_000 := by
  simp only [art140TierOfSales]
  by_cases h1 : salesFen < 5_000_000 <;>
    by_cases h2 : salesFen < 20_000_000 <;>
    by_cases h3 : salesFen < 50_000_000 <;>
    by_cases h4 : salesFen < 200_000_000 <;>
    simp [h1, h2, h3, h4] <;> omega

theorem art140_tier4_iff (salesFen : Nat) :
    art140TierOfSales.expected salesFen = some .tier2mOrMore ↔
      200_000_000 ≤ salesFen := by
  simp only [art140TierOfSales]
  by_cases h1 : salesFen < 5_000_000 <;>
    by_cases h2 : salesFen < 20_000_000 <;>
    by_cases h3 : salesFen < 50_000_000 <;>
    by_cases h4 : salesFen < 200_000_000 <;>
    simp [h1, h2, h3, h4] <;> omega

/-- 第140条四个法定分界点的精确 ±1 分边界定理。 -/
theorem art140_sales_boundaries :
    art140TierOfSales.expected 4_999_999 = none ∧
    art140TierOfSales.expected 5_000_000 = some .tier50kTo200k ∧
    art140TierOfSales.expected 19_999_999 = some .tier50kTo200k ∧
    art140TierOfSales.expected 20_000_000 = some .tier200kTo500k ∧
    art140TierOfSales.expected 49_999_999 = some .tier200kTo500k ∧
    art140TierOfSales.expected 50_000_000 = some .tier500kTo2m ∧
    art140TierOfSales.expected 199_999_999 = some .tier500kTo2m ∧
    art140TierOfSales.expected 200_000_000 = some .tier2mOrMore := by
  decide

/-- 销售金额增加时，第140条量刑档位严格保持单调不降。 -/
theorem art140_tier_monotone (s₁ s₂ : Nat) (hle : s₁ ≤ s₂) :
    art140TierRank (art140TierOfSales.expected s₁) ≤
      art140TierRank (art140TierOfSales.expected s₂) := by
  simp only [art140TierOfSales]
  by_cases a1 : s₁ < 5_000_000 <;>
    by_cases a2 : s₁ < 20_000_000 <;>
    by_cases a3 : s₁ < 50_000_000 <;>
    by_cases a4 : s₁ < 200_000_000 <;>
    by_cases b1 : s₂ < 5_000_000 <;>
    by_cases b2 : s₂ < 20_000_000 <;>
    by_cases b3 : s₂ < 50_000_000 <;>
    by_cases b4 : s₂ < 200_000_000 <;>
    simp [a1, a2, a3, a4, b1, b2, b3, b4, art140TierRank] <;> omega

example :
    art140TierRank none = 0 ∧
    art140TierRank (some .tier50kTo200k) = 1 ∧
    art140TierRank (some .tier200kTo500k) = 2 ∧
    art140TierRank (some .tier500kTo2m) = 3 ∧
    art140TierRank (some .tier2mOrMore) = 4 := by decide

/-- 第140条个案事实：主体（生产者或销售者）、四类伪劣行为核定、已销售金额（分）与尚未销售货值金额（分）。 -/
@[legal_model] structure Art140Facts where
  producer : FactStatus
  seller : FactStatus
  act : CounterfeitAct → FactStatus
  salesFen : Nat
  unsoldValueFen : Nat

/-- 第140条主体与行为方式前置要件：具备生产者或销售者身份，且实施至少一类法定伪劣行为。 -/
@[legal_model] def art140SubjectAndAct (f : Art140Facts) : FactStatus :=
  (f.producer.or f.seller).and
    ((f.act .adulteration).or ((f.act .fakeAsGenuine).or
      ((f.act .inferiorAsGood).or (f.act .substandardAsQualified))))

/-- 第140条既遂入罪判断：主体与行为方式成立，且销售金额满五万元（5,000,000分）。 -/
@[legal_model] def art140CompletedCrime : LegalModel (Art140Facts → FactStatus) :=
  ⟨{ source := counterfeitActs.reading.source
     methods := [.literal]
     conclusion := "主体与伪劣行为成立且销售金额达到五万元以上时，构成第140条既遂。"
     scopeNote := "未计入第141至148条特殊罪名竞合，竞合分流由第149条单独核定。"
     externalFacts := ["主体身份、伪劣行为与已核定销售金额。"] },
   fun f => (art140SubjectAndAct f).and (FactStatus.ofBool (decide (5_000_000 ≤ f.salesFen)))⟩

/-- 法释〔2001〕10号第2条第2款：伪劣产品尚未销售（`salesFen = 0`），货值金额达到第140条销售金额起点3倍以上（15万元 = 15,000,000分），以未遂定罪处罚。 -/
@[legal_model] def art140UnsoldAttempt : LegalModel (Art140Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fashi_2001_10" "最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释",
        "2001-04-10", 2, "2"⟩,
        "伪劣产品尚未销售，货值金额达到刑法第一百四十条规定的销售金额3倍以上的，以生产、销售伪劣产品罪（未遂）定罪处罚。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨counterfeitActs.reading.source, .relatedProvision, "第140条规定销售金额起点为五万元，其3倍为十五万元（15,000,000分）。"⟩,
       ⟨⟨⟨.pending "fashi_2001_10" "最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释",
          "2001-04-10", 2, "3"⟩,
        "货值金额以违法生产、销售的伪劣产品的标价计算；没有标价的，按照同类合格产品的市场中间价格计算。货值金额难以确定的，按照国家计划委员会、最高人民法院、最高人民检察院、公安部1997年4月22日联合发布的《扣押、追缴、没收物品估价管理办法》的规定，委托指定的估价机构确定。"⟩,
        .authoritativeInterpretation, "尚未销售伪劣产品的货值金额计算口径。"⟩]
     conclusion := "完全未销售（销售金额为0）且尚未销售货值金额满15,000,000分（15万元）的，依本款按生产、销售伪劣产品罪（未遂）定罪处罚。"
     scopeNote := "本款原文限“尚未销售”；既有部分销售未满五万元又有库存未销售的混合情形由立案追诉标准第16条第1款第3项另行衔接。"
     externalFacts := ["主体与伪劣行为、零销售事实及按标价/市场中间价/估价核定的未销售货值金额。"] },
   fun f =>
     (art140SubjectAndAct f).and
       (FactStatus.ofBool (decide (f.salesFen = 0 ∧ 15_000_000 ≤ f.unsoldValueFen)))⟩

/-- 公通字〔2008〕36号第16条第1款第3项：部分销售但销售金额不满五万元（`0 < salesFen < 5_000_000`），将已销售金额乘以3倍后与尚未销售货值金额合计满十五万元（15,000,000分）的混合折算追诉规则。 -/
@[legal_model] def art140PartialSaleFiling : LegalModel (Art140Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "gongtongzi_2008_36" "最高人民检察院、公安部关于公安机关管辖的刑事案件立案追诉标准的规定（一）",
        "2008-06-25", 16, "1.3"⟩,
        "（三）伪劣产品销售金额不满五万元，但将已销售金额乘以三倍后，与尚未销售的伪劣产品货值金额合计十五万元以上的。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨counterfeitActs.reading.source, .relatedProvision, "衔接刑法第140条五万元既遂门槛。"⟩,
       ⟨art140UnsoldAttempt.reading.source, .companionNorm, "衔接法释〔2001〕10号第2条第2款尚未销售货值金额十五万元未遂标准。"⟩]
     conclusion := "已有部分销售（0 < salesFen < 5,000,000）且 3 * salesFen + unsoldValueFen ≥ 15,000,000 时，满足混合折算立案追诉条件。"
     scopeNote := "与完全未销售分支（salesFen = 0）互不重叠，共同覆盖未满五万元既遂门槛的全部可追诉未完成形态。"
     externalFacts := ["已销售金额与尚未销售伪劣产品货值金额。"] },
   fun f =>
     (art140SubjectAndAct f).and
       (FactStatus.ofBool (decide
         (0 < f.salesFen ∧ f.salesFen < 5_000_000 ∧
           15_000_000 ≤ 3 * f.salesFen + f.unsoldValueFen)))⟩

theorem art140_completed_iff (f : Art140Facts) :
    art140CompletedCrime.expected f = .established ↔
      (f.producer = .established ∨ f.seller = .established) ∧
      (∃ a ∈ counterfeitActs.expected, f.act a = .established) ∧
      5_000_000 ≤ f.salesFen := by
  simp only [art140CompletedCrime, art140SubjectAndAct, counterfeitActs,
    FactStatus.and_eq_established_iff, either]
  cases h : decide (5_000_000 ≤ f.salesFen) <;>
    simp_all [FactStatus.ofBool, decide_eq_true_eq, decide_eq_false_iff_not]

theorem art140_unsold_attempt_iff (f : Art140Facts) :
    art140UnsoldAttempt.expected f = .established ↔
      art140SubjectAndAct f = .established ∧
      f.salesFen = 0 ∧ 3 * 5_000_000 ≤ f.unsoldValueFen := by
  simp only [art140UnsoldAttempt, FactStatus.and_eq_established_iff]
  cases h : decide (f.salesFen = 0 ∧ 15_000_000 ≤ f.unsoldValueFen) <;>
    simp_all [FactStatus.ofBool, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

theorem art140_partial_sale_filing_iff (f : Art140Facts) :
    art140PartialSaleFiling.expected f = .established ↔
      art140SubjectAndAct f = .established ∧
      0 < f.salesFen ∧ f.salesFen < 5_000_000 ∧
      15_000_000 ≤ 3 * f.salesFen + f.unsoldValueFen := by
  simp only [art140PartialSaleFiling, FactStatus.and_eq_established_iff]
  cases h : decide (0 < f.salesFen ∧ f.salesFen < 5_000_000 ∧
      15_000_000 ≤ 3 * f.salesFen + f.unsoldValueFen) <;>
    simp_all [FactStatus.ofBool, decide_eq_true_eq, decide_eq_false_iff_not]

/-- 完全未销售未遂（法释〔2001〕10号第2条第2款）与部分销售混合折算（公通字〔2008〕36号第16条第1款第3项）互不相交，且二者并集恰好等价于 `salesFen < 5_000_000 ∧ 15_000_000 ≤ 3 * salesFen + unsoldValueFen`，并与既遂分支严格互斥。 -/
theorem art140_uncompleted_routes_partition (f : Art140Facts) :
    ((art140UnsoldAttempt.expected f = .established ∨
        art140PartialSaleFiling.expected f = .established) ↔
      art140SubjectAndAct f = .established ∧
      f.salesFen < 5_000_000 ∧
      15_000_000 ≤ 3 * f.salesFen + f.unsoldValueFen) ∧
    ¬(art140UnsoldAttempt.expected f = .established ∧
      art140PartialSaleFiling.expected f = .established) ∧
    ¬(art140CompletedCrime.expected f = .established ∧
      (art140UnsoldAttempt.expected f = .established ∨
        art140PartialSaleFiling.expected f = .established)) := by
  rw [art140_unsold_attempt_iff, art140_partial_sale_filing_iff]
  have hcomp : art140CompletedCrime.expected f = .established ↔
      art140SubjectAndAct f = .established ∧ 5_000_000 ≤ f.salesFen := by
    simp only [art140CompletedCrime, FactStatus.and_eq_established_iff]
    cases h : decide (5_000_000 ≤ f.salesFen) <;>
      simp_all [FactStatus.ofBool, decide_eq_true_eq, decide_eq_false_iff_not]
  rw [hcomp]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro (⟨hs, h0, hu⟩ | ⟨hs, hp, hlt, hm⟩) <;> refine ⟨hs, by omega, by omega⟩
    · rintro ⟨hs, hlt, hm⟩
      by_cases h0 : f.salesFen = 0
      · left; exact ⟨hs, h0, by omega⟩
      · right; exact ⟨hs, by omega, hlt, hm⟩
  · rintro ⟨⟨_, h0, _⟩, ⟨_, hp, _, _⟩⟩; omega
  · rintro ⟨⟨_, hge⟩, (⟨_, h0, _⟩ | ⟨_, _, hlt, _⟩)⟩ <;> omega

/-- 未销售货值 15 万元（`14_999_999` vs `15_000_000`）及部分销售混合 3 倍折算的精确 ±1 分边界定理。 -/
theorem art140_attempt_boundaries :
    let mkFact (s u : Nat) : Art140Facts :=
      ⟨.established, .negated, (fun | .adulteration => .established | _ => .negated), s, u⟩
    art140UnsoldAttempt.expected (mkFact 0 14_999_999) = .negated ∧
    art140UnsoldAttempt.expected (mkFact 0 15_000_000) = .established ∧
    art140PartialSaleFiling.expected (mkFact 0 15_000_000) = .negated ∧
    art140PartialSaleFiling.expected (mkFact 1_000_000 11_999_999) = .negated ∧
    art140PartialSaleFiling.expected (mkFact 1_000_000 12_000_000) = .established ∧
    art140PartialSaleFiling.expected (mkFact 4_999_999 3) = .established ∧
    art140PartialSaleFiling.expected (mkFact 5_000_000 0) = .negated ∧
    art140CompletedCrime.expected (mkFact 4_999_999 3) = .negated ∧
    art140CompletedCrime.expected (mkFact 5_000_000 0) = .established := by
  decide

/-- 销售金额百分之五十以上二倍以下罚金的精确整数交叉相乘校验（`baseFen ≤ 2 * fineFen ∧ fineFen ≤ 2 * baseFen`）。 -/
@[legal_model] def proportionalFineValid : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := counterfeitActs.reading.source
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 145, "1"⟩,
        "生产不符合保障人体健康的国家标准、行业标准的医疗器械、医用卫生材料，或者销售明知是不符合保障人体健康的国家标准、行业标准的医疗器械、医用卫生材料，足以严重危害人体健康的，处三年以下有期徒刑或者拘役，并处销售金额百分之五十以上二倍以下罚金；对人体健康造成严重危害的，处三年以上十年以下有期徒刑，并处销售金额百分之五十以上二倍以下罚金；后果特别严重的，处十年以上有期徒刑或者无期徒刑，并处销售金额百分之五十以上二倍以下罚金或者没收财产。"⟩,
        .relatedProvision, "第145条采用同一比例罚金公式。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 146, "1"⟩,
        "生产不符合保障人身、财产安全的国家标准、行业标准的电器、压力容器、易燃易爆产品或者其他不符合保障人身、财产安全的国家标准、行业标准的产品，或者销售明知是以上不符合保障人身、财产安全的国家标准、行业标准的产品，造成严重后果的，处五年以下有期徒刑，并处销售金额百分之五十以上二倍以下罚金；后果特别严重的，处五年以上有期徒刑，并处销售金额百分之五十以上二倍以下罚金。"⟩,
        .relatedProvision, "第146条采用同一比例罚金公式。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 147, "1"⟩,
        "生产假农药、假兽药、假化肥，销售明知是假的或者失去使用效能的农药、兽药、化肥、种子，或者生产者、销售者以不合格的农药、兽药、化肥、种子冒充合格的农药、兽药、化肥、种子，使生产遭受较大损失的，处三年以下有期徒刑或者拘役，并处或者单处销售金额百分之五十以上二倍以下罚金；使生产遭受重大损失的，处三年以上七年以下有期徒刑，并处销售金额百分之五十以上二倍以下罚金；使生产遭受特别重大损失的，处七年以上有期徒刑或者无期徒刑，并处销售金额百分之五十以上二倍以下罚金或者没收财产。"⟩,
        .relatedProvision, "第147条采用同一比例罚金公式。"⟩,
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 148, "1"⟩,
        "生产不符合卫生标准的化妆品，或者销售明知是不符合卫生标准的化妆品，造成严重后果的，处三年以下有期徒刑或者拘役，并处或者单处销售金额百分之五十以上二倍以下罚金。"⟩,
        .relatedProvision, "第148条采用同一比例罚金公式。"⟩]
     conclusion := "以分计的罚金 fineFen 落在基数 baseFen 的 [50%, 200%] 闭区间内，当且仅当 baseFen ≤ 2 * fineFen 且 fineFen ≤ 2 * baseFen。"
     scopeNote := "同时供第140、145、146、147、148条校验比例罚金幅度。“以上”“以下”均含本数。"
     assumptions := ["交叉相乘不等式等价于有理数闭区间 [baseFen / 2, 2 * baseFen] 上的整数分点集。"] },
   fun baseFen fineFen => decide (baseFen ≤ 2 * fineFen ∧ fineFen ≤ 2 * baseFen)⟩

/-- 第140条仅第一档（五万元以上不满二十万元）允许单处罚金，第二至四档均须并处财产刑。 -/
@[legal_model] def art140StandaloneFineAllowed : LegalModel (Art140SalesTier → Bool) :=
  ⟨{ source := counterfeitActs.reading.source
     methods := [.literal]
     conclusion := "第一档规定“并处或者单处”，允许单处罚金；第二至四档规定“并处”，不得单处罚金。"
     scopeNote := "仅核对第140条各档是否允许免除自由刑而单处罚金。" },
   fun
     | .tier50kTo200k => true
     | .tier200kTo500k | .tier500kTo2m | .tier2mOrMore => false⟩

/-- 第140条各档财产刑合法性核验：前三档须判处 `[50%, 200%]` 比例罚金且不得适用没收财产；第四档可在比例罚金与没收财产之间择一适用。 -/
@[legal_model] def art140PropertyPenaltyValid :
    LegalModel (Art140SalesTier → Nat → Option Nat → Bool → Bool) :=
  ⟨{ source := counterfeitActs.reading.source
     methods := [.literal]
     conclusion := "前三档财产刑仅限比例罚金；第四档（二百万元以上）可判处比例罚金或者没收财产。"
     scopeNote := "输入分别为既遂档位、销售金额（分）、拟判罚金（分，none表示未判罚金）及是否判处没收财产。" },
   fun tier salesFen fineFen? confiscateProperty =>
     match tier with
     | .tier2mOrMore =>
       match fineFen?, confiscateProperty with
       | some fineFen, false => proportionalFineValid.expected salesFen fineFen
       | none, true => true
       | _, _ => false
     | .tier50kTo200k | .tier200kTo500k | .tier500kTo2m =>
       match fineFen?, confiscateProperty with
       | some fineFen, false => proportionalFineValid.expected salesFen fineFen
       | _, _ => false⟩

theorem proportionalFineValid_iff (baseFen fineFen : Nat) :
    proportionalFineValid.expected baseFen fineFen = true ↔
      baseFen ≤ 2 * fineFen ∧ fineFen ≤ 2 * baseFen := by
  simp [proportionalFineValid, decide_eq_true_eq]

/-- 零基数坍缩引理：当比例罚金计算基数为 0 时，`[50%, 200%]` 区间坍缩为单点 `{0}`，不存在任何正数合法罚金。 -/
theorem proportionalFine_zero_base_collapse (fineFen : Nat) :
    (proportionalFineValid.expected 0 fineFen = true ↔ fineFen = 0) ∧
    ¬(0 < fineFen ∧ proportionalFineValid.expected 0 fineFen = true) := by
  rw [proportionalFineValid_iff]
  omega

/-- 五万元基数与奇数 1 分基数下的 `[50%, 200%]` 闭区间精确 ±1 分边界定理。 -/
theorem proportionalFine_edges :
    proportionalFineValid.expected 5_000_000 2_499_999 = false ∧
    proportionalFineValid.expected 5_000_000 2_500_000 = true ∧
    proportionalFineValid.expected 5_000_000 10_000_000 = true ∧
    proportionalFineValid.expected 5_000_000 10_000_001 = false ∧
    proportionalFineValid.expected 1 0 = false ∧
    proportionalFineValid.expected 1 1 = true ∧
    proportionalFineValid.expected 1 2 = true ∧
    proportionalFineValid.expected 1 3 = false := by
  decide

theorem art140_property_penalty_iff (tier : Art140SalesTier) (salesFen : Nat)
    (fineFen? : Option Nat) (confiscate : Bool) :
    art140PropertyPenaltyValid.expected tier salesFen fineFen? confiscate = true ↔
      (∃ fineFen, fineFen? = some fineFen ∧ confiscate = false ∧
        salesFen ≤ 2 * fineFen ∧ fineFen ≤ 2 * salesFen) ∨
      (tier = .tier2mOrMore ∧ fineFen? = none ∧ confiscate = true) := by
  cases tier <;> cases fineFen? <;> cases confiscate <;>
    simp [art140PropertyPenaltyValid, proportionalFineValid_iff]

theorem art140_standalone_and_confiscation_tiers (tier : Art140SalesTier) (salesFen : Nat) :
    (art140StandaloneFineAllowed.expected tier = true ↔ tier = .tier50kTo200k) ∧
    (art140PropertyPenaltyValid.expected tier salesFen none true = true ↔ tier = .tier2mOrMore) := by
  cases tier <;> simp [art140StandaloneFineAllowed, art140PropertyPenaltyValid]

/-! ## 二、第145至148条特殊伪劣商品罪与零销售金额罚金归零发现（#448 第4、6、7、8项） -/

/-- 第145条（生产、销售不符合标准的医用器材罪）三档危害结果阶梯。 -/
@[legal_model, legal_non_action] inductive Art145HarmTier where
  | sufficientToEndanger
  | seriousHarm
  | especiallySerious
  deriving DecidableEq, Repr

@[legal_model] def art145HarmTiers : LegalModel (List Art145HarmTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 145, "1"⟩,
        "生产不符合保障人体健康的国家标准、行业标准的医疗器械、医用卫生材料，或者销售明知是不符合保障人体健康的国家标准、行业标准的医疗器械、医用卫生材料，足以严重危害人体健康的，处三年以下有期徒刑或者拘役，并处销售金额百分之五十以上二倍以下罚金；对人体健康造成严重危害的，处三年以上十年以下有期徒刑，并处销售金额百分之五十以上二倍以下罚金；后果特别严重的，处十年以上有期徒刑或者无期徒刑，并处销售金额百分之五十以上二倍以下罚金或者没收财产。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi_2001_10" "最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释",
          "2001-04-10", 6, "1"⟩,
        "生产、销售不符合标准的医疗器械、医用卫生材料，致人轻伤或者其他严重后果的，应认定为刑法第一百四十五条规定的“对人体健康造成严重危害”。"⟩,
        .authoritativeInterpretation, "第二档严重危害健康的具体认定标准。"⟩,
       ⟨⟨⟨.pending "fashi_2001_10" "最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释",
          "2001-04-10", 6, "2"⟩,
        "生产、销售不符合标准的医疗器械、医用卫生材料，造成感染病毒性肝炎等难以治愈的疾病、1人以上重伤、3人以上轻伤或者其他严重后果的，应认定为“后果特别严重”。"⟩,
        .authoritativeInterpretation, "第三档后果特别严重的具体认定标准。"⟩]
     conclusion := "按具体危险（足以严重危害人体健康）、实害（对人体健康造成严重危害）与加重实害（后果特别严重）递进分档。"
     scopeNote := "第一档为具体危险犯，无需已经售出或实际致伤即可成立。" },
   [.sufficientToEndanger, .seriousHarm, .especiallySerious]⟩

@[legal_model] def art145HarmTiersTerms : LegalModel.EnumerationMapping art145HarmTiers :=
  { entries := [
      ("足以严重危害人体健康", [.sufficientToEndanger]),
      ("对人体健康造成严重危害", [.seriousHarm]),
      ("后果特别严重", [.especiallySerious])] }

@[legal_model] structure Art145Facts where
  producedSubstandard : FactStatus
  soldSubstandard : FactStatus
  knewSubstandard : FactStatus
  sufficientToEndanger : FactStatus
  seriousHarm : FactStatus
  especiallySerious : FactStatus
  salesFen : Nat
  goodsValueFen : Nat

/-- 第145条实行行为：生产不合格医用器材，或者销售明知是不合格的医用器材。 -/
@[legal_model] def art145Conduct : LegalModel (Art145Facts → FactStatus) :=
  ⟨{ source := art145HarmTiers.reading.source
     methods := [.literal]
     supporting := [
       ⟨⟨⟨.pending "fashi_2001_10" "最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释",
          "2001-04-10", 6, "4"⟩,
        "医疗机构或者个人，知道或者应当知道是不符合保障人体健康的国家标准、行业标准的医疗器械、医用卫生材料而购买、使用，对人体健康造成严重危害的，以销售不符合标准的医用器材罪定罪处罚。"⟩,
        .authoritativeInterpretation, "医疗机构或个人知情购买使用致严重危害的拟制销售规则。"⟩]
     conclusion := "生产行为独立入罪；销售行为另须核实行为人明知是不符合标准的医用器材。"
     scopeNote := "两路径择一成立即可进入危害结果分档判断。"
     externalFacts := ["生产事实、销售事实及销售者主观明知状态。"] },
   fun f => f.producedSubstandard.or (f.soldSubstandard.and f.knewSubstandard)⟩

/-- 第145条定罪量刑档位核定（重档优先吸收轻档）。 -/
@[legal_model] def art145TierSelection : LegalModel (Art145Facts → Option Art145HarmTier) :=
  ⟨{ source := art145HarmTiers.reading.source
     methods := [.literal]
     conclusion := "实行行为成立后，按后果特别严重、严重危害人体健康、足以严重危害人体健康由重到轻确定适用档位。"
     scopeNote := "未确立实行行为或未达任一法定危险/实害标准时返回 none。"
     externalFacts := ["专业机构鉴定或司法认定的危险与实害等级。"] },
   fun f =>
     if art145Conduct.expected f = .established then
       if f.especiallySerious = .established then some .especiallySerious
       else if f.seriousHarm = .established then some .seriousHarm
       else if f.sufficientToEndanger = .established then some .sufficientToEndanger
       else none
     else none⟩

/-- 第145条财产刑核验：第一、二档必须“并处”销售金额 50%–200% 罚金；第三档“并处”比例罚金或者没收财产。 -/
@[legal_model] def art145PropertyPenaltyValid :
    LegalModel (Art145HarmTier → Nat → Option Nat → Bool → Bool) :=
  ⟨{ source := art145HarmTiers.reading.source
     methods := [.literal]
     conclusion := "全三档均为必并处财产刑（无单处罚金选项）；前两档仅限销售金额比例罚金，第三档可改判没收财产。"
     scopeNote := "严格按条文原文以 salesFen 为比例罚金基数。" },
   fun tier salesFen fineFen? confiscate =>
     match tier with
     | .especiallySerious =>
       match fineFen?, confiscate with
       | some fineFen, false => proportionalFineValid.expected salesFen fineFen
       | none, true => true
       | _, _ => false
     | .sufficientToEndanger | .seriousHarm =>
       match fineFen?, confiscate with
       | some fineFen, false => proportionalFineValid.expected salesFen fineFen
       | _, _ => false⟩

theorem art145_conduct_iff (f : Art145Facts) :
    art145Conduct.expected f = .established ↔
      f.producedSubstandard = .established ∨
      (f.soldSubstandard = .established ∧ f.knewSubstandard = .established) := by
  simp [art145Conduct, either, FactStatus.and_eq_established_iff]

theorem art145_tier_iff (f : Art145Facts) :
    (art145TierSelection.expected f = some .especiallySerious ↔
      art145Conduct.expected f = .established ∧ f.especiallySerious = .established) ∧
    (art145TierSelection.expected f = some .seriousHarm ↔
      art145Conduct.expected f = .established ∧ f.especiallySerious ≠ .established ∧
        f.seriousHarm = .established) ∧
    (art145TierSelection.expected f = some .sufficientToEndanger ↔
      art145Conduct.expected f = .established ∧ f.especiallySerious ≠ .established ∧
        f.seriousHarm ≠ .established ∧ f.sufficientToEndanger = .established) ∧
    (art145TierSelection.expected f = none ↔
      art145Conduct.expected f ≠ .established ∨
      (f.especiallySerious ≠ .established ∧ f.seriousHarm ≠ .established ∧
        f.sufficientToEndanger ≠ .established)) := by
  by_cases hc : art145Conduct.expected f = .established <;>
    by_cases h3 : f.especiallySerious = .established <;>
    by_cases h2 : f.seriousHarm = .established <;>
    by_cases h1 : f.sufficientToEndanger = .established <;>
    simp [art145TierSelection, hc, h3, h2, h1]

/-- 反隐藏冲突定理（#448 第7项）：第145条第一、二档在单纯生产尚未销售（`salesFen = 0`，如出厂前查获经鉴定足以严重危害人体健康，或免费试用致人轻伤）时，定罪与必并处罚金均已触发，且无没收财产替代项，但字面合法罚金被唯一锁定为 `0` 分，任何正数罚金均违反条文比例上限。 -/
theorem art145_zero_sales_fine_collapse (goodsValueFen : Nat) :
    let f : Art145Facts :=
      ⟨.established, .negated, .negated, .established, .negated, .negated, 0, goodsValueFen⟩
    art145TierSelection.expected f = some .sufficientToEndanger ∧
    (∀ fineFen? confiscate,
      art145PropertyPenaltyValid.expected .sufficientToEndanger f.salesFen fineFen? confiscate = true ↔
        fineFen? = some 0 ∧ confiscate = false) ∧
    (∀ fineFen? confiscate,
      art145PropertyPenaltyValid.expected .seriousHarm f.salesFen fineFen? confiscate = true ↔
        fineFen? = some 0 ∧ confiscate = false) ∧
    ¬(∃ fineFen > 0,
      art145PropertyPenaltyValid.expected .sufficientToEndanger f.salesFen (some fineFen) false = true) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro fineFen? confiscate
    cases fineFen? <;> cases confiscate <;>
      simp [art145PropertyPenaltyValid, proportionalFineValid_iff]
  · intro fineFen? confiscate
    cases fineFen? <;> cases confiscate <;>
      simp [art145PropertyPenaltyValid, proportionalFineValid_iff]
  · rintro ⟨fineFen, hpos, hok⟩
    simp [art145PropertyPenaltyValid, proportionalFineValid_iff] at hok
    omega

/-- 第146条（生产、销售不符合安全标准的产品罪）明列产品类别。 -/
@[legal_model, legal_non_action] inductive Art146Product where
  | electricalAppliance
  | pressureVessel
  | flammableExplosive
  | otherUnsafeProduct
  deriving DecidableEq, Repr

@[legal_model] def art146Products : LegalModel (List Art146Product) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 146, "1"⟩,
        "生产不符合保障人身、财产安全的国家标准、行业标准的电器、压力容器、易燃易爆产品或者其他不符合保障人身、财产安全的国家标准、行业标准的产品，或者销售明知是以上不符合保障人身、财产安全的国家标准、行业标准的产品，造成严重后果的，处五年以下有期徒刑，并处销售金额百分之五十以上二倍以下罚金；后果特别严重的，处五年以上有期徒刑，并处销售金额百分之五十以上二倍以下罚金。"⟩
     methods := [.literal]
     conclusion := "明列电器、压力容器、易燃易爆产品三类典型产品，并保留其他不符合保障人身、财产安全国标或行标产品的法定类别。"
     scopeNote := "第四类仍须受保障人身、财产安全的国家标准或行业标准约束。" },
   [.electricalAppliance, .pressureVessel, .flammableExplosive, .otherUnsafeProduct]⟩

@[legal_model] def art146ProductsTerms : LegalModel.EnumerationMapping art146Products :=
  { entries := [
      ("电器", [.electricalAppliance]),
      ("压力容器", [.pressureVessel]),
      ("易燃易爆产品", [.flammableExplosive]),
      ("其他不符合保障人身、财产安全的国家标准、行业标准的产品", [.otherUnsafeProduct])] }

/-- 第146条两档实害结果阶梯。 -/
@[legal_model, legal_non_action] inductive Art146HarmTier where
  | seriousConsequences
  | especiallySerious
  deriving DecidableEq, Repr

@[legal_model] def art146HarmTiers : LegalModel (List Art146HarmTier) :=
  ⟨{ source := art146Products.reading.source
     methods := [.literal]
     conclusion := "按造成严重后果（五年以下）与后果特别严重（五年以上）分两档，两档均无没收财产选项。"
     scopeNote := "须实际造成严重后果方可构成本条犯罪。" },
   [.seriousConsequences, .especiallySerious]⟩

@[legal_model] def art146HarmTiersTerms : LegalModel.EnumerationMapping art146HarmTiers :=
  { entries := [
      ("造成严重后果", [.seriousConsequences]),
      ("后果特别严重", [.especiallySerious])] }

@[legal_model] structure Art146Facts where
  produced : Art146Product → FactStatus
  sold : Art146Product → FactStatus
  knewUnsafe : FactStatus
  seriousConsequences : FactStatus
  especiallySerious : FactStatus
  salesFen : Nat
  goodsValueFen : Nat

@[legal_model] def art146Conduct : LegalModel (Art146Facts → FactStatus) :=
  ⟨{ source := art146Products.reading.source
     methods := [.literal]
     conclusion := "生产任一列举类别的不符合安全标准产品，或明知而销售任一类别该类产品。"
     scopeNote := "仅核实行行为，实害结果在档位选择中核对。"
     externalFacts := ["产品类别、安全标准符合性、生产或明知销售事实。"] },
   fun f =>
     let anyProd := (f.produced .electricalAppliance).or ((f.produced .pressureVessel).or
       ((f.produced .flammableExplosive).or (f.produced .otherUnsafeProduct)))
     let anySold := (f.sold .electricalAppliance).or ((f.sold .pressureVessel).or
       ((f.sold .flammableExplosive).or (f.sold .otherUnsafeProduct)))
     anyProd.or (anySold.and f.knewUnsafe)⟩

@[legal_model] def art146TierSelection : LegalModel (Art146Facts → Option Art146HarmTier) :=
  ⟨{ source := art146Products.reading.source
     methods := [.literal]
     conclusion := "实行行为成立后，后果特别严重适用第二档，否则造成严重后果适用第一档。"
     scopeNote := "未造成严重后果不构成本罪（销售金额满五万元时转入第149条第1款核验）。"
     externalFacts := ["事故或损害后果等级。"] },
   fun f =>
     if art146Conduct.expected f = .established then
       if f.especiallySerious = .established then some .especiallySerious
       else if f.seriousConsequences = .established then some .seriousConsequences
       else none
     else none⟩

/-- 第146条财产刑核验：两档均规定“并处销售金额百分之五十以上二倍以下罚金”，既无单处罚金也无没收财产替代。 -/
@[legal_model] def art146PropertyPenaltyValid :
    LegalModel (Art146HarmTier → Nat → Option Nat → Bool → Bool) :=
  ⟨{ source := art146Products.reading.source
     methods := [.literal]
     conclusion := "无论第一档或第二档，均须并处销售金额 50%–200% 罚金，且不可判处没收财产。"
     scopeNote := "严格按字面以 salesFen 为比例罚金基数。" },
   fun _ salesFen fineFen? confiscate =>
     match fineFen?, confiscate with
     | some fineFen, false => proportionalFineValid.expected salesFen fineFen
     | _, _ => false⟩

theorem art146_conduct_iff (f : Art146Facts) :
    art146Conduct.expected f = .established ↔
      (∃ p ∈ art146Products.expected, f.produced p = .established) ∨
      ((∃ p ∈ art146Products.expected, f.sold p = .established) ∧ f.knewUnsafe = .established) := by
  simp [art146Conduct, art146Products, either, FactStatus.and_eq_established_iff]

theorem art146_tier_iff (f : Art146Facts) :
    (art146TierSelection.expected f = some .especiallySerious ↔
      art146Conduct.expected f = .established ∧ f.especiallySerious = .established) ∧
    (art146TierSelection.expected f = some .seriousConsequences ↔
      art146Conduct.expected f = .established ∧ f.especiallySerious ≠ .established ∧
        f.seriousConsequences = .established) ∧
    (art146TierSelection.expected f = none ↔
      art146Conduct.expected f ≠ .established ∨
      (f.especiallySerious ≠ .established ∧ f.seriousConsequences ≠ .established)) := by
  by_cases hc : art146Conduct.expected f = .established <;>
    by_cases h2 : f.especiallySerious = .established <;>
    by_cases h1 : f.seriousConsequences = .established <;>
    simp [art146TierSelection, hc, h2, h1]

/-- 反隐藏冲突定理（#448 第8项）：第146条即便在“后果特别严重”（五年以上有期徒刑）加重档亦未设没收财产选项，故单纯生产未销售（如无偿赠与或自装不合格电器引发火灾，`salesFen = 0`）时，两档全部陷入必并处罚金但合法罚金唯一等于 `0` 分的归零状态。 -/
theorem art146_zero_sales_fine_collapse (tier : Art146HarmTier) (goodsValueFen : Nat) :
    let f : Art146Facts :=
      ⟨(fun | .electricalAppliance => .established | _ => .negated),
       (fun _ => .negated), .negated, .established, .established, 0, goodsValueFen⟩
    art146TierSelection.expected f = some .especiallySerious ∧
    (∀ fineFen? confiscate,
      art146PropertyPenaltyValid.expected tier f.salesFen fineFen? confiscate = true ↔
        fineFen? = some 0 ∧ confiscate = false) ∧
    ¬(∃ fineFen > 0,
      art146PropertyPenaltyValid.expected tier f.salesFen (some fineFen) false = true) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro fineFen? confiscate
    cases fineFen? <;> cases confiscate <;>
      simp [art146PropertyPenaltyValid, proportionalFineValid_iff]
  · rintro ⟨fineFen, hpos, hok⟩
    simp [art146PropertyPenaltyValid, proportionalFineValid_iff] at hok
    omega

/-- 第147条（生产、销售伪劣农药、兽药、化肥、种子罪）三档生产损失阶梯。 -/
@[legal_model, legal_non_action] inductive Art147LossTier where
  | relativelyLargeLoss
  | majorLoss
  | especiallyMajorLoss
  deriving DecidableEq, Repr

@[legal_model] def art147LossTiers : LegalModel (List Art147LossTier) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 147, "1"⟩,
        "生产假农药、假兽药、假化肥，销售明知是假的或者失去使用效能的农药、兽药、化肥、种子，或者生产者、销售者以不合格的农药、兽药、化肥、种子冒充合格的农药、兽药、化肥、种子，使生产遭受较大损失的，处三年以下有期徒刑或者拘役，并处或者单处销售金额百分之五十以上二倍以下罚金；使生产遭受重大损失的，处三年以上七年以下有期徒刑，并处销售金额百分之五十以上二倍以下罚金；使生产遭受特别重大损失的，处七年以上有期徒刑或者无期徒刑，并处销售金额百分之五十以上二倍以下罚金或者没收财产。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.pending "fashi_2001_10" "最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释",
          "2001-04-10", 7, "1"⟩,
        "刑法第一百四十七条规定的生产、销售伪劣农药、兽药、化肥、种子罪中“使生产遭受较大损失”，一般以2万元为起点；“重大损失”，一般以10万元为起点；“特别重大损失”，一般以50万元为起点。"⟩,
        .authoritativeInterpretation, "三档生产损失的一般数额起点（2万元、10万元、50万元）。"⟩]
     conclusion := "按使生产遭受较大损失、重大损失、特别重大损失三档递进处罚。"
     scopeNote := "第一档可并处或者单处罚金，第二档必并处罚金，第三档并处罚金或者没收财产。" },
   [.relativelyLargeLoss, .majorLoss, .especiallyMajorLoss]⟩

@[legal_model] def art147LossTiersTerms : LegalModel.EnumerationMapping art147LossTiers :=
  { entries := [
      ("使生产遭受较大损失", [.relativelyLargeLoss]),
      ("使生产遭受重大损失", [.majorLoss]),
      ("使生产遭受特别重大损失", [.especiallyMajorLoss])] }

/-- 法释〔2001〕10号第7条关于第147条生产损失一般数额起点的换算函数（2万元=`2_000_000`分，10万元=`10_000_000`分，50万元=`50_000_000`分）。 -/
@[legal_model] def art147LossTierByAmount : LegalModel (Nat → Option Art147LossTier) :=
  ⟨{ source := ⟨⟨.pending "fashi_2001_10" "最高人民法院、最高人民检察院关于办理生产、销售伪劣商品刑事案件具体应用法律若干问题的解释",
        "2001-04-10", 7, "1"⟩,
        "刑法第一百四十七条规定的生产、销售伪劣农药、兽药、化肥、种子罪中“使生产遭受较大损失”，一般以2万元为起点；“重大损失”，一般以10万元为起点；“特别重大损失”，一般以50万元为起点。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨art147LossTiers.reading.source, .relatedProvision, "对应刑法第147条三档损失要件。"⟩]
     conclusion := "一般数额标准下，损失满2,000,000分（2万元）为较大损失，满10,000,000分（10万元）为重大损失，满50,000,000分（50万元）为特别重大损失。"
     scopeNote := "解释原文表述为“一般以……为起点”，个案有特殊情节时由司法机关核定后传入 Art147Facts。"
     externalFacts := ["农业生产实际遭受的经济损失金额（分）。"] },
   fun lossFen =>
     if lossFen < 2_000_000 then none
     else if lossFen < 10_000_000 then some .relativelyLargeLoss
     else if lossFen < 50_000_000 then some .majorLoss
     else some .especiallyMajorLoss⟩

@[legal_model] structure Art147Facts where
  producedFakePesticideVetFertilizer : FactStatus
  soldKnowingFakeOrIneffectiveAgro : FactStatus
  passedOffSubstandardAgro : FactStatus
  lossTier : Option Art147LossTier
  salesFen : Nat
  goodsValueFen : Nat

@[legal_model] def art147TierSelection : LegalModel (Art147Facts → Option Art147LossTier) :=
  ⟨{ source := art147LossTiers.reading.source
     methods := [.literal]
     conclusion := "生产假农药/假兽药/假化肥、明知而销售假或失效农资、或生产者/销售者以不合格农资冒充合格农资三类行为择一成立，即按已核定生产损失档位定罪量刑。"
     scopeNote := "严格保留第147条三段并列行为结构（如生产者以不合格种子冒充合格种子归入第三段）。"
     externalFacts := ["三类法定涉农资行为事实及生产损失档位认定。"] },
   fun f =>
     if (f.producedFakePesticideVetFertilizer.or
         (f.soldKnowingFakeOrIneffectiveAgro.or f.passedOffSubstandardAgro)) = .established then
       f.lossTier
     else none⟩

@[legal_model] def art147StandaloneFineAllowed : LegalModel (Art147LossTier → Bool) :=
  ⟨{ source := art147LossTiers.reading.source
     methods := [.literal]
     conclusion := "第147条仅第一档（较大损失）规定“并处或者单处”，第二、三档均须“并处”财产刑。"
     scopeNote := "用于核验单处罚金在第147条的法定适用范围。" },
   fun
     | .relativelyLargeLoss => true
     | .majorLoss | .especiallyMajorLoss => false⟩

@[legal_model] def art147PropertyPenaltyValid :
    LegalModel (Art147LossTier → Nat → Option Nat → Bool → Bool) :=
  ⟨{ source := art147LossTiers.reading.source
     methods := [.literal]
     conclusion := "第一、二档财产刑仅限销售金额 50%–200% 罚金；第三档（特别重大损失）可在比例罚金与没收财产间择一适用。"
     scopeNote := "严格按条文字面以 salesFen 为罚金计算基数。" },
   fun tier salesFen fineFen? confiscate =>
     match tier with
     | .especiallyMajorLoss =>
       match fineFen?, confiscate with
       | some fineFen, false => proportionalFineValid.expected salesFen fineFen
       | none, true => true
       | _, _ => false
     | .relativelyLargeLoss | .majorLoss =>
       match fineFen?, confiscate with
       | some fineFen, false => proportionalFineValid.expected salesFen fineFen
       | _, _ => false⟩

theorem art147_loss_amount_iff (lossFen : Nat) :
    (art147LossTierByAmount.expected lossFen = none ↔ lossFen < 2_000_000) ∧
    (art147LossTierByAmount.expected lossFen = some .relativelyLargeLoss ↔
      2_000_000 ≤ lossFen ∧ lossFen < 10_000_000) ∧
    (art147LossTierByAmount.expected lossFen = some .majorLoss ↔
      10_000_000 ≤ lossFen ∧ lossFen < 50_000_000) ∧
    (art147LossTierByAmount.expected lossFen = some .especiallyMajorLoss ↔
      50_000_000 ≤ lossFen) := by
  by_cases h1 : lossFen < 2_000_000 <;>
    by_cases h2 : lossFen < 10_000_000 <;>
    by_cases h3 : lossFen < 50_000_000 <;>
    simp [art147LossTierByAmount, h1, h2, h3] <;> omega

/-- 法释〔2001〕10号第7条 2万元、10万元、50万元三个生产损失分界点的精确 ±1 分边界定理。 -/
theorem art147_loss_boundaries :
    art147LossTierByAmount.expected 1_999_999 = none ∧
    art147LossTierByAmount.expected 2_000_000 = some .relativelyLargeLoss ∧
    art147LossTierByAmount.expected 9_999_999 = some .relativelyLargeLoss ∧
    art147LossTierByAmount.expected 10_000_000 = some .majorLoss ∧
    art147LossTierByAmount.expected 49_999_999 = some .majorLoss ∧
    art147LossTierByAmount.expected 50_000_000 = some .especiallyMajorLoss := by
  decide

theorem art147_tier_selection_iff (f : Art147Facts) (tier : Art147LossTier) :
    (art147TierSelection.expected f = some tier ↔
      (f.producedFakePesticideVetFertilizer = .established ∨
        f.soldKnowingFakeOrIneffectiveAgro = .established ∨
        f.passedOffSubstandardAgro = .established) ∧ f.lossTier = some tier) ∧
    (art147StandaloneFineAllowed.expected tier = true ↔ tier = .relativelyLargeLoss) := by
  constructor
  · simp only [art147TierSelection, either]
    split <;> simp_all
  · cases tier <;> simp [art147StandaloneFineAllowed]

/-- 反隐藏冲突定理（#448 第4、6项）：生产者生产假农药后免费提供试用致农户损失10万元（`lossFen = 10_000_000`，第二档重大损失）或2万元（第一档较大损失），`salesFen = 0` 时构成第147条犯罪；第二档必并处罚金但合法罚金唯一为 `0` 分，第一档若适用“单处罚金”则全部刑罚退化为 `0` 分。 -/
theorem art147_zero_sales_fine_collapse (goodsValueFen : Nat) :
    let fMajor : Art147Facts :=
      ⟨.established, .negated, .negated, art147LossTierByAmount.expected 10_000_000, 0, goodsValueFen⟩
    art147TierSelection.expected fMajor = some .majorLoss ∧
    art147StandaloneFineAllowed.expected .relativelyLargeLoss = true ∧
    (∀ fineFen? confiscate,
      art147PropertyPenaltyValid.expected .relativelyLargeLoss 0 fineFen? confiscate = true ↔
        fineFen? = some 0 ∧ confiscate = false) ∧
    (∀ fineFen? confiscate,
      art147PropertyPenaltyValid.expected .majorLoss 0 fineFen? confiscate = true ↔
        fineFen? = some 0 ∧ confiscate = false) ∧
    ¬(∃ fineFen > 0,
      art147PropertyPenaltyValid.expected .majorLoss 0 (some fineFen) false = true) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro fineFen? confiscate
    cases fineFen? <;> cases confiscate <;>
      simp [art147PropertyPenaltyValid, proportionalFineValid_iff]
  · intro fineFen? confiscate
    cases fineFen? <;> cases confiscate <;>
      simp [art147PropertyPenaltyValid, proportionalFineValid_iff]
  · rintro ⟨fineFen, hpos, hok⟩
    simp [art147PropertyPenaltyValid, proportionalFineValid_iff] at hok
    omega

/-- 第148条（生产、销售不符合卫生标准的化妆品罪）个案事实。 -/
@[legal_model] structure Art148Facts where
  producedUnhygienic : FactStatus
  soldUnhygienic : FactStatus
  knewUnhygienic : FactStatus
  seriousConsequences : FactStatus
  salesFen : Nat
  goodsValueFen : Nat

@[legal_model] def art148Conviction : LegalModel (Art148Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 148, "1"⟩,
        "生产不符合卫生标准的化妆品，或者销售明知是不符合卫生标准的化妆品，造成严重后果的，处三年以下有期徒刑或者拘役，并处或者单处销售金额百分之五十以上二倍以下罚金。"⟩
     methods := [.literal]
     conclusion := "生产不符合卫生标准化妆品、或销售明知是不符合卫生标准化妆品，且造成严重后果的，构成本条犯罪。"
     scopeNote := "法定刑仅设一档（三年以下有期徒刑或者拘役，并处或者单处销售金额 50%–200% 罚金），无没收财产选项。"
     externalFacts := ["化妆品卫生标准符合性、生产或明知销售事实、严重后果。"] },
   fun f => (f.producedUnhygienic.or (f.soldUnhygienic.and f.knewUnhygienic)).and f.seriousConsequences⟩

@[legal_model] def art148FineValid : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := art148Conviction.reading.source
     methods := [.literal]
     conclusion := "并处或单处罚金均须落在销售金额百分之五十以上二倍以下区间内。"
     scopeNote := "严格按条文字面以 salesFen 为唯一计算基数。" },
   fun salesFen fineFen => proportionalFineValid.expected salesFen fineFen⟩

theorem art148_conviction_iff (f : Art148Facts) :
    art148Conviction.expected f = .established ↔
      (f.producedUnhygienic = .established ∨
        (f.soldUnhygienic = .established ∧ f.knewUnhygienic = .established)) ∧
      f.seriousConsequences = .established := by
  simp [art148Conviction, either, FactStatus.and_eq_established_iff]

/-- 反隐藏冲突定理（#448 第4、6项）：第148条在单纯生产不符合卫生标准的化妆品后免费赠送试用造成严重后果（`salesFen = 0`）时，罪名成立，但无论并处罚金还是单处罚金，合法罚金数额唯一等于 `0` 分。 -/
theorem art148_zero_sales_fine_collapse (goodsValueFen : Nat) :
    let f : Art148Facts := ⟨.established, .negated, .negated, .established, 0, goodsValueFen⟩
    art148Conviction.expected f = .established ∧
    (∀ fineFen, art148FineValid.expected f.salesFen fineFen = true ↔ fineFen = 0) ∧
    ¬(∃ fineFen > 0, art148FineValid.expected f.salesFen fineFen = true) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro fineFen
    simp [art148FineValid, proportionalFineValid_iff]
  · rintro ⟨fineFen, hpos, hok⟩
    simp [art148FineValid, proportionalFineValid_iff] at hok
    omega

/-- 反事实修法补丁基数：取 `max (max salesFen goodsValueFen) floorFen` 作为比例罚金有效计算基数（供消除第145至148条零销售金额罚金归零的修法对照，不冒充现行有效法条）。 -/
@[legal_auxiliary "反事实修法补丁：以销售金额、货值金额与法定最低正底线的最大值作为有效基数，仅供对照现行第145至148条零销售金额归零现象"]
def patchedEffectiveFineBase (salesFen goodsValueFen floorFen : Nat) : Nat :=
  max (max salesFen goodsValueFen) floorFen

/-- 候选修法补丁消除零销售归零定理：只要查获伪劣产品货值 `goodsValueFen > 0` 或设定法定正底线 `floorFen > 0`，哪怕 `salesFen = 0`，补丁基数下的 `[50%, 200%]` 比例罚金区间恒非空，且该区间内每一个合法罚金均严格大于 `0`；同时当已销售金额不低于货值与底线时，补丁与现行字面规则完全等价。 -/
theorem patched_fine_base_eliminates_zero_collapse (salesFen goodsValueFen floorFen : Nat) :
    ((0 < goodsValueFen ∨ 0 < floorFen) →
      0 < patchedEffectiveFineBase salesFen goodsValueFen floorFen ∧
      (∃ fineFen > 0,
        proportionalFineValid.expected
          (patchedEffectiveFineBase salesFen goodsValueFen floorFen) fineFen = true) ∧
      (∀ fineFen,
        proportionalFineValid.expected
          (patchedEffectiveFineBase salesFen goodsValueFen floorFen) fineFen = true →
        0 < fineFen)) ∧
    ((goodsValueFen ≤ salesFen ∧ floorFen ≤ salesFen) →
      patchedEffectiveFineBase salesFen goodsValueFen floorFen = salesFen ∧
      ∀ fineFen,
        proportionalFineValid.expected
          (patchedEffectiveFineBase salesFen goodsValueFen floorFen) fineFen =
        proportionalFineValid.expected salesFen fineFen) := by
  constructor
  · intro hpos
    have hbase : 0 < patchedEffectiveFineBase salesFen goodsValueFen floorFen := by
      unfold patchedEffectiveFineBase; omega
    refine ⟨hbase, ⟨patchedEffectiveFineBase salesFen goodsValueFen floorFen, hbase, ?_⟩, ?_⟩
    · rw [proportionalFineValid_iff]; omega
    · intro fineFen hvalid
      rw [proportionalFineValid_iff] at hvalid
      omega
  · rintro ⟨hg, hf⟩
    have heq : patchedEffectiveFineBase salesFen goodsValueFen floorFen = salesFen := by
      unfold patchedEffectiveFineBase; omega
    exact ⟨heq, fun fineFen => by rw [heq]⟩

/-! ## 三、第149条双轨竞合分流与第150条单位犯罪双罚制 -/

/-- 第149条规定的五类规范适用流向。 -/
@[legal_model, legal_non_action] inductive Art149Route where
  | fallbackToArt140
  | specificCrimeOnly
  | competitionHeavierSpecific
  | competitionHeavierArt140
  | neitherCrime
  deriving DecidableEq, Repr

@[legal_model] def art149Routes : LegalModel (List Art149Route) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 149, "1"⟩,
        "生产、销售本节第一百四十一条至第一百四十八条所列产品，不构成各该条规定的犯罪，但是销售金额在五万元以上的，依照本节第一百四十条的规定定罪处罚。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_08_001", "2024-03-01", 149, "2"⟩,
        "生产、销售本节第一百四十一条至第一百四十八条所列产品，构成各该条规定的犯罪，同时又构成本节第一百四十条规定之罪的，依照处罚较重的规定定罪处罚。"⟩,
        .relatedProvision, "第149条第2款法条竞合择一重处断规则。"⟩]
     conclusion := "区分第1款未构特殊罪名但满五万元回落第140条、仅构特殊罪名、两罪竞合择特殊罪名、两罪竞合择第140条、以及两罪均不构成五种流向。"
     scopeNote := "仅处理第140条与第141至148条之间的节内竞合与兜底关系。" },
   [.fallbackToArt140, .specificCrimeOnly, .competitionHeavierSpecific,
    .competitionHeavierArt140, .neitherCrime]⟩

@[legal_model] def art149RoutesTerms : LegalModel.EnumerationMapping art149Routes :=
  { entries := [
      ("依照本节第一百四十条的规定定罪处罚", [.fallbackToArt140]),
      ("构成各该条规定的犯罪", [.specificCrimeOnly]),
      ("依照处罚较重的规定定罪处罚", [.competitionHeavierSpecific, .competitionHeavierArt140]),
      ("不构成各该条规定的犯罪", [.neitherCrime])] }

/-- 法定刑轻重比较输入：先比该档法定最高刑等级 `maxRank`，最高刑相同时再比法定最低刑等级 `minRank`。 -/
@[legal_model] structure PenaltyBandRank where
  maxRank : Nat
  minRank : Nat
  deriving DecidableEq, Repr

/-- 第149条第2款“依照处罚较重的规定定罪处罚”的法定刑档序比较：特殊罪名最高刑更高，或最高刑相同且最低刑不低于第140条对应档位时，适用特殊罪名；否则适用第140条。 -/
@[legal_model] def specificAtLeastAsHeavy :
    LegalModel (PenaltyBandRank → PenaltyBandRank → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 149, "2"⟩,
        "生产、销售本节第一百四十一条至第一百四十八条所列产品，构成各该条规定的犯罪，同时又构成本节第一百四十条规定之罪的，依照处罚较重的规定定罪处罚。"⟩
     methods := [.literal, .systematic]
     conclusion := "先比较两罪所处量刑档位的法定最高刑，最高刑相同时比较法定最低刑；完全等重时保留特别法条定性。"
     scopeNote := "等级序数须在同一法定刑种—刑期序尺下由外部对齐后传入。"
     assumptions := ["两罪法定刑幅度完全相同时按特别法优于普通法保留第141至148条罪名。"]
     externalFacts := ["个案所触发的特殊罪名档位与第140条档位的最高刑、最低刑等级。"] },
   fun specificBand art140Band =>
     decide (art140Band.maxRank < specificBand.maxRank ∨
       (art140Band.maxRank = specificBand.maxRank ∧ art140Band.minRank ≤ specificBand.minRank))⟩

@[legal_model] structure Art149Facts where
  listedProduct141To148 : FactStatus
  specificCrimeEstablished : FactStatus
  art140ActEstablished : FactStatus
  salesFen : Nat
  specificPenalty : PenaltyBandRank
  art140Penalty : PenaltyBandRank

/-- 第149条第1、2款联合分流器。 -/
@[legal_model] def art149Routing : LegalModel (Art149Facts → Option Art149Route) :=
  ⟨{ source := art149Routes.reading.source
     methods := [.literal, .systematic]
     supporting := [
       ⟨specificAtLeastAsHeavy.reading.source, .relatedProvision, "同时构成特殊罪名与第140条之罪时择一重处断。"⟩,
       ⟨counterfeitActs.reading.source, .relatedProvision, "第140条五万元销售金额起点及伪劣行为要件。"⟩]
     conclusion := "不构特殊罪名但符合第140条伪劣要件且销售金额满5,000,000分时回落第140条；已构特殊罪名但未同时构成第140条既遂时按特殊罪名论处；两罪均构成时依处罚较重的规定定罪处罚。"
     scopeNote := "产品不属于第141至148条所列范围或关键事实未决时返回 none。未销售货值未遂可另结合法释〔2001〕10号第2条第2款核验。"
     externalFacts := ["涉案产品是否属第141至148条范围、特殊罪名构成情况、第140条伪劣行为及销售金额、两罪法定刑等级。"] },
   fun f =>
     if f.listedProduct141To148 = .established then
       match f.specificCrimeEstablished with
       | .negated =>
         if 5_000_000 ≤ f.salesFen then
           match f.art140ActEstablished with
           | .established => some .fallbackToArt140
           | .negated => some .neitherCrime
           | .undetermined => none
         else some .neitherCrime
       | .established =>
         if 5_000_000 ≤ f.salesFen then
           match f.art140ActEstablished with
           | .established =>
             if specificAtLeastAsHeavy.expected f.specificPenalty f.art140Penalty then
               some .competitionHeavierSpecific
             else some .competitionHeavierArt140
           | .negated => some .specificCrimeOnly
           | .undetermined => none
         else some .specificCrimeOnly
       | .undetermined => none
     else none⟩

theorem art149_fallback_iff (f : Art149Facts) :
    art149Routing.expected f = some .fallbackToArt140 ↔
      f.listedProduct141To148 = .established ∧
      f.specificCrimeEstablished = .negated ∧
      5_000_000 ≤ f.salesFen ∧
      f.art140ActEstablished = .established := by
  cases hl : f.listedProduct141To148 <;>
    cases hs : f.specificCrimeEstablished <;>
    cases ha : f.art140ActEstablished <;>
    by_cases h5 : 5_000_000 ≤ f.salesFen <;>
    simp [art149Routing, hl, hs, ha, h5]
  split <;> simp

theorem art149_specific_only_iff (f : Art149Facts) :
    art149Routing.expected f = some .specificCrimeOnly ↔
      f.listedProduct141To148 = .established ∧
      f.specificCrimeEstablished = .established ∧
      (f.salesFen < 5_000_000 ∨ f.art140ActEstablished = .negated) := by
  cases hl : f.listedProduct141To148 <;>
    cases hs : f.specificCrimeEstablished <;>
    cases ha : f.art140ActEstablished <;>
    by_cases h5 : 5_000_000 ≤ f.salesFen <;>
    simp [art149Routing, hl, hs, ha, h5] <;> try omega
  split <;> simp <;> omega

theorem art149_competition_iff (f : Art149Facts) :
    (art149Routing.expected f = some .competitionHeavierSpecific ↔
      f.listedProduct141To148 = .established ∧
      f.specificCrimeEstablished = .established ∧
      5_000_000 ≤ f.salesFen ∧
      f.art140ActEstablished = .established ∧
      (f.art140Penalty.maxRank < f.specificPenalty.maxRank ∨
        (f.art140Penalty.maxRank = f.specificPenalty.maxRank ∧
          f.art140Penalty.minRank ≤ f.specificPenalty.minRank))) ∧
    (art149Routing.expected f = some .competitionHeavierArt140 ↔
      f.listedProduct141To148 = .established ∧
      f.specificCrimeEstablished = .established ∧
      5_000_000 ≤ f.salesFen ∧
      f.art140ActEstablished = .established ∧
      (f.specificPenalty.maxRank < f.art140Penalty.maxRank ∨
        (f.specificPenalty.maxRank = f.art140Penalty.maxRank ∧
          f.specificPenalty.minRank < f.art140Penalty.minRank))) := by
  constructor
  · cases hl : f.listedProduct141To148 <;>
      cases hs : f.specificCrimeEstablished <;>
      cases ha : f.art140ActEstablished <;>
      by_cases h5 : 5_000_000 ≤ f.salesFen <;>
      simp [art149Routing, specificAtLeastAsHeavy, hl, hs, ha, h5, decide_eq_true_eq] <;> omega
  · cases hl : f.listedProduct141To148 <;>
      cases hs : f.specificCrimeEstablished <;>
      cases ha : f.art140ActEstablished <;>
      by_cases h5 : 5_000_000 ≤ f.salesFen <;>
      simp [art149Routing, specificAtLeastAsHeavy, hl, hs, ha, h5, decide_eq_true_eq] <;> omega

theorem art149_neither_and_pending_iff (f : Art149Facts) :
    (art149Routing.expected f = some .neitherCrime ↔
      f.listedProduct141To148 = .established ∧
      f.specificCrimeEstablished = .negated ∧
      (f.salesFen < 5_000_000 ∨ f.art140ActEstablished = .negated)) ∧
    (art149Routing.expected f = none ↔
      f.listedProduct141To148 ≠ .established ∨
      f.specificCrimeEstablished = .undetermined ∨
      (5_000_000 ≤ f.salesFen ∧ f.art140ActEstablished = .undetermined)) := by
  constructor
  · cases hl : f.listedProduct141To148 <;>
      cases hs : f.specificCrimeEstablished <;>
      cases ha : f.art140ActEstablished <;>
      by_cases h5 : 5_000_000 ≤ f.salesFen <;>
      simp [art149Routing, hl, hs, ha, h5] <;> try omega
    split <;> simp
  · cases hl : f.listedProduct141To148 <;>
      cases hs : f.specificCrimeEstablished <;>
      cases ha : f.art140ActEstablished <;>
      by_cases h5 : 5_000_000 ≤ f.salesFen <;>
      simp [art149Routing, hl, hs, ha, h5]
    split <;> simp

/-- 第149条五万元分界点（`4_999_999` vs `5_000_000`）与第148条（最高36个月）对第140条第一档（最高24个月）/第三档（84至180个月）的双向竞合逆转验证。 -/
theorem art149_boundaries_and_crossover :
    let band148 : PenaltyBandRank := ⟨36, 1⟩
    let band140Tier1 : PenaltyBandRank := ⟨24, 1⟩
    let band140Tier3 : PenaltyBandRank := ⟨180, 84⟩
    art149Routing.expected ⟨.established, .negated, .established, 4_999_999, band148, band140Tier1⟩ =
      some .neitherCrime ∧
    art149Routing.expected ⟨.established, .negated, .established, 5_000_000, band148, band140Tier1⟩ =
      some .fallbackToArt140 ∧
    art149Routing.expected ⟨.established, .established, .established, 10_000_000, band148, band140Tier1⟩ =
      some .competitionHeavierSpecific ∧
    art149Routing.expected ⟨.established, .established, .established, 60_000_000, band148, band140Tier3⟩ =
      some .competitionHeavierArt140 ∧
    art149Routing.expected ⟨.established, .established, .established, 10_000_000, ⟨36, 6⟩, ⟨36, 6⟩⟩ =
      some .competitionHeavierSpecific ∧
    art149Routing.expected ⟨.established, .established, .established, 10_000_000, ⟨36, 5⟩, ⟨36, 6⟩⟩ =
      some .competitionHeavierArt140 := by
  decide

/-- 第150条单位犯罪中承担个人刑事责任的两类法定自然人角色。 -/
@[legal_model, legal_non_action] inductive UnitResponsibleRole where
  | directlyInChargeSupervisor
  | otherDirectlyResponsiblePerson
  deriving DecidableEq, Repr

@[legal_model] def unitResponsibleRoles : LegalModel (List UnitResponsibleRole) :=
  ⟨{ source := ⟨⟨.registered "cn_08_001", "2024-03-01", 150, "1"⟩,
        "单位犯本节第一百四十条至第一百四十八条规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该条的规定处罚。"⟩
     methods := [.literal]
     conclusion := "单位犯第140至148条之罪时，自然人追责范围限于直接负责的主管人员和其他直接责任人员两类。"
     scopeNote := "普通雇员如既非直接负责的主管人员亦非其他直接责任人员，不依本条承担个人刑事责任。" },
   [.directlyInChargeSupervisor, .otherDirectlyResponsiblePerson]⟩

@[legal_model] def unitResponsibleRolesTerms :
    LegalModel.EnumerationMapping unitResponsibleRoles :=
  { entries := [
      ("直接负责的主管人员", [.directlyInChargeSupervisor]),
      ("其他直接责任人员", [.otherDirectlyResponsiblePerson])] }

/-- 第150条自然人责任判断：在单位犯第140至148条之罪已核定成立的前提下，核验特定自然人是否属两类责任人员之一。 -/
@[legal_model] def art150IndividualLiability :
    LegalModel (FactStatus → (UnitResponsibleRole → FactStatus) → FactStatus) :=
  ⟨{ source := unitResponsibleRoles.reading.source
     methods := [.literal]
     conclusion := "单位犯本节第140至148条之罪成立时，具备直接负责的主管人员或其他直接责任人员任一身份的自然人应依照各该条规定处罚。"
     scopeNote := "单位犯罪前提未成立或未查清时保留未决。"
     externalFacts := ["单位是否构成第140至148条之罪、该自然人在涉案业务中的主管或直接责任身份。"] },
   fun unitCrimeIn140To148 role =>
     if unitCrimeIn140To148 = .established then
       (role .directlyInChargeSupervisor).or (role .otherDirectlyResponsiblePerson)
     else .undetermined⟩

/-- 第150条双罚制裁判结构核验输入。 -/
@[legal_model] structure Art150DispositionFacts where
  unitCrimeIn140To148 : FactStatus
  unitFined : FactStatus
  hasSupervisor : FactStatus
  supervisorPunishedByArticle : FactStatus
  hasOtherDirectPerson : FactStatus
  otherDirectPersonPunishedByArticle : FactStatus

/-- 第150条单位双罚制合规核验：分别输出双罚义务触发状态，以及“对单位判处罚金 + 对已查明直接负责的主管人员和其他直接责任人员依各该条处罚”是否一并落实。 -/
@[legal_model] def art150UnitDualPunishment :
    LegalModel (Art150DispositionFacts → FactStatus × FactStatus) :=
  ⟨{ source := unitResponsibleRoles.reading.source
     methods := [.literal]
     conclusion := "单位犯第140至148条之罪实行双罚制：既须对单位判处罚金，又须对直接负责的主管人员和其他直接责任人员依各该条处罚；仅罚单位不罚责任人或仅罚责任人不罚单位均不符合本条。"
     scopeNote := "若某一类责任人员经核实客观不存在（如无其他直接责任人员），仅要求已存在类别依各该条受罚，但两类责任人员不能同时全无。"
     externalFacts := ["单位犯第140至148条之罪认定、对单位判处罚金事实、两类责任人员存在及依法判处事实。"] },
   fun d =>
     if d.unitCrimeIn140To148 = .established then
       let supOk :=
         if d.hasSupervisor = .established then d.supervisorPunishedByArticle
         else if d.hasSupervisor = .negated then .established
         else .undetermined
       let othOk :=
         if d.hasOtherDirectPerson = .established then d.otherDirectPersonPunishedByArticle
         else if d.hasOtherDirectPerson = .negated then .established
         else .undetermined
       (.established,
        FactStatus.all [d.unitFined, d.hasSupervisor.or d.hasOtherDirectPerson, supOk, othOk])
     else (.undetermined, .undetermined)⟩

theorem art150_individual_liability_iff (unitCrime : FactStatus)
    (role : UnitResponsibleRole → FactStatus) :
    (art150IndividualLiability.expected unitCrime role = .established ↔
      unitCrime = .established ∧
      (role .directlyInChargeSupervisor = .established ∨
        role .otherDirectlyResponsiblePerson = .established)) ∧
    (art150IndividualLiability.expected .established (fun _ => .negated) = .negated) ∧
    (unitCrime ≠ .established → art150IndividualLiability.expected unitCrime role = .undetermined) := by
  refine ⟨?_, rfl, fun h => by simp [art150IndividualLiability, h]⟩
  by_cases hu : unitCrime = .established <;>
    simp [art150IndividualLiability, hu, either]

theorem art150_dual_punishment_iff (d : Art150DispositionFacts) :
    ((art150UnitDualPunishment.expected d).1 = .established ↔
      d.unitCrimeIn140To148 = .established) ∧
    ((art150UnitDualPunishment.expected d).2 = .established ↔
      d.unitCrimeIn140To148 = .established ∧
      d.unitFined = .established ∧
      (d.hasSupervisor = .established ∨ d.hasOtherDirectPerson = .established) ∧
      ((d.hasSupervisor = .established ∧ d.supervisorPunishedByArticle = .established) ∨
        d.hasSupervisor = .negated) ∧
      ((d.hasOtherDirectPerson = .established ∧
          d.otherDirectPersonPunishedByArticle = .established) ∨
        d.hasOtherDirectPerson = .negated)) := by
  by_cases hu : d.unitCrimeIn140To148 = .established
  · simp only [art150UnitDualPunishment, hu, ↓reduceIte, FactStatus.all,
      FactStatus.and_eq_established_iff, either, true_and]
    cases hs : d.hasSupervisor <;> cases ho : d.hasOtherDirectPerson <;> simp
  · simp [art150UnitDualPunishment, hu]

/-- 双罚制排斥单罚定理：仅对单位判处罚金而免除已查明主管人员处罚，或仅处罚主管人员而不对单位判处罚金，均违反第150条。 -/
theorem art150_single_punishment_rejected :
    (art150UnitDualPunishment.expected
      ⟨.established, .established, .established, .negated, .negated, .negated⟩).2 = .negated ∧
    (art150UnitDualPunishment.expected
      ⟨.established, .negated, .established, .established, .negated, .negated⟩).2 = .negated ∧
    (art150UnitDualPunishment.expected
      ⟨.established, .established, .negated, .negated, .negated, .negated⟩).2 = .negated ∧
    (art150UnitDualPunishment.expected
      ⟨.negated, .established, .established, .established, .established, .established⟩) =
      (.undetermined, .undetermined) := by
  decide

/-! ## 四、法源定位与支撑条款防漂移回归 -/

example :
    [counterfeitActs.reading.source, art140SalesTiers.reading.source,
     art140TierOfSales.reading.source,
     art140CompletedCrime.reading.source, art140UnsoldAttempt.reading.source,
     art140PartialSaleFiling.reading.source, proportionalFineValid.reading.source,
     art140StandaloneFineAllowed.reading.source, art140PropertyPenaltyValid.reading.source,
     art145HarmTiers.reading.source, art145Conduct.reading.source,
     art145TierSelection.reading.source, art145PropertyPenaltyValid.reading.source,
     art146Products.reading.source, art146HarmTiers.reading.source,
     art146Conduct.reading.source, art146TierSelection.reading.source,
     art146PropertyPenaltyValid.reading.source, art147LossTiers.reading.source,
     art147LossTierByAmount.reading.source, art147TierSelection.reading.source,
     art147StandaloneFineAllowed.reading.source, art147PropertyPenaltyValid.reading.source,
     art148Conviction.reading.source, art148FineValid.reading.source,
     art149Routes.reading.source, specificAtLeastAsHeavy.reading.source,
     art149Routing.reading.source, unitResponsibleRoles.reading.source,
     art150IndividualLiability.reading.source, art150UnitDualPunishment.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(140, "1"), (140, "1"), (140, "1"), (140, "1"), (2, "2"), (16, "1.3"),
     (140, "1"), (140, "1"), (140, "1"), (145, "1"), (145, "1"), (145, "1"), (145, "1"),
     (146, "1"), (146, "1"), (146, "1"), (146, "1"), (146, "1"), (147, "1"), (7, "1"),
     (147, "1"), (147, "1"), (147, "1"), (148, "1"), (148, "1"), (149, "1"), (149, "2"),
     (149, "1"), (150, "1"), (150, "1"), (150, "1")] := by
  decide

example :
    [counterfeitActs.reading, art140TierOfSales.reading, art140UnsoldAttempt.reading,
     art140PartialSaleFiling.reading, proportionalFineValid.reading,
     art145HarmTiers.reading, art145Conduct.reading, art147LossTiers.reading,
     art147LossTierByAmount.reading, art149Routes.reading, art149Routing.reading].map
      (fun r => r.supporting.map (fun s => (s.source.provision.article, s.source.provision.paragraph))) =
    [[(1, "1"), (1, "2"), (1, "3"), (1, "4")],
     [(2, "1"), (2, "4")],
     [(140, "1"), (2, "3")],
     [(140, "1"), (2, "2")],
     [(145, "1"), (146, "1"), (147, "1"), (148, "1")],
     [(6, "1"), (6, "2")],
     [(6, "4")],
     [(7, "1")],
     [(147, "1")],
     [(149, "2")],
     [(149, "2"), (140, "1")]] := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.CounterfeitGoods
