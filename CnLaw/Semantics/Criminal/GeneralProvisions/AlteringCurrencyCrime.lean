import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百七十三条：变造货币罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百七十三条：变造货币，数额较大的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金；
数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金。

本模块按「第173条构成要件 → 第173条两档法定刑（基本档与数额巨大档） →
基本档有期徒刑幅度 → 数额巨大档有期徒刑幅度 → 基本档罚金幅度 → 数额巨大档罚金幅度」核验第173条：
构成要件为“变造货币 ∧ 数额较大”；
两档法定刑为“三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金”与
“数额巨大 → 三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金”，互斥；
基本档“三年以下”有期徒刑幅度为 6–36 个月，数额巨大档“三年以上十年以下”为 36–120 个月（第45条、第99条）；
基本档罚金为“一万元以上十万元以下”（1_000_000 至 10_000_000 分），数额巨大档罚金为
“二万元以上二十万元以下”（2_000_000 至 20_000_000 分），均以整数分精确表示。

本模块不认定立法缺陷。“变造货币”“数额较大”“数额巨大”的认定（含具体数额标准）、
拘役、罚金的具体适用、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAlteringCurrency

open CnLaw CnLaw.Organization

/-! ## 一、第173条：变造货币罪的构成要件 -/

@[legal_model] structure AlteringCurrencyFacts where
  /-- 变造货币。 -/
  altersCurrency : FactStatus
  /-- 数额较大。 -/
  amountRelativelyLarge : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art173Elements :
    LegalModel (AlteringCurrencyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 173 "1"
       "变造货币，数额较大的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金。"
     methods := [.literal]
     conclusion := "变造货币且数额较大的，第173条变造货币罪构成要件成立；变造货币或者数额较大之一不成立的不成立。"
     scopeNote := "只核第173条的构成要件：变造货币 ∧ 数额较大；“变造货币”“数额较大”的认定（含具体数额标准）由外部事实或有权解释核定。"
     externalFacts := ["是否变造货币，是否达到数额较大。"] },
   fun f => f.altersCurrency.and f.amountRelativelyLarge⟩

theorem art173_elements_iff (f : AlteringCurrencyFacts) :
    art173Elements.expected f = .established ↔
      f.altersCurrency = .established ∧ f.amountRelativelyLarge = .established := by
  unfold art173Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art173_elements_negated_iff (f : AlteringCurrencyFacts) :
    art173Elements.expected f = .negated ↔
      f.altersCurrency = .negated ∨ f.amountRelativelyLarge = .negated := by
  unfold art173Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art173_elements_edges :
    art173Elements.expected ⟨.established, .established⟩ = .established ∧
    art173Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art173Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art173Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第173条两档法定刑：基本档与数额巨大档 -/

@[legal_model] structure AlteringCurrencyTierFacts where
  /-- 第173条构成要件成立（变造货币且数额较大）。 -/
  elementsEstablished : FactStatus
  /-- 数额巨大。 -/
  amountHuge : FactStatus
  deriving DecidableEq, Repr

/-- 第173条两档法定刑分量：第一分量为“数额较大的，处三年以下有期徒刑或者拘役，并处或者单处
一万元以上十万元以下罚金”基本档，第二分量为“数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上
二十万元以下罚金”数额巨大档。 -/
@[legal_model] def art173PenaltyTiers :
    LegalModel (AlteringCurrencyTierFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 173 "1"
       "变造货币，数额较大的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金。"
     methods := [.literal, .systematic]
     conclusion := "第173条构成要件成立且数额巨大未成立的 → 三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金；构成要件成立且数额巨大的 → 三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金；两档互斥。"
     scopeNote := "只核第173条两档法定刑选择；“数额巨大”的认定（含具体数额标准）、拘役、罚金适用方式与宣告刑裁量不在本模型。"
     externalFacts := ["第173条构成要件是否成立，是否达到数额巨大。"] },
   fun f =>
     (f.elementsEstablished.and f.amountHuge.not,
      f.elementsEstablished.and f.amountHuge)⟩

theorem art173_penalty_tiers_iff (f : AlteringCurrencyTierFacts) :
    ((art173PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.amountHuge = .negated) ∧
    ((art173PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.amountHuge = .established) := by
  unfold art173PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art173_penalty_tiers_negated_iff (f : AlteringCurrencyTierFacts) :
    ((art173PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHuge = .established) ∧
    ((art173PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHuge = .negated) := by
  unfold art173PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art173_penalty_tiers_exclusive (f : AlteringCurrencyTierFacts) :
    ¬ ((art173PenaltyTiers.expected f).1 = .established ∧
        (art173PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art173_penalty_tiers_edges :
    (art173PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art173PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art173PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art173PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art173PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art173PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art173PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art173PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第173条基本档有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure AlteringCurrencyFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art173BasicFixedTermBounds :
    LegalModel (AlteringCurrencyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 173 "1"
       "数额较大的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第173条基本档“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第173条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第173条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art173_basic_fixed_term_bounds_iff (f : AlteringCurrencyFixedTermFacts) :
    art173BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art173BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art173_basic_fixed_term_bounds_negated_iff (f : AlteringCurrencyFixedTermFacts) :
    art173BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art173BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art173_basic_fixed_term_bounds_edges :
    art173BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art173BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art173BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art173BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 四、第173条数额巨大档有期徒刑幅度：三年以上十年以下 = 36–120 个月（第45条、第99条） -/

@[legal_model] def art173HugeFixedTermBounds :
    LegalModel (AlteringCurrencyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 173 "1"
       "数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第173条数额巨大档“三年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第173条数额巨大档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     scopeNote := "只核第173条数额巨大档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art173_huge_fixed_term_bounds_iff (f : AlteringCurrencyFixedTermFacts) :
    art173HugeFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art173HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art173_huge_fixed_term_bounds_negated_iff (f : AlteringCurrencyFixedTermFacts) :
    art173HugeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art173HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art173_huge_fixed_term_bounds_edges :
    art173HugeFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art173HugeFixedTermBounds.expected ⟨36⟩ = .established ∧
    art173HugeFixedTermBounds.expected ⟨120⟩ = .established ∧
    art173HugeFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 五、第173条基本档罚金幅度：一万元以上十万元以下 -/

@[legal_model] structure AlteringCurrencyFineFacts where
  /-- 拟判处的罚金（单位：分，1元=100分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art173BasicFineRange :
    LegalModel (AlteringCurrencyFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 173 "1"
       "并处或者单处一万元以上十万元以下罚金"
     methods := [.literal]
     conclusion := "第173条基本档罚金须在一万元以上十万元以下（1_000_000 ≤ 罚金 ≤ 10_000_000 分，含本数）。"
     scopeNote := "只核第173条基本档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处或者单处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，1万元=1_000_000分，10万元=10_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (1_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 10_000_000))⟩

theorem art173_basic_fine_range_iff (f : AlteringCurrencyFineFacts) :
    art173BasicFineRange.expected f = .established ↔
      1_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 10_000_000 := by
  unfold art173BasicFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art173_basic_fine_range_negated_iff (f : AlteringCurrencyFineFacts) :
    art173BasicFineRange.expected f = .negated ↔
      f.fineFen < 1_000_000 ∨ 10_000_000 < f.fineFen := by
  unfold art173BasicFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art173_basic_fine_range_edges :
    art173BasicFineRange.expected ⟨999_999⟩ = .negated ∧
    art173BasicFineRange.expected ⟨1_000_000⟩ = .established ∧
    art173BasicFineRange.expected ⟨10_000_000⟩ = .established ∧
    art173BasicFineRange.expected ⟨10_000_001⟩ = .negated := by
  decide

/-! ## 六、第173条数额巨大档罚金幅度：二万元以上二十万元以下 -/

@[legal_model] def art173HugeFineRange :
    LegalModel (AlteringCurrencyFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 173 "1"
       "并处二万元以上二十万元以下罚金"
     methods := [.literal]
     conclusion := "第173条数额巨大档罚金须在二万元以上二十万元以下（2_000_000 ≤ 罚金 ≤ 20_000_000 分，含本数）。"
     scopeNote := "只核第173条数额巨大档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，2万元=2_000_000分，20万元=20_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art173_huge_fine_range_iff (f : AlteringCurrencyFineFacts) :
    art173HugeFineRange.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art173HugeFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art173_huge_fine_range_negated_iff (f : AlteringCurrencyFineFacts) :
    art173HugeFineRange.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art173HugeFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art173_huge_fine_range_edges :
    art173HugeFineRange.expected ⟨1_999_999⟩ = .negated ∧
    art173HugeFineRange.expected ⟨2_000_000⟩ = .established ∧
    art173HugeFineRange.expected ⟨20_000_000⟩ = .established ∧
    art173HugeFineRange.expected ⟨20_000_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art173Elements.reading.source.provision.article.base,
        art173Elements.reading.source.provision.paragraph),
      (art173PenaltyTiers.reading.source.provision.article.base,
        art173PenaltyTiers.reading.source.provision.paragraph),
      (art173BasicFixedTermBounds.reading.source.provision.article.base,
        art173BasicFixedTermBounds.reading.source.provision.paragraph),
      (art173HugeFixedTermBounds.reading.source.provision.article.base,
        art173HugeFixedTermBounds.reading.source.provision.paragraph),
      (art173BasicFineRange.reading.source.provision.article.base,
        art173BasicFineRange.reading.source.provision.paragraph),
      (art173HugeFineRange.reading.source.provision.article.base,
        art173HugeFineRange.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(173, "1"), (173, "1"), (173, "1"), (173, "1"), (173, "1"), (173, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art173BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art173HugeFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalAlteringCurrency
