import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百二十六条：倒卖文物罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第四节：
第三百二十六条第一款：以牟利为目的，倒卖国家禁止经营的文物，情节严重的，处五年以下有期徒刑或者拘役，
并处罚金；情节特别严重的，处五年以上十年以下有期徒刑，并处罚金。
第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款基本档有期徒刑幅度 →
第1款情节特别严重档有期徒刑幅度 → 第2款单位犯罪」核验第326条：
第1款构成要件为“以牟利为目的 ∧ 倒卖国家禁止经营的文物 ∧ 情节严重”；
第1款两档法定刑为“五年以下有期徒刑或者拘役，并处罚金”与“情节特别严重 → 五年以上十年以下有期徒刑，并处罚金”，互斥；
基本档有期徒刑幅度为 6–60 个月，情节特别严重档为 60–120 个月（第45条、第99条）；
第2款为“单位 ∧ 犯第1款罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚”。

本模块不认定立法缺陷。“以牟利为目的”“倒卖国家禁止经营的文物”“情节严重”“情节特别严重”“单位”
“直接负责的主管人员和其他直接责任人员”的认定，拘役、罚金数额、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalResellingCulturalRelics

open CnLaw CnLaw.Organization

/-! ## 一、第326条第1款：倒卖文物罪的构成要件 -/

@[legal_model] structure ResellingCulturalRelicsFacts where
  /-- 以牟利为目的。 -/
  forPurposeOfProfit : FactStatus
  /-- 倒卖国家禁止经营的文物。 -/
  resellsStateProhibitedCulturalRelics : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art326_1Elements :
    LegalModel (ResellingCulturalRelicsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 326 "1"
       "以牟利为目的，倒卖国家禁止经营的文物，情节严重的，处五年以下有期徒刑或者拘役，并处罚金；情节特别严重的，处五年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "以牟利为目的、倒卖国家禁止经营的文物且情节严重的，第326条第1款倒卖文物罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第326条第1款的构成要件：以牟利为目的 ∧ 倒卖国家禁止经营的文物 ∧ 情节严重；“以牟利为目的”“倒卖国家禁止经营的文物”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否以牟利为目的，是否倒卖国家禁止经营的文物，是否情节严重。"] },
   fun f =>
     f.forPurposeOfProfit.and
       (f.resellsStateProhibitedCulturalRelics.and f.seriousCircumstances)⟩

theorem art326_1_elements_iff (f : ResellingCulturalRelicsFacts) :
    art326_1Elements.expected f = .established ↔
      f.forPurposeOfProfit = .established ∧
        f.resellsStateProhibitedCulturalRelics = .established ∧
        f.seriousCircumstances = .established := by
  unfold art326_1Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art326_1_elements_negated_iff (f : ResellingCulturalRelicsFacts) :
    art326_1Elements.expected f = .negated ↔
      f.forPurposeOfProfit = .negated ∨
        f.resellsStateProhibitedCulturalRelics = .negated ∨
        f.seriousCircumstances = .negated := by
  unfold art326_1Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art326_1_elements_edges :
    art326_1Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art326_1Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art326_1Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art326_1Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art326_1Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第326条第1款两档法定刑：基本档与情节特别严重档 -/

@[legal_model] structure ResellingCulturalRelicsPenaltyFacts where
  /-- 第326条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第326条第1款两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役，并处罚金”基本档，
第二分量为“情节特别严重的，处五年以上十年以下有期徒刑，并处罚金”情节特别严重档。 -/
@[legal_model] def art326_1PenaltyTiers :
    LegalModel (ResellingCulturalRelicsPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 326 "1"
       "以牟利为目的，倒卖国家禁止经营的文物，情节严重的，处五年以下有期徒刑或者拘役，并处罚金；情节特别严重的，处五年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "第326条第1款构成要件成立且不构成情节特别严重的 → 五年以下有期徒刑或者拘役，并处罚金；构成要件成立且情节特别严重的 → 五年以上十年以下有期徒刑，并处罚金；两档互斥。"
     scopeNote := "只核第326条第1款两档法定刑选择；“情节特别严重”的认定、拘役、罚金与宣告刑裁量不在本模型。"
     externalFacts := ["第326条第1款构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art326_1_penalty_tiers_iff (f : ResellingCulturalRelicsPenaltyFacts) :
    ((art326_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art326_1PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.especiallySeriousCircumstances = .established) := by
  unfold art326_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art326_1_penalty_tiers_negated_iff (f : ResellingCulturalRelicsPenaltyFacts) :
    ((art326_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art326_1PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.especiallySeriousCircumstances = .negated) := by
  unfold art326_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art326_1_penalty_tiers_exclusive (f : ResellingCulturalRelicsPenaltyFacts) :
    ¬ ((art326_1PenaltyTiers.expected f).1 = .established ∧
        (art326_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art326_1_penalty_tiers_edges :
    (art326_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art326_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art326_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art326_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art326_1PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art326_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art326_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art326_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第326条第1款基本档有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure ResellingCulturalRelicsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art326_1BasicFixedTermBounds :
    LegalModel (ResellingCulturalRelicsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 326 "1"
       "处五年以下有期徒刑或者拘役，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第326条第1款基本档“五年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第326条第1款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役与罚金不在本模型。"
     scopeNote := "只核第326条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art326_1_basic_fixed_term_bounds_iff (f : ResellingCulturalRelicsFixedTermFacts) :
    art326_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art326_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art326_1_basic_fixed_term_bounds_negated_iff
    (f : ResellingCulturalRelicsFixedTermFacts) :
    art326_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art326_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art326_1_basic_fixed_term_bounds_edges :
    art326_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art326_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art326_1BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art326_1BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 四、第326条第1款情节特别严重档有期徒刑幅度：五年以上十年以下 = 60–120 个月（第45条、第99条） -/

@[legal_model] def art326_1AggravatedFixedTermBounds :
    LegalModel (ResellingCulturalRelicsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 326 "1"
       "情节特别严重的，处五年以上十年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第326条第1款情节特别严重档“五年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故五年以上十年以下为60至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第326条第1款情节特别严重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第326条第1款情节特别严重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art326_1_aggravated_fixed_term_bounds_iff
    (f : ResellingCulturalRelicsFixedTermFacts) :
    art326_1AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art326_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art326_1_aggravated_fixed_term_bounds_negated_iff
    (f : ResellingCulturalRelicsFixedTermFacts) :
    art326_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art326_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art326_1_aggravated_fixed_term_bounds_edges :
    art326_1AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art326_1AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art326_1AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art326_1AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 五、第326条第2款：单位犯罪 -/

@[legal_model] structure ResellingCulturalRelicsUnitFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第326条第1款之罪。 -/
  commitsParagraphOneCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art326_2UnitCrime :
    LegalModel (ResellingCulturalRelicsUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 326 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第326条第1款之罪的，第326条第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。"
     scopeNote := "只核第326条第2款的适用条件：单位 ∧ 犯第1款之罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第326条第1款之罪。"] },
   fun f => f.isUnit.and f.commitsParagraphOneCrime⟩

theorem art326_2_unit_crime_iff (f : ResellingCulturalRelicsUnitFacts) :
    art326_2UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsParagraphOneCrime = .established := by
  unfold art326_2UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art326_2_unit_crime_negated_iff (f : ResellingCulturalRelicsUnitFacts) :
    art326_2UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsParagraphOneCrime = .negated := by
  unfold art326_2UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art326_2_unit_crime_edges :
    art326_2UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art326_2UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art326_2UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art326_2UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art326_1Elements.reading.source.provision.article.base,
        art326_1Elements.reading.source.provision.paragraph),
      (art326_1PenaltyTiers.reading.source.provision.article.base,
        art326_1PenaltyTiers.reading.source.provision.paragraph),
      (art326_1BasicFixedTermBounds.reading.source.provision.article.base,
        art326_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art326_1AggravatedFixedTermBounds.reading.source.provision.article.base,
        art326_1AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art326_2UnitCrime.reading.source.provision.article.base,
        art326_2UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(326, "1"), (326, "1"), (326, "1"), (326, "1"), (326, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art326_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art326_1AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalResellingCulturalRelics
