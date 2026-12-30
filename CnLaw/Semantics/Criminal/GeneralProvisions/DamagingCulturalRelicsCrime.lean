import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百二十四条：故意损毁文物罪；故意损毁名胜古迹罪；过失损毁文物罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
故意损毁国家保护的珍贵文物或者被确定为全国重点文物保护单位、省级文物保护单位的文物的，
处三年以下有期徒刑或者拘役，并处或者单处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。
故意损毁国家保护的名胜古迹，情节严重的，处五年以下有期徒刑或者拘役，并处或者单处罚金。
过失损毁国家保护的珍贵文物或者被确定为全国重点文物保护单位、省级文物保护单位的文物，
造成严重后果的，处三年以下有期徒刑或者拘役。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款有期徒刑幅度 → 第2款构成要件与幅度 →
第3款构成要件与幅度」核验第324条：
第1款构成要件为“故意损毁国家保护的珍贵文物 ∨ 故意损毁被确定为全国重点文物保护单位、省级文物保护单位的文物”；
第1款两档法定刑为三年以下（基本档）与三年以上十年以下（情节严重的加重档），互斥；
第2款构成要件为“故意损毁国家保护的名胜古迹 ∧ 情节严重”，处五年以下有期徒刑或者拘役；
第3款构成要件为“过失损毁国家保护的珍贵文物或者被确定为全国重点文物保护单位、省级文物保护单位的文物 ∧ 造成严重后果”，
处三年以下有期徒刑或者拘役；
有期徒刑月数依第45条与第99条核定（6–36 / 36–120 / 6–60）。

本模块不认定立法缺陷。“国家保护的珍贵文物”“全国重点文物保护单位、省级文物保护单位”“故意损毁”
“过失损毁”“名胜古迹”“情节严重”“造成严重后果”的认定、罚金数额、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDamagingCulturalRelics

open CnLaw CnLaw.Organization

/-! ## 一、第324条第1款：故意损毁文物罪的构成要件 -/

@[legal_model] structure DamagingCulturalRelicsFacts where
  /-- 故意损毁国家保护的珍贵文物。 -/
  damagesPreciousRelicProtectedByState : FactStatus
  /-- 故意损毁被确定为全国重点文物保护单位、省级文物保护单位的文物。 -/
  damagesKeyOrProvincialProtectedSite : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art324DamagingCulturalRelicsElements :
    LegalModel (DamagingCulturalRelicsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 324 "1"
       "故意损毁国家保护的珍贵文物或者被确定为全国重点文物保护单位、省级文物保护单位的文物的，处三年以下有期徒刑或者拘役，并处或者单处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "故意损毁国家保护的珍贵文物，或者故意损毁被确定为全国重点文物保护单位、省级文物保护单位的文物的，第324条第1款故意损毁文物罪的构成要件成立。只有两类故意损毁行为均被否定时，构成要件才不成立。两类行为均未确认且至少一类仍待核时，结果未定。"
     scopeNote := "只核第324条第1款的构成要件：故意损毁国家保护的珍贵文物 ∨ 故意损毁被确定为全国重点文物保护单位、省级文物保护单位的文物；“国家保护的珍贵文物”“全国重点文物保护单位、省级文物保护单位”“故意损毁”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否故意损毁国家保护的珍贵文物，是否故意损毁被确定为全国重点文物保护单位、省级文物保护单位的文物。"] },
   fun f => f.damagesPreciousRelicProtectedByState.or f.damagesKeyOrProvincialProtectedSite⟩

theorem art324_damaging_cultural_relics_elements_iff (f : DamagingCulturalRelicsFacts) :
    art324DamagingCulturalRelicsElements.expected f = .established ↔
      f.damagesPreciousRelicProtectedByState = .established ∨
        f.damagesKeyOrProvincialProtectedSite = .established := by
  unfold art324DamagingCulturalRelicsElements
  simp only [FactStatus.or_eq_established_iff]

theorem art324_damaging_cultural_relics_elements_negated_iff (f : DamagingCulturalRelicsFacts) :
    art324DamagingCulturalRelicsElements.expected f = .negated ↔
      f.damagesPreciousRelicProtectedByState = .negated ∧
        f.damagesKeyOrProvincialProtectedSite = .negated := by
  unfold art324DamagingCulturalRelicsElements
  simp only [FactStatus.or_eq_negated_iff]

theorem art324_damaging_cultural_relics_elements_edges :
    art324DamagingCulturalRelicsElements.expected ⟨.established, .negated⟩ = .established ∧
    art324DamagingCulturalRelicsElements.expected ⟨.negated, .established⟩ = .established ∧
    art324DamagingCulturalRelicsElements.expected ⟨.negated, .negated⟩ = .negated ∧
    art324DamagingCulturalRelicsElements.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art324DamagingCulturalRelicsElements.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第324条第1款两档法定刑：基本档与情节严重的加重档 -/

@[legal_model] structure DamagingCulturalRelicsPenaltyFacts where
  /-- 第324条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第324条第1款两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“情节严重的，处三年以上十年以下有期徒刑”加重档。 -/
@[legal_model] def art324PenaltyTiers :
    LegalModel (DamagingCulturalRelicsPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 324 "1"
       "故意损毁国家保护的珍贵文物或者被确定为全国重点文物保护单位、省级文物保护单位的文物的，处三年以下有期徒刑或者拘役，并处或者单处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节非严重的，处三年以下有期徒刑或者拘役；构成要件成立且情节严重的，处三年以上十年以下有期徒刑；两档均并处罚金。"
     scopeNote := "只核第324条第1款的两档法定刑选择；“情节严重”的认定与宣告刑裁量由外部核定；罚金不在本模型。"
     externalFacts := ["第324条第1款的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art324_penalty_tiers_iff (f : DamagingCulturalRelicsPenaltyFacts) :
    ((art324PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art324PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art324PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art324_penalty_tiers_negated_iff (f : DamagingCulturalRelicsPenaltyFacts) :
    ((art324PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art324PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art324PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art324_penalty_tiers_exclusive (f : DamagingCulturalRelicsPenaltyFacts) :
    ¬ ((art324PenaltyTiers.expected f).1 = .established ∧
        (art324PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art324_penalty_tiers_edges :
    (art324PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art324PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art324PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art324PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art324PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art324PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art324PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art324PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第324条第1款有期徒刑幅度：基本档 6–36 月、加重档 36–120 月（第45条、第99条） -/

@[legal_model] structure DamagingCulturalRelicsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art324BasicFixedTermBounds :
    LegalModel (DamagingCulturalRelicsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 324 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第324条第1款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第324条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art324_basic_fixed_term_bounds_iff (f : DamagingCulturalRelicsFixedTermFacts) :
    art324BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art324BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art324_basic_fixed_term_bounds_negated_iff (f : DamagingCulturalRelicsFixedTermFacts) :
    art324BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art324BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art324_basic_fixed_term_bounds_edges :
    art324BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art324BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art324BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art324BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art324AggravatedFixedTermBounds :
    LegalModel (DamagingCulturalRelicsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 324 "1"
       "情节严重的，处三年以上十年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上十年以下为闭区间 36 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第324条第1款加重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；并处罚金不在本模型。"
     scopeNote := "只核第324条第1款加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；并处罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art324_aggravated_fixed_term_bounds_iff (f : DamagingCulturalRelicsFixedTermFacts) :
    art324AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art324AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art324_aggravated_fixed_term_bounds_negated_iff (f : DamagingCulturalRelicsFixedTermFacts) :
    art324AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art324AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art324_aggravated_fixed_term_bounds_edges :
    art324AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art324AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art324AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art324AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 四、第324条第2款：故意损毁名胜古迹罪的构成要件与有期徒刑幅度 -/

@[legal_model] structure DamagingScenicSiteFacts where
  /-- 故意损毁国家保护的名胜古迹。 -/
  intentionallyDamagesProtectedScenicSite : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art324ScenicSiteElements :
    LegalModel (DamagingScenicSiteFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 324 "2"
       "故意损毁国家保护的名胜古迹，情节严重的，处五年以下有期徒刑或者拘役，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "故意损毁国家保护的名胜古迹，情节严重的，第324条第2款故意损毁名胜古迹罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第324条第2款的构成要件：故意损毁国家保护的名胜古迹 ∧ 情节严重；“国家保护的名胜古迹”“故意损毁”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否故意损毁国家保护的名胜古迹，是否情节严重。"] },
   fun f => f.intentionallyDamagesProtectedScenicSite.and f.seriousCircumstances⟩

theorem art324_scenic_site_elements_iff (f : DamagingScenicSiteFacts) :
    art324ScenicSiteElements.expected f = .established ↔
      f.intentionallyDamagesProtectedScenicSite = .established ∧
        f.seriousCircumstances = .established := by
  unfold art324ScenicSiteElements
  simp only [FactStatus.and_eq_established_iff]

theorem art324_scenic_site_elements_negated_iff (f : DamagingScenicSiteFacts) :
    art324ScenicSiteElements.expected f = .negated ↔
      f.intentionallyDamagesProtectedScenicSite = .negated ∨
        f.seriousCircumstances = .negated := by
  unfold art324ScenicSiteElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art324_scenic_site_elements_edges :
    art324ScenicSiteElements.expected ⟨.established, .established⟩ = .established ∧
    art324ScenicSiteElements.expected ⟨.negated, .established⟩ = .negated ∧
    art324ScenicSiteElements.expected ⟨.established, .negated⟩ = .negated ∧
    art324ScenicSiteElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] def art324ScenicSiteFixedTermBounds :
    LegalModel (DamagingCulturalRelicsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 324 "2"
       "处五年以下有期徒刑或者拘役，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第324条第2款五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第324条第2款“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第324条第2款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art324_scenic_site_fixed_term_bounds_iff (f : DamagingCulturalRelicsFixedTermFacts) :
    art324ScenicSiteFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art324ScenicSiteFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art324_scenic_site_fixed_term_bounds_negated_iff
    (f : DamagingCulturalRelicsFixedTermFacts) :
    art324ScenicSiteFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art324ScenicSiteFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art324_scenic_site_fixed_term_bounds_edges :
    art324ScenicSiteFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art324ScenicSiteFixedTermBounds.expected ⟨6⟩ = .established ∧
    art324ScenicSiteFixedTermBounds.expected ⟨60⟩ = .established ∧
    art324ScenicSiteFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 五、第324条第3款：过失损毁文物罪的构成要件与有期徒刑幅度 -/

@[legal_model] structure NegligentDamagingRelicsFacts where
  /-- 过失损毁国家保护的珍贵文物或者被确定为全国重点文物保护单位、省级文物保护单位的文物。 -/
  negligentlyDamagesCulturalRelic : FactStatus
  /-- 造成严重后果。 -/
  causesSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art324NegligentDamagingElements :
    LegalModel (NegligentDamagingRelicsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 324 "3"
       "过失损毁国家保护的珍贵文物或者被确定为全国重点文物保护单位、省级文物保护单位的文物，造成严重后果的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "过失损毁国家保护的珍贵文物或者被确定为全国重点文物保护单位、省级文物保护单位的文物，造成严重后果的，第324条第3款过失损毁文物罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第324条第3款的构成要件：过失损毁国家保护的珍贵文物或者被确定为全国重点文物保护单位、省级文物保护单位的文物 ∧ 造成严重后果；“过失损毁”“造成严重后果”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否过失损毁国家保护的珍贵文物或者被确定为全国重点文物保护单位、省级文物保护单位的文物，是否造成严重后果。"] },
   fun f => f.negligentlyDamagesCulturalRelic.and f.causesSeriousConsequences⟩

theorem art324_negligent_damaging_elements_iff (f : NegligentDamagingRelicsFacts) :
    art324NegligentDamagingElements.expected f = .established ↔
      f.negligentlyDamagesCulturalRelic = .established ∧
        f.causesSeriousConsequences = .established := by
  unfold art324NegligentDamagingElements
  simp only [FactStatus.and_eq_established_iff]

theorem art324_negligent_damaging_elements_negated_iff (f : NegligentDamagingRelicsFacts) :
    art324NegligentDamagingElements.expected f = .negated ↔
      f.negligentlyDamagesCulturalRelic = .negated ∨
        f.causesSeriousConsequences = .negated := by
  unfold art324NegligentDamagingElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art324_negligent_damaging_elements_edges :
    art324NegligentDamagingElements.expected ⟨.established, .established⟩ = .established ∧
    art324NegligentDamagingElements.expected ⟨.negated, .established⟩ = .negated ∧
    art324NegligentDamagingElements.expected ⟨.established, .negated⟩ = .negated ∧
    art324NegligentDamagingElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] def art324NegligentDamagingFixedTermBounds :
    LegalModel (DamagingCulturalRelicsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 324 "3"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第324条第3款三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第324条第3款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第324条第3款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art324_negligent_damaging_fixed_term_bounds_iff
    (f : DamagingCulturalRelicsFixedTermFacts) :
    art324NegligentDamagingFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art324NegligentDamagingFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art324_negligent_damaging_fixed_term_bounds_negated_iff
    (f : DamagingCulturalRelicsFixedTermFacts) :
    art324NegligentDamagingFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art324NegligentDamagingFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art324_negligent_damaging_fixed_term_bounds_edges :
    art324NegligentDamagingFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art324NegligentDamagingFixedTermBounds.expected ⟨6⟩ = .established ∧
    art324NegligentDamagingFixedTermBounds.expected ⟨36⟩ = .established ∧
    art324NegligentDamagingFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art324DamagingCulturalRelicsElements.reading.source.provision.article.base,
        art324DamagingCulturalRelicsElements.reading.source.provision.paragraph),
      (art324PenaltyTiers.reading.source.provision.article.base,
        art324PenaltyTiers.reading.source.provision.paragraph),
      (art324BasicFixedTermBounds.reading.source.provision.article.base,
        art324BasicFixedTermBounds.reading.source.provision.paragraph),
      (art324AggravatedFixedTermBounds.reading.source.provision.article.base,
        art324AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art324ScenicSiteElements.reading.source.provision.article.base,
        art324ScenicSiteElements.reading.source.provision.paragraph),
      (art324ScenicSiteFixedTermBounds.reading.source.provision.article.base,
        art324ScenicSiteFixedTermBounds.reading.source.provision.paragraph),
      (art324NegligentDamagingElements.reading.source.provision.article.base,
        art324NegligentDamagingElements.reading.source.provision.paragraph),
      (art324NegligentDamagingFixedTermBounds.reading.source.provision.article.base,
        art324NegligentDamagingFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(324, "1"), (324, "1"), (324, "1"), (324, "1"), (324, "2"), (324, "2"), (324, "3"), (324, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art324BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art324AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art324ScenicSiteFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art324NegligentDamagingFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalDamagingCulturalRelics
