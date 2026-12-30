import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百二十条之三、之五、之六：宣扬恐怖主义、极端主义犯罪，强制穿戴宣扬恐怖主义、极端主义服饰、标志罪，非法持有宣扬恐怖主义、极端主义物品罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二章：
- 第一百二十条之三：以制作、散发宣扬恐怖主义、极端主义的图书、音频视频资料或者其他物品，
  或者通过讲授、发布信息等方式宣扬恐怖主义、极端主义的，或者煽动实施恐怖活动的，
  处五年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产。
- 第一百二十条之五：以暴力、胁迫等方式强制他人在公共场所穿着、佩戴宣扬恐怖主义、极端主义服饰、标志的，
  处三年以下有期徒刑、拘役或者管制，并处罚金。
- 第一百二十条之六：明知是宣扬恐怖主义、极端主义的图书、音频视频资料或者其他物品而非法持有，
  情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金。

本模块按「构成要件 → 两档法定刑（限于第120条之三） → 有期徒刑幅度」核验三条：
第120条之三为三种行为择一（制作散发宣扬物品 ∨ 讲授发布宣扬 ∨ 煽动实施恐怖活动）＋情节严重两档；
第120条之五四要件并存（暴力胁迫等方式强制他人 ∧ 在公共场所 ∧ 穿着佩戴宣扬服饰标志）；
第120条之六三要件并存（明知宣扬物品 ∧ 非法持有 ∧ 情节严重）。
有期徒刑月数依第45条与第99条核定（五年以下 6–60、五年以上 60–180、三年以下 6–36），
拘役、管制与剥夺政治权利等不在本模型。

本模块不认定立法缺陷。“恐怖主义、极端主义”“宣扬”“煽动”“公共场所”“服饰、标志”“明知”
“情节严重”的认定，与第120条（组织、领导、参加恐怖组织罪）等罪的竞合、自首立功、数罪并罚、
附加刑与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalTerrorismAdvocacyOffences

open CnLaw CnLaw.Organization

/-! ## 一、第120条之三：宣扬恐怖主义、极端主义、煽动实施恐怖活动罪的构成要件 -/

@[legal_model] structure TerrorismAdvocacyElementFacts where
  /-- 以制作、散发宣扬恐怖主义、极端主义的图书、音频视频资料或者其他物品。 -/
  makesOrDistributesAdvocacyItems : FactStatus
  /-- 通过讲授、发布信息等方式宣扬恐怖主义、极端主义。 -/
  advocatesByTeachingOrPublishing : FactStatus
  /-- 煽动实施恐怖活动。 -/
  incitesTerroristActivity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art120_3TerrorismAdvocacyElements :
    LegalModel (TerrorismAdvocacyElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 3) "1"
       "以制作、散发宣扬恐怖主义、极端主义的图书、音频视频资料或者其他物品，或者通过讲授、发布信息等方式宣扬恐怖主义、极端主义的，或者煽动实施恐怖活动的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产。"
     methods := [.literal]
     conclusion := "以制作、散发宣扬恐怖主义、极端主义的物品，或者通过讲授、发布信息等方式宣扬恐怖主义、极端主义，或者煽动实施恐怖活动，三种行为之一的，第120条之三的构成要件成立；三者均不成立的不成立。"
     scopeNote := "只核第120条之三前段的三种行为择一：制作散发宣扬物品、讲授发布宣扬、煽动实施恐怖活动；“恐怖主义、极端主义”“宣扬”“煽动”“音频视频资料等其他物品”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否制作、散发宣扬恐怖主义、极端主义的物品，是否通过讲授、发布信息等方式宣扬恐怖主义、极端主义，是否煽动实施恐怖活动。"] },
   fun f =>
     (f.makesOrDistributesAdvocacyItems.or f.advocatesByTeachingOrPublishing).or f.incitesTerroristActivity⟩

theorem art120_3_terrorism_advocacy_elements_iff (f : TerrorismAdvocacyElementFacts) :
    art120_3TerrorismAdvocacyElements.expected f = .established ↔
      f.makesOrDistributesAdvocacyItems = .established ∨
        f.advocatesByTeachingOrPublishing = .established ∨
          f.incitesTerroristActivity = .established := by
  unfold art120_3TerrorismAdvocacyElements
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art120_3_terrorism_advocacy_elements_negated_iff (f : TerrorismAdvocacyElementFacts) :
    art120_3TerrorismAdvocacyElements.expected f = .negated ↔
      f.makesOrDistributesAdvocacyItems = .negated ∧
        f.advocatesByTeachingOrPublishing = .negated ∧
          f.incitesTerroristActivity = .negated := by
  unfold art120_3TerrorismAdvocacyElements
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art120_3_terrorism_advocacy_elements_edges :
    art120_3TerrorismAdvocacyElements.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art120_3TerrorismAdvocacyElements.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art120_3TerrorismAdvocacyElements.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art120_3TerrorismAdvocacyElements.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art120_3TerrorismAdvocacyElements.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第120条之三：两档法定刑 -/

@[legal_model] structure TerrorismAdvocacyPenaltyFacts where
  /-- 第120条之三的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第120条之三两档法定刑分量：第一分量为“五年以下有期徒刑、拘役、管制或者剥夺政治权利”基本档，
第二分量为“五年以上有期徒刑”加重档。 -/
@[legal_model] def art120_3PenaltyTiers :
    LegalModel (TerrorismAdvocacyPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 3) "1"
       "处五年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节不严重的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且情节严重的，处五年以上有期徒刑。"
     scopeNote := "只核第120条之三两档法定刑选择；“情节严重”的认定与附加刑（罚金、剥夺政治权利、没收财产）不在本模型。"
     externalFacts := ["宣扬恐怖主义、极端主义的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art120_3_penalty_tiers_iff (f : TerrorismAdvocacyPenaltyFacts) :
    ((art120_3PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art120_3PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art120_3PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art120_3_penalty_tiers_negated_iff (f : TerrorismAdvocacyPenaltyFacts) :
    ((art120_3PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art120_3PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art120_3PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art120_3_penalty_tiers_exclusive (f : TerrorismAdvocacyPenaltyFacts) :
    ¬ ((art120_3PenaltyTiers.expected f).1 = .established ∧
        (art120_3PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art120_3_penalty_tiers_edges :
    (art120_3PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art120_3PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art120_3PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art120_3PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art120_3PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art120_3PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art120_3PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art120_3PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第120条之五：强制穿戴宣扬恐怖主义、极端主义服饰、标志罪的构成要件 -/

@[legal_model] structure ForcedWearingElementFacts where
  /-- 以暴力、胁迫等方式强制他人。 -/
  coercesOthersByViolenceOrCoercion : FactStatus
  /-- 在公共场所。 -/
  inPublicPlace : FactStatus
  /-- 穿着、佩戴宣扬恐怖主义、极端主义服饰、标志。 -/
  wearsAdvocacyClothingOrSymbol : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art120_5ForcedWearingElements :
    LegalModel (ForcedWearingElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 5) "1"
       "以暴力、胁迫等方式强制他人在公共场所穿着、佩戴宣扬恐怖主义、极端主义服饰、标志的，处三年以下有期徒刑、拘役或者管制，并处罚金。"
     methods := [.literal]
     conclusion := "以暴力、胁迫等方式强制他人在公共场所穿着、佩戴宣扬恐怖主义、极端主义服饰、标志的，第120条之五强制穿戴宣扬恐怖主义、极端主义服饰、标志罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第120条之五的构成要件：以暴力、胁迫等方式强制他人、在公共场所、穿着佩戴宣扬恐怖主义、极端主义服饰标志三者并存时成立；“暴力、胁迫等方式”的范围、公共场所与服饰标志的认定由外部事实或有权解释核定；并处罚金不在本模型。"
     externalFacts := ["是否以暴力、胁迫等方式强制他人，是否在公共场所，是否穿着、佩戴宣扬恐怖主义、极端主义的服饰、标志。"] },
   fun f => (f.coercesOthersByViolenceOrCoercion.and f.inPublicPlace).and f.wearsAdvocacyClothingOrSymbol⟩

theorem art120_5_forced_wearing_elements_iff (f : ForcedWearingElementFacts) :
    art120_5ForcedWearingElements.expected f = .established ↔
      f.coercesOthersByViolenceOrCoercion = .established ∧
        f.inPublicPlace = .established ∧
          f.wearsAdvocacyClothingOrSymbol = .established := by
  unfold art120_5ForcedWearingElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art120_5_forced_wearing_elements_negated_iff (f : ForcedWearingElementFacts) :
    art120_5ForcedWearingElements.expected f = .negated ↔
      f.coercesOthersByViolenceOrCoercion = .negated ∨
        f.inPublicPlace = .negated ∨
          f.wearsAdvocacyClothingOrSymbol = .negated := by
  unfold art120_5ForcedWearingElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art120_5_forced_wearing_elements_edges :
    art120_5ForcedWearingElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art120_5ForcedWearingElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art120_5ForcedWearingElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art120_5ForcedWearingElements.expected ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    art120_5ForcedWearingElements.expected ⟨.negated, .established, .established⟩ = .negated := by
  decide

/-! ## 四、第120条之六：非法持有宣扬恐怖主义、极端主义物品罪的构成要件 -/

@[legal_model] structure TerroristMaterialPossessionFacts where
  /-- 明知是宣扬恐怖主义、极端主义的图书、音频视频资料或者其他物品。 -/
  knowsAdvocacyMaterial : FactStatus
  /-- 非法持有。 -/
  illegallyPossesses : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art120_6TerroristMaterialPossessionElements :
    LegalModel (TerroristMaterialPossessionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 6) "1"
       "明知是宣扬恐怖主义、极端主义的图书、音频视频资料或者其他物品而非法持有，情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "明知是宣扬恐怖主义、极端主义的图书、音频视频资料或者其他物品而非法持有，情节严重的，第120条之六非法持有宣扬恐怖主义、极端主义物品罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第120条之六的构成要件：明知宣扬恐怖主义、极端主义物品、非法持有、情节严重三者并存时成立；“明知”的证明、物品范围与情节严重的标准由外部事实或有权解释核定；并处或单处罚金不在本模型。"
     externalFacts := ["是否明知是宣扬恐怖主义、极端主义的图书、音频视频资料或者其他物品，是否非法持有，是否情节严重。"] },
   fun f => (f.knowsAdvocacyMaterial.and f.illegallyPossesses).and f.seriousCircumstances⟩

theorem art120_6_terrorist_material_possession_elements_iff (f : TerroristMaterialPossessionFacts) :
    art120_6TerroristMaterialPossessionElements.expected f = .established ↔
      f.knowsAdvocacyMaterial = .established ∧
        f.illegallyPossesses = .established ∧
          f.seriousCircumstances = .established := by
  unfold art120_6TerroristMaterialPossessionElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art120_6_terrorist_material_possession_elements_negated_iff
    (f : TerroristMaterialPossessionFacts) :
    art120_6TerroristMaterialPossessionElements.expected f = .negated ↔
      f.knowsAdvocacyMaterial = .negated ∨
        f.illegallyPossesses = .negated ∨
          f.seriousCircumstances = .negated := by
  unfold art120_6TerroristMaterialPossessionElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art120_6_terrorist_material_possession_elements_edges :
    art120_6TerroristMaterialPossessionElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art120_6TerroristMaterialPossessionElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art120_6TerroristMaterialPossessionElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art120_6TerroristMaterialPossessionElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art120_6TerroristMaterialPossessionElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 五、有期徒刑幅度：五年以下 / 五年以上 / 三年以下（第45条、第99条） -/

@[legal_model] structure TerrorismOffenceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art120_3BasicFixedTermBounds :
    LegalModel (TerrorismOffenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 3) "1"
       "处五年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第120条之三基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第120条之三基本档有期徒刑的闭区间与第45条总则幅度；其他主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art120_3_basic_fixed_term_bounds_iff (f : TerrorismOffenceFixedTermFacts) :
    art120_3BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art120_3BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art120_3_basic_fixed_term_bounds_negated_iff (f : TerrorismOffenceFixedTermFacts) :
    art120_3BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art120_3BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art120_3_basic_fixed_term_bounds_edges :
    art120_3BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art120_3BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art120_3BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art120_3BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art120_3AggravatedFixedTermBounds :
    LegalModel (TerrorismOffenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 3) "1"
       "情节严重的，处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，加重档“五年以上”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上以60个月为下限并包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第120条之三加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（第45条十五年上限、第99条“以上”包括本数）。"
     scopeNote := "只核第120条之三加重档有期徒刑的下限与第45条上限；减轻处罚、数罪并罚及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art120_3_aggravated_fixed_term_bounds_iff (f : TerrorismOffenceFixedTermFacts) :
    art120_3AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art120_3AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art120_3_aggravated_fixed_term_bounds_negated_iff (f : TerrorismOffenceFixedTermFacts) :
    art120_3AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art120_3AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art120_3_aggravated_fixed_term_bounds_edges :
    art120_3AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art120_3AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art120_3AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art120_3AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

@[legal_model] def art120_5FixedTermBounds :
    LegalModel (TerrorismOffenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 5) "1"
       "处三年以下有期徒刑、拘役或者管制，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第120条之五“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制与并处罚金不在本模型。"
     scopeNote := "只核第120条之五有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art120_5_fixed_term_bounds_iff (f : TerrorismOffenceFixedTermFacts) :
    art120_5FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art120_5FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art120_5_fixed_term_bounds_negated_iff (f : TerrorismOffenceFixedTermFacts) :
    art120_5FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art120_5FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art120_5_fixed_term_bounds_edges :
    art120_5FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art120_5FixedTermBounds.expected ⟨6⟩ = .established ∧
    art120_5FixedTermBounds.expected ⟨36⟩ = .established ∧
    art120_5FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art120_6FixedTermBounds :
    LegalModel (TerrorismOffenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 6) "1"
       "处三年以下有期徒刑、拘役或者管制，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第120条之六“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制与并处或单处罚金不在本模型。"
     scopeNote := "只核第120条之六有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art120_6_fixed_term_bounds_iff (f : TerrorismOffenceFixedTermFacts) :
    art120_6FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art120_6FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art120_6_fixed_term_bounds_negated_iff (f : TerrorismOffenceFixedTermFacts) :
    art120_6FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art120_6FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art120_6_fixed_term_bounds_edges :
    art120_6FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art120_6FixedTermBounds.expected ⟨6⟩ = .established ∧
    art120_6FixedTermBounds.expected ⟨36⟩ = .established ∧
    art120_6FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art120_3TerrorismAdvocacyElements.reading.source.provision.article,
        art120_3TerrorismAdvocacyElements.reading.source.provision.paragraph),
      (art120_3PenaltyTiers.reading.source.provision.article,
        art120_3PenaltyTiers.reading.source.provision.paragraph),
      (art120_5ForcedWearingElements.reading.source.provision.article,
        art120_5ForcedWearingElements.reading.source.provision.paragraph),
      (art120_6TerroristMaterialPossessionElements.reading.source.provision.article,
        art120_6TerroristMaterialPossessionElements.reading.source.provision.paragraph),
      (art120_3BasicFixedTermBounds.reading.source.provision.article,
        art120_3BasicFixedTermBounds.reading.source.provision.paragraph),
      (art120_3AggravatedFixedTermBounds.reading.source.provision.article,
        art120_3AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art120_5FixedTermBounds.reading.source.provision.article,
        art120_5FixedTermBounds.reading.source.provision.paragraph),
      (art120_6FixedTermBounds.reading.source.provision.article,
        art120_6FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 120 3 : ArticleId), "1"), ((.inserted 120 3 : ArticleId), "1"),
       ((.inserted 120 5 : ArticleId), "1"), ((.inserted 120 6 : ArticleId), "1"),
       ((.inserted 120 3 : ArticleId), "1"), ((.inserted 120 3 : ArticleId), "1"),
       ((.inserted 120 5 : ArticleId), "1"), ((.inserted 120 6 : ArticleId), "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art120_3BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art120_3AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art120_5FixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art120_6FixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalTerrorismAdvocacyOffences
