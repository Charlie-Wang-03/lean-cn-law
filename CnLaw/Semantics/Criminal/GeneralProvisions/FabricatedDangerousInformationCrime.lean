import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百九十一条之一：投放虚假危险物质罪、编造、故意传播虚假恐怖信息罪、编造、故意传播虚假信息罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第1款：投放虚假的爆炸性、毒害性、放射性、传染病病原体等物质，或者编造爆炸威胁、生化威胁、
放射威胁等恐怖信息，或者明知是编造的恐怖信息而故意传播，严重扰乱社会秩序的，处五年以下有期徒刑、
拘役或者管制；造成严重后果的，处五年以上有期徒刑。
第2款：编造虚假的险情、疫情、灾情、警情，在信息网络或者其他媒体上传播，或者明知是上述虚假信息，
故意在信息网络或者其他媒体上传播，严重扰乱社会秩序的，处三年以下有期徒刑、拘役或者管制；
造成严重后果的，处三年以上七年以下有期徒刑。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款有期徒刑幅度；第2款构成要件 → 第2款两档法定刑 →
第2款有期徒刑幅度」核验第291条之一。有期徒刑月数依第45条与第99条核定
（第1款 6–60 / 60–180 个月；第2款 6–36 / 36–84 个月）；拘役、管制不在本模型。

本模块不认定立法缺陷。“虚假的爆炸性、毒害性、放射性、传染病病原体等物质”“爆炸威胁、生化威胁、
放射威胁等恐怖信息”“故意传播”“严重扰乱社会秩序”“虚假的险情、疫情、灾情、警情”“在信息网络
或者其他媒体上传播”“故意”“造成严重后果”的认定、与第291条、第293条等罪的竞合关系、自首立功、
数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFabricatedDangerousInformation

open CnLaw CnLaw.Organization

/-! ## 一、第291条之一第1款：投放虚假危险物质罪、编造、故意传播虚假恐怖信息罪的构成要件 -/

@[legal_model] structure ParagraphOneElementFacts where
  /-- 投放虚假的爆炸性、毒害性、放射性、传染病病原体等物质。 -/
  placesFalseDangerousSubstance : FactStatus
  /-- 编造爆炸威胁、生化威胁、放射威胁等恐怖信息。 -/
  fabricatesTerroristInformation : FactStatus
  /-- 明知是编造的恐怖信息而故意传播。 -/
  knowinglyDisseminatesFabricatedTerroristInformation : FactStatus
  /-- 严重扰乱社会秩序。 -/
  seriouslyDisruptsSocialOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art291_1ParagraphOneElements :
    LegalModel (ParagraphOneElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 291 1) "1"
       "投放虚假的爆炸性、毒害性、放射性、传染病病原体等物质，或者编造爆炸威胁、生化威胁、放射威胁等恐怖信息，或者明知是编造的恐怖信息而故意传播，严重扰乱社会秩序的，处五年以下有期徒刑、拘役或者管制；造成严重后果的，处五年以上有期徒刑。"
     methods := [.literal]
     conclusion := "投放虚假的爆炸性、毒害性、放射性、传染病病原体等物质，或者编造爆炸威胁、生化威胁、放射威胁等恐怖信息，或者明知是编造的恐怖信息而故意传播，严重扰乱社会秩序的，第291条之一第1款的构成要件成立；三行为皆不成立或者未严重扰乱社会秩序的不成立。"
     scopeNote := "只核第291条之一第1款的构成要件：（投放虚假的爆炸性、毒害性、放射性、传染病病原体等物质 ∨ 编造爆炸威胁、生化威胁、放射威胁等恐怖信息 ∨ 明知是编造的恐怖信息而故意传播）∧ 严重扰乱社会秩序；两处“等”为开放列举，本模型不将其收窄；“故意传播”“严重扰乱社会秩序”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否投放虚假的爆炸性、毒害性、放射性、传染病病原体等物质，是否编造爆炸威胁、生化威胁、放射威胁等恐怖信息，是否明知是编造的恐怖信息而故意传播，是否严重扰乱社会秩序。"] },
   fun f =>
     ((f.placesFalseDangerousSubstance.or f.fabricatesTerroristInformation).or
       f.knowinglyDisseminatesFabricatedTerroristInformation).and
       f.seriouslyDisruptsSocialOrder⟩

theorem art291_1_paragraph_one_elements_iff (f : ParagraphOneElementFacts) :
    art291_1ParagraphOneElements.expected f = .established ↔
      (f.placesFalseDangerousSubstance = .established ∨
        f.fabricatesTerroristInformation = .established ∨
        f.knowinglyDisseminatesFabricatedTerroristInformation = .established) ∧
        f.seriouslyDisruptsSocialOrder = .established := by
  unfold art291_1ParagraphOneElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art291_1_paragraph_one_elements_negated_iff (f : ParagraphOneElementFacts) :
    art291_1ParagraphOneElements.expected f = .negated ↔
      (f.placesFalseDangerousSubstance = .negated ∧
        f.fabricatesTerroristInformation = .negated ∧
        f.knowinglyDisseminatesFabricatedTerroristInformation = .negated) ∨
        f.seriouslyDisruptsSocialOrder = .negated := by
  unfold art291_1ParagraphOneElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art291_1_paragraph_one_elements_edges :
    art291_1ParagraphOneElements.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art291_1ParagraphOneElements.expected ⟨.negated, .established, .negated, .established⟩ = .established ∧
    art291_1ParagraphOneElements.expected ⟨.negated, .negated, .established, .established⟩ = .established ∧
    art291_1ParagraphOneElements.expected ⟨.negated, .negated, .negated, .established⟩ = .negated ∧
    art291_1ParagraphOneElements.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art291_1ParagraphOneElements.expected ⟨.established, .negated, .negated, .undetermined⟩ = .undetermined ∧
    art291_1ParagraphOneElements.expected ⟨.undetermined, .established, .negated, .established⟩ = .established ∧
    art291_1ParagraphOneElements.expected ⟨.undetermined, .negated, .negated, .established⟩ = .undetermined := by
  decide

/-! ## 二、第291条之一第1款：两档法定刑 -/

@[legal_model] structure ParagraphOnePenaltyFacts where
  /-- 第1款构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 造成严重后果。 -/
  causesSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第291条之一第1款两档法定刑分量：第一分量为“五年以下有期徒刑、拘役或者管制”基本档，
第二分量为“五年以上有期徒刑”加重档。 -/
@[legal_model] def art291_1ParagraphOnePenaltyTiers :
    LegalModel (ParagraphOnePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 291 1) "1"
       "处五年以下有期徒刑、拘役或者管制；造成严重后果的，处五年以上有期徒刑"
     methods := [.literal, .systematic]
     conclusion := "第291条之一第1款构成要件成立且未造成严重后果的，处五年以下有期徒刑、拘役或者管制；构成要件成立且造成严重后果的，处五年以上有期徒刑。"
     scopeNote := "只核第291条之一第1款的两档法定刑选择；“造成严重后果”的认定与拘役、管制不在本模型。"
     externalFacts := ["第291条之一第1款的构成要件是否成立，是否造成严重后果。"] },
   fun f =>
     (f.elementsEstablished.and f.causesSeriousConsequences.not,
      f.elementsEstablished.and f.causesSeriousConsequences)⟩

theorem art291_1_paragraph_one_penalty_tiers_iff (f : ParagraphOnePenaltyFacts) :
    ((art291_1ParagraphOnePenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.causesSeriousConsequences = .negated) ∧
    ((art291_1ParagraphOnePenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.causesSeriousConsequences = .established) := by
  unfold art291_1ParagraphOnePenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art291_1_paragraph_one_penalty_tiers_negated_iff (f : ParagraphOnePenaltyFacts) :
    ((art291_1ParagraphOnePenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesSeriousConsequences = .established) ∧
    ((art291_1ParagraphOnePenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesSeriousConsequences = .negated) := by
  unfold art291_1ParagraphOnePenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art291_1_paragraph_one_penalty_tiers_exclusive (f : ParagraphOnePenaltyFacts) :
    ¬ ((art291_1ParagraphOnePenaltyTiers.expected f).1 = .established ∧
        (art291_1ParagraphOnePenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art291_1_paragraph_one_penalty_tiers_edges :
    (art291_1ParagraphOnePenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art291_1ParagraphOnePenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art291_1ParagraphOnePenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art291_1ParagraphOnePenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art291_1ParagraphOnePenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art291_1ParagraphOnePenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art291_1ParagraphOnePenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art291_1ParagraphOnePenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第291条之一第1款有期徒刑幅度：五年以下 6–60 月、五年以上 60–180 月（第45条、第99条） -/

@[legal_model] structure FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art291_1ParagraphOneBasicFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 291 1) "1"
       "处五年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第291条之一第1款基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第291条之一第1款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第291条之一第1款基本档有期徒刑的闭区间与第45条总则幅度；拘役、管制等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art291_1_paragraph_one_basic_fixed_term_bounds_iff (f : FixedTermFacts) :
    art291_1ParagraphOneBasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art291_1ParagraphOneBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art291_1_paragraph_one_basic_fixed_term_bounds_negated_iff (f : FixedTermFacts) :
    art291_1ParagraphOneBasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art291_1ParagraphOneBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art291_1_paragraph_one_basic_fixed_term_bounds_edges :
    art291_1ParagraphOneBasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art291_1ParagraphOneBasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art291_1ParagraphOneBasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art291_1ParagraphOneBasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art291_1ParagraphOneAggravatedFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 291 1) "1"
       "造成严重后果的，处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第291条之一第1款加重档“五年以上”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上以60个月为下限并包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第291条之一第1款加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（第45条十五年上限、第99条“以上”包括本数）。"
     scopeNote := "只核第291条之一第1款加重档有期徒刑的下限与第45条上限；减轻处罚、数罪并罚及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art291_1_paragraph_one_aggravated_fixed_term_bounds_iff (f : FixedTermFacts) :
    art291_1ParagraphOneAggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art291_1ParagraphOneAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art291_1_paragraph_one_aggravated_fixed_term_bounds_negated_iff (f : FixedTermFacts) :
    art291_1ParagraphOneAggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art291_1ParagraphOneAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art291_1_paragraph_one_aggravated_fixed_term_bounds_edges :
    art291_1ParagraphOneAggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art291_1ParagraphOneAggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art291_1ParagraphOneAggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art291_1ParagraphOneAggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第291条之一第2款：编造、故意传播虚假信息罪的构成要件 -/

@[legal_model] structure ParagraphTwoElementFacts where
  /-- 编造虚假的险情、疫情、灾情、警情。 -/
  fabricatesFalseDangerEpidemicDisasterPoliceInfo : FactStatus
  /-- 在信息网络或者其他媒体上传播。 -/
  disseminatesOnInformationNetworkOrOtherMedia : FactStatus
  /-- 明知是上述虚假信息。 -/
  knowsInformationIsFalse : FactStatus
  /-- 严重扰乱社会秩序。 -/
  seriouslyDisruptsSocialOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art291_1ParagraphTwoElements :
    LegalModel (ParagraphTwoElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 291 1) "2"
       "编造虚假的险情、疫情、灾情、警情，在信息网络或者其他媒体上传播，或者明知是上述虚假信息，故意在信息网络或者其他媒体上传播，严重扰乱社会秩序的，处三年以下有期徒刑、拘役或者管制；造成严重后果的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "（编造虚假的险情、疫情、灾情、警情 ∧ 在信息网络或者其他媒体上传播）或者（明知是上述虚假信息 ∧ 在信息网络或者其他媒体上传播），严重扰乱社会秩序的，第291条之一第2款的构成要件成立；两支皆不成立或者未严重扰乱社会秩序的不成立。"
     scopeNote := "只核第291条之一第2款的构成要件：（编造虚假的险情、疫情、灾情、警情 ∧ 在信息网络或者其他媒体上传播）∨（明知是上述虚假信息 ∧ 在信息网络或者其他媒体上传播），并与严重扰乱社会秩序合取；“虚假的险情、疫情、灾情、警情”“在信息网络或者其他媒体上传播”“故意”“严重扰乱社会秩序”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否编造虚假的险情、疫情、灾情、警情，是否在信息网络或者其他媒体上传播，是否明知是上述虚假信息，是否严重扰乱社会秩序。"] },
   fun f =>
     (((f.fabricatesFalseDangerEpidemicDisasterPoliceInfo.and
        f.disseminatesOnInformationNetworkOrOtherMedia).or
        (f.knowsInformationIsFalse.and
          f.disseminatesOnInformationNetworkOrOtherMedia)).and
        f.seriouslyDisruptsSocialOrder)⟩

theorem art291_1_paragraph_two_elements_iff (f : ParagraphTwoElementFacts) :
    art291_1ParagraphTwoElements.expected f = .established ↔
      ((f.fabricatesFalseDangerEpidemicDisasterPoliceInfo = .established ∧
          f.disseminatesOnInformationNetworkOrOtherMedia = .established) ∨
        (f.knowsInformationIsFalse = .established ∧
          f.disseminatesOnInformationNetworkOrOtherMedia = .established)) ∧
        f.seriouslyDisruptsSocialOrder = .established := by
  unfold art291_1ParagraphTwoElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art291_1_paragraph_two_elements_negated_iff (f : ParagraphTwoElementFacts) :
    art291_1ParagraphTwoElements.expected f = .negated ↔
      ((f.fabricatesFalseDangerEpidemicDisasterPoliceInfo = .negated ∨
          f.disseminatesOnInformationNetworkOrOtherMedia = .negated) ∧
        (f.knowsInformationIsFalse = .negated ∨
          f.disseminatesOnInformationNetworkOrOtherMedia = .negated)) ∨
        f.seriouslyDisruptsSocialOrder = .negated := by
  unfold art291_1ParagraphTwoElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art291_1_paragraph_two_elements_edges :
    art291_1ParagraphTwoElements.expected ⟨.established, .established, .negated, .established⟩ = .established ∧
    art291_1ParagraphTwoElements.expected ⟨.negated, .established, .established, .established⟩ = .established ∧
    art291_1ParagraphTwoElements.expected ⟨.negated, .negated, .negated, .established⟩ = .negated ∧
    art291_1ParagraphTwoElements.expected ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art291_1ParagraphTwoElements.expected ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    art291_1ParagraphTwoElements.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art291_1ParagraphTwoElements.expected ⟨.established, .established, .negated, .undetermined⟩ = .undetermined ∧
    art291_1ParagraphTwoElements.expected ⟨.undetermined, .established, .negated, .established⟩ = .undetermined ∧
    art291_1ParagraphTwoElements.expected ⟨.established, .undetermined, .negated, .established⟩ = .undetermined ∧
    art291_1ParagraphTwoElements.expected ⟨.established, .established, .undetermined, .established⟩ = .established := by
  decide

/-! ## 五、第291条之一第2款：两档法定刑 -/

@[legal_model] structure ParagraphTwoPenaltyFacts where
  /-- 第2款构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 造成严重后果。 -/
  causesSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第291条之一第2款两档法定刑分量：第一分量为“三年以下有期徒刑、拘役或者管制”基本档，
第二分量为“三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art291_1ParagraphTwoPenaltyTiers :
    LegalModel (ParagraphTwoPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 291 1) "2"
       "处三年以下有期徒刑、拘役或者管制；造成严重后果的，处三年以上七年以下有期徒刑"
     methods := [.literal, .systematic]
     conclusion := "第291条之一第2款构成要件成立且未造成严重后果的，处三年以下有期徒刑、拘役或者管制；构成要件成立且造成严重后果的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第291条之一第2款的两档法定刑选择；“造成严重后果”的认定与拘役、管制不在本模型。"
     externalFacts := ["第291条之一第2款的构成要件是否成立，是否造成严重后果。"] },
   fun f =>
     (f.elementsEstablished.and f.causesSeriousConsequences.not,
      f.elementsEstablished.and f.causesSeriousConsequences)⟩

theorem art291_1_paragraph_two_penalty_tiers_iff (f : ParagraphTwoPenaltyFacts) :
    ((art291_1ParagraphTwoPenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.causesSeriousConsequences = .negated) ∧
    ((art291_1ParagraphTwoPenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.causesSeriousConsequences = .established) := by
  unfold art291_1ParagraphTwoPenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art291_1_paragraph_two_penalty_tiers_negated_iff (f : ParagraphTwoPenaltyFacts) :
    ((art291_1ParagraphTwoPenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesSeriousConsequences = .established) ∧
    ((art291_1ParagraphTwoPenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesSeriousConsequences = .negated) := by
  unfold art291_1ParagraphTwoPenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art291_1_paragraph_two_penalty_tiers_exclusive (f : ParagraphTwoPenaltyFacts) :
    ¬ ((art291_1ParagraphTwoPenaltyTiers.expected f).1 = .established ∧
        (art291_1ParagraphTwoPenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art291_1_paragraph_two_penalty_tiers_edges :
    (art291_1ParagraphTwoPenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art291_1ParagraphTwoPenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art291_1ParagraphTwoPenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art291_1ParagraphTwoPenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art291_1ParagraphTwoPenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art291_1ParagraphTwoPenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art291_1ParagraphTwoPenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art291_1ParagraphTwoPenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 六、第291条之一第2款有期徒刑幅度：三年以下 6–36 月、三年以上七年以下 36–84 月（第45条、第99条） -/

@[legal_model] def art291_1ParagraphTwoBasicFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 291 1) "2"
       "处三年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第291条之一第2款基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第291条之一第2款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第291条之一第2款基本档有期徒刑的闭区间与第45条总则幅度；拘役、管制等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art291_1_paragraph_two_basic_fixed_term_bounds_iff (f : FixedTermFacts) :
    art291_1ParagraphTwoBasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art291_1ParagraphTwoBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art291_1_paragraph_two_basic_fixed_term_bounds_negated_iff (f : FixedTermFacts) :
    art291_1ParagraphTwoBasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art291_1ParagraphTwoBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art291_1_paragraph_two_basic_fixed_term_bounds_edges :
    art291_1ParagraphTwoBasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art291_1ParagraphTwoBasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art291_1ParagraphTwoBasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art291_1ParagraphTwoBasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art291_1ParagraphTwoAggravatedFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 291 1) "2"
       "造成严重后果的，处三年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第291条之一第2款加重档“三年以上七年以下”的闭区间为36至84个月。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上七年以下为36至84个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第291条之一第2款加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（第99条“以上”“以下”包括本数）。"
     scopeNote := "只核第291条之一第2款加重档有期徒刑的闭区间；减轻处罚、数罪并罚及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art291_1_paragraph_two_aggravated_fixed_term_bounds_iff (f : FixedTermFacts) :
    art291_1ParagraphTwoAggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art291_1ParagraphTwoAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art291_1_paragraph_two_aggravated_fixed_term_bounds_negated_iff (f : FixedTermFacts) :
    art291_1ParagraphTwoAggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art291_1ParagraphTwoAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art291_1_paragraph_two_aggravated_fixed_term_bounds_edges :
    art291_1ParagraphTwoAggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art291_1ParagraphTwoAggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art291_1ParagraphTwoAggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art291_1ParagraphTwoAggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art291_1ParagraphOneElements.reading.source.provision.article,
        art291_1ParagraphOneElements.reading.source.provision.paragraph),
      (art291_1ParagraphOnePenaltyTiers.reading.source.provision.article,
        art291_1ParagraphOnePenaltyTiers.reading.source.provision.paragraph),
      (art291_1ParagraphOneBasicFixedTermBounds.reading.source.provision.article,
        art291_1ParagraphOneBasicFixedTermBounds.reading.source.provision.paragraph),
      (art291_1ParagraphOneAggravatedFixedTermBounds.reading.source.provision.article,
        art291_1ParagraphOneAggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art291_1ParagraphTwoElements.reading.source.provision.article,
        art291_1ParagraphTwoElements.reading.source.provision.paragraph),
      (art291_1ParagraphTwoPenaltyTiers.reading.source.provision.article,
        art291_1ParagraphTwoPenaltyTiers.reading.source.provision.paragraph),
      (art291_1ParagraphTwoBasicFixedTermBounds.reading.source.provision.article,
        art291_1ParagraphTwoBasicFixedTermBounds.reading.source.provision.paragraph),
      (art291_1ParagraphTwoAggravatedFixedTermBounds.reading.source.provision.article,
        art291_1ParagraphTwoAggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 291 1 : ArticleId), "1"), ((.inserted 291 1 : ArticleId), "1"),
       ((.inserted 291 1 : ArticleId), "1"), ((.inserted 291 1 : ArticleId), "1"),
       ((.inserted 291 1 : ArticleId), "2"), ((.inserted 291 1 : ArticleId), "2"),
       ((.inserted 291 1 : ArticleId), "2"), ((.inserted 291 1 : ArticleId), "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art291_1ParagraphOneBasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art291_1ParagraphOneAggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art291_1ParagraphTwoBasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art291_1ParagraphTwoAggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalFabricatedDangerousInformation
