import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百零八条：打击报复证人罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
对证人进行打击报复的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度」核验第308条：
构成要件为“证人 ∧ 对证人进行打击报复”；
两档法定刑为三年以下（基本档）与三年以上七年以下（情节严重的加重档），互斥；
有期徒刑月数依第45条与第99条核定（6–36 / 36–84）；拘役不在本模型。

本模块不认定立法缺陷。“证人”“打击报复”“情节严重”的认定、自首立功、数罪并罚
与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalRetaliatingAgainstWitness

open CnLaw CnLaw.Organization

/-! ## 一、第308条：打击报复证人罪的构成要件 -/

@[legal_model] structure RetaliatingAgainstWitnessFacts where
  /-- 证人。 -/
  isWitness : FactStatus
  /-- 对证人进行打击报复。 -/
  retaliatesAgainstWitness : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art308RetaliatingAgainstWitnessElements :
    LegalModel (RetaliatingAgainstWitnessFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 308 "1"
       "对证人进行打击报复的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "对证人进行打击报复的，第308条打击报复证人罪的构成要件成立；对象非证人或未进行打击报复的不成立。"
     scopeNote := "只核第308条的构成要件：证人与对证人进行打击报复二者并存时成立；“证人”的范围与“打击报复”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为证人，是否对证人进行打击报复。"] },
   fun f => f.isWitness.and f.retaliatesAgainstWitness⟩

theorem art308_retaliating_against_witness_elements_iff (f : RetaliatingAgainstWitnessFacts) :
    art308RetaliatingAgainstWitnessElements.expected f = .established ↔
      f.isWitness = .established ∧ f.retaliatesAgainstWitness = .established := by
  unfold art308RetaliatingAgainstWitnessElements
  simp only [FactStatus.and_eq_established_iff]

theorem art308_retaliating_against_witness_elements_negated_iff (f : RetaliatingAgainstWitnessFacts) :
    art308RetaliatingAgainstWitnessElements.expected f = .negated ↔
      f.isWitness = .negated ∨ f.retaliatesAgainstWitness = .negated := by
  unfold art308RetaliatingAgainstWitnessElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art308_retaliating_against_witness_elements_edges :
    art308RetaliatingAgainstWitnessElements.expected ⟨.established, .established⟩ = .established ∧
    art308RetaliatingAgainstWitnessElements.expected ⟨.negated, .established⟩ = .negated ∧
    art308RetaliatingAgainstWitnessElements.expected ⟨.established, .negated⟩ = .negated ∧
    art308RetaliatingAgainstWitnessElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第308条：两档法定刑 -/

@[legal_model] structure RetaliatingAgainstWitnessPenaltyFacts where
  /-- 第308条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第308条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art308PenaltyTiers :
    LegalModel (RetaliatingAgainstWitnessPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 308 "1"
       "处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节不严重的，处三年以下有期徒刑或者拘役；构成要件成立且情节严重的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第308条的两档法定刑选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["打击报复证人罪的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art308_penalty_tiers_iff (f : RetaliatingAgainstWitnessPenaltyFacts) :
    ((art308PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art308PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art308PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art308_penalty_tiers_negated_iff (f : RetaliatingAgainstWitnessPenaltyFacts) :
    ((art308PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art308PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art308PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art308_penalty_tiers_exclusive (f : RetaliatingAgainstWitnessPenaltyFacts) :
    ¬ ((art308PenaltyTiers.expected f).1 = .established ∧
        (art308PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art308_penalty_tiers_edges :
    (art308PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art308PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art308PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art308PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art308PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art308PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art308PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art308PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第308条有期徒刑幅度：三年以下 6–36 月、三年以上七年以下 36–84 月（第45条、第99条） -/

@[legal_model] structure RetaliatingAgainstWitnessFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art308BasicFixedTermBounds :
    LegalModel (RetaliatingAgainstWitnessFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 308 "1"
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
     conclusion := "第308条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第308条基本档有期徒刑的闭区间与第45条总则幅度；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art308_basic_fixed_term_bounds_iff (f : RetaliatingAgainstWitnessFixedTermFacts) :
    art308BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art308BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art308_basic_fixed_term_bounds_negated_iff (f : RetaliatingAgainstWitnessFixedTermFacts) :
    art308BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art308BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art308_basic_fixed_term_bounds_edges :
    art308BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art308BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art308BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art308BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art308AggravatedFixedTermBounds :
    LegalModel (RetaliatingAgainstWitnessFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 308 "1"
       "情节严重的，处三年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上七年以下为闭区间 36 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第308条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第308条加重档有期徒刑的闭区间与第45条总则幅度；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art308_aggravated_fixed_term_bounds_iff (f : RetaliatingAgainstWitnessFixedTermFacts) :
    art308AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art308AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art308_aggravated_fixed_term_bounds_negated_iff (f : RetaliatingAgainstWitnessFixedTermFacts) :
    art308AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art308AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art308_aggravated_fixed_term_bounds_edges :
    art308AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art308AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art308AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art308AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art308RetaliatingAgainstWitnessElements.reading.source.provision.article.base,
        art308RetaliatingAgainstWitnessElements.reading.source.provision.paragraph),
      (art308PenaltyTiers.reading.source.provision.article.base,
        art308PenaltyTiers.reading.source.provision.paragraph),
      (art308BasicFixedTermBounds.reading.source.provision.article.base,
        art308BasicFixedTermBounds.reading.source.provision.paragraph),
      (art308AggravatedFixedTermBounds.reading.source.provision.article.base,
        art308AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) = [(308, "1"), (308, "1"), (308, "1"), (308, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art308BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art308AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalRetaliatingAgainstWitness
