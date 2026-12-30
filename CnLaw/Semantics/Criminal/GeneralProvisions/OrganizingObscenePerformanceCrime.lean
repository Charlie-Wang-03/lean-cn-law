import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百六十五条：组织淫秽表演罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第八节：
第三百六十五条：组织进行淫秽表演的，处三年以下有期徒刑、拘役或者管制，并处罚金；
情节严重的，处三年以上十年以下有期徒刑，并处罚金。

本模块按「构成要件 → 两档法定刑 → 基本档有期徒刑幅度 → 情节严重档有期徒刑幅度」核验第365条：
构成要件为“组织进行表演 ∧ 表演属于淫秽表演”；
两档法定刑为“三年以下有期徒刑、拘役或者管制，并处罚金”与“情节严重 → 三年以上十年以下有期徒刑，并处罚金”，互斥；
有期徒刑幅度为 6–36 个月与 36–120 个月（第45条、第99条）；
拘役、管制与罚金不在本模型。

本模块不认定立法缺陷。“组织”“进行淫秽表演”“淫秽表演”“情节严重”的认定，拘役、管制、罚金数额、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalOrganizingObscenePerformance

open CnLaw CnLaw.Organization

/-! ## 一、第365条：组织淫秽表演罪的构成要件 -/

@[legal_model] structure ObscenePerformanceFacts where
  /-- 组织进行表演。 -/
  organizesPerformance : FactStatus
  /-- 表演属于淫秽表演。 -/
  performanceIsObscene : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art365Elements :
    LegalModel (ObscenePerformanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 365 "1"
       "组织进行淫秽表演的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "组织进行淫秽表演的，第365条组织淫秽表演罪的构成要件成立；组织不成立或者表演不属于淫秽表演的不成立。"
     scopeNote := "只核第365条的构成要件：组织进行表演 ∧ 表演属于淫秽表演；“组织”“进行淫秽表演”“淫秽表演”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否组织进行表演，该表演是否属于淫秽表演。"] },
   fun f => f.organizesPerformance.and f.performanceIsObscene⟩

theorem art365_elements_iff (f : ObscenePerformanceFacts) :
    art365Elements.expected f = .established ↔
      f.organizesPerformance = .established ∧
        f.performanceIsObscene = .established := by
  unfold art365Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art365_elements_negated_iff (f : ObscenePerformanceFacts) :
    art365Elements.expected f = .negated ↔
      f.organizesPerformance = .negated ∨
        f.performanceIsObscene = .negated := by
  unfold art365Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art365_elements_edges :
    art365Elements.expected ⟨.established, .established⟩ = .established ∧
    art365Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art365Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art365Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第365条两档法定刑：基本档与情节严重档 -/

@[legal_model] structure ObscenePerformancePenaltyFacts where
  /-- 第365条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第365条两档法定刑分量：第一分量为“三年以下有期徒刑、拘役或者管制，并处罚金”基本档，
第二分量为“情节严重的，处三年以上十年以下有期徒刑，并处罚金”情节严重档。 -/
@[legal_model] def art365PenaltyTiers :
    LegalModel (ObscenePerformancePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 365 "1"
       "组织进行淫秽表演的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "第365条构成要件成立且不构成情节严重的 → 三年以下有期徒刑、拘役或者管制，并处罚金；构成要件成立且情节严重的 → 三年以上十年以下有期徒刑，并处罚金；两档互斥。"
     scopeNote := "只核第365条两档法定刑选择；“情节严重”的认定、拘役、管制、罚金与宣告刑裁量不在本模型。"
     externalFacts := ["第365条构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art365_penalty_tiers_iff (f : ObscenePerformancePenaltyFacts) :
    ((art365PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.seriousCircumstances = .negated) ∧
    ((art365PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.seriousCircumstances = .established) := by
  unfold art365PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art365_penalty_tiers_negated_iff (f : ObscenePerformancePenaltyFacts) :
    ((art365PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art365PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art365PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art365_penalty_tiers_exclusive (f : ObscenePerformancePenaltyFacts) :
    ¬ ((art365PenaltyTiers.expected f).1 = .established ∧
        (art365PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art365_penalty_tiers_edges :
    (art365PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art365PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art365PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art365PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art365PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art365PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art365PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art365PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第365条基本档有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure ObscenePerformanceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art365BasicFixedTermBounds :
    LegalModel (ObscenePerformanceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 365 "1"
       "处三年以下有期徒刑、拘役或者管制，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第365条基本档“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第365条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、罚金不在本模型。"
     scopeNote := "只核第365条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art365_basic_fixed_term_bounds_iff (f : ObscenePerformanceFixedTermFacts) :
    art365BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art365BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art365_basic_fixed_term_bounds_negated_iff (f : ObscenePerformanceFixedTermFacts) :
    art365BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art365BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art365_basic_fixed_term_bounds_edges :
    art365BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art365BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art365BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art365BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 四、第365条情节严重档有期徒刑幅度：三年以上十年以下 = 36–120 个月（第45条、第99条） -/

@[legal_model] def art365SeriousFixedTermBounds :
    LegalModel (ObscenePerformanceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 365 "1"
       "情节严重的，处三年以上十年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第365条情节严重档“三年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第365条情节严重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     scopeNote := "只核第365条情节严重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art365_serious_fixed_term_bounds_iff (f : ObscenePerformanceFixedTermFacts) :
    art365SeriousFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art365SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art365_serious_fixed_term_bounds_negated_iff (f : ObscenePerformanceFixedTermFacts) :
    art365SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art365SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art365_serious_fixed_term_bounds_edges :
    art365SeriousFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art365SeriousFixedTermBounds.expected ⟨36⟩ = .established ∧
    art365SeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art365SeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art365Elements.reading.source.provision.article.base,
        art365Elements.reading.source.provision.paragraph),
      (art365PenaltyTiers.reading.source.provision.article.base,
        art365PenaltyTiers.reading.source.provision.paragraph),
      (art365BasicFixedTermBounds.reading.source.provision.article.base,
        art365BasicFixedTermBounds.reading.source.provision.paragraph),
      (art365SeriousFixedTermBounds.reading.source.provision.article.base,
        art365SeriousFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(365, "1"), (365, "1"), (365, "1"), (365, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art365BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art365SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalOrganizingObscenePerformance
