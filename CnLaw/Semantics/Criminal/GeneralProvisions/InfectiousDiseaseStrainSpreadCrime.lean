import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百三十一条：传染病菌种、毒种扩散罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
从事实验、保藏、携带、运输传染病菌种、毒种的人员，违反国务院卫生行政部门的有关规定，
造成传染病菌种、毒种扩散，后果严重的，处三年以下有期徒刑或者拘役；
后果特别严重的，处三年以上七年以下有期徒刑。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度」核验第331条：
构成要件为“从事实验、保藏、携带、运输传染病菌种、毒种的人员 ∧ 违反国务院卫生行政部门的有关规定 ∧
造成传染病菌种、毒种扩散 ∧ 后果严重”；
两档法定刑为三年以下（基本档）与三年以上七年以下（后果特别严重的加重档），互斥；
有期徒刑月数依第45条与第99条核定（6–36 / 36–84）。

本模块不认定立法缺陷。“从事实验、保藏、携带、运输传染病菌种、毒种的人员”“国务院卫生行政部门的有关规定”
“造成传染病菌种、毒种扩散”“后果严重”“后果特别严重”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalInfectiousDiseaseStrainSpread

open CnLaw CnLaw.Organization

/-! ## 一、第331条：传染病菌种、毒种扩散罪的构成要件 -/

@[legal_model] structure InfectiousDiseaseStrainSpreadFacts where
  /-- 从事实验、保藏、携带、运输传染病菌种、毒种的人员。 -/
  isPersonnelHandlingInfectiousDiseaseStrains : FactStatus
  /-- 违反国务院卫生行政部门的有关规定。 -/
  violatesStateCouncilHealthDepartmentRegulations : FactStatus
  /-- 造成传染病菌种、毒种扩散。 -/
  causesSpreadOfStrains : FactStatus
  /-- 后果严重。 -/
  causesSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art331InfectiousDiseaseStrainSpreadElements :
    LegalModel (InfectiousDiseaseStrainSpreadFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 331 "1"
       "从事实验、保藏、携带、运输传染病菌种、毒种的人员，违反国务院卫生行政部门的有关规定，造成传染病菌种、毒种扩散，后果严重的，处三年以下有期徒刑或者拘役；后果特别严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "从事实验、保藏、携带、运输传染病菌种、毒种的人员，违反国务院卫生行政部门的有关规定，造成传染病菌种、毒种扩散，后果严重的，第331条传染病菌种、毒种扩散罪的构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第331条的构成要件：从事实验、保藏、携带、运输传染病菌种、毒种的人员 ∧ 违反国务院卫生行政部门的有关规定 ∧ 造成传染病菌种、毒种扩散 ∧ 后果严重；“从事实验、保藏、携带、运输传染病菌种、毒种的人员”“国务院卫生行政部门的有关规定”“造成传染病菌种、毒种扩散”“后果严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否从事实验、保藏、携带、运输传染病菌种、毒种的人员，是否违反国务院卫生行政部门的有关规定，是否造成传染病菌种、毒种扩散，是否后果严重。"] },
   fun f =>
     (((f.isPersonnelHandlingInfectiousDiseaseStrains.and
       f.violatesStateCouncilHealthDepartmentRegulations).and
       f.causesSpreadOfStrains).and f.causesSeriousConsequences)⟩

theorem art331_infectious_disease_strain_spread_elements_iff
    (f : InfectiousDiseaseStrainSpreadFacts) :
    art331InfectiousDiseaseStrainSpreadElements.expected f = .established ↔
      f.isPersonnelHandlingInfectiousDiseaseStrains = .established ∧
      f.violatesStateCouncilHealthDepartmentRegulations = .established ∧
      f.causesSpreadOfStrains = .established ∧
      f.causesSeriousConsequences = .established := by
  unfold art331InfectiousDiseaseStrainSpreadElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art331_infectious_disease_strain_spread_elements_negated_iff
    (f : InfectiousDiseaseStrainSpreadFacts) :
    art331InfectiousDiseaseStrainSpreadElements.expected f = .negated ↔
      f.isPersonnelHandlingInfectiousDiseaseStrains = .negated ∨
      f.violatesStateCouncilHealthDepartmentRegulations = .negated ∨
      f.causesSpreadOfStrains = .negated ∨
      f.causesSeriousConsequences = .negated := by
  unfold art331InfectiousDiseaseStrainSpreadElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art331_infectious_disease_strain_spread_elements_edges :
    art331InfectiousDiseaseStrainSpreadElements.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art331InfectiousDiseaseStrainSpreadElements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art331InfectiousDiseaseStrainSpreadElements.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art331InfectiousDiseaseStrainSpreadElements.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art331InfectiousDiseaseStrainSpreadElements.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art331InfectiousDiseaseStrainSpreadElements.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art331InfectiousDiseaseStrainSpreadElements.expected ⟨.established, .established, .undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第331条两档法定刑：基本档与后果特别严重的加重档 -/

@[legal_model] structure InfectiousDiseaseStrainSpreadPenaltyFacts where
  /-- 第331条的构成要件成立（含后果严重）。 -/
  elementsEstablished : FactStatus
  /-- 后果特别严重。 -/
  especiallySeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第331条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“后果特别严重的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art331PenaltyTiers :
    LegalModel (InfectiousDiseaseStrainSpreadPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 331 "1"
       "从事实验、保藏、携带、运输传染病菌种、毒种的人员，违反国务院卫生行政部门的有关规定，造成传染病菌种、毒种扩散，后果严重的，处三年以下有期徒刑或者拘役；后果特别严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且后果非特别严重的，处三年以下有期徒刑或者拘役；构成要件成立且后果特别严重的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第331条的两档法定刑选择；“后果特别严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第331条的构成要件是否成立，是否后果特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousConsequences.not,
      f.elementsEstablished.and f.especiallySeriousConsequences)⟩

theorem art331_penalty_tiers_iff (f : InfectiousDiseaseStrainSpreadPenaltyFacts) :
    ((art331PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousConsequences = .negated) ∧
    ((art331PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousConsequences = .established) := by
  unfold art331PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art331_penalty_tiers_negated_iff (f : InfectiousDiseaseStrainSpreadPenaltyFacts) :
    ((art331PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousConsequences = .established) ∧
    ((art331PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousConsequences = .negated) := by
  unfold art331PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art331_penalty_tiers_exclusive (f : InfectiousDiseaseStrainSpreadPenaltyFacts) :
    ¬ ((art331PenaltyTiers.expected f).1 = .established ∧
        (art331PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art331_penalty_tiers_edges :
    (art331PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art331PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art331PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art331PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art331PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art331PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art331PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art331PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第331条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure InfectiousDiseaseStrainSpreadFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art331BasicFixedTermBounds :
    LegalModel (InfectiousDiseaseStrainSpreadFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 331 "1"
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
     conclusion := "第331条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第331条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art331_basic_fixed_term_bounds_iff (f : InfectiousDiseaseStrainSpreadFixedTermFacts) :
    art331BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art331BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art331_basic_fixed_term_bounds_negated_iff (f : InfectiousDiseaseStrainSpreadFixedTermFacts) :
    art331BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art331BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art331_basic_fixed_term_bounds_edges :
    art331BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art331BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art331BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art331BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art331AggravatedFixedTermBounds :
    LegalModel (InfectiousDiseaseStrainSpreadFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 331 "1"
       "后果特别严重的，处三年以上七年以下有期徒刑"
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
     conclusion := "第331条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第331条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art331_aggravated_fixed_term_bounds_iff (f : InfectiousDiseaseStrainSpreadFixedTermFacts) :
    art331AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art331AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art331_aggravated_fixed_term_bounds_negated_iff
    (f : InfectiousDiseaseStrainSpreadFixedTermFacts) :
    art331AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art331AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art331_aggravated_fixed_term_bounds_edges :
    art331AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art331AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art331AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art331AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art331InfectiousDiseaseStrainSpreadElements.reading.source.provision.article.base,
        art331InfectiousDiseaseStrainSpreadElements.reading.source.provision.paragraph),
      (art331PenaltyTiers.reading.source.provision.article.base,
        art331PenaltyTiers.reading.source.provision.paragraph),
      (art331BasicFixedTermBounds.reading.source.provision.article.base,
        art331BasicFixedTermBounds.reading.source.provision.paragraph),
      (art331AggravatedFixedTermBounds.reading.source.provision.article.base,
        art331AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(331, "1"), (331, "1"), (331, "1"), (331, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art331BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art331AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalInfectiousDiseaseStrainSpread
