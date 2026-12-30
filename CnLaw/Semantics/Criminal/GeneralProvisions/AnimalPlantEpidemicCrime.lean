import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百三十七条：妨害动植物防疫、检疫罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
违反有关动植物防疫、检疫的国家规定，引起重大动植物疫情的，或者有引起重大动植物疫情危险，
情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。
单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「构成要件 → 有期徒刑幅度 → 单位犯罪」核验第337条：
构成要件为“违反有关动植物防疫、检疫的国家规定 ∧（引起重大动植物疫情 ∨
（有引起重大动植物疫情危险 ∧ 情节严重））”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月），拘役、罚金不在本模型；
第2款以“单位 ∧ 犯第1款罪”为单位犯罪适用条件。

本模块不认定立法缺陷。“违反有关动植物防疫、检疫的国家规定”“引起重大动植物疫情”
“有引起重大动植物疫情危险”“情节严重”“单位”“直接负责的主管人员和其他直接责任人员”的认定、
罚金数额、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAnimalPlantEpidemic

open CnLaw CnLaw.Organization

/-! ## 一、第337条第1款：妨害动植物防疫、检疫罪的构成要件 -/

@[legal_model] structure AnimalPlantEpidemicFacts where
  /-- 违反有关动植物防疫、检疫的国家规定。 -/
  violatesAnimalPlantQuarantineRegulations : FactStatus
  /-- 引起重大动植物疫情。 -/
  causesMajorAnimalPlantEpidemic : FactStatus
  /-- 有引起重大动植物疫情危险。 -/
  posesMajorAnimalPlantEpidemicRisk : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art337AnimalPlantEpidemicElements :
    LegalModel (AnimalPlantEpidemicFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 337 "1"
       "违反有关动植物防疫、检疫的国家规定，引起重大动植物疫情的，或者有引起重大动植物疫情危险，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "违反有关动植物防疫、检疫的国家规定，引起重大动植物疫情的，或者有引起重大动植物疫情危险，情节严重的，第337条妨害动植物防疫、检疫罪的构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第337条第1款的构成要件：违反有关动植物防疫、检疫的国家规定 ∧（引起重大动植物疫情 ∨（有引起重大动植物疫情危险 ∧ 情节严重））；“违反有关动植物防疫、检疫的国家规定”“引起重大动植物疫情”“有引起重大动植物疫情危险”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反有关动植物防疫、检疫的国家规定，是否引起重大动植物疫情，是否有引起重大动植物疫情危险，是否情节严重。"] },
   fun f =>
     f.violatesAnimalPlantQuarantineRegulations.and
       (f.causesMajorAnimalPlantEpidemic.or
         (f.posesMajorAnimalPlantEpidemicRisk.and f.seriousCircumstances))⟩

theorem art337_animal_plant_epidemic_elements_iff (f : AnimalPlantEpidemicFacts) :
    art337AnimalPlantEpidemicElements.expected f = .established ↔
      f.violatesAnimalPlantQuarantineRegulations = .established ∧
        (f.causesMajorAnimalPlantEpidemic = .established ∨
          (f.posesMajorAnimalPlantEpidemicRisk = .established ∧
            f.seriousCircumstances = .established)) := by
  unfold art337AnimalPlantEpidemicElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art337_animal_plant_epidemic_elements_negated_iff (f : AnimalPlantEpidemicFacts) :
    art337AnimalPlantEpidemicElements.expected f = .negated ↔
      f.violatesAnimalPlantQuarantineRegulations = .negated ∨
        (f.causesMajorAnimalPlantEpidemic = .negated ∧
          (f.posesMajorAnimalPlantEpidemicRisk = .negated ∨
            f.seriousCircumstances = .negated)) := by
  unfold art337AnimalPlantEpidemicElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art337_animal_plant_epidemic_elements_edges :
    art337AnimalPlantEpidemicElements.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art337AnimalPlantEpidemicElements.expected ⟨.established, .negated, .established, .established⟩ = .established ∧
    art337AnimalPlantEpidemicElements.expected ⟨.established, .negated, .established, .negated⟩ = .negated ∧
    art337AnimalPlantEpidemicElements.expected ⟨.established, .established, .established, .negated⟩ = .established ∧
    art337AnimalPlantEpidemicElements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art337AnimalPlantEpidemicElements.expected ⟨.undetermined, .established, .negated, .negated⟩ = .undetermined ∧
    art337AnimalPlantEpidemicElements.expected ⟨.established, .undetermined, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第337条第1款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure AnimalPlantEpidemicFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art337FixedTermBounds :
    LegalModel (AnimalPlantEpidemicFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 337 "1"
       "处三年以下有期徒刑或者拘役，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第337条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第337条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第337条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art337_fixed_term_bounds_iff (f : AnimalPlantEpidemicFixedTermFacts) :
    art337FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art337FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art337_fixed_term_bounds_negated_iff (f : AnimalPlantEpidemicFixedTermFacts) :
    art337FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art337FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art337_fixed_term_bounds_edges :
    art337FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art337FixedTermBounds.expected ⟨6⟩ = .established ∧
    art337FixedTermBounds.expected ⟨36⟩ = .established ∧
    art337FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第337条第2款：单位犯罪 -/

@[legal_model] structure AnimalPlantEpidemicUnitFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第337条第1款之罪。 -/
  commitsParagraphOneCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art337UnitCrime :
    LegalModel (AnimalPlantEpidemicUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 337 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第337条第1款之罪的，第337条第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。"
     scopeNote := "只核第337条第2款的适用条件：单位 ∧ 犯第1款之罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第337条第1款之罪。"] },
   fun f => f.isUnit.and f.commitsParagraphOneCrime⟩

theorem art337_unit_crime_iff (f : AnimalPlantEpidemicUnitFacts) :
    art337UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsParagraphOneCrime = .established := by
  unfold art337UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art337_unit_crime_negated_iff (f : AnimalPlantEpidemicUnitFacts) :
    art337UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsParagraphOneCrime = .negated := by
  unfold art337UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art337_unit_crime_edges :
    art337UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art337UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art337UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art337UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art337AnimalPlantEpidemicElements.reading.source.provision.article.base,
        art337AnimalPlantEpidemicElements.reading.source.provision.paragraph),
      (art337FixedTermBounds.reading.source.provision.article.base,
        art337FixedTermBounds.reading.source.provision.paragraph),
      (art337UnitCrime.reading.source.provision.article.base,
        art337UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(337, "1"), (337, "1"), (337, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art337FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalAnimalPlantEpidemic
