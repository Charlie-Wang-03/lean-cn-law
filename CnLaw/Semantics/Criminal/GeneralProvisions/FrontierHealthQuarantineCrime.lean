import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百三十二条：妨害国境卫生检疫罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
违反国境卫生检疫规定，引起检疫传染病传播或者有传播严重危险的，
处三年以下有期徒刑或者拘役，并处或者单处罚金。
单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「构成要件 → 有期徒刑幅度 → 单位犯罪」核验第332条：
构成要件为“违反国境卫生检疫规定 ∧（引起检疫传染病传播 ∨ 有传播严重危险）”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月），拘役、罚金不在本模型；
第2款以“单位 ∧ 犯第1款罪”为单位犯罪适用条件。

本模块不认定立法缺陷。“违反国境卫生检疫规定”“检疫传染病”“传播”“传播严重危险”“单位”
“直接负责的主管人员和其他直接责任人员”的认定、罚金数额、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFrontierHealthQuarantine

open CnLaw CnLaw.Organization

/-! ## 一、第332条第1款：妨害国境卫生检疫罪的构成要件 -/

@[legal_model] structure FrontierHealthQuarantineFacts where
  /-- 违反国境卫生检疫规定。 -/
  violatesFrontierHealthQuarantineRegulations : FactStatus
  /-- 引起检疫传染病传播或者有传播严重危险。 -/
  causesQuarantineDiseaseSpreadOrSeriousRisk : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art332FrontierQuarantineElements :
    LegalModel (FrontierHealthQuarantineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 332 "1"
       "违反国境卫生检疫规定，引起检疫传染病传播或者有传播严重危险的，处三年以下有期徒刑或者拘役，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "违反国境卫生检疫规定，引起检疫传染病传播或者有传播严重危险的，第332条第1款妨害国境卫生检疫罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第332条第1款的构成要件：违反国境卫生检疫规定 ∧（引起检疫传染病传播 ∨ 有传播严重危险）；“违反国境卫生检疫规定”“检疫传染病”“传播”“传播严重危险”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反国境卫生检疫规定，是否引起检疫传染病传播或者有传播严重危险。"] },
   fun f =>
     f.violatesFrontierHealthQuarantineRegulations.and
       f.causesQuarantineDiseaseSpreadOrSeriousRisk⟩

theorem art332_frontier_quarantine_elements_iff (f : FrontierHealthQuarantineFacts) :
    art332FrontierQuarantineElements.expected f = .established ↔
      f.violatesFrontierHealthQuarantineRegulations = .established ∧
        f.causesQuarantineDiseaseSpreadOrSeriousRisk = .established := by
  unfold art332FrontierQuarantineElements
  simp only [FactStatus.and_eq_established_iff]

theorem art332_frontier_quarantine_elements_negated_iff (f : FrontierHealthQuarantineFacts) :
    art332FrontierQuarantineElements.expected f = .negated ↔
      f.violatesFrontierHealthQuarantineRegulations = .negated ∨
        f.causesQuarantineDiseaseSpreadOrSeriousRisk = .negated := by
  unfold art332FrontierQuarantineElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art332_frontier_quarantine_elements_edges :
    art332FrontierQuarantineElements.expected ⟨.established, .established⟩ = .established ∧
    art332FrontierQuarantineElements.expected ⟨.negated, .established⟩ = .negated ∧
    art332FrontierQuarantineElements.expected ⟨.established, .negated⟩ = .negated ∧
    art332FrontierQuarantineElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第332条第1款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure FrontierHealthQuarantineFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art332FixedTermBounds :
    LegalModel (FrontierHealthQuarantineFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 332 "1"
       "处三年以下有期徒刑或者拘役，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第332条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第332条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第332条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art332_fixed_term_bounds_iff (f : FrontierHealthQuarantineFixedTermFacts) :
    art332FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art332FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art332_fixed_term_bounds_negated_iff (f : FrontierHealthQuarantineFixedTermFacts) :
    art332FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art332FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art332_fixed_term_bounds_edges :
    art332FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art332FixedTermBounds.expected ⟨6⟩ = .established ∧
    art332FixedTermBounds.expected ⟨36⟩ = .established ∧
    art332FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第332条第2款：单位犯罪 -/

@[legal_model] structure FrontierHealthQuarantineUnitFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第332条第1款之罪。 -/
  commitsParagraphOneCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art332UnitCrime :
    LegalModel (FrontierHealthQuarantineUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 332 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第332条第1款之罪的，第332条第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。"
     scopeNote := "只核第332条第2款的适用条件：单位 ∧ 犯第1款之罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第332条第1款之罪。"] },
   fun f => f.isUnit.and f.commitsParagraphOneCrime⟩

theorem art332_unit_crime_iff (f : FrontierHealthQuarantineUnitFacts) :
    art332UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsParagraphOneCrime = .established := by
  unfold art332UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art332_unit_crime_negated_iff (f : FrontierHealthQuarantineUnitFacts) :
    art332UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsParagraphOneCrime = .negated := by
  unfold art332UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art332_unit_crime_edges :
    art332UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art332UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art332UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art332UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art332FrontierQuarantineElements.reading.source.provision.article.base,
        art332FrontierQuarantineElements.reading.source.provision.paragraph),
      (art332FixedTermBounds.reading.source.provision.article.base,
        art332FixedTermBounds.reading.source.provision.paragraph),
      (art332UnitCrime.reading.source.provision.article.base,
        art332UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(332, "1"), (332, "1"), (332, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art332FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalFrontierHealthQuarantine
