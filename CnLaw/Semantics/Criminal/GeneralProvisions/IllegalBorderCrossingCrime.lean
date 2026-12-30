import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百二十二条：偷越国（边）境罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
违反国（边）境管理法规，偷越国（边）境，情节严重的，处一年以下有期徒刑、拘役或者管制，并处罚金；
为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动，偷越国（边）境的，
处一年以上三年以下有期徒刑，并处罚金。

本模块按「基本构成要件 → 基本档有期徒刑幅度 → 恐怖活动目的构成要件 → 恐怖活动目的档有期徒刑幅度」核验第322条：
基本构成要件为“违反国（边）境管理法规 ∧ 偷越国（边）境 ∧ 情节严重”，有期徒刑月数依第45条与第99条核定（6–12）；
恐怖活动目的构成要件为“为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动 ∧ 偷越国（边）境”，
有期徒刑月数依第45条与第99条核定（12–36）；罚金不在本模型。

本模块不认定立法缺陷。“违反国（边）境管理法规”“偷越国（边）境”“情节严重”“为参加恐怖活动组织、
接受恐怖活动培训或者实施恐怖活动”的认定、罚金数额、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalIllegalBorderCrossing

open CnLaw CnLaw.Organization

/-! ## 一、第322条：偷越国（边）境罪的基本构成要件 -/

@[legal_model] structure IllegalBorderCrossingFacts where
  /-- 违反国（边）境管理法规。 -/
  violatesBorderManagementRegulations : FactStatus
  /-- 偷越国（边）境。 -/
  crossesBorderIllegally : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art322IllegalCrossingElements :
    LegalModel (IllegalBorderCrossingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 322 "1"
       "违反国（边）境管理法规，偷越国（边）境，情节严重的，处一年以下有期徒刑、拘役或者管制，并处罚金；为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动，偷越国（边）境的，处一年以上三年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "违反国（边）境管理法规，偷越国（边）境，情节严重的，第322条偷越国（边）境罪的基本构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第322条基本构成要件：违反国（边）境管理法规 ∧ 偷越国（边）境 ∧ 情节严重；“违反国（边）境管理法规”“偷越国（边）境”“情节严重”的认定由外部事实或有权解释核定；恐怖活动目的情形另由本模块相应模型核定。"
     externalFacts := ["是否违反国（边）境管理法规，是否偷越国（边）境，是否情节严重。"] },
   fun f =>
     (f.violatesBorderManagementRegulations.and f.crossesBorderIllegally).and
       f.seriousCircumstances⟩

theorem art322_illegal_crossing_elements_iff (f : IllegalBorderCrossingFacts) :
    art322IllegalCrossingElements.expected f = .established ↔
      f.violatesBorderManagementRegulations = .established ∧
      f.crossesBorderIllegally = .established ∧
      f.seriousCircumstances = .established := by
  unfold art322IllegalCrossingElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art322_illegal_crossing_elements_negated_iff (f : IllegalBorderCrossingFacts) :
    art322IllegalCrossingElements.expected f = .negated ↔
      f.violatesBorderManagementRegulations = .negated ∨
      f.crossesBorderIllegally = .negated ∨
      f.seriousCircumstances = .negated := by
  unfold art322IllegalCrossingElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art322_illegal_crossing_elements_edges :
    art322IllegalCrossingElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art322IllegalCrossingElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art322IllegalCrossingElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art322IllegalCrossingElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art322IllegalCrossingElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第322条基本档有期徒刑幅度：一年以下 = 6–12 个月（第45条、第99条） -/

@[legal_model] structure IllegalBorderCrossingFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art322IllegalCrossingFixedTermBounds :
    LegalModel (IllegalBorderCrossingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 322 "1"
       "处一年以下有期徒刑、拘役或者管制，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第322条一年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故一年以下以12个月为上界且包括12个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第322条基本档“一年以下有期徒刑”的宣告刑月数须在 6 至 12 个月之间（含本数）；拘役、管制、罚金不在本模型。"
     scopeNote := "只核第322条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 12))⟩

theorem art322_illegal_crossing_fixed_term_bounds_iff
    (f : IllegalBorderCrossingFixedTermFacts) :
    art322IllegalCrossingFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 12 := by
  unfold art322IllegalCrossingFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art322_illegal_crossing_fixed_term_bounds_negated_iff
    (f : IllegalBorderCrossingFixedTermFacts) :
    art322IllegalCrossingFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 12 < f.sentencedMonths := by
  unfold art322IllegalCrossingFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art322_illegal_crossing_fixed_term_bounds_edges :
    art322IllegalCrossingFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art322IllegalCrossingFixedTermBounds.expected ⟨6⟩ = .established ∧
    art322IllegalCrossingFixedTermBounds.expected ⟨12⟩ = .established ∧
    art322IllegalCrossingFixedTermBounds.expected ⟨13⟩ = .negated := by
  decide

/-! ## 三、第322条：为恐怖活动目的偷越国（边）境的构成要件 -/

@[legal_model] structure TerrorPurposeCrossingFacts where
  /-- 为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动。 -/
  forTerroristPurpose : FactStatus
  /-- 偷越国（边）境。 -/
  crossesBorderIllegally : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art322TerrorPurposeCrossingElements :
    LegalModel (TerrorPurposeCrossingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 322 "1"
       "为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动，偷越国（边）境的，处一年以上三年以下有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动，偷越国（边）境的，第322条恐怖活动目的情形成立；二要件之一不成立的不成立。"
     scopeNote := "只核第322条恐怖活动目的情形：为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动 ∧ 偷越国（边）境；“为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动”“偷越国（边）境”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动，是否偷越国（边）境。"] },
   fun f => f.forTerroristPurpose.and f.crossesBorderIllegally⟩

theorem art322_terror_purpose_crossing_elements_iff (f : TerrorPurposeCrossingFacts) :
    art322TerrorPurposeCrossingElements.expected f = .established ↔
      f.forTerroristPurpose = .established ∧ f.crossesBorderIllegally = .established := by
  unfold art322TerrorPurposeCrossingElements
  simp only [FactStatus.and_eq_established_iff]

theorem art322_terror_purpose_crossing_elements_negated_iff (f : TerrorPurposeCrossingFacts) :
    art322TerrorPurposeCrossingElements.expected f = .negated ↔
      f.forTerroristPurpose = .negated ∨ f.crossesBorderIllegally = .negated := by
  unfold art322TerrorPurposeCrossingElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art322_terror_purpose_crossing_elements_edges :
    art322TerrorPurposeCrossingElements.expected ⟨.established, .established⟩ = .established ∧
    art322TerrorPurposeCrossingElements.expected ⟨.negated, .established⟩ = .negated ∧
    art322TerrorPurposeCrossingElements.expected ⟨.established, .negated⟩ = .negated ∧
    art322TerrorPurposeCrossingElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 四、第322条恐怖活动目的档有期徒刑幅度：一年以上三年以下 = 12–36 个月（第45条、第99条） -/

@[legal_model] def art322TerrorPurposeFixedTermBounds :
    LegalModel (IllegalBorderCrossingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 322 "1"
       "处一年以上三年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故一年以上三年以下为闭区间 12 至 36 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第322条恐怖活动目的档“一年以上三年以下有期徒刑”的宣告刑月数须在 12 至 36 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第322条恐怖活动目的档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；并处罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art322_terror_purpose_fixed_term_bounds_iff
    (f : IllegalBorderCrossingFixedTermFacts) :
    art322TerrorPurposeFixedTermBounds.expected f = .established ↔
      12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art322TerrorPurposeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art322_terror_purpose_fixed_term_bounds_negated_iff
    (f : IllegalBorderCrossingFixedTermFacts) :
    art322TerrorPurposeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 12 ∨ 36 < f.sentencedMonths := by
  unfold art322TerrorPurposeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art322_terror_purpose_fixed_term_bounds_edges :
    art322TerrorPurposeFixedTermBounds.expected ⟨11⟩ = .negated ∧
    art322TerrorPurposeFixedTermBounds.expected ⟨12⟩ = .established ∧
    art322TerrorPurposeFixedTermBounds.expected ⟨36⟩ = .established ∧
    art322TerrorPurposeFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art322IllegalCrossingElements.reading.source.provision.article.base,
        art322IllegalCrossingElements.reading.source.provision.paragraph),
      (art322IllegalCrossingFixedTermBounds.reading.source.provision.article.base,
        art322IllegalCrossingFixedTermBounds.reading.source.provision.paragraph),
      (art322TerrorPurposeCrossingElements.reading.source.provision.article.base,
        art322TerrorPurposeCrossingElements.reading.source.provision.paragraph),
      (art322TerrorPurposeFixedTermBounds.reading.source.provision.article.base,
        art322TerrorPurposeFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(322, "1"), (322, "1"), (322, "1"), (322, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art322IllegalCrossingFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art322TerrorPurposeFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalIllegalBorderCrossing
