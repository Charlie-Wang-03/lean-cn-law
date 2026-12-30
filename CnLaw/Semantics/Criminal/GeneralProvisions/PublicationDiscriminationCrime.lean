import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百五十条：出版歧视、侮辱少数民族作品罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
在出版物中刊载歧视、侮辱少数民族的内容，情节恶劣，造成严重后果的，
对直接责任人员，处三年以下有期徒刑、拘役或者管制。

本模块按「构成要件 → 有期徒刑幅度」核验第250条：
构成要件为“在出版物中刊载 ∧ 歧视、侮辱少数民族的内容 ∧ 情节恶劣 ∧ 造成严重后果 ∧ 直接责任人员”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月），拘役、管制不在本模型。

本模块不认定立法缺陷。“出版物”“刊载”“歧视、侮辱少数民族的内容”“情节恶劣”“造成严重后果”
“直接责任人员”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPublicationDiscrimination

open CnLaw CnLaw.Organization

/-! ## 一、第250条：出版歧视、侮辱少数民族作品罪的构成要件 -/

@[legal_model] structure PublicationDiscriminationFacts where
  /-- 在出版物中刊载。 -/
  publishesInPublication : FactStatus
  /-- 歧视、侮辱少数民族的内容。 -/
  contentDiscriminatesOrInsultsEthnicMinorities : FactStatus
  /-- 情节恶劣。 -/
  vileCircumstances : FactStatus
  /-- 造成严重后果。 -/
  seriousConsequences : FactStatus
  /-- 直接责任人员。 -/
  isDirectlyResponsiblePerson : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art250PublicationDiscriminationElements :
    LegalModel (PublicationDiscriminationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 250 "1"
       "在出版物中刊载歧视、侮辱少数民族的内容，情节恶劣，造成严重后果的，对直接责任人员，处三年以下有期徒刑、拘役或者管制。"
     methods := [.literal]
     conclusion := "在出版物中刊载歧视、侮辱少数民族的内容，情节恶劣，造成严重后果的，对直接责任人员，第250条出版歧视、侮辱少数民族作品罪的构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第250条的构成要件：在出版物中刊载 ∧ 歧视、侮辱少数民族的内容 ∧ 情节恶劣 ∧ 造成严重后果 ∧ 直接责任人员；“出版物”“刊载”“歧视、侮辱少数民族的内容”“情节恶劣”“造成严重后果”“直接责任人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在出版物中刊载，内容是否歧视、侮辱少数民族，是否情节恶劣，是否造成严重后果，是否为直接责任人员。"] },
   fun f =>
     ((((f.publishesInPublication.and f.contentDiscriminatesOrInsultsEthnicMinorities).and
       f.vileCircumstances).and f.seriousConsequences).and f.isDirectlyResponsiblePerson)⟩

theorem art250_publication_discrimination_elements_iff (f : PublicationDiscriminationFacts) :
    art250PublicationDiscriminationElements.expected f = .established ↔
      f.publishesInPublication = .established ∧
      f.contentDiscriminatesOrInsultsEthnicMinorities = .established ∧
      f.vileCircumstances = .established ∧
      f.seriousConsequences = .established ∧
      f.isDirectlyResponsiblePerson = .established := by
  unfold art250PublicationDiscriminationElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art250_publication_discrimination_elements_negated_iff
    (f : PublicationDiscriminationFacts) :
    art250PublicationDiscriminationElements.expected f = .negated ↔
      f.publishesInPublication = .negated ∨
      f.contentDiscriminatesOrInsultsEthnicMinorities = .negated ∨
      f.vileCircumstances = .negated ∨
      f.seriousConsequences = .negated ∨
      f.isDirectlyResponsiblePerson = .negated := by
  unfold art250PublicationDiscriminationElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art250_publication_discrimination_elements_edges :
    art250PublicationDiscriminationElements.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art250PublicationDiscriminationElements.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art250PublicationDiscriminationElements.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art250PublicationDiscriminationElements.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art250PublicationDiscriminationElements.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art250PublicationDiscriminationElements.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art250PublicationDiscriminationElements.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined ∧
    art250PublicationDiscriminationElements.expected ⟨.established, .established, .undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第250条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure PublicationDiscriminationFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art250FixedTermBounds :
    LegalModel (PublicationDiscriminationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 250 "1"
       "处三年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第250条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第250条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第250条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art250_fixed_term_bounds_iff (f : PublicationDiscriminationFixedTermFacts) :
    art250FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art250FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art250_fixed_term_bounds_negated_iff (f : PublicationDiscriminationFixedTermFacts) :
    art250FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art250FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art250_fixed_term_bounds_edges :
    art250FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art250FixedTermBounds.expected ⟨6⟩ = .established ∧
    art250FixedTermBounds.expected ⟨36⟩ = .established ∧
    art250FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art250PublicationDiscriminationElements.reading.source.provision.article.base,
        art250PublicationDiscriminationElements.reading.source.provision.paragraph),
      (art250FixedTermBounds.reading.source.provision.article.base,
        art250FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(250, "1"), (250, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art250FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalPublicationDiscrimination
