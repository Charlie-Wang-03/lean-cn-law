import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百一十一条：拒绝提供间谍犯罪、恐怖主义、极端主义犯罪证据罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
明知他人有间谍犯罪或者恐怖主义、极端主义犯罪行为，在司法机关向其调查有关情况、
收集有关证据时，拒绝提供，情节严重的，处三年以下有期徒刑、拘役或者管制。

本模块按「构成要件 → 有期徒刑幅度」核验第311条：
构成要件为“（明知他人有间谍犯罪行为 ∨ 明知他人有恐怖主义、极端主义犯罪行为） ∧
在司法机关向其调查有关情况、收集有关证据时 ∧ 拒绝提供 ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月），拘役、管制不在本模型。

本模块不认定立法缺陷。“明知”“间谍犯罪”“恐怖主义、极端主义犯罪行为”“司法机关”
“调查有关情况、收集有关证据”“拒绝提供”“情节严重”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalRefusingEvidence

open CnLaw CnLaw.Organization

/-! ## 一、第311条：拒绝提供间谍犯罪、恐怖主义、极端主义犯罪证据罪的构成要件 -/

@[legal_model] structure RefusingEvidenceFacts where
  /-- 明知他人有间谍犯罪行为。 -/
  knowsOtherEspionageCrime : FactStatus
  /-- 明知他人有恐怖主义、极端主义犯罪行为。 -/
  knowsOtherTerrorismOrExtremismCrime : FactStatus
  /-- 在司法机关向其调查有关情况、收集有关证据时。 -/
  duringJudicialInvestigation : FactStatus
  /-- 拒绝提供。 -/
  refusesToProvide : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art311RefusingEvidenceElements :
    LegalModel (RefusingEvidenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 311 "1"
       "明知他人有间谍犯罪或者恐怖主义、极端主义犯罪行为，在司法机关向其调查有关情况、收集有关证据时，拒绝提供，情节严重的，处三年以下有期徒刑、拘役或者管制。"
     methods := [.literal]
     conclusion := "明知他人有间谍犯罪或者恐怖主义、极端主义犯罪行为，在司法机关向其调查有关情况、收集有关证据时，拒绝提供，情节严重的，第311条构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第311条的构成要件：（明知他人有间谍犯罪行为 ∨ 明知他人有恐怖主义、极端主义犯罪行为） ∧ 在司法机关向其调查有关情况、收集有关证据时 ∧ 拒绝提供 ∧ 情节严重；“明知”“间谍犯罪”“恐怖主义、极端主义犯罪行为”“司法机关”“拒绝提供”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否明知他人有间谍犯罪行为，是否明知他人有恐怖主义、极端主义犯罪行为，是否在司法机关向其调查有关情况、收集有关证据时，是否拒绝提供，是否情节严重。"] },
   fun f =>
     ((((f.knowsOtherEspionageCrime.or f.knowsOtherTerrorismOrExtremismCrime).and
       f.duringJudicialInvestigation).and f.refusesToProvide).and f.seriousCircumstances)⟩

theorem art311_refusing_evidence_elements_iff (f : RefusingEvidenceFacts) :
    art311RefusingEvidenceElements.expected f = .established ↔
      (f.knowsOtherEspionageCrime = .established ∨
        f.knowsOtherTerrorismOrExtremismCrime = .established) ∧
      f.duringJudicialInvestigation = .established ∧
      f.refusesToProvide = .established ∧
      f.seriousCircumstances = .established := by
  unfold art311RefusingEvidenceElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art311_refusing_evidence_elements_negated_iff (f : RefusingEvidenceFacts) :
    art311RefusingEvidenceElements.expected f = .negated ↔
      (f.knowsOtherEspionageCrime = .negated ∧
        f.knowsOtherTerrorismOrExtremismCrime = .negated) ∨
      f.duringJudicialInvestigation = .negated ∨
      f.refusesToProvide = .negated ∨
      f.seriousCircumstances = .negated := by
  unfold art311RefusingEvidenceElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art311_refusing_evidence_elements_edges :
    art311RefusingEvidenceElements.expected ⟨.established, .negated, .established, .established, .established⟩ = .established ∧
    art311RefusingEvidenceElements.expected ⟨.negated, .established, .established, .established, .established⟩ = .established ∧
    art311RefusingEvidenceElements.expected ⟨.negated, .negated, .established, .established, .established⟩ = .negated ∧
    art311RefusingEvidenceElements.expected ⟨.established, .negated, .negated, .established, .established⟩ = .negated ∧
    art311RefusingEvidenceElements.expected ⟨.established, .negated, .established, .negated, .established⟩ = .negated ∧
    art311RefusingEvidenceElements.expected ⟨.established, .negated, .established, .established, .negated⟩ = .negated ∧
    art311RefusingEvidenceElements.expected ⟨.undetermined, .negated, .established, .established, .established⟩ = .undetermined ∧
    art311RefusingEvidenceElements.expected ⟨.established, .negated, .undetermined, .established, .established⟩ = .undetermined ∧
    art311RefusingEvidenceElements.expected ⟨.established, .negated, .established, .undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第311条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure RefusingEvidenceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art311FixedTermBounds :
    LegalModel (RefusingEvidenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 311 "1"
       "处三年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第311条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第311条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第311条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art311_fixed_term_bounds_iff (f : RefusingEvidenceFixedTermFacts) :
    art311FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art311FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art311_fixed_term_bounds_negated_iff (f : RefusingEvidenceFixedTermFacts) :
    art311FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art311FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art311_fixed_term_bounds_edges :
    art311FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art311FixedTermBounds.expected ⟨6⟩ = .established ∧
    art311FixedTermBounds.expected ⟨36⟩ = .established ∧
    art311FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art311RefusingEvidenceElements.reading.source.provision.article.base,
        art311RefusingEvidenceElements.reading.source.provision.paragraph),
      (art311FixedTermBounds.reading.source.provision.article.base,
        art311FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(311, "1"), (311, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art311FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalRefusingEvidence
