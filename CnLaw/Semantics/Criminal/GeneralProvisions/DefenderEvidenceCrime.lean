import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百零六条：辩护人、诉讼代理人毁灭证据、伪造证据、妨害作证罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
在刑事诉讼中，辩护人、诉讼代理人毁灭、伪造证据，帮助当事人毁灭、伪造证据，威胁、引诱证人
违背事实改变证言或者作伪证的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。
辩护人、诉讼代理人提供、出示、引用的证人证言或者其他证据失实，不是有意伪造的，不属于伪造证据。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度 → 第2款出罪界限」核验第306条：
第1款构成要件为“在刑事诉讼中 ∧ 辩护人、诉讼代理人 ∧（毁灭、伪造证据 ∨ 帮助当事人毁灭、伪造证据 ∨
威胁、引诱证人违背事实改变证言或者作伪证）”；
两档法定刑为三年以下（基本档）与三年以上七年以下（情节严重的加重档），互斥；
有期徒刑月数依第45条与第99条核定（6–36 / 36–84）；
第2款为出罪界限：证据失实但非有意伪造的，不属于伪造证据。

本模块不认定立法缺陷。“在刑事诉讼中”“辩护人、诉讼代理人”“毁灭、伪造证据”“帮助当事人毁灭、
伪造证据”“威胁、引诱证人违背事实改变证言或者作伪证”“情节严重”“失实”“有意伪造”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDefenderEvidence

open CnLaw CnLaw.Organization

/-! ## 一、第306条第1款：构成要件 -/

@[legal_model] structure DefenderEvidenceFacts where
  /-- 在刑事诉讼中。 -/
  inCriminalProceedings : FactStatus
  /-- 辩护人、诉讼代理人。 -/
  isDefenderOrAgent : FactStatus
  /-- 毁灭、伪造证据。 -/
  destroysOrFabricatesEvidence : FactStatus
  /-- 帮助当事人毁灭、伪造证据。 -/
  helpsPartyDestroyOrFabricateEvidence : FactStatus
  /-- 威胁、引诱证人违背事实改变证言或者作伪证。 -/
  threatensOrInducesWitness : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art306DefenderEvidenceElements :
    LegalModel (DefenderEvidenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 306 "1"
       "在刑事诉讼中，辩护人、诉讼代理人毁灭、伪造证据，帮助当事人毁灭、伪造证据，威胁、引诱证人违背事实改变证言或者作伪证的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "在刑事诉讼中，辩护人、诉讼代理人毁灭、伪造证据，帮助当事人毁灭、伪造证据，或者威胁、引诱证人违背事实改变证言或者作伪证的，第306条构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第306条第1款的构成要件：在刑事诉讼中 ∧ 辩护人、诉讼代理人 ∧（毁灭、伪造证据 ∨ 帮助当事人毁灭、伪造证据 ∨ 威胁、引诱证人违背事实改变证言或者作伪证）；各项认定由外部事实或有权解释核定；第2款的出罪界限另由本模块相应模型核定。"
     externalFacts := ["是否在刑事诉讼中，是否为辩护人、诉讼代理人，是否毁灭、伪造证据，是否帮助当事人毁灭、伪造证据，是否威胁、引诱证人违背事实改变证言或者作伪证。"] },
   fun f =>
     ((f.inCriminalProceedings.and f.isDefenderOrAgent).and
       ((f.destroysOrFabricatesEvidence.or f.helpsPartyDestroyOrFabricateEvidence).or
         f.threatensOrInducesWitness))⟩

theorem art306_defender_evidence_elements_iff (f : DefenderEvidenceFacts) :
    art306DefenderEvidenceElements.expected f = .established ↔
      f.inCriminalProceedings = .established ∧ f.isDefenderOrAgent = .established ∧
        (f.destroysOrFabricatesEvidence = .established ∨
          f.helpsPartyDestroyOrFabricateEvidence = .established ∨
            f.threatensOrInducesWitness = .established) := by
  unfold art306DefenderEvidenceElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art306_defender_evidence_elements_negated_iff (f : DefenderEvidenceFacts) :
    art306DefenderEvidenceElements.expected f = .negated ↔
      f.inCriminalProceedings = .negated ∨ f.isDefenderOrAgent = .negated ∨
        (f.destroysOrFabricatesEvidence = .negated ∧
          f.helpsPartyDestroyOrFabricateEvidence = .negated ∧
            f.threatensOrInducesWitness = .negated) := by
  unfold art306DefenderEvidenceElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art306_defender_evidence_elements_edges :
    art306DefenderEvidenceElements.expected ⟨.established, .established, .established, .negated, .negated⟩ = .established ∧
    art306DefenderEvidenceElements.expected ⟨.established, .established, .negated, .established, .negated⟩ = .established ∧
    art306DefenderEvidenceElements.expected ⟨.established, .established, .negated, .negated, .established⟩ = .established ∧
    art306DefenderEvidenceElements.expected ⟨.negated, .established, .established, .negated, .negated⟩ = .negated ∧
    art306DefenderEvidenceElements.expected ⟨.established, .negated, .established, .negated, .negated⟩ = .negated ∧
    art306DefenderEvidenceElements.expected ⟨.established, .established, .negated, .negated, .negated⟩ = .negated ∧
    art306DefenderEvidenceElements.expected ⟨.undetermined, .established, .established, .negated, .negated⟩ = .undetermined ∧
    art306DefenderEvidenceElements.expected ⟨.established, .established, .undetermined, .negated, .negated⟩ = .undetermined ∧
    art306DefenderEvidenceElements.expected ⟨.established, .established, .undetermined, .established, .negated⟩ = .established := by
  decide

/-! ## 二、第306条两档法定刑：基本档与情节严重的加重档 -/

@[legal_model] structure DefenderEvidencePenaltyFacts where
  /-- 第306条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第306条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“情节严重的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art306PenaltyTiers :
    LegalModel (DefenderEvidencePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 306 "1"
       "在刑事诉讼中，辩护人、诉讼代理人毁灭、伪造证据，帮助当事人毁灭、伪造证据，威胁、引诱证人违背事实改变证言或者作伪证的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节非严重的，处三年以下有期徒刑或者拘役；构成要件成立且情节严重的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第306条第1款的两档法定刑选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第306条第1款的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art306_penalty_tiers_iff (f : DefenderEvidencePenaltyFacts) :
    ((art306PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art306PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art306PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art306_penalty_tiers_negated_iff (f : DefenderEvidencePenaltyFacts) :
    ((art306PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art306PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art306PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art306_penalty_tiers_exclusive (f : DefenderEvidencePenaltyFacts) :
    ¬ ((art306PenaltyTiers.expected f).1 = .established ∧
        (art306PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art306_penalty_tiers_edges :
    (art306PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art306PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art306PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art306PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art306PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art306PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art306PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art306PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第306条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure DefenderEvidenceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art306BasicFixedTermBounds :
    LegalModel (DefenderEvidenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 306 "1"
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
     conclusion := "第306条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第306条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art306_basic_fixed_term_bounds_iff (f : DefenderEvidenceFixedTermFacts) :
    art306BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art306BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art306_basic_fixed_term_bounds_negated_iff (f : DefenderEvidenceFixedTermFacts) :
    art306BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art306BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art306_basic_fixed_term_bounds_edges :
    art306BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art306BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art306BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art306BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art306AggravatedFixedTermBounds :
    LegalModel (DefenderEvidenceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 306 "1"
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
     conclusion := "第306条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第306条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art306_aggravated_fixed_term_bounds_iff (f : DefenderEvidenceFixedTermFacts) :
    art306AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art306AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art306_aggravated_fixed_term_bounds_negated_iff (f : DefenderEvidenceFixedTermFacts) :
    art306AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art306AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art306_aggravated_fixed_term_bounds_edges :
    art306AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art306AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art306AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art306AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第306条第2款：证据失实非有意伪造，不属于伪造证据 -/

@[legal_model] structure DefenderEvidenceExclusionFacts where
  /-- 提供、出示、引用的证人证言或者其他证据失实。 -/
  evidenceUntrue : FactStatus
  /-- 有意伪造。 -/
  intentionallyFabricated : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art306NotFabricatedExclusion :
    LegalModel (DefenderEvidenceExclusionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 306 "2"
       "辩护人、诉讼代理人提供、出示、引用的证人证言或者其他证据失实，不是有意伪造的，不属于伪造证据。"
     methods := [.literal]
     conclusion := "辩护人、诉讼代理人提供、出示、引用的证人证言或者其他证据失实，但不是有意伪造的，不属于伪造证据。"
     scopeNote := "只核第306条第2款的出罪界限：提供、出示、引用的证人证言或者其他证据失实 ∧ 有意伪造不成立 → 不属于伪造证据；“失实”“有意伪造”的认定由外部事实或有权解释核定。"
     externalFacts := ["提供、出示、引用的证人证言或者其他证据是否失实，是否存在有意伪造。"] },
   fun f => f.evidenceUntrue.and f.intentionallyFabricated.not⟩

theorem art306_not_fabricated_exclusion_iff (f : DefenderEvidenceExclusionFacts) :
    art306NotFabricatedExclusion.expected f = .established ↔
      f.evidenceUntrue = .established ∧ f.intentionallyFabricated = .negated := by
  unfold art306NotFabricatedExclusion
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art306_not_fabricated_exclusion_negated_iff (f : DefenderEvidenceExclusionFacts) :
    art306NotFabricatedExclusion.expected f = .negated ↔
      f.evidenceUntrue = .negated ∨ f.intentionallyFabricated = .established := by
  unfold art306NotFabricatedExclusion
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art306_not_fabricated_exclusion_edges :
    art306NotFabricatedExclusion.expected ⟨.established, .negated⟩ = .established ∧
    art306NotFabricatedExclusion.expected ⟨.established, .established⟩ = .negated ∧
    art306NotFabricatedExclusion.expected ⟨.negated, .negated⟩ = .negated ∧
    art306NotFabricatedExclusion.expected ⟨.negated, .established⟩ = .negated ∧
    art306NotFabricatedExclusion.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art306NotFabricatedExclusion.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art306DefenderEvidenceElements.reading.source.provision.article.base,
        art306DefenderEvidenceElements.reading.source.provision.paragraph),
      (art306PenaltyTiers.reading.source.provision.article.base,
        art306PenaltyTiers.reading.source.provision.paragraph),
      (art306BasicFixedTermBounds.reading.source.provision.article.base,
        art306BasicFixedTermBounds.reading.source.provision.paragraph),
      (art306AggravatedFixedTermBounds.reading.source.provision.article.base,
        art306AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art306NotFabricatedExclusion.reading.source.provision.article.base,
        art306NotFabricatedExclusion.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(306, "1"), (306, "1"), (306, "1"), (306, "1"), (306, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art306BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art306AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalDefenderEvidence
