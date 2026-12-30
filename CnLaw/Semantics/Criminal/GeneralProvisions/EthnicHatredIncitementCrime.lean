import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百四十九条：煽动民族仇恨、民族歧视罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
煽动民族仇恨、民族歧视，情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；
情节特别严重的，处三年以上十年以下有期徒刑。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度」核验第249条：
构成要件为“（煽动民族仇恨 ∨ 煽动民族歧视） ∧ 情节严重”；
两档法定刑为三年以下（基本档）与三年以上十年以下（情节特别严重的加重档），互斥；
有期徒刑月数依第45条与第99条核定（6–36 / 36–120）。

本模块不认定立法缺陷。“煽动民族仇恨”“煽动民族歧视”“情节严重”“情节特别严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalEthnicHatredIncitement

open CnLaw CnLaw.Organization

/-! ## 一、第249条：煽动民族仇恨、民族歧视罪的构成要件 -/

@[legal_model] structure EthnicHatredIncitementFacts where
  /-- 煽动民族仇恨。 -/
  incitesEthnicHatred : FactStatus
  /-- 煽动民族歧视。 -/
  incitesEthnicDiscrimination : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art249EthnicHatredIncitementElements :
    LegalModel (EthnicHatredIncitementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 249 "1"
       "煽动民族仇恨、民族歧视，情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节特别严重的，处三年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "煽动民族仇恨、民族歧视，情节严重的，第249条煽动民族仇恨、民族歧视罪的构成要件成立；煽动行为或情节严重不成立的不成立。"
     scopeNote := "只核第249条的构成要件：（煽动民族仇恨 ∨ 煽动民族歧视） ∧ 情节严重；“煽动民族仇恨”“煽动民族歧视”“情节严重”的认定由外部事实或有权解释核定；两档法定刑另由本模块相应模型核定。"
     externalFacts := ["是否煽动民族仇恨，是否煽动民族歧视，是否情节严重。"] },
   fun f =>
     (f.incitesEthnicHatred.or f.incitesEthnicDiscrimination).and f.seriousCircumstances⟩

theorem art249_ethnic_hatred_incitement_elements_iff (f : EthnicHatredIncitementFacts) :
    art249EthnicHatredIncitementElements.expected f = .established ↔
      (f.incitesEthnicHatred = .established ∨ f.incitesEthnicDiscrimination = .established) ∧
      f.seriousCircumstances = .established := by
  unfold art249EthnicHatredIncitementElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art249_ethnic_hatred_incitement_elements_negated_iff
    (f : EthnicHatredIncitementFacts) :
    art249EthnicHatredIncitementElements.expected f = .negated ↔
      (f.incitesEthnicHatred = .negated ∧ f.incitesEthnicDiscrimination = .negated) ∨
      f.seriousCircumstances = .negated := by
  unfold art249EthnicHatredIncitementElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art249_ethnic_hatred_incitement_elements_edges :
    art249EthnicHatredIncitementElements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art249EthnicHatredIncitementElements.expected ⟨.negated, .established, .established⟩ = .established ∧
    art249EthnicHatredIncitementElements.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art249EthnicHatredIncitementElements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art249EthnicHatredIncitementElements.expected ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art249EthnicHatredIncitementElements.expected ⟨.established, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第249条两档法定刑：基本档与情节特别严重的加重档 -/

@[legal_model] structure EthnicHatredIncitementPenaltyFacts where
  /-- 第249条的构成要件成立（含情节严重）。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第249条两档法定刑分量：第一分量为“三年以下有期徒刑、拘役、管制或者剥夺政治权利”基本档，
第二分量为“情节特别严重的，处三年以上十年以下有期徒刑”加重档。 -/
@[legal_model] def art249PenaltyTiers :
    LegalModel (EthnicHatredIncitementPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 249 "1"
       "煽动民族仇恨、民族歧视，情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节特别严重的，处三年以上十年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节非特别严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且情节特别严重的，处三年以上十年以下有期徒刑。"
     scopeNote := "只核第249条的两档法定刑选择；“情节特别严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["煽动民族仇恨、民族歧视罪的构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art249_penalty_tiers_iff (f : EthnicHatredIncitementPenaltyFacts) :
    ((art249PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art249PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art249PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art249_penalty_tiers_negated_iff (f : EthnicHatredIncitementPenaltyFacts) :
    ((art249PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art249PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art249PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art249_penalty_tiers_exclusive (f : EthnicHatredIncitementPenaltyFacts) :
    ¬ ((art249PenaltyTiers.expected f).1 = .established ∧
        (art249PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art249_penalty_tiers_edges :
    (art249PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art249PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art249PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art249PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art249PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art249PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art249PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art249PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第249条有期徒刑幅度：基本档 6–36 月、加重档 36–120 月（第45条、第99条） -/

@[legal_model] structure EthnicHatredIncitementFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art249BasicFixedTermBounds :
    LegalModel (EthnicHatredIncitementFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 249 "1"
       "处三年以下有期徒刑、拘役、管制或者剥夺政治权利"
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
     conclusion := "第249条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第249条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利等主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art249_basic_fixed_term_bounds_iff (f : EthnicHatredIncitementFixedTermFacts) :
    art249BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art249BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art249_basic_fixed_term_bounds_negated_iff (f : EthnicHatredIncitementFixedTermFacts) :
    art249BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art249BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art249_basic_fixed_term_bounds_edges :
    art249BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art249BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art249BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art249BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art249AggravatedFixedTermBounds :
    LegalModel (EthnicHatredIncitementFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 249 "1"
       "情节特别严重的，处三年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上十年以下为闭区间 36 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第249条加重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第249条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art249_aggravated_fixed_term_bounds_iff (f : EthnicHatredIncitementFixedTermFacts) :
    art249AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art249AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art249_aggravated_fixed_term_bounds_negated_iff (f : EthnicHatredIncitementFixedTermFacts) :
    art249AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art249AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art249_aggravated_fixed_term_bounds_edges :
    art249AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art249AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art249AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art249AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art249EthnicHatredIncitementElements.reading.source.provision.article.base,
        art249EthnicHatredIncitementElements.reading.source.provision.paragraph),
      (art249PenaltyTiers.reading.source.provision.article.base,
        art249PenaltyTiers.reading.source.provision.paragraph),
      (art249BasicFixedTermBounds.reading.source.provision.article.base,
        art249BasicFixedTermBounds.reading.source.provision.paragraph),
      (art249AggravatedFixedTermBounds.reading.source.provision.article.base,
        art249AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(249, "1"), (249, "1"), (249, "1"), (249, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art249BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art249AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalEthnicHatredIncitement
