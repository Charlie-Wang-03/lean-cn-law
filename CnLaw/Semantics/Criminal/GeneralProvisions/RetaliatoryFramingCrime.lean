import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百五十四条：报复陷害罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
国家机关工作人员滥用职权、假公济私，对控告人、申诉人、批评人、举报人实行报复陷害的，
处二年以下有期徒刑或者拘役；情节严重的，处二年以上七年以下有期徒刑。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度」核验第254条：
构成要件为“国家机关工作人员 ∧ 滥用职权、假公济私 ∧ 对控告人、申诉人、批评人、举报人实行报复陷害”；
两档法定刑为二年以下（基本档）与二年以上七年以下（情节严重的加重档），互斥；
有期徒刑月数依第45条与第99条核定（6–24 / 24–84）。

本模块不认定立法缺陷。“国家机关工作人员”“滥用职权、假公济私”“控告人、申诉人、批评人、举报人”
“报复陷害”“情节严重”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalRetaliatoryFraming

open CnLaw CnLaw.Organization

/-! ## 一、第254条：报复陷害罪的构成要件 -/

@[legal_model] structure RetaliatoryFramingFacts where
  /-- 国家机关工作人员。 -/
  isStateFunctionary : FactStatus
  /-- 滥用职权、假公济私。 -/
  abusesPowerOrOffice : FactStatus
  /-- 对控告人、申诉人、批评人、举报人实行报复陷害。 -/
  retaliatesAgainstComplainant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art254RetaliatoryFramingElements :
    LegalModel (RetaliatoryFramingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 254 "1"
       "国家机关工作人员滥用职权、假公济私，对控告人、申诉人、批评人、举报人实行报复陷害的，处二年以下有期徒刑或者拘役；情节严重的，处二年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "国家机关工作人员滥用职权、假公济私，对控告人、申诉人、批评人、举报人实行报复陷害的，第254条报复陷害罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第254条的构成要件：国家机关工作人员、滥用职权、假公济私、对控告人、申诉人、批评人、举报人实行报复陷害三者并存时成立；“国家机关工作人员”“滥用职权、假公济私”“控告人、申诉人、批评人、举报人”“报复陷害”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家机关工作人员，是否滥用职权、假公济私，是否对控告人、申诉人、批评人、举报人实行报复陷害。"] },
   fun f =>
     (f.isStateFunctionary.and f.abusesPowerOrOffice).and f.retaliatesAgainstComplainant⟩

theorem art254_retaliatory_framing_elements_iff (f : RetaliatoryFramingFacts) :
    art254RetaliatoryFramingElements.expected f = .established ↔
      f.isStateFunctionary = .established ∧
        f.abusesPowerOrOffice = .established ∧
          f.retaliatesAgainstComplainant = .established := by
  unfold art254RetaliatoryFramingElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art254_retaliatory_framing_elements_negated_iff (f : RetaliatoryFramingFacts) :
    art254RetaliatoryFramingElements.expected f = .negated ↔
      f.isStateFunctionary = .negated ∨
        f.abusesPowerOrOffice = .negated ∨
          f.retaliatesAgainstComplainant = .negated := by
  unfold art254RetaliatoryFramingElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art254_retaliatory_framing_elements_edges :
    art254RetaliatoryFramingElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art254RetaliatoryFramingElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art254RetaliatoryFramingElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art254RetaliatoryFramingElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art254RetaliatoryFramingElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第254条：两档法定刑 -/

@[legal_model] structure RetaliatoryFramingPenaltyFacts where
  /-- 第254条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第254条两档法定刑分量：第一分量为“二年以下有期徒刑或者拘役”基本档，
第二分量为“二年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art254PenaltyTiers :
    LegalModel (RetaliatoryFramingPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 254 "1"
       "处二年以下有期徒刑或者拘役；情节严重的，处二年以上七年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节不严重的，处二年以下有期徒刑或者拘役；构成要件成立且情节严重的，处二年以上七年以下有期徒刑。"
     scopeNote := "只核第254条的两档法定刑选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["报复陷害罪的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art254_penalty_tiers_iff (f : RetaliatoryFramingPenaltyFacts) :
    ((art254PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art254PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art254PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art254_penalty_tiers_negated_iff (f : RetaliatoryFramingPenaltyFacts) :
    ((art254PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art254PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art254PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art254_penalty_tiers_exclusive (f : RetaliatoryFramingPenaltyFacts) :
    ¬ ((art254PenaltyTiers.expected f).1 = .established ∧
        (art254PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art254_penalty_tiers_edges :
    (art254PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art254PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art254PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art254PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art254PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art254PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art254PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art254PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第254条有期徒刑幅度：二年以下 6–24 月、二年以上七年以下 24–84 月（第45条、第99条） -/

@[legal_model] structure RetaliatoryFramingFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art254BasicFixedTermBounds :
    LegalModel (RetaliatoryFramingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 254 "1"
       "处二年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，基本档二年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下以24个月为上界且包括24个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第254条基本档“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第254条基本档有期徒刑的闭区间与第45条总则幅度；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24))⟩

theorem art254_basic_fixed_term_bounds_iff (f : RetaliatoryFramingFixedTermFacts) :
    art254BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24 := by
  unfold art254BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art254_basic_fixed_term_bounds_negated_iff (f : RetaliatoryFramingFixedTermFacts) :
    art254BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 24 < f.sentencedMonths := by
  unfold art254BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art254_basic_fixed_term_bounds_edges :
    art254BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art254BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art254BasicFixedTermBounds.expected ⟨24⟩ = .established ∧
    art254BasicFixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

@[legal_model] def art254AggravatedFixedTermBounds :
    LegalModel (RetaliatoryFramingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 254 "1"
       "情节严重的，处二年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故二年以上七年以下为闭区间 24 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第254条加重档“二年以上七年以下有期徒刑”的宣告刑月数须在 24 至 84 个月之间（含本数）。"
     scopeNote := "只核第254条加重档有期徒刑的闭区间与第45条总则幅度；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (24 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art254_aggravated_fixed_term_bounds_iff (f : RetaliatoryFramingFixedTermFacts) :
    art254AggravatedFixedTermBounds.expected f = .established ↔
      24 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art254AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art254_aggravated_fixed_term_bounds_negated_iff (f : RetaliatoryFramingFixedTermFacts) :
    art254AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 24 ∨ 84 < f.sentencedMonths := by
  unfold art254AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art254_aggravated_fixed_term_bounds_edges :
    art254AggravatedFixedTermBounds.expected ⟨23⟩ = .negated ∧
    art254AggravatedFixedTermBounds.expected ⟨24⟩ = .established ∧
    art254AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art254AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art254RetaliatoryFramingElements.reading.source.provision.article.base,
        art254RetaliatoryFramingElements.reading.source.provision.paragraph),
      (art254PenaltyTiers.reading.source.provision.article.base,
        art254PenaltyTiers.reading.source.provision.paragraph),
      (art254BasicFixedTermBounds.reading.source.provision.article.base,
        art254BasicFixedTermBounds.reading.source.provision.paragraph),
      (art254AggravatedFixedTermBounds.reading.source.provision.article.base,
        art254AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(254, "1"), (254, "1"), (254, "1"), (254, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art254BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art254AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalRetaliatoryFraming
