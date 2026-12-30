import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百二十条之二：准备实施恐怖活动罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二章：
有下列情形之一的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；
情节严重的，处五年以上有期徒刑，并处罚金或者没收财产：
（一）为实施恐怖活动准备凶器、危险物品或者其他工具的；
（二）组织恐怖活动培训或者积极参加恐怖活动培训的；
（三）为实施恐怖活动与境外恐怖活动组织或者人员联络的；
（四）为实施恐怖活动进行策划或者其他准备的。
有前款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度」核验第120条之二：
构成要件为四项行为择一；两档法定刑（五年以下 / 情节严重五年以上）互斥；
有期徒刑月数依第45条与第99条核定（基本档 6–60 个月、加重档 60–180 个月）；
“同时构成其他犯罪的，依照处罚较重的规定定罪处罚”的择一重处理不在本模型。

本模块不认定立法缺陷。“为实施恐怖活动”“凶器、危险物品或者其他工具”“恐怖活动培训”
“境外恐怖活动组织或者人员”“策划或者其他准备”“情节严重”的认定，与他罪的竞合与择一重、
附加刑、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPreparingTerroristActivities

open CnLaw CnLaw.Organization

/-! ## 一、第120条之二：准备实施恐怖活动罪的构成要件（四行为择一） -/

@[legal_model] structure PreparingTerroristElementFacts where
  /-- 为实施恐怖活动准备凶器、危险物品或者其他工具。 -/
  preparesWeaponsOrTools : FactStatus
  /-- 组织恐怖活动培训或者积极参加恐怖活动培训。 -/
  organizesOrActivelyParticipatesInTraining : FactStatus
  /-- 为实施恐怖活动与境外恐怖活动组织或者人员联络。 -/
  contactsOverseasTerroristOrganizationOrPersonnel : FactStatus
  /-- 为实施恐怖活动进行策划或者其他准备。 -/
  plansOrOtherPreparation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art120_2PreparingTerroristElements :
    LegalModel (PreparingTerroristElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 2) "1"
       "有下列情形之一的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产：（一）为实施恐怖活动准备凶器、危险物品或者其他工具的；（二）组织恐怖活动培训或者积极参加恐怖活动培训的；（三）为实施恐怖活动与境外恐怖活动组织或者人员联络的；（四）为实施恐怖活动进行策划或者其他准备的。"
     methods := [.literal]
     conclusion := "有第120条之二所列四项行为之一（准备凶器、危险物品或者其他工具；组织或者积极参加恐怖活动培训；与境外恐怖活动组织或者人员联络；进行策划或者其他准备）的，准备实施恐怖活动罪的构成要件成立；四项均不成立的不成立。"
     scopeNote := "只核第120条之二第一款的四项行为择一；四项行为的实质认定、“凶器、危险物品或者其他工具”“境外恐怖活动组织或者人员”“策划或者其他准备”的范围由外部事实或有权解释核定；第二款“同时构成其他犯罪的，依照处罚较重的规定定罪处罚”的择一重处理不在本模型。"
     externalFacts := ["是否为实施恐怖活动准备凶器、危险物品或者其他工具，是否组织或者积极参加恐怖活动培训，是否为实施恐怖活动与境外恐怖活动组织或者人员联络，是否为实施恐怖活动进行策划或者其他准备。"] },
   fun f =>
     ((f.preparesWeaponsOrTools.or f.organizesOrActivelyParticipatesInTraining).or
       f.contactsOverseasTerroristOrganizationOrPersonnel).or f.plansOrOtherPreparation⟩

theorem art120_2_preparing_terrorist_elements_iff (f : PreparingTerroristElementFacts) :
    art120_2PreparingTerroristElements.expected f = .established ↔
      f.preparesWeaponsOrTools = .established ∨
        f.organizesOrActivelyParticipatesInTraining = .established ∨
          f.contactsOverseasTerroristOrganizationOrPersonnel = .established ∨
            f.plansOrOtherPreparation = .established := by
  unfold art120_2PreparingTerroristElements
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art120_2_preparing_terrorist_elements_negated_iff (f : PreparingTerroristElementFacts) :
    art120_2PreparingTerroristElements.expected f = .negated ↔
      f.preparesWeaponsOrTools = .negated ∧
        f.organizesOrActivelyParticipatesInTraining = .negated ∧
          f.contactsOverseasTerroristOrganizationOrPersonnel = .negated ∧
            f.plansOrOtherPreparation = .negated := by
  unfold art120_2PreparingTerroristElements
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art120_2_preparing_terrorist_elements_edges :
    art120_2PreparingTerroristElements.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art120_2PreparingTerroristElements.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art120_2PreparingTerroristElements.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art120_2PreparingTerroristElements.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art120_2PreparingTerroristElements.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art120_2PreparingTerroristElements.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第120条之二：两档法定刑 -/

@[legal_model] structure PreparingTerroristPenaltyFacts where
  /-- 第120条之二的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第120条之二两档法定刑分量：第一分量为“五年以下有期徒刑、拘役、管制或者剥夺政治权利”基本档，
第二分量为“五年以上有期徒刑”加重档。 -/
@[legal_model] def art120_2PenaltyTiers :
    LegalModel (PreparingTerroristPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 2) "1"
       "处五年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节不严重的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且情节严重的，处五年以上有期徒刑。"
     scopeNote := "只核第120条之二第一款的两档法定刑选择；“情节严重”的认定与附加刑（罚金、剥夺政治权利、没收财产）不在本模型。"
     externalFacts := ["准备实施恐怖活动罪的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art120_2_penalty_tiers_iff (f : PreparingTerroristPenaltyFacts) :
    ((art120_2PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art120_2PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art120_2PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art120_2_penalty_tiers_negated_iff (f : PreparingTerroristPenaltyFacts) :
    ((art120_2PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art120_2PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art120_2PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art120_2_penalty_tiers_exclusive (f : PreparingTerroristPenaltyFacts) :
    ¬ ((art120_2PenaltyTiers.expected f).1 = .established ∧
        (art120_2PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art120_2_penalty_tiers_edges :
    (art120_2PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art120_2PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art120_2PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art120_2PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art120_2PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art120_2PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art120_2PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art120_2PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第120条之二有期徒刑幅度：五年以下 6–60 月、五年以上 60–180 月（第45条、第99条） -/

@[legal_model] structure PreparingTerroristFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art120_2BasicFixedTermBounds :
    LegalModel (PreparingTerroristFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 2) "1"
       "处五年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第120条之二基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制、剥夺政治权利与罚金不在本模型。"
     scopeNote := "只核第120条之二基本档有期徒刑的闭区间与第45条总则幅度；其他主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art120_2_basic_fixed_term_bounds_iff (f : PreparingTerroristFixedTermFacts) :
    art120_2BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art120_2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art120_2_basic_fixed_term_bounds_negated_iff (f : PreparingTerroristFixedTermFacts) :
    art120_2BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art120_2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art120_2_basic_fixed_term_bounds_edges :
    art120_2BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art120_2BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art120_2BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art120_2BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art120_2AggravatedFixedTermBounds :
    LegalModel (PreparingTerroristFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 2) "1"
       "情节严重的，处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，加重档“五年以上”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上以60个月为下限并包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第120条之二加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（第45条十五年上限、第99条“以上”包括本数）。"
     scopeNote := "只核第120条之二加重档有期徒刑的下限与第45条上限；减轻处罚、数罪并罚及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art120_2_aggravated_fixed_term_bounds_iff (f : PreparingTerroristFixedTermFacts) :
    art120_2AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art120_2AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art120_2_aggravated_fixed_term_bounds_negated_iff (f : PreparingTerroristFixedTermFacts) :
    art120_2AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art120_2AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art120_2_aggravated_fixed_term_bounds_edges :
    art120_2AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art120_2AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art120_2AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art120_2AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art120_2PreparingTerroristElements.reading.source.provision.article,
        art120_2PreparingTerroristElements.reading.source.provision.paragraph),
      (art120_2PenaltyTiers.reading.source.provision.article,
        art120_2PenaltyTiers.reading.source.provision.paragraph),
      (art120_2BasicFixedTermBounds.reading.source.provision.article,
        art120_2BasicFixedTermBounds.reading.source.provision.paragraph),
      (art120_2AggravatedFixedTermBounds.reading.source.provision.article,
        art120_2AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 120 2 : ArticleId), "1"), ((.inserted 120 2 : ArticleId), "1"),
       ((.inserted 120 2 : ArticleId), "1"), ((.inserted 120 2 : ArticleId), "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art120_2BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art120_2AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalPreparingTerroristActivities
