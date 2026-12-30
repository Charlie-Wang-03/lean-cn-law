import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百二十条：组织、领导、参加恐怖组织罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二章：
组织、领导恐怖活动组织的，处十年以上有期徒刑或者无期徒刑，并处没收财产；
积极参加的，处三年以上十年以下有期徒刑，并处罚金；
其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，可以并处罚金。
犯前款罪并实施杀人、爆炸、绑架等犯罪的，依照数罪并罚的规定处罚。

本模块按「三档法定刑 → 三档有期徒刑幅度」核验第120条：
三档以角色划分且互斥——组织、领导者（十年以上或者无期）；
积极参加者（三年以上十年以下）；其他参加者（三年以下、拘役、管制或者剥夺政治权利）。
三档均由“组织、领导”“积极参加”“其他参加”的角色事实推定，其他参加者以不属于组织、领导
且非积极参加者为限。有期徒刑月数依第45条与第99条核定（120–180 / 36–120 / 6–36）；
无期徒刑、附加刑（没收财产、罚金）、拘役、管制、剥夺政治权利与第二款数罪并罚不在本模型。

本模块不认定立法缺陷。“恐怖活动组织”“组织、领导”“积极参加”“其他参加”的认定，
第二款数罪并罚、与第120条之一至之六等罪的竞合、自首立功与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalTerroristOrganization

open CnLaw CnLaw.Organization

/-! ## 一、第120条：三档法定刑（以角色划分） -/

@[legal_model] structure TerroristOrganizationRoleFacts where
  /-- 组织、领导恐怖活动组织。 -/
  organizesOrLeads : FactStatus
  /-- 积极参加恐怖活动组织。 -/
  activelyParticipates : FactStatus
  /-- 其他参加恐怖活动组织。 -/
  otherwiseParticipates : FactStatus
  deriving DecidableEq, Repr

/-- 第120条三档法定刑分量：第一分量为“十年以上有期徒刑或者无期徒刑”的组织、领导者档，
第二分量为“三年以上十年以下有期徒刑”的积极参加者档，
第三分量为“三年以下有期徒刑、拘役、管制或者剥夺政治权利”的其他参加者档。 -/
@[legal_model] def art120PenaltyTiers :
    LegalModel (TerroristOrganizationRoleFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 120 "1"
       "组织、领导恐怖活动组织的，处十年以上有期徒刑或者无期徒刑，并处没收财产；积极参加的，处三年以上十年以下有期徒刑，并处罚金；其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，可以并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "组织、领导恐怖活动组织的，进入十年以上有期徒刑或者无期徒刑档；积极参加的，进入三年以上十年以下有期徒刑档；其他参加的，进入三年以下有期徒刑、拘役、管制或者剥夺政治权利档；三档互斥。"
     scopeNote := "只核第120条第一款的三档法定刑选择：组织、领导者档以“组织、领导”成立为准；积极参加者档以不属于组织、领导且“积极参加”成立为准；其他参加者档以不属于组织、领导、非积极参加且“其他参加”成立为准；“恐怖活动组织”“组织、领导”“积极参加”“其他参加”的认定由外部事实或有权解释核定；第二款数罪并罚与附加刑不在本模型。"
     assumptions := ["“积极参加”“其他参加”均为参加恐怖活动组织的角色事实；其他参加者档以组织、领导不成立且积极参加不成立为前提（条文的“其他参加的”）。"]
     externalFacts := ["是否组织、领导恐怖活动组织，是否积极参加恐怖活动组织，是否其他参加恐怖活动组织。"] },
   fun f =>
     (f.organizesOrLeads,
      (f.organizesOrLeads.not).and f.activelyParticipates,
      ((f.organizesOrLeads.not).and (f.activelyParticipates.not)).and f.otherwiseParticipates)⟩

theorem art120_penalty_tiers_iff (f : TerroristOrganizationRoleFacts) :
    ((art120PenaltyTiers.expected f).1 = .established ↔
      f.organizesOrLeads = .established) ∧
    ((art120PenaltyTiers.expected f).2.1 = .established ↔
      f.organizesOrLeads = .negated ∧ f.activelyParticipates = .established) ∧
    ((art120PenaltyTiers.expected f).2.2 = .established ↔
      f.organizesOrLeads = .negated ∧ f.activelyParticipates = .negated ∧
        f.otherwiseParticipates = .established) := by
  unfold art120PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art120_penalty_tiers_negated_iff (f : TerroristOrganizationRoleFacts) :
    ((art120PenaltyTiers.expected f).1 = .negated ↔
      f.organizesOrLeads = .negated) ∧
    ((art120PenaltyTiers.expected f).2.1 = .negated ↔
      f.organizesOrLeads = .established ∨ f.activelyParticipates = .negated) ∧
    ((art120PenaltyTiers.expected f).2.2 = .negated ↔
      f.organizesOrLeads = .established ∨ f.activelyParticipates = .established ∨
        f.otherwiseParticipates = .negated) := by
  unfold art120PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art120_penalty_tiers_exclusive (f : TerroristOrganizationRoleFacts) :
    (¬ ((art120PenaltyTiers.expected f).1 = .established ∧
        (art120PenaltyTiers.expected f).2.1 = .established)) ∧
    (¬ ((art120PenaltyTiers.expected f).1 = .established ∧
        (art120PenaltyTiers.expected f).2.2 = .established)) ∧
    (¬ ((art120PenaltyTiers.expected f).2.1 = .established ∧
        (art120PenaltyTiers.expected f).2.2 = .established)) := by
  cases f with
  | mk o a p => cases o <;> cases a <;> cases p <;> decide

theorem art120_penalty_tiers_edges :
    (art120PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art120PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art120PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art120PenaltyTiers.expected ⟨.negated, .established, .negated⟩).1 = .negated ∧
    (art120PenaltyTiers.expected ⟨.negated, .established, .negated⟩).2.1 = .established ∧
    (art120PenaltyTiers.expected ⟨.negated, .established, .negated⟩).2.2 = .negated ∧
    (art120PenaltyTiers.expected ⟨.negated, .negated, .established⟩).1 = .negated ∧
    (art120PenaltyTiers.expected ⟨.negated, .negated, .established⟩).2.1 = .negated ∧
    (art120PenaltyTiers.expected ⟨.negated, .negated, .established⟩).2.2 = .established ∧
    (art120PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).1 = .negated ∧
    (art120PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).2.1 = .negated ∧
    (art120PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).2.2 = .negated ∧
    (art120PenaltyTiers.expected ⟨.undetermined, .established, .negated⟩).1 = .undetermined ∧
    (art120PenaltyTiers.expected ⟨.undetermined, .established, .negated⟩).2.1 = .undetermined ∧
    (art120PenaltyTiers.expected ⟨.undetermined, .established, .negated⟩).2.2 = .negated := by
  decide

/-! ## 二、第120条有期徒刑幅度：十年以上 / 三年以上十年以下 / 三年以下（第45条、第99条） -/

@[legal_model] structure TerroristOrganizationFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art120OrganizesOrLeadsFixedTermBounds :
    LegalModel (TerroristOrganizationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 120 "1"
       "组织、领导恐怖活动组织的，处十年以上有期徒刑或者无期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，组织、领导者档“十年以上”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上以120个月为下限并包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第120条组织、领导者档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（第45条十五年上限、第99条“以上”包括本数；无期徒刑不在本模型）。"
     scopeNote := "只核第120条组织、领导者档有期徒刑的下限与第45条上限；无期徒刑、没收财产、数罪并罚及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art120_organizes_or_leads_fixed_term_bounds_iff (f : TerroristOrganizationFixedTermFacts) :
    art120OrganizesOrLeadsFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art120OrganizesOrLeadsFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art120_organizes_or_leads_fixed_term_bounds_negated_iff
    (f : TerroristOrganizationFixedTermFacts) :
    art120OrganizesOrLeadsFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art120OrganizesOrLeadsFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art120_organizes_or_leads_fixed_term_bounds_edges :
    art120OrganizesOrLeadsFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art120OrganizesOrLeadsFixedTermBounds.expected ⟨120⟩ = .established ∧
    art120OrganizesOrLeadsFixedTermBounds.expected ⟨180⟩ = .established ∧
    art120OrganizesOrLeadsFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

@[legal_model] def art120ActivelyParticipatesFixedTermBounds :
    LegalModel (TerroristOrganizationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 120 "1"
       "积极参加的，处三年以上十年以下有期徒刑"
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
     conclusion := "第120条积极参加者档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第120条积极参加者档有期徒刑的闭区间与第45条总则幅度；罚金、数罪并罚及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art120_actively_participates_fixed_term_bounds_iff
    (f : TerroristOrganizationFixedTermFacts) :
    art120ActivelyParticipatesFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art120ActivelyParticipatesFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art120_actively_participates_fixed_term_bounds_negated_iff
    (f : TerroristOrganizationFixedTermFacts) :
    art120ActivelyParticipatesFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art120ActivelyParticipatesFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art120_actively_participates_fixed_term_bounds_edges :
    art120ActivelyParticipatesFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art120ActivelyParticipatesFixedTermBounds.expected ⟨36⟩ = .established ∧
    art120ActivelyParticipatesFixedTermBounds.expected ⟨120⟩ = .established ∧
    art120ActivelyParticipatesFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art120OtherwiseParticipatesFixedTermBounds :
    LegalModel (TerroristOrganizationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 120 "1"
       "其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第120条其他参加者档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利与罚金不在本模型。"
     scopeNote := "只核第120条其他参加者档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art120_otherwise_participates_fixed_term_bounds_iff
    (f : TerroristOrganizationFixedTermFacts) :
    art120OtherwiseParticipatesFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art120OtherwiseParticipatesFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art120_otherwise_participates_fixed_term_bounds_negated_iff
    (f : TerroristOrganizationFixedTermFacts) :
    art120OtherwiseParticipatesFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art120OtherwiseParticipatesFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art120_otherwise_participates_fixed_term_bounds_edges :
    art120OtherwiseParticipatesFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art120OtherwiseParticipatesFixedTermBounds.expected ⟨6⟩ = .established ∧
    art120OtherwiseParticipatesFixedTermBounds.expected ⟨36⟩ = .established ∧
    art120OtherwiseParticipatesFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art120PenaltyTiers.reading.source.provision.article,
        art120PenaltyTiers.reading.source.provision.paragraph),
      (art120OrganizesOrLeadsFixedTermBounds.reading.source.provision.article,
        art120OrganizesOrLeadsFixedTermBounds.reading.source.provision.paragraph),
      (art120ActivelyParticipatesFixedTermBounds.reading.source.provision.article,
        art120ActivelyParticipatesFixedTermBounds.reading.source.provision.paragraph),
      (art120OtherwiseParticipatesFixedTermBounds.reading.source.provision.article,
        art120OtherwiseParticipatesFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((120 : ArticleId), "1"), ((120 : ArticleId), "1"),
       ((120 : ArticleId), "1"), ((120 : ArticleId), "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art120OrganizesOrLeadsFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art120ActivelyParticipatesFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art120OtherwiseParticipatesFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalTerroristOrganization
