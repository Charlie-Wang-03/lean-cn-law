import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百九十四条：组织、领导、参加黑社会性质组织罪等

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第二百九十四条第一款：组织、领导黑社会性质的组织的，处七年以上有期徒刑，并处没收财产；
积极参加的，处三年以上七年以下有期徒刑，可以并处罚金或者没收财产；其他参加的，处三年以下有期徒刑、
拘役、管制或者剥夺政治权利，可以并处罚金。
第二款：境外的黑社会组织的人员到中华人民共和国境内发展组织成员的，处三年以上十年以下有期徒刑。
第三款：国家机关工作人员包庇黑社会性质的组织，或者纵容黑社会性质的组织进行违法犯罪活动的，
处五年以下有期徒刑；情节严重的，处五年以上有期徒刑。
第四款：犯前三款罪又有其他犯罪行为的，依照数罪并罚的规定处罚。
第五款：黑社会性质的组织应当同时具备以下特征：
（一）形成较稳定的犯罪组织，人数较多，有明确的组织者、领导者，骨干成员基本固定；
（二）有组织地通过违法犯罪活动或者其他手段获取经济利益，具有一定的经济实力，以支持该组织的活动；
（三）以暴力、威胁或者其他手段，有组织地多次进行违法犯罪活动，为非作恶，欺压、残害群众；
（四）通过实施违法犯罪活动，或者利用国家工作人员的包庇或者纵容，称霸一方，在一定区域或者行业内，
形成非法控制或者重大影响，严重破坏经济、社会生活秩序。

本模块按「第1款构成要件 → 第1款三档法定刑 → 第1款三档有期徒刑幅度 → 第2款入境发展黑社会组织罪
构成要件与有期徒刑幅度 → 第3款包庇、纵容黑社会性质组织罪构成要件、两档法定刑与有期徒刑幅度 →
第4款数罪并罚规则 → 第5款黑社会性质组织的四项特征」核验第294条：
第1款三档法定刑为组织、领导档（七年以上有期徒刑，并处没收财产）、积极参加档（三年以上七年以下有期徒刑）、
其他参加档（三年以下有期徒刑、拘役、管制或者剥夺政治权利），按“组织、领导 → 积极参加 → 其他参加”
的角色划分互斥；有期徒刑月数依第45条与第99条核定（组织、领导档 84–180 个月、积极参加档 36–84 个月、
其他参加档 6–36 个月、第2款 36–120 个月、第3款 6–60 个月与 60–180 个月）。

本模块不认定立法缺陷。“组织、领导”“积极参加”“其他参加”“黑社会性质的组织”第（一）至（四）项
特征的认定，“境外”“发展组织成员”“国家机关工作人员”“包庇”“纵容”“违法犯罪活动”“情节严重”
“其他犯罪行为”的认定，“没收财产”“罚金”“拘役、管制、剥夺政治权利”的适用，自首立功、
数罪并罚的具体刑期计算与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalMafiaOrganization

open CnLaw CnLaw.Organization

/-! ## 一、第294条第1款：组织、领导、参加黑社会性质组织罪的构成要件 -/

@[legal_model] structure MafiaOrganizationElementsFacts where
  /-- 组织、领导。 -/
  organizesOrLeads : FactStatus
  /-- 积极参加。 -/
  activelyParticipates : FactStatus
  /-- 其他参加。 -/
  otherwiseParticipates : FactStatus
  /-- 对象为黑社会性质的组织。 -/
  targetIsMafiaNatureOrganization : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art294_1Elements :
    LegalModel (MafiaOrganizationElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 294 "1"
       "组织、领导黑社会性质的组织的，处七年以上有期徒刑，并处没收财产；积极参加的，处三年以上七年以下有期徒刑，可以并处罚金或者没收财产；其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，可以并处罚金。"
     methods := [.literal]
     conclusion := "组织、领导黑社会性质的组织，或者积极参加，或者其他参加，且对象为黑社会性质组织的，第294条第1款组织、领导、参加黑社会性质组织罪的构成要件成立；三类行为均不成立或者对象不是黑社会性质组织的不成立。"
     scopeNote := "只核第294条第1款的构成要件：（组织、领导 ∨ 积极参加 ∨ 其他参加）∧ 对象为黑社会性质的组织；三类行为的认定、黑社会性质组织的认定（并见第5款特征模型）由外部事实或有权解释核定。"
     externalFacts := ["是否实施组织、领导行为，是否积极参加，是否其他参加，对象是否属于黑社会性质的组织。"] },
   fun f =>
     f.targetIsMafiaNatureOrganization.and
       (f.organizesOrLeads.or (f.activelyParticipates.or f.otherwiseParticipates))⟩

theorem art294_1_elements_iff (f : MafiaOrganizationElementsFacts) :
    art294_1Elements.expected f = .established ↔
      f.targetIsMafiaNatureOrganization = .established ∧
        (f.organizesOrLeads = .established ∨
          f.activelyParticipates = .established ∨
          f.otherwiseParticipates = .established) := by
  unfold art294_1Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art294_1_elements_negated_iff (f : MafiaOrganizationElementsFacts) :
    art294_1Elements.expected f = .negated ↔
      f.targetIsMafiaNatureOrganization = .negated ∨
        (f.organizesOrLeads = .negated ∧
          f.activelyParticipates = .negated ∧
          f.otherwiseParticipates = .negated) := by
  unfold art294_1Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art294_1_elements_edges :
    art294_1Elements.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art294_1Elements.expected ⟨.negated, .established, .negated, .established⟩ = .established ∧
    art294_1Elements.expected ⟨.negated, .negated, .established, .established⟩ = .established ∧
    art294_1Elements.expected ⟨.negated, .negated, .negated, .established⟩ = .negated ∧
    art294_1Elements.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art294_1Elements.expected ⟨.undetermined, .negated, .negated, .established⟩ = .undetermined ∧
    art294_1Elements.expected ⟨.negated, .undetermined, .negated, .established⟩ = .undetermined := by
  decide

/-! ## 二、第294条第1款：三档法定刑（组织、领导档、积极参加档、其他参加档） -/

@[legal_model] structure MafiaOrganizationPenaltyFacts where
  /-- 对象为黑社会性质的组织。 -/
  targetIsMafiaNatureOrganization : FactStatus
  /-- 组织、领导。 -/
  organizesOrLeads : FactStatus
  /-- 积极参加。 -/
  activelyParticipates : FactStatus
  /-- 其他参加。 -/
  otherwiseParticipates : FactStatus
  deriving DecidableEq, Repr

/-- 第294条第1款三档法定刑分量：第一分量为“组织、领导黑社会性质的组织的”组织、领导档，
第二分量为“积极参加的”积极参加档，第三分量为“其他参加的”其他参加档。按文义三档角色依次划分：
组织、领导；积极参加（非组织、领导者）；其他参加（非组织、领导者且非积极参加者）。 -/
@[legal_model] def art294_1PenaltyTiers :
    LegalModel (MafiaOrganizationPenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 294 "1"
       "组织、领导黑社会性质的组织的，处七年以上有期徒刑，并处没收财产；积极参加的，处三年以上七年以下有期徒刑，可以并处罚金或者没收财产；其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，可以并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "对象为黑社会性质的组织且组织、领导的 → 七年以上有期徒刑，并处没收财产；对象为黑社会性质的组织且非组织、领导者而积极参加的 → 三年以上七年以下有期徒刑；对象为黑社会性质的组织且非组织、领导者、非积极参加者的其他参加的 → 三年以下有期徒刑、拘役、管制或者剥夺政治权利；三档互斥。"
     scopeNote := "只核第294条第1款的三档法定刑选择：三档角色按组织、领导 → 积极参加 → 其他参加的先后排他划分；没收财产、罚金、拘役、管制、剥夺政治权利不在本模型。"
     externalFacts := ["对象是否属于黑社会性质的组织，是否组织、领导，是否积极参加，是否其他参加。"] },
   fun f =>
     (f.targetIsMafiaNatureOrganization.and f.organizesOrLeads,
      (f.targetIsMafiaNatureOrganization.and f.organizesOrLeads.not).and f.activelyParticipates,
      ((f.targetIsMafiaNatureOrganization.and f.organizesOrLeads.not).and
        f.activelyParticipates.not).and f.otherwiseParticipates)⟩

theorem art294_1_penalty_tiers_iff (f : MafiaOrganizationPenaltyFacts) :
    ((art294_1PenaltyTiers.expected f).1 = .established ↔
      f.targetIsMafiaNatureOrganization = .established ∧ f.organizesOrLeads = .established) ∧
    ((art294_1PenaltyTiers.expected f).2.1 = .established ↔
      f.targetIsMafiaNatureOrganization = .established ∧ f.organizesOrLeads = .negated ∧
        f.activelyParticipates = .established) ∧
    ((art294_1PenaltyTiers.expected f).2.2 = .established ↔
      f.targetIsMafiaNatureOrganization = .established ∧ f.organizesOrLeads = .negated ∧
        f.activelyParticipates = .negated ∧ f.otherwiseParticipates = .established) := by
  unfold art294_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art294_1_penalty_tiers_negated_iff (f : MafiaOrganizationPenaltyFacts) :
    ((art294_1PenaltyTiers.expected f).1 = .negated ↔
      f.targetIsMafiaNatureOrganization = .negated ∨ f.organizesOrLeads = .negated) ∧
    ((art294_1PenaltyTiers.expected f).2.1 = .negated ↔
      f.targetIsMafiaNatureOrganization = .negated ∨ f.organizesOrLeads = .established ∨
        f.activelyParticipates = .negated) ∧
    ((art294_1PenaltyTiers.expected f).2.2 = .negated ↔
      f.targetIsMafiaNatureOrganization = .negated ∨ f.organizesOrLeads = .established ∨
        f.activelyParticipates = .established ∨ f.otherwiseParticipates = .negated) := by
  unfold art294_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art294_1_penalty_tiers_exclusive (f : MafiaOrganizationPenaltyFacts) :
    ¬ ((art294_1PenaltyTiers.expected f).1 = .established ∧
        (art294_1PenaltyTiers.expected f).2.1 = .established) ∧
    ¬ ((art294_1PenaltyTiers.expected f).1 = .established ∧
        (art294_1PenaltyTiers.expected f).2.2 = .established) ∧
    ¬ ((art294_1PenaltyTiers.expected f).2.1 = .established ∧
        (art294_1PenaltyTiers.expected f).2.2 = .established) := by
  cases f with
  | mk i o a x => cases i <;> cases o <;> cases a <;> cases x <;> decide

theorem art294_1_penalty_tiers_edges :
    (art294_1PenaltyTiers.expected ⟨.established, .established, .negated, .negated⟩).1 = .established ∧
    (art294_1PenaltyTiers.expected ⟨.established, .negated, .established, .negated⟩).2.1 = .established ∧
    (art294_1PenaltyTiers.expected ⟨.established, .negated, .negated, .established⟩).2.2 = .established ∧
    (art294_1PenaltyTiers.expected ⟨.negated, .established, .established, .established⟩).1 = .negated ∧
    (art294_1PenaltyTiers.expected ⟨.negated, .established, .established, .established⟩).2.1 = .negated ∧
    (art294_1PenaltyTiers.expected ⟨.negated, .established, .established, .established⟩).2.2 = .negated ∧
    (art294_1PenaltyTiers.expected ⟨.established, .negated, .negated, .negated⟩).2.2 = .negated ∧
    (art294_1PenaltyTiers.expected ⟨.established, .undetermined, .negated, .negated⟩).1 = .undetermined ∧
    (art294_1PenaltyTiers.expected ⟨.established, .undetermined, .negated, .negated⟩).2.1 = .negated ∧
    (art294_1PenaltyTiers.expected ⟨.established, .undetermined, .negated, .negated⟩).2.2 = .negated ∧
    (art294_1PenaltyTiers.expected ⟨.established, .negated, .negated, .undetermined⟩).2.2 = .undetermined := by
  decide

/-! ## 三、第294条第1款有期徒刑幅度：组织、领导档 84–180 月、积极参加档 36–84 月、其他参加档 6–36 月（第45条、第99条） -/

@[legal_model] structure MafiaFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art294_1OrganizeLeadFixedTermBounds :
    LegalModel (MafiaFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 294 "1"
       "组织、领导黑社会性质的组织的，处七年以上有期徒刑，并处没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第294条第1款组织、领导档“七年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故七年以上有期徒刑的下限为84个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第294条第1款组织、领导档“七年以上有期徒刑”的宣告刑月数须在 84 至 180 个月之间（第99条“以上”包括本数、第45条有期徒刑十五年上限）；没收财产不在本模型。"
     scopeNote := "只核第294条第1款组织、领导档有期徒刑的闭区间（第45条十五年上限、第99条“以上”包括本数）；没收财产、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art294_1_organize_lead_fixed_term_bounds_iff (f : MafiaFixedTermFacts) :
    art294_1OrganizeLeadFixedTermBounds.expected f = .established ↔
      84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art294_1OrganizeLeadFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art294_1_organize_lead_fixed_term_bounds_negated_iff (f : MafiaFixedTermFacts) :
    art294_1OrganizeLeadFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 84 ∨ 180 < f.sentencedMonths := by
  unfold art294_1OrganizeLeadFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art294_1_organize_lead_fixed_term_bounds_edges :
    art294_1OrganizeLeadFixedTermBounds.expected ⟨83⟩ = .negated ∧
    art294_1OrganizeLeadFixedTermBounds.expected ⟨84⟩ = .established ∧
    art294_1OrganizeLeadFixedTermBounds.expected ⟨180⟩ = .established ∧
    art294_1OrganizeLeadFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

@[legal_model] def art294_1ActiveParticipantFixedTermBounds :
    LegalModel (MafiaFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 294 "1"
       "积极参加的，处三年以上七年以下有期徒刑，可以并处罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第294条第1款积极参加档三年以上七年以下在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上七年以下为36至84个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第294条第1款积极参加档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）；罚金与没收财产不在本模型。"
     scopeNote := "只核第294条第1款积极参加档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金与没收财产不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art294_1_active_participant_fixed_term_bounds_iff (f : MafiaFixedTermFacts) :
    art294_1ActiveParticipantFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art294_1ActiveParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art294_1_active_participant_fixed_term_bounds_negated_iff (f : MafiaFixedTermFacts) :
    art294_1ActiveParticipantFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art294_1ActiveParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art294_1_active_participant_fixed_term_bounds_edges :
    art294_1ActiveParticipantFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art294_1ActiveParticipantFixedTermBounds.expected ⟨36⟩ = .established ∧
    art294_1ActiveParticipantFixedTermBounds.expected ⟨84⟩ = .established ∧
    art294_1ActiveParticipantFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art294_1OtherParticipantFixedTermBounds :
    LegalModel (MafiaFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 294 "1"
       "其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，可以并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第294条第1款其他参加档“三年以下有期徒刑”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第294条第1款其他参加档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利与罚金不在本模型。"
     scopeNote := "只核第294条第1款其他参加档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art294_1_other_participant_fixed_term_bounds_iff (f : MafiaFixedTermFacts) :
    art294_1OtherParticipantFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art294_1OtherParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art294_1_other_participant_fixed_term_bounds_negated_iff (f : MafiaFixedTermFacts) :
    art294_1OtherParticipantFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art294_1OtherParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art294_1_other_participant_fixed_term_bounds_edges :
    art294_1OtherParticipantFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art294_1OtherParticipantFixedTermBounds.expected ⟨6⟩ = .established ∧
    art294_1OtherParticipantFixedTermBounds.expected ⟨36⟩ = .established ∧
    art294_1OtherParticipantFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 四、第294条第2款：入境发展黑社会组织罪（构成要件与有期徒刑幅度） -/

@[legal_model] structure IncomingMafiaDevelopmentFacts where
  /-- 系境外的黑社会组织的人员。 -/
  isOverseasMafiaOrganizationMember : FactStatus
  /-- 到中华人民共和国境内发展组织成员。 -/
  developsMembersWithinPrc : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art294_2IncomingDevelopmentElements :
    LegalModel (IncomingMafiaDevelopmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 294 "2"
       "境外的黑社会组织的人员到中华人民共和国境内发展组织成员的，处三年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "境外的黑社会组织的人员到中华人民共和国境内发展组织成员的，第294条第2款入境发展黑社会组织罪的构成要件成立；主体或行为之一不成立的不成立。"
     scopeNote := "只核第294条第2款的构成要件：境外的黑社会组织的人员 ∧ 到中华人民共和国境内发展组织成员；“境外”“黑社会组织”“发展组织成员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于境外的黑社会组织的人员，是否到中华人民共和国境内发展组织成员。"] },
   fun f => f.isOverseasMafiaOrganizationMember.and f.developsMembersWithinPrc⟩

theorem art294_2_incoming_development_elements_iff (f : IncomingMafiaDevelopmentFacts) :
    art294_2IncomingDevelopmentElements.expected f = .established ↔
      f.isOverseasMafiaOrganizationMember = .established ∧
        f.developsMembersWithinPrc = .established := by
  unfold art294_2IncomingDevelopmentElements
  simp only [FactStatus.and_eq_established_iff]

theorem art294_2_incoming_development_elements_negated_iff (f : IncomingMafiaDevelopmentFacts) :
    art294_2IncomingDevelopmentElements.expected f = .negated ↔
      f.isOverseasMafiaOrganizationMember = .negated ∨
        f.developsMembersWithinPrc = .negated := by
  unfold art294_2IncomingDevelopmentElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art294_2_incoming_development_elements_edges :
    art294_2IncomingDevelopmentElements.expected ⟨.established, .established⟩ = .established ∧
    art294_2IncomingDevelopmentElements.expected ⟨.negated, .established⟩ = .negated ∧
    art294_2IncomingDevelopmentElements.expected ⟨.established, .negated⟩ = .negated ∧
    art294_2IncomingDevelopmentElements.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art294_2IncomingDevelopmentElements.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

@[legal_model] def art294_2IncomingDevelopmentFixedTermBounds :
    LegalModel (MafiaFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 294 "2"
       "境外的黑社会组织的人员到中华人民共和国境内发展组织成员的，处三年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第294条第2款三年以上十年以下在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第294条第2款“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第294条第2款有期徒刑的闭区间（第99条“以上”“以下”包括本数）；其他刑罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art294_2_incoming_development_fixed_term_bounds_iff (f : MafiaFixedTermFacts) :
    art294_2IncomingDevelopmentFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art294_2IncomingDevelopmentFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art294_2_incoming_development_fixed_term_bounds_negated_iff
    (f : MafiaFixedTermFacts) :
    art294_2IncomingDevelopmentFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art294_2IncomingDevelopmentFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art294_2_incoming_development_fixed_term_bounds_edges :
    art294_2IncomingDevelopmentFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art294_2IncomingDevelopmentFixedTermBounds.expected ⟨36⟩ = .established ∧
    art294_2IncomingDevelopmentFixedTermBounds.expected ⟨120⟩ = .established ∧
    art294_2IncomingDevelopmentFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 五、第294条第3款：包庇、纵容黑社会性质组织罪（构成要件、两档法定刑与有期徒刑幅度） -/

@[legal_model] structure ShieldingMafiaFacts where
  /-- 系国家机关工作人员。 -/
  isStateOrganStaff : FactStatus
  /-- 包庇黑社会性质的组织。 -/
  sheltersMafiaOrganization : FactStatus
  /-- 纵容黑社会性质的组织进行违法犯罪活动。 -/
  toleratesMafiaCrimes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art294_3ShieldingElements :
    LegalModel (ShieldingMafiaFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 294 "3"
       "国家机关工作人员包庇黑社会性质的组织，或者纵容黑社会性质的组织进行违法犯罪活动的，处五年以下有期徒刑；情节严重的，处五年以上有期徒刑。"
     methods := [.literal]
     conclusion := "国家机关工作人员包庇黑社会性质的组织，或者纵容黑社会性质的组织进行违法犯罪活动的，第294条第3款包庇、纵容黑社会性质组织罪的构成要件成立；主体不成立或者包庇、纵容均不成立的不成立。"
     scopeNote := "只核第294条第3款的构成要件：国家机关工作人员 ∧（包庇黑社会性质的组织 ∨ 纵容黑社会性质的组织进行违法犯罪活动）；“包庇”“纵容”“违法犯罪活动”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于国家机关工作人员，是否包庇黑社会性质的组织，是否纵容黑社会性质的组织进行违法犯罪活动。"] },
   fun f =>
     f.isStateOrganStaff.and (f.sheltersMafiaOrganization.or f.toleratesMafiaCrimes)⟩

theorem art294_3_shielding_elements_iff (f : ShieldingMafiaFacts) :
    art294_3ShieldingElements.expected f = .established ↔
      f.isStateOrganStaff = .established ∧
        (f.sheltersMafiaOrganization = .established ∨ f.toleratesMafiaCrimes = .established) := by
  unfold art294_3ShieldingElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art294_3_shielding_elements_negated_iff (f : ShieldingMafiaFacts) :
    art294_3ShieldingElements.expected f = .negated ↔
      f.isStateOrganStaff = .negated ∨
        (f.sheltersMafiaOrganization = .negated ∧ f.toleratesMafiaCrimes = .negated) := by
  unfold art294_3ShieldingElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art294_3_shielding_elements_edges :
    art294_3ShieldingElements.expected ⟨.established, .established, .negated⟩ = .established ∧
    art294_3ShieldingElements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art294_3ShieldingElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art294_3ShieldingElements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art294_3ShieldingElements.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art294_3ShieldingElements.expected ⟨.negated, .undetermined, .established⟩ = .negated := by
  decide

@[legal_model] structure ShieldingPenaltyFacts where
  /-- 第294条第3款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第294条第3款两档法定刑分量：第一分量为“处五年以下有期徒刑”基本档，
第二分量为“情节严重的，处五年以上有期徒刑”加重档。 -/
@[legal_model] def art294_3PenaltyTiers :
    LegalModel (ShieldingPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 294 "3"
       "国家机关工作人员包庇黑社会性质的组织，或者纵容黑社会性质的组织进行违法犯罪活动的，处五年以下有期徒刑；情节严重的，处五年以上有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "第294条第3款构成要件成立且情节不严重的，处五年以下有期徒刑；构成要件成立且情节严重的，处五年以上有期徒刑；两档互斥。"
     scopeNote := "只核第294条第3款的两档法定刑选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第294条第3款的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art294_3_penalty_tiers_iff (f : ShieldingPenaltyFacts) :
    ((art294_3PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art294_3PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art294_3PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art294_3_penalty_tiers_negated_iff (f : ShieldingPenaltyFacts) :
    ((art294_3PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art294_3PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art294_3PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art294_3_penalty_tiers_exclusive (f : ShieldingPenaltyFacts) :
    ¬ ((art294_3PenaltyTiers.expected f).1 = .established ∧
        (art294_3PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art294_3_penalty_tiers_edges :
    (art294_3PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art294_3PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art294_3PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art294_3PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art294_3PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art294_3PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art294_3PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art294_3PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

@[legal_model] def art294_3BasicFixedTermBounds :
    LegalModel (MafiaFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 294 "3"
       "处五年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第294条第3款基本档“五年以下有期徒刑”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第294条第3款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）。"
     scopeNote := "只核第294条第3款基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art294_3_basic_fixed_term_bounds_iff (f : MafiaFixedTermFacts) :
    art294_3BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art294_3BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art294_3_basic_fixed_term_bounds_negated_iff (f : MafiaFixedTermFacts) :
    art294_3BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art294_3BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art294_3_basic_fixed_term_bounds_edges :
    art294_3BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art294_3BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art294_3BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art294_3BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art294_3AggravatedFixedTermBounds :
    LegalModel (MafiaFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 294 "3"
       "情节严重的，处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第294条第3款加重档“五年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑的下限为60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第294条第3款加重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（第99条“以上”包括本数、第45条有期徒刑十五年上限）。"
     scopeNote := "只核第294条第3款加重档有期徒刑的闭区间（第45条十五年上限、第99条“以上”包括本数）；减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art294_3_aggravated_fixed_term_bounds_iff (f : MafiaFixedTermFacts) :
    art294_3AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art294_3AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art294_3_aggravated_fixed_term_bounds_negated_iff (f : MafiaFixedTermFacts) :
    art294_3AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art294_3AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art294_3_aggravated_fixed_term_bounds_edges :
    art294_3AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art294_3AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art294_3AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art294_3AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 六、第294条第4款：数罪并罚规则 -/

@[legal_model] structure MafiaCombinedPunishmentFacts where
  /-- 犯前三款罪。 -/
  commitsFirstThreeParagraphCrimes : FactStatus
  /-- 又有其他犯罪行为。 -/
  commitsOtherCrimes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art294_4CombinedPunishmentRule :
    LegalModel (MafiaCombinedPunishmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 294 "4"
       "犯前三款罪又有其他犯罪行为的，依照数罪并罚的规定处罚。"
     methods := [.literal]
     conclusion := "犯第294条前三款罪又有其他犯罪行为的，第294条第4款数罪并罚规则成立，依照数罪并罚的规定处罚；两者之一不成立的不成立。"
     scopeNote := "只核第294条第4款数罪并罚规则的适用条件：犯前三款罪 ∧ 又有其他犯罪行为；“其他犯罪行为”的认定与第69条数罪并罚的具体刑期计算由外部规范或事实核定。"
     externalFacts := ["是否犯前三款罪，是否又有其他犯罪行为。"] },
   fun f => f.commitsFirstThreeParagraphCrimes.and f.commitsOtherCrimes⟩

theorem art294_4_combined_punishment_rule_iff (f : MafiaCombinedPunishmentFacts) :
    art294_4CombinedPunishmentRule.expected f = .established ↔
      f.commitsFirstThreeParagraphCrimes = .established ∧
        f.commitsOtherCrimes = .established := by
  unfold art294_4CombinedPunishmentRule
  simp only [FactStatus.and_eq_established_iff]

theorem art294_4_combined_punishment_rule_negated_iff (f : MafiaCombinedPunishmentFacts) :
    art294_4CombinedPunishmentRule.expected f = .negated ↔
      f.commitsFirstThreeParagraphCrimes = .negated ∨
        f.commitsOtherCrimes = .negated := by
  unfold art294_4CombinedPunishmentRule
  simp only [FactStatus.and_eq_negated_iff]

theorem art294_4_combined_punishment_rule_edges :
    art294_4CombinedPunishmentRule.expected ⟨.established, .established⟩ = .established ∧
    art294_4CombinedPunishmentRule.expected ⟨.negated, .established⟩ = .negated ∧
    art294_4CombinedPunishmentRule.expected ⟨.established, .negated⟩ = .negated ∧
    art294_4CombinedPunishmentRule.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art294_4CombinedPunishmentRule.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-! ## 七、第294条第5款：黑社会性质组织的四项特征 -/

@[legal_model] structure MafiaOrganizationFeaturesFacts where
  /-- 第（一）项：形成较稳定的犯罪组织。 -/
  formsRelativelyStableCriminalOrganization : FactStatus
  /-- 第（一）项：人数较多。 -/
  hasRelativelyLargeMembership : FactStatus
  /-- 第（一）项：有明确的组织者、领导者。 -/
  hasClearOrganizersAndLeaders : FactStatus
  /-- 第（一）项：骨干成员基本固定。 -/
  coreMembersBasicallyFixed : FactStatus
  /-- 第（二）项：有组织地通过违法犯罪活动或者其他手段获取经济利益。 -/
  obtainsEconomicBenefitsByOrganizedCrimeOrOtherMeans : FactStatus
  /-- 第（二）项：具有一定的经济实力。 -/
  hasCertainEconomicStrength : FactStatus
  /-- 第（二）项：以支持该组织的活动。 -/
  usesWealthToSupportOrganization : FactStatus
  /-- 第（三）项：以暴力、威胁或者其他手段。 -/
  usesViolenceThreatsOrOtherMeans : FactStatus
  /-- 第（三）项：有组织地多次进行违法犯罪活动。 -/
  organizedlyRepeatedlyCommitsUnlawfulActs : FactStatus
  /-- 第（三）项：为非作恶，欺压、残害群众。 -/
  actsToBullyAndHarmMasses : FactStatus
  /-- 第（四）项：通过实施违法犯罪活动，或者利用国家工作人员的包庇或者纵容。 -/
  viaUnlawfulActsOrOfficialSheltering : FactStatus
  /-- 第（四）项：称霸一方。 -/
  domineers : FactStatus
  /-- 第（四）项：在一定区域或者行业内，形成非法控制或者重大影响。 -/
  formsIllegalControlOrMajorInfluence : FactStatus
  /-- 第（四）项：严重破坏经济、社会生活秩序。 -/
  seriouslyDisruptsEconomicAndSocialOrder : FactStatus
  deriving DecidableEq, Repr

/-- 第294条第5款黑社会性质组织特征：应当同时具备第（一）至（四）项特征，
每项特征下的法定要素并列合取。 -/
@[legal_model] def art294_5OrganizationFeatures :
    LegalModel (MafiaOrganizationFeaturesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 294 "5"
       "黑社会性质的组织应当同时具备以下特征：（一）形成较稳定的犯罪组织，人数较多，有明确的组织者、领导者，骨干成员基本固定；（二）有组织地通过违法犯罪活动或者其他手段获取经济利益，具有一定的经济实力，以支持该组织的活动；（三）以暴力、威胁或者其他手段，有组织地多次进行违法犯罪活动，为非作恶，欺压、残害群众；（四）通过实施违法犯罪活动，或者利用国家工作人员的包庇或者纵容，称霸一方，在一定区域或者行业内，形成非法控制或者重大影响，严重破坏经济、社会生活秩序。"
     methods := [.literal]
     conclusion := "同时具备第294条第5款第（一）至（四）项特征的，属于黑社会性质的组织；四项特征及其法定要素任一不成立的不属于黑社会性质的组织。"
     scopeNote := "只核第294条第5款黑社会性质组织四项特征的合取关系：“暴力、威胁或者其他手段”“违法犯罪活动或者其他手段”“包庇或者纵容”等选择关系保留原文语义；各项要件的具体认定由外部事实或有权解释核定。"
     externalFacts := ["第294条第5款第（一）至（四）项特征及其各项要素是否各自成立。"] },
   fun f =>
     (((((f.formsRelativelyStableCriminalOrganization.and
            f.hasRelativelyLargeMembership).and
           f.hasClearOrganizersAndLeaders).and
          f.coreMembersBasicallyFixed).and
         ((f.obtainsEconomicBenefitsByOrganizedCrimeOrOtherMeans.and
            f.hasCertainEconomicStrength).and
           f.usesWealthToSupportOrganization)).and
        ((f.usesViolenceThreatsOrOtherMeans.and
            f.organizedlyRepeatedlyCommitsUnlawfulActs).and
           f.actsToBullyAndHarmMasses)).and
       (((f.viaUnlawfulActsOrOfficialSheltering.and
            f.domineers).and
           f.formsIllegalControlOrMajorInfluence).and
          f.seriouslyDisruptsEconomicAndSocialOrder)⟩

theorem art294_5_organization_features_iff (f : MafiaOrganizationFeaturesFacts) :
    art294_5OrganizationFeatures.expected f = .established ↔
      f.formsRelativelyStableCriminalOrganization = .established ∧
        f.hasRelativelyLargeMembership = .established ∧
        f.hasClearOrganizersAndLeaders = .established ∧
        f.coreMembersBasicallyFixed = .established ∧
        f.obtainsEconomicBenefitsByOrganizedCrimeOrOtherMeans = .established ∧
        f.hasCertainEconomicStrength = .established ∧
        f.usesWealthToSupportOrganization = .established ∧
        f.usesViolenceThreatsOrOtherMeans = .established ∧
        f.organizedlyRepeatedlyCommitsUnlawfulActs = .established ∧
        f.actsToBullyAndHarmMasses = .established ∧
        f.viaUnlawfulActsOrOfficialSheltering = .established ∧
        f.domineers = .established ∧
        f.formsIllegalControlOrMajorInfluence = .established ∧
        f.seriouslyDisruptsEconomicAndSocialOrder = .established := by
  unfold art294_5OrganizationFeatures
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art294_5_organization_features_negated_iff (f : MafiaOrganizationFeaturesFacts) :
    art294_5OrganizationFeatures.expected f = .negated ↔
      (f.formsRelativelyStableCriminalOrganization = .negated ∨
        f.hasRelativelyLargeMembership = .negated ∨
        f.hasClearOrganizersAndLeaders = .negated ∨
        f.coreMembersBasicallyFixed = .negated) ∨
      (f.obtainsEconomicBenefitsByOrganizedCrimeOrOtherMeans = .negated ∨
        f.hasCertainEconomicStrength = .negated ∨
        f.usesWealthToSupportOrganization = .negated) ∨
      (f.usesViolenceThreatsOrOtherMeans = .negated ∨
        f.organizedlyRepeatedlyCommitsUnlawfulActs = .negated ∨
        f.actsToBullyAndHarmMasses = .negated) ∨
      (f.viaUnlawfulActsOrOfficialSheltering = .negated ∨
        f.domineers = .negated ∨
        f.formsIllegalControlOrMajorInfluence = .negated ∨
        f.seriouslyDisruptsEconomicAndSocialOrder = .negated) := by
  unfold art294_5OrganizationFeatures
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art294_5_organization_features_edges :
    art294_5OrganizationFeatures.expected
        ⟨.established, .established, .established, .established,
         .established, .established, .established,
         .established, .established, .established,
         .established, .established, .established, .established⟩ = .established ∧
    art294_5OrganizationFeatures.expected
        ⟨.negated, .established, .established, .established,
         .established, .established, .established,
         .established, .established, .established,
         .established, .established, .established, .established⟩ = .negated ∧
    art294_5OrganizationFeatures.expected
        ⟨.established, .established, .established, .established,
         .negated, .established, .established,
         .established, .established, .established,
         .established, .established, .established, .established⟩ = .negated ∧
    art294_5OrganizationFeatures.expected
        ⟨.established, .established, .established, .established,
         .established, .established, .established,
         .negated, .established, .established,
         .established, .established, .established, .established⟩ = .negated ∧
    art294_5OrganizationFeatures.expected
        ⟨.established, .established, .established, .established,
         .established, .established, .established,
         .established, .established, .established,
         .negated, .established, .established, .established⟩ = .negated ∧
    art294_5OrganizationFeatures.expected
        ⟨.established, .established, .established, .established,
         .established, .established, .established,
         .established, .established, .established,
         .established, .established, .established, .negated⟩ = .negated ∧
    art294_5OrganizationFeatures.expected
        ⟨.established, .established, .established, .established,
         .established, .established, .established,
         .established, .established, .established,
         .established, .established, .established, .undetermined⟩ = .undetermined ∧
    art294_5OrganizationFeatures.expected
        ⟨.negated, .undetermined, .established, .established,
         .established, .established, .established,
         .established, .established, .established,
         .established, .established, .established, .established⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art294_1Elements.reading.source.provision.article.base,
        art294_1Elements.reading.source.provision.paragraph),
      (art294_1PenaltyTiers.reading.source.provision.article.base,
        art294_1PenaltyTiers.reading.source.provision.paragraph),
      (art294_1OrganizeLeadFixedTermBounds.reading.source.provision.article.base,
        art294_1OrganizeLeadFixedTermBounds.reading.source.provision.paragraph),
      (art294_1ActiveParticipantFixedTermBounds.reading.source.provision.article.base,
        art294_1ActiveParticipantFixedTermBounds.reading.source.provision.paragraph),
      (art294_1OtherParticipantFixedTermBounds.reading.source.provision.article.base,
        art294_1OtherParticipantFixedTermBounds.reading.source.provision.paragraph),
      (art294_2IncomingDevelopmentElements.reading.source.provision.article.base,
        art294_2IncomingDevelopmentElements.reading.source.provision.paragraph),
      (art294_2IncomingDevelopmentFixedTermBounds.reading.source.provision.article.base,
        art294_2IncomingDevelopmentFixedTermBounds.reading.source.provision.paragraph),
      (art294_3ShieldingElements.reading.source.provision.article.base,
        art294_3ShieldingElements.reading.source.provision.paragraph),
      (art294_3PenaltyTiers.reading.source.provision.article.base,
        art294_3PenaltyTiers.reading.source.provision.paragraph),
      (art294_3BasicFixedTermBounds.reading.source.provision.article.base,
        art294_3BasicFixedTermBounds.reading.source.provision.paragraph),
      (art294_3AggravatedFixedTermBounds.reading.source.provision.article.base,
        art294_3AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art294_4CombinedPunishmentRule.reading.source.provision.article.base,
        art294_4CombinedPunishmentRule.reading.source.provision.paragraph),
      (art294_5OrganizationFeatures.reading.source.provision.article.base,
        art294_5OrganizationFeatures.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(294, "1"), (294, "1"), (294, "1"), (294, "1"), (294, "1"), (294, "2"),
       (294, "2"), (294, "3"), (294, "3"), (294, "3"), (294, "3"), (294, "4"),
       (294, "5")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art294_1OrganizeLeadFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art294_1ActiveParticipantFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art294_1OtherParticipantFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art294_2IncomingDevelopmentFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art294_3BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art294_3AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99], [45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalMafiaOrganization
