import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百四十四条之一：雇用童工从事危重劳动罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
第1款：违反劳动管理法规，雇用未满十六周岁的未成年人从事超强度体力劳动的，或者从事高空、井下作业的，
或者在爆炸性、易燃性、放射性、毒害性等危险环境下从事劳动，情节严重的，对直接责任人员，
处三年以下有期徒刑或者拘役，并处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。
第2款：有前款行为，造成事故，又构成其他犯罪的，依照数罪并罚的规定处罚。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款两档有期徒刑幅度 → 第2款数罪并罚规则」核验第244条之一：
有期徒刑月数依第45条与第99条核定（基本档 6–36 个月、加重档 36–84 个月）；拘役与罚金不在本模型；
第2款以“有第1款行为 ∧ 造成事故 ∧ 又构成其他犯罪”为数罪并罚规则的适用条件。

本模块不认定立法缺陷。“违反劳动管理法规”“未满十六周岁的未成年人”“超强度体力劳动”“高空、井下作业”
“爆炸性、易燃性、放射性、毒害性等危险环境”“情节严重”“情节特别严重”“事故”“其他犯罪”的认定、
“直接责任人员”的范围、与强迫劳动罪（第244条）及其他犯罪的竞合、自首立功与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalChildLaborDangerousWork

open CnLaw CnLaw.Organization

/-! ## 一、第244条之一第1款：雇用童工从事危重劳动罪的构成要件 -/

@[legal_model] structure ChildLaborDangerousWorkFacts where
  /-- 违反劳动管理法规。 -/
  violatesLaborAdministrationRegulations : FactStatus
  /-- 雇用未满十六周岁的未成年人。 -/
  employsMinorUnderSixteen : FactStatus
  /-- 从事超强度体力劳动。 -/
  engagesInExcessivePhysicalLabor : FactStatus
  /-- 从事高空作业。 -/
  worksAtHeight : FactStatus
  /-- 从事井下作业。 -/
  worksUnderground : FactStatus
  /-- 在爆炸性、易燃性、放射性、毒害性等危险环境下从事劳动。 -/
  worksInDangerousEnvironment : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art244_1Elements :
    LegalModel (ChildLaborDangerousWorkFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 244 1) "1"
       "违反劳动管理法规，雇用未满十六周岁的未成年人从事超强度体力劳动的，或者从事高空、井下作业的，或者在爆炸性、易燃性、放射性、毒害性等危险环境下从事劳动，情节严重的，对直接责任人员，处三年以下有期徒刑或者拘役，并处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "违反劳动管理法规，雇用未满十六周岁的未成年人从事超强度体力劳动，或者从事高空、井下作业，或者在爆炸性、易燃性、放射性、毒害性等危险环境下从事劳动，情节严重的，第244条之一第1款雇用童工从事危重劳动罪的构成要件成立；违反劳动管理法规、雇用未满十六周岁的未成年人、危重劳动情形（四类之一）、情节严重任一不成立的不成立。"
     scopeNote := "只核第244条之一第1款的构成要件：违反劳动管理法规 ∧ 雇用未满十六周岁的未成年人 ∧（超强度体力劳动 ∨ 高空作业 ∨ 井下作业 ∨ 在爆炸性、易燃性、放射性、毒害性等危险环境下从事劳动）∧ 情节严重；“爆炸性、易燃性、放射性、毒害性等危险环境”的“等”为开放列举，本模型不将其收窄；“违反劳动管理法规”“超强度体力劳动”“危险环境”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反劳动管理法规，是否雇用未满十六周岁的未成年人，是否从事超强度体力劳动，是否从事高空作业，是否从事井下作业，是否在爆炸性、易燃性、放射性、毒害性等危险环境下从事劳动，是否情节严重。"] },
   fun f =>
     (((f.violatesLaborAdministrationRegulations.and f.employsMinorUnderSixteen).and
       ((f.engagesInExcessivePhysicalLabor.or
         (f.worksAtHeight.or f.worksUnderground)).or
         f.worksInDangerousEnvironment)).and f.seriousCircumstances)⟩

theorem art244_1_elements_iff (f : ChildLaborDangerousWorkFacts) :
    art244_1Elements.expected f = .established ↔
      f.violatesLaborAdministrationRegulations = .established ∧
        f.employsMinorUnderSixteen = .established ∧
        (f.engagesInExcessivePhysicalLabor = .established ∨
          f.worksAtHeight = .established ∨
          f.worksUnderground = .established ∨
          f.worksInDangerousEnvironment = .established) ∧
        f.seriousCircumstances = .established := by
  unfold art244_1Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art244_1_elements_negated_iff (f : ChildLaborDangerousWorkFacts) :
    art244_1Elements.expected f = .negated ↔
      f.violatesLaborAdministrationRegulations = .negated ∨
        f.employsMinorUnderSixteen = .negated ∨
        (f.engagesInExcessivePhysicalLabor = .negated ∧
          f.worksAtHeight = .negated ∧
          f.worksUnderground = .negated ∧
          f.worksInDangerousEnvironment = .negated) ∨
        f.seriousCircumstances = .negated := by
  unfold art244_1Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art244_1_elements_edges :
    art244_1Elements.expected ⟨.established, .established, .established, .negated, .negated, .negated, .established⟩ = .established ∧
    art244_1Elements.expected ⟨.established, .established, .negated, .established, .negated, .negated, .established⟩ = .established ∧
    art244_1Elements.expected ⟨.established, .established, .negated, .negated, .established, .negated, .established⟩ = .established ∧
    art244_1Elements.expected ⟨.established, .established, .negated, .negated, .negated, .established, .established⟩ = .established ∧
    art244_1Elements.expected ⟨.negated, .established, .established, .negated, .negated, .negated, .established⟩ = .negated ∧
    art244_1Elements.expected ⟨.established, .negated, .established, .negated, .negated, .negated, .established⟩ = .negated ∧
    art244_1Elements.expected ⟨.established, .established, .negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art244_1Elements.expected ⟨.established, .established, .established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art244_1Elements.expected ⟨.established, .established, .negated, .negated, .negated, .negated, .undetermined⟩ = .negated ∧
    art244_1Elements.expected ⟨.established, .established, .undetermined, .negated, .negated, .negated, .established⟩ = .undetermined ∧
    art244_1Elements.expected ⟨.undetermined, .established, .established, .negated, .negated, .negated, .established⟩ = .undetermined ∧
    art244_1Elements.expected ⟨.negated, .established, .undetermined, .negated, .negated, .negated, .established⟩ = .negated := by
  decide

/-! ## 二、第244条之一第1款：两档法定刑 -/

@[legal_model] structure ChildLaborPenaltyFacts where
  /-- 第1款构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第244条之一第1款两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art244_1PenaltyTiers :
    LegalModel (ChildLaborPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 244 1) "1"
       "处三年以下有期徒刑或者拘役，并处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金"
     methods := [.literal, .systematic]
     conclusion := "第244条之一第1款构成要件成立且情节不特别严重的，处三年以下有期徒刑或者拘役；构成要件成立且情节特别严重的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第244条之一第1款的两档法定刑选择；“情节特别严重”的认定与罚金、拘役不在本模型。"
     externalFacts := ["第244条之一第1款的构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art244_1_penalty_tiers_iff (f : ChildLaborPenaltyFacts) :
    ((art244_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art244_1PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art244_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art244_1_penalty_tiers_negated_iff (f : ChildLaborPenaltyFacts) :
    ((art244_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art244_1PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art244_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art244_1_penalty_tiers_exclusive (f : ChildLaborPenaltyFacts) :
    ¬ ((art244_1PenaltyTiers.expected f).1 = .established ∧
        (art244_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art244_1_penalty_tiers_edges :
    (art244_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art244_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art244_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art244_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art244_1PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art244_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art244_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art244_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第244条之一第1款有期徒刑幅度：三年以下 6–36 月、三年以上七年以下 36–84 月（第45条、第99条） -/

@[legal_model] structure ChildLaborFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art244_1BasicFixedTermBounds :
    LegalModel (ChildLaborFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 244 1) "1"
       "处三年以下有期徒刑或者拘役，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第244条之一基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第244条之一基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役与罚金不在本模型。"
     scopeNote := "只核第244条之一基本档有期徒刑的闭区间与第45条总则幅度；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art244_1_basic_fixed_term_bounds_iff (f : ChildLaborFixedTermFacts) :
    art244_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art244_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art244_1_basic_fixed_term_bounds_negated_iff (f : ChildLaborFixedTermFacts) :
    art244_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art244_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art244_1_basic_fixed_term_bounds_edges :
    art244_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art244_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art244_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art244_1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art244_1AggravatedFixedTermBounds :
    LegalModel (ChildLaborFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 244 1) "1"
       "情节特别严重的，处三年以上七年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第244条之一加重档“三年以上七年以下”的闭区间为36至84个月。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上七年以下为36至84个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第244条之一加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（第99条“以上”“以下”包括本数）。"
     scopeNote := "只核第244条之一加重档有期徒刑的闭区间；减轻处罚、数罪并罚及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art244_1_aggravated_fixed_term_bounds_iff (f : ChildLaborFixedTermFacts) :
    art244_1AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art244_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art244_1_aggravated_fixed_term_bounds_negated_iff (f : ChildLaborFixedTermFacts) :
    art244_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art244_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art244_1_aggravated_fixed_term_bounds_edges :
    art244_1AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art244_1AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art244_1AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art244_1AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第244条之一第2款：数罪并罚规则的适用条件 -/

@[legal_model] structure ChildLaborCombinedPunishmentFacts where
  /-- 有第1款行为。 -/
  commitsParagraphOneAct : FactStatus
  /-- 造成事故。 -/
  causesAccident : FactStatus
  /-- 又构成其他犯罪。 -/
  constitutesOtherCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art244_1CombinedPunishmentRule :
    LegalModel (ChildLaborCombinedPunishmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 244 1) "2"
       "有前款行为，造成事故，又构成其他犯罪的，依照数罪并罚的规定处罚。"
     methods := [.literal]
     conclusion := "有第244条之一第1款行为，造成事故，又构成其他犯罪的，第244条之一第2款的数罪并罚规则成立，依照数罪并罚的规定处罚；三者之一不成立的不成立。"
     scopeNote := "只核第244条之一第2款数罪并罚规则的适用条件：有第1款行为 ∧ 造成事故 ∧ 又构成其他犯罪；“事故”与“其他犯罪”的认定、第69条数罪并罚的具体刑期计算由外部规范或事实核定。"
     externalFacts := ["是否有第244条之一第1款行为，是否造成事故，是否又构成其他犯罪。"] },
   fun f =>
     (f.commitsParagraphOneAct.and f.causesAccident).and f.constitutesOtherCrime⟩

theorem art244_1_combined_punishment_rule_iff (f : ChildLaborCombinedPunishmentFacts) :
    art244_1CombinedPunishmentRule.expected f = .established ↔
      f.commitsParagraphOneAct = .established ∧
        f.causesAccident = .established ∧
        f.constitutesOtherCrime = .established := by
  unfold art244_1CombinedPunishmentRule
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art244_1_combined_punishment_rule_negated_iff (f : ChildLaborCombinedPunishmentFacts) :
    art244_1CombinedPunishmentRule.expected f = .negated ↔
      f.commitsParagraphOneAct = .negated ∨
        f.causesAccident = .negated ∨
        f.constitutesOtherCrime = .negated := by
  unfold art244_1CombinedPunishmentRule
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art244_1_combined_punishment_rule_edges :
    art244_1CombinedPunishmentRule.expected ⟨.established, .established, .established⟩ = .established ∧
    art244_1CombinedPunishmentRule.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art244_1CombinedPunishmentRule.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art244_1CombinedPunishmentRule.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art244_1CombinedPunishmentRule.expected ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    art244_1CombinedPunishmentRule.expected ⟨.negated, .undetermined, .established⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art244_1Elements.reading.source.provision.article,
        art244_1Elements.reading.source.provision.paragraph),
      (art244_1PenaltyTiers.reading.source.provision.article,
        art244_1PenaltyTiers.reading.source.provision.paragraph),
      (art244_1BasicFixedTermBounds.reading.source.provision.article,
        art244_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art244_1AggravatedFixedTermBounds.reading.source.provision.article,
        art244_1AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art244_1CombinedPunishmentRule.reading.source.provision.article,
        art244_1CombinedPunishmentRule.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 244 1 : ArticleId), "1"), ((.inserted 244 1 : ArticleId), "1"),
       ((.inserted 244 1 : ArticleId), "1"), ((.inserted 244 1 : ArticleId), "1"),
       ((.inserted 244 1 : ArticleId), "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art244_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art244_1AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalChildLaborDangerousWork
