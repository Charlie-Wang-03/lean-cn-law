import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百五十八条：组织卖淫罪、强迫卖淫罪、协助组织卖淫罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第三百五十八条第一款：组织、强迫他人卖淫的，处五年以上十年以下有期徒刑，并处罚金；情节严重的，
处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。
第二款：组织、强迫未成年人卖淫的，依照前款的规定从重处罚。
第三款：犯前两款罪，并有杀害、伤害、强奸、绑架等犯罪行为的，依照数罪并罚的规定处罚。
第四款：为组织卖淫的人招募、运送人员或者有其他协助组织他人卖淫行为的，处五年以下有期徒刑，
并处罚金；情节严重的，处五年以上十年以下有期徒刑，并处罚金。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款两档有期徒刑幅度 →
第2款未成年人从重规则 → 第3款数罪并罚规则 → 第4款协助组织卖淫罪构成要件 →
第4款两档法定刑 → 第4款两档有期徒刑幅度」核验第358条：
第1款构成要件为“组织他人卖淫 ∨ 强迫他人卖淫”；
第1款两档法定刑为“五年以上十年以下有期徒刑”与“情节严重 → 十年以上有期徒刑或者无期徒刑”；
第2款为“组织未成年人卖淫 ∨ 强迫未成年人卖淫 → 依照第1款的规定从重处罚”；
第3款为“犯前两款罪 ∧（杀害 ∨ 伤害 ∨ 强奸 ∨ 绑架 ∨ 其他犯罪行为）→ 依照数罪并罚的规定处罚”；
第4款构成要件为“为组织卖淫的人招募人员 ∨ 运送人员 ∨ 其他协助组织他人卖淫行为”；
第4款两档法定刑为“五年以下有期徒刑”与“情节严重 → 五年以上十年以下有期徒刑”；
有期徒刑月数依第45条与第99条核定（五年以上十年以下 60–120、十年以上 120–180、
五年以下 6–60、五年以上十年以下 60–120）；无期徒刑、拘役与附加刑不在本模型。

本模块不认定立法缺陷。“组织”“强迫”“他人卖淫”“未成年人”“情节严重”“杀害、伤害、强奸、绑架等犯罪行为”
“为组织卖淫的人招募、运送人员”“其他协助组织他人卖淫行为”的认定，无期徒刑、附加刑、从重与
数罪并罚的具体裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalOrganizingProstitution

open CnLaw CnLaw.Organization

/-! ## 一、第358条第1款：组织、强迫他人卖淫罪的构成要件 -/

@[legal_model] structure OrganizingForcingProstitutionFacts where
  /-- 组织他人卖淫。 -/
  organizesProstitution : FactStatus
  /-- 强迫他人卖淫。 -/
  forcesProstitution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art358_1Elements :
    LegalModel (OrganizingForcingProstitutionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 358 "1"
       "组织、强迫他人卖淫的，处五年以上十年以下有期徒刑，并处罚金；情节严重的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。"
     methods := [.literal]
     conclusion := "组织他人卖淫或者强迫他人卖淫的，第358条第1款组织卖淫罪、强迫卖淫罪的构成要件成立；两项行为均不成立的不成立。"
     scopeNote := "只核第358条第1款的构成要件：组织他人卖淫 ∨ 强迫他人卖淫；“组织”“强迫”“他人卖淫”的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否组织他人卖淫，是否强迫他人卖淫。"] },
   fun f => f.organizesProstitution.or f.forcesProstitution⟩

theorem art358_1_elements_iff (f : OrganizingForcingProstitutionFacts) :
    art358_1Elements.expected f = .established ↔
      f.organizesProstitution = .established ∨
        f.forcesProstitution = .established := by
  unfold art358_1Elements
  simp only [FactStatus.or_eq_established_iff]

theorem art358_1_elements_negated_iff (f : OrganizingForcingProstitutionFacts) :
    art358_1Elements.expected f = .negated ↔
      f.organizesProstitution = .negated ∧
        f.forcesProstitution = .negated := by
  unfold art358_1Elements
  simp only [FactStatus.or_eq_negated_iff]

theorem art358_1_elements_edges :
    art358_1Elements.expected ⟨.established, .negated⟩ = .established ∧
    art358_1Elements.expected ⟨.negated, .established⟩ = .established ∧
    art358_1Elements.expected ⟨.negated, .negated⟩ = .negated ∧
    art358_1Elements.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art358_1Elements.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第358条第1款：两档法定刑（基本档、情节严重档） -/

@[legal_model] structure ProstitutionPenaltyFacts where
  /-- 第358条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第358条第1款两档法定刑分量：第一分量为“五年以上十年以下有期徒刑，并处罚金”基本档，
第二分量为“情节严重的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产”情节严重档。 -/
@[legal_model] def art358_1PenaltyTiers :
    LegalModel (ProstitutionPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 358 "1"
       "组织、强迫他人卖淫的，处五年以上十年以下有期徒刑，并处罚金；情节严重的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。"
     methods := [.literal, .systematic]
     conclusion := "第358条第1款构成要件成立且不构成情节严重的 → 五年以上十年以下有期徒刑，并处罚金；构成要件成立且情节严重的 → 十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产；两档互斥。"
     scopeNote := "只核第358条第1款两档法定刑选择；“情节严重”的认定、罚金、没收财产与无期徒刑、宣告刑裁量不在本模型。"
     externalFacts := ["第358条第1款构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art358_1_penalty_tiers_iff (f : ProstitutionPenaltyFacts) :
    ((art358_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art358_1PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art358_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art358_1_penalty_tiers_negated_iff (f : ProstitutionPenaltyFacts) :
    ((art358_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art358_1PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art358_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art358_1_penalty_tiers_exclusive (f : ProstitutionPenaltyFacts) :
    ¬ ((art358_1PenaltyTiers.expected f).1 = .established ∧
        (art358_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art358_1_penalty_tiers_edges :
    (art358_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art358_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art358_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art358_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art358_1PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art358_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art358_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art358_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第358条第1款有期徒刑幅度：基本档 60–120 月、情节严重档 120–180 月（第45条、第99条） -/

@[legal_model] structure ProstitutionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art358_1BasicFixedTermBounds :
    LegalModel (ProstitutionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 358 "1"
       "组织、强迫他人卖淫的，处五年以上十年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第358条第1款基本档“五年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故五年以上十年以下为60至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第358条第1款基本档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第358条第1款基本档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art358_1_basic_fixed_term_bounds_iff (f : ProstitutionFixedTermFacts) :
    art358_1BasicFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art358_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art358_1_basic_fixed_term_bounds_negated_iff (f : ProstitutionFixedTermFacts) :
    art358_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art358_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art358_1_basic_fixed_term_bounds_edges :
    art358_1BasicFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art358_1BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art358_1BasicFixedTermBounds.expected ⟨120⟩ = .established ∧
    art358_1BasicFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art358_1AggravatedFixedTermBounds :
    LegalModel (ProstitutionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 358 "1"
       "情节严重的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第358条第1款情节严重档“十年以上有期徒刑或者无期徒刑”中的有期徒刑上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下限为120个月，十年整本身在幅度内。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第358条第1款情节严重档“十年以上有期徒刑或者无期徒刑”中，选择有期徒刑时宣告刑月数须在 120 至 180 个月之间（第99条“以上”包括本数、第45条有期徒刑十五年上限）；无期徒刑、罚金与没收财产不在本模型。"
     scopeNote := "只核第358条第1款情节严重档有期徒刑的闭区间（第45条十五年上限、第99条“以上”包括本数）；“或者无期徒刑”、罚金与没收财产、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art358_1_aggravated_fixed_term_bounds_iff (f : ProstitutionFixedTermFacts) :
    art358_1AggravatedFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art358_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art358_1_aggravated_fixed_term_bounds_negated_iff (f : ProstitutionFixedTermFacts) :
    art358_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art358_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art358_1_aggravated_fixed_term_bounds_edges :
    art358_1AggravatedFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art358_1AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art358_1AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art358_1AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第358条第2款：组织、强迫未成年人卖淫的从重处罚规则 -/

@[legal_model] structure MinorProstitutionAggravationFacts where
  /-- 组织未成年人卖淫。 -/
  organizesMinorProstitution : FactStatus
  /-- 强迫未成年人卖淫。 -/
  forcesMinorProstitution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art358_2MinorAggravationRule :
    LegalModel (MinorProstitutionAggravationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 358 "2"
       "组织、强迫未成年人卖淫的，依照前款的规定从重处罚。"
     methods := [.literal]
     conclusion := "组织未成年人卖淫或者强迫未成年人卖淫的，第358条第2款从重处罚规则成立，依照第1款的规定从重处罚；两项行为均不成立的不成立。"
     scopeNote := "只核第358条第2款从重处罚规则的适用条件：组织未成年人卖淫 ∨ 强迫未成年人卖淫；“未成年人”“从重处罚”的具体认定与幅度由外部规范或事实核定，依照第1款的规定从重处罚。"
     externalFacts := ["是否组织未成年人卖淫，是否强迫未成年人卖淫。"] },
   fun f => f.organizesMinorProstitution.or f.forcesMinorProstitution⟩

theorem art358_2_minor_aggravation_rule_iff (f : MinorProstitutionAggravationFacts) :
    art358_2MinorAggravationRule.expected f = .established ↔
      f.organizesMinorProstitution = .established ∨
        f.forcesMinorProstitution = .established := by
  unfold art358_2MinorAggravationRule
  simp only [FactStatus.or_eq_established_iff]

theorem art358_2_minor_aggravation_rule_negated_iff (f : MinorProstitutionAggravationFacts) :
    art358_2MinorAggravationRule.expected f = .negated ↔
      f.organizesMinorProstitution = .negated ∧
        f.forcesMinorProstitution = .negated := by
  unfold art358_2MinorAggravationRule
  simp only [FactStatus.or_eq_negated_iff]

theorem art358_2_minor_aggravation_rule_edges :
    art358_2MinorAggravationRule.expected ⟨.established, .negated⟩ = .established ∧
    art358_2MinorAggravationRule.expected ⟨.negated, .established⟩ = .established ∧
    art358_2MinorAggravationRule.expected ⟨.negated, .negated⟩ = .negated ∧
    art358_2MinorAggravationRule.expected ⟨.established, .undetermined⟩ = .established ∧
    art358_2MinorAggravationRule.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 五、第358条第3款：犯前两款罪并有杀害、伤害、强奸、绑架等犯罪行为的数罪并罚规则 -/

@[legal_model] structure ProstitutionCombinedPunishmentFacts where
  /-- 犯第358条第1款、第2款之罪。 -/
  commitsParagraphOneOrTwoCrime : FactStatus
  /-- 并有杀害犯罪行为。 -/
  commitsKilling : FactStatus
  /-- 并有伤害犯罪行为。 -/
  commitsInjury : FactStatus
  /-- 并有强奸犯罪行为。 -/
  commitsRape : FactStatus
  /-- 并有绑架犯罪行为。 -/
  commitsKidnapping : FactStatus
  /-- 并有其他等犯罪行为（“等”的兜底部分）。 -/
  commitsOtherSuchCrimes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art358_3CombinedPunishmentRule :
    LegalModel (ProstitutionCombinedPunishmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 358 "3"
       "犯前两款罪，并有杀害、伤害、强奸、绑架等犯罪行为的，依照数罪并罚的规定处罚。"
     methods := [.literal]
     conclusion := "犯第358条第1款、第2款之罪，并有杀害、伤害、强奸、绑架等犯罪行为之一的，第358条第3款数罪并罚规则成立，依照数罪并罚的规定处罚；前两款罪不成立或者所列犯罪行为均不成立的不成立。"
     scopeNote := "只核第358条第3款数罪并罚规则的适用条件：犯前两款罪 ∧（杀害 ∨ 伤害 ∨ 强奸 ∨ 绑架 ∨ 其他等犯罪行为）；“等犯罪行为”保留为兜底，具体行为的认定与第69条数罪并罚的具体刑期计算由外部规范或事实核定。"
     externalFacts := ["是否犯第358条第1款、第2款之罪，是否并有杀害、伤害、强奸、绑架等犯罪行为。"] },
   fun f =>
     f.commitsParagraphOneOrTwoCrime.and
       ((((f.commitsKilling.or f.commitsInjury).or f.commitsRape).or
          f.commitsKidnapping).or f.commitsOtherSuchCrimes)⟩

theorem art358_3_combined_punishment_rule_iff (f : ProstitutionCombinedPunishmentFacts) :
    art358_3CombinedPunishmentRule.expected f = .established ↔
      f.commitsParagraphOneOrTwoCrime = .established ∧
        (f.commitsKilling = .established ∨ f.commitsInjury = .established ∨
          f.commitsRape = .established ∨ f.commitsKidnapping = .established ∨
          f.commitsOtherSuchCrimes = .established) := by
  unfold art358_3CombinedPunishmentRule
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art358_3_combined_punishment_rule_negated_iff (f : ProstitutionCombinedPunishmentFacts) :
    art358_3CombinedPunishmentRule.expected f = .negated ↔
      f.commitsParagraphOneOrTwoCrime = .negated ∨
        (f.commitsKilling = .negated ∧ f.commitsInjury = .negated ∧
          f.commitsRape = .negated ∧ f.commitsKidnapping = .negated ∧
          f.commitsOtherSuchCrimes = .negated) := by
  unfold art358_3CombinedPunishmentRule
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art358_3_combined_punishment_rule_edges :
    art358_3CombinedPunishmentRule.expected ⟨.established, .established, .negated, .negated, .negated, .negated⟩ = .established ∧
    art358_3CombinedPunishmentRule.expected ⟨.established, .negated, .established, .negated, .negated, .negated⟩ = .established ∧
    art358_3CombinedPunishmentRule.expected ⟨.established, .negated, .negated, .established, .negated, .negated⟩ = .established ∧
    art358_3CombinedPunishmentRule.expected ⟨.established, .negated, .negated, .negated, .established, .negated⟩ = .established ∧
    art358_3CombinedPunishmentRule.expected ⟨.established, .negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art358_3CombinedPunishmentRule.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art358_3CombinedPunishmentRule.expected ⟨.established, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art358_3CombinedPunishmentRule.expected ⟨.established, .undetermined, .negated, .negated, .negated, .negated⟩ = .undetermined ∧
    art358_3CombinedPunishmentRule.expected ⟨.established, .established, .undetermined, .negated, .negated, .negated⟩ = .established := by
  decide

/-! ## 六、第358条第4款：协助组织卖淫罪的构成要件 -/

@[legal_model] structure AssistingProstitutionFacts where
  /-- 为组织卖淫的人招募人员。 -/
  recruitsPersonsForOrganizer : FactStatus
  /-- 为组织卖淫的人运送人员。 -/
  transportsPersonsForOrganizer : FactStatus
  /-- 有其他协助组织他人卖淫行为。 -/
  otherAssistsOrganizingProstitution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art358_4Elements :
    LegalModel (AssistingProstitutionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 358 "4"
       "为组织卖淫的人招募、运送人员或者有其他协助组织他人卖淫行为的，处五年以下有期徒刑，并处罚金；情节严重的，处五年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "为组织卖淫的人招募人员、运送人员或者有其他协助组织他人卖淫行为之一的，第358条第4款协助组织卖淫罪的构成要件成立；三类行为均不成立的不成立。"
     scopeNote := "只核第358条第4款的构成要件：为组织卖淫的人招募人员 ∨ 运送人员 ∨ 其他协助组织他人卖淫行为；“组织卖淫的人”“招募、运送人员”“其他协助组织他人卖淫行为”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为组织卖淫的人招募人员，是否为组织卖淫的人运送人员，是否有其他协助组织他人卖淫行为。"] },
   fun f =>
     (f.recruitsPersonsForOrganizer.or f.transportsPersonsForOrganizer).or
       f.otherAssistsOrganizingProstitution⟩

theorem art358_4_elements_iff (f : AssistingProstitutionFacts) :
    art358_4Elements.expected f = .established ↔
      f.recruitsPersonsForOrganizer = .established ∨
        f.transportsPersonsForOrganizer = .established ∨
        f.otherAssistsOrganizingProstitution = .established := by
  unfold art358_4Elements
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art358_4_elements_negated_iff (f : AssistingProstitutionFacts) :
    art358_4Elements.expected f = .negated ↔
      f.recruitsPersonsForOrganizer = .negated ∧
        f.transportsPersonsForOrganizer = .negated ∧
        f.otherAssistsOrganizingProstitution = .negated := by
  unfold art358_4Elements
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art358_4_elements_edges :
    art358_4Elements.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art358_4Elements.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art358_4Elements.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art358_4Elements.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art358_4Elements.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art358_4Elements.expected ⟨.undetermined, .established, .negated⟩ = .established := by
  decide

/-! ## 七、第358条第4款：协助组织卖淫罪两档法定刑（五年以下档、情节严重档） -/

@[legal_model] structure AssistingProstitutionPenaltyFacts where
  /-- 第358条第4款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第358条第4款两档法定刑分量：第一分量为“五年以下有期徒刑，并处罚金”基本档，
第二分量为“情节严重的，处五年以上十年以下有期徒刑，并处罚金”情节严重档。 -/
@[legal_model] def art358_4PenaltyTiers :
    LegalModel (AssistingProstitutionPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 358 "4"
       "为组织卖淫的人招募、运送人员或者有其他协助组织他人卖淫行为的，处五年以下有期徒刑，并处罚金；情节严重的，处五年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "第358条第4款构成要件成立且不构成情节严重的 → 五年以下有期徒刑，并处罚金；构成要件成立且情节严重的 → 五年以上十年以下有期徒刑，并处罚金；两档互斥。"
     scopeNote := "只核第358条第4款两档法定刑选择；“情节严重”的认定、罚金、宣告刑裁量不在本模型。"
     externalFacts := ["第358条第4款构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art358_4_penalty_tiers_iff (f : AssistingProstitutionPenaltyFacts) :
    ((art358_4PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art358_4PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art358_4PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art358_4_penalty_tiers_negated_iff (f : AssistingProstitutionPenaltyFacts) :
    ((art358_4PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art358_4PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art358_4PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art358_4_penalty_tiers_exclusive (f : AssistingProstitutionPenaltyFacts) :
    ¬ ((art358_4PenaltyTiers.expected f).1 = .established ∧
        (art358_4PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art358_4_penalty_tiers_edges :
    (art358_4PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art358_4PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art358_4PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art358_4PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art358_4PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art358_4PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art358_4PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art358_4PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 八、第358条第4款有期徒刑幅度：基本档 6–60 月、情节严重档 60–120 月（第45条、第99条） -/

@[legal_model] def art358_4BasicFixedTermBounds :
    LegalModel (ProstitutionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 358 "4"
       "为组织卖淫的人招募、运送人员或者有其他协助组织他人卖淫行为的，处五年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第358条第4款基本档“五年以下有期徒刑”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第358条第4款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第358条第4款基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art358_4_basic_fixed_term_bounds_iff (f : ProstitutionFixedTermFacts) :
    art358_4BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art358_4BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art358_4_basic_fixed_term_bounds_negated_iff (f : ProstitutionFixedTermFacts) :
    art358_4BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art358_4BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art358_4_basic_fixed_term_bounds_edges :
    art358_4BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art358_4BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art358_4BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art358_4BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art358_4AggravatedFixedTermBounds :
    LegalModel (ProstitutionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 358 "4"
       "情节严重的，处五年以上十年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第358条第4款情节严重档“五年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故五年以上十年以下为60至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第358条第4款情节严重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第358条第4款情节严重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art358_4_aggravated_fixed_term_bounds_iff (f : ProstitutionFixedTermFacts) :
    art358_4AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art358_4AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art358_4_aggravated_fixed_term_bounds_negated_iff (f : ProstitutionFixedTermFacts) :
    art358_4AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art358_4AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art358_4_aggravated_fixed_term_bounds_edges :
    art358_4AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art358_4AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art358_4AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art358_4AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art358_1Elements.reading.source.provision.article.base,
        art358_1Elements.reading.source.provision.paragraph),
      (art358_1PenaltyTiers.reading.source.provision.article.base,
        art358_1PenaltyTiers.reading.source.provision.paragraph),
      (art358_1BasicFixedTermBounds.reading.source.provision.article.base,
        art358_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art358_1AggravatedFixedTermBounds.reading.source.provision.article.base,
        art358_1AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art358_2MinorAggravationRule.reading.source.provision.article.base,
        art358_2MinorAggravationRule.reading.source.provision.paragraph),
      (art358_3CombinedPunishmentRule.reading.source.provision.article.base,
        art358_3CombinedPunishmentRule.reading.source.provision.paragraph),
      (art358_4Elements.reading.source.provision.article.base,
        art358_4Elements.reading.source.provision.paragraph),
      (art358_4PenaltyTiers.reading.source.provision.article.base,
        art358_4PenaltyTiers.reading.source.provision.paragraph),
      (art358_4BasicFixedTermBounds.reading.source.provision.article.base,
        art358_4BasicFixedTermBounds.reading.source.provision.paragraph),
      (art358_4AggravatedFixedTermBounds.reading.source.provision.article.base,
        art358_4AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(358, "1"), (358, "1"), (358, "1"), (358, "1"),
       (358, "2"), (358, "3"), (358, "4"), (358, "4"),
       (358, "4"), (358, "4")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art358_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art358_1AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art358_4BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art358_4AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalOrganizingProstitution
