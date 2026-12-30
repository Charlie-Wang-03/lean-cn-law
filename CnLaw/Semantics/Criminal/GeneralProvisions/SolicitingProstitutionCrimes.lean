import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百五十九条：引诱、容留、介绍卖淫罪；引诱幼女卖淫罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第三百五十九条第一款：引诱、容留、介绍他人卖淫的，处五年以下有期徒刑、拘役或者管制，并处罚金；
情节严重的，处五年以上有期徒刑，并处罚金。
第二款：引诱不满十四周岁的幼女卖淫的，处五年以上有期徒刑，并处罚金。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款基本档、情节严重档有期徒刑幅度 →
第2款构成要件 → 第2款“不满十四周岁”年龄上界 → 第2款有期徒刑幅度」核验第359条：
第1款构成要件为“引诱他人卖淫 ∨ 容留他人卖淫 ∨ 介绍他人卖淫”；
第1款两档法定刑为基本档（五年以下有期徒刑、拘役或者管制，并处罚金）与
情节严重档（五年以上有期徒刑，并处罚金），互斥；
第2款构成要件为“引诱幼女卖淫 ∧ 被引诱者不满十四周岁”；
“不满十四周岁”严格为周岁年龄 < 14（以数值模型精确锁定 13/14 边界）；
有期徒刑月数依第45条与第99条核定（第1款基本档 6–60 个月、情节严重档 60–180 个月、
第2款 60–180 个月）；拘役、管制、罚金与宣告刑裁量不在本模型。

本模块不认定立法缺陷。“引诱、容留、介绍”“他人卖淫”“情节严重”“幼女”“不满十四周岁”
的认定，周岁计算，拘役、管制与罚金，自首立功与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSolicitingProstitution

open CnLaw CnLaw.Organization

/-! ## 一、第359条第1款：引诱、容留、介绍卖淫罪的构成要件 -/

@[legal_model] structure SolicitingProstitutionFacts where
  /-- 引诱他人卖淫。 -/
  solicitsOthers : FactStatus
  /-- 容留他人卖淫。 -/
  harborsOthers : FactStatus
  /-- 介绍他人卖淫。 -/
  introducesOthers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art359_1Elements :
    LegalModel (SolicitingProstitutionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 359 "1"
       "引诱、容留、介绍他人卖淫的，处五年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "实施引诱他人卖淫、容留他人卖淫或者介绍他人卖淫行为之一的，第359条第1款引诱、容留、介绍卖淫罪的构成要件成立；三者均不成立的不成立。"
     scopeNote := "只核第359条第1款构成要件：引诱他人卖淫 ∨ 容留他人卖淫 ∨ 介绍他人卖淫；“引诱、容留、介绍”“他人卖淫”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否引诱他人卖淫，是否容留他人卖淫，是否介绍他人卖淫。"] },
   fun f => f.solicitsOthers.or (f.harborsOthers.or f.introducesOthers)⟩

theorem art359_1_elements_iff (f : SolicitingProstitutionFacts) :
    art359_1Elements.expected f = .established ↔
      f.solicitsOthers = .established ∨ f.harborsOthers = .established ∨
        f.introducesOthers = .established := by
  unfold art359_1Elements
  simp only [FactStatus.or_eq_established_iff]

theorem art359_1_elements_negated_iff (f : SolicitingProstitutionFacts) :
    art359_1Elements.expected f = .negated ↔
      f.solicitsOthers = .negated ∧ f.harborsOthers = .negated ∧
        f.introducesOthers = .negated := by
  unfold art359_1Elements
  simp only [FactStatus.or_eq_negated_iff]

theorem art359_1_elements_edges :
    art359_1Elements.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art359_1Elements.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art359_1Elements.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art359_1Elements.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art359_1Elements.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art359_1Elements.expected ⟨.established, .negated, .undetermined⟩ = .established := by
  decide

/-! ## 二、第359条第1款：两档法定刑（基本档与情节严重档） -/

@[legal_model] structure SolicitingProstitutionPenaltyFacts where
  /-- 第359条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第359条第1款两档法定刑分量：第一分量为“五年以下有期徒刑、拘役或者管制，并处罚金”基本档，
第二分量为“情节严重的，处五年以上有期徒刑，并处罚金”情节严重档。 -/
@[legal_model] def art359_1PenaltyTiers :
    LegalModel (SolicitingProstitutionPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 359 "1"
       "引诱、容留、介绍他人卖淫的，处五年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "第359条第1款构成要件成立且情节严重不成立的 → 基本档（五年以下有期徒刑、拘役或者管制，并处罚金）；构成要件成立且情节严重的 → 情节严重档（五年以上有期徒刑，并处罚金）；两档互斥。"
     scopeNote := "只核第359条第1款两档法定刑选择；“情节严重”的认定、拘役、管制、罚金与宣告刑裁量不在本模型。"
     externalFacts := ["第359条第1款的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art359_1_penalty_tiers_iff (f : SolicitingProstitutionPenaltyFacts) :
    ((art359_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art359_1PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art359_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art359_1_penalty_tiers_negated_iff (f : SolicitingProstitutionPenaltyFacts) :
    ((art359_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art359_1PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art359_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art359_1_penalty_tiers_exclusive (f : SolicitingProstitutionPenaltyFacts) :
    ¬ ((art359_1PenaltyTiers.expected f).1 = .established ∧
        (art359_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art359_1_penalty_tiers_edges :
    (art359_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art359_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art359_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art359_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art359_1PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art359_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art359_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art359_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第359条第1款有期徒刑幅度：基本档 6–60 月、情节严重档 60–180 月（第45条、第99条） -/

@[legal_model] structure SolicitingProstitutionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art359_1BasicFixedTermBounds :
    LegalModel (SolicitingProstitutionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 359 "1"
       "处五年以下有期徒刑、拘役或者管制，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第359条第1款基本档“五年以下”的闭区间为6至60个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下为6至60个月且上限60个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第359条第1款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。"
     scopeNote := "只核第359条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art359_1_basic_fixed_term_bounds_iff (f : SolicitingProstitutionFixedTermFacts) :
    art359_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art359_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art359_1_basic_fixed_term_bounds_negated_iff
    (f : SolicitingProstitutionFixedTermFacts) :
    art359_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art359_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art359_1_basic_fixed_term_bounds_edges :
    art359_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art359_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art359_1BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art359_1BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art359_1SeriousFixedTermBounds :
    LegalModel (SolicitingProstitutionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 359 "1"
       "情节严重的，处五年以上有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第359条第1款情节严重档“五年以上有期徒刑”的闭区间为60至180个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑的下限60个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第359条第1款情节严重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（第45条十五年上限、第99条“以上”包括本数）；罚金不在本模型。"
     scopeNote := "只核第359条第1款情节严重档有期徒刑的闭区间（第45条十五年上限、第99条“以上”包括本数）；罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art359_1_serious_fixed_term_bounds_iff (f : SolicitingProstitutionFixedTermFacts) :
    art359_1SeriousFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art359_1SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art359_1_serious_fixed_term_bounds_negated_iff
    (f : SolicitingProstitutionFixedTermFacts) :
    art359_1SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art359_1SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art359_1_serious_fixed_term_bounds_edges :
    art359_1SeriousFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art359_1SeriousFixedTermBounds.expected ⟨60⟩ = .established ∧
    art359_1SeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art359_1SeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第359条第2款：引诱幼女卖淫罪的构成要件 -/

@[legal_model] structure SolicitingUnderageGirlFacts where
  /-- 引诱幼女卖淫。 -/
  solicitsGirlsIntoProstitution : FactStatus
  /-- 被引诱者不满十四周岁。 -/
  victimUnderFourteen : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art359_2Elements :
    LegalModel (SolicitingUnderageGirlFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 359 "2"
       "引诱不满十四周岁的幼女卖淫的，处五年以上有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "引诱幼女卖淫且被引诱者不满十四周岁的，第359条第2款引诱幼女卖淫罪的构成要件成立；引诱行为或者被害人不满十四周岁任一不成立的不成立。"
     scopeNote := "只核第359条第2款构成要件：引诱幼女卖淫 ∧ 被引诱者不满十四周岁；“引诱”“幼女”的认定由外部事实或有权解释核定；“不满十四周岁”的数值边界另由 art359_2UnderFourteenBound 精确刻画。"
     externalFacts := ["是否引诱幼女卖淫，被引诱者是否不满十四周岁。"] },
   fun f => f.solicitsGirlsIntoProstitution.and f.victimUnderFourteen⟩

theorem art359_2_elements_iff (f : SolicitingUnderageGirlFacts) :
    art359_2Elements.expected f = .established ↔
      f.solicitsGirlsIntoProstitution = .established ∧
        f.victimUnderFourteen = .established := by
  unfold art359_2Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art359_2_elements_negated_iff (f : SolicitingUnderageGirlFacts) :
    art359_2Elements.expected f = .negated ↔
      f.solicitsGirlsIntoProstitution = .negated ∨ f.victimUnderFourteen = .negated := by
  unfold art359_2Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art359_2_elements_edges :
    art359_2Elements.expected ⟨.established, .established⟩ = .established ∧
    art359_2Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art359_2Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art359_2Elements.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art359_2Elements.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-! ## 五、第359条第2款“不满十四周岁”的年龄上界：严格小于 14 周岁 -/

@[legal_model] structure SolicitingUnderageGirlAgeFacts where
  /-- 被引诱者的周岁年龄。 -/
  victimAge : Nat
  deriving DecidableEq, Repr

@[legal_model] def art359_2UnderFourteenBound :
    LegalModel (SolicitingUnderageGirlAgeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 359 "2"
       "引诱不满十四周岁的幼女卖淫的"
     methods := [.literal, .systematic]
     conclusion := "“不满十四周岁”严格为周岁年龄 < 14：13 周岁及以下成立，14 周岁及以上不成立。"
     scopeNote := "只核第359条第2款“不满十四周岁”的年龄上界（严格小于 14 周岁）；周岁计算（含生日当日是否已满周岁）由外部事实核定。"
     assumptions := ["年龄以周岁计，按整岁自然数表示。"]
     externalFacts := ["被引诱者的周岁年龄。"] },
   fun f => FactStatus.ofBool (decide (f.victimAge < 14))⟩

theorem art359_2_under_fourteen_bound_iff (f : SolicitingUnderageGirlAgeFacts) :
    art359_2UnderFourteenBound.expected f = .established ↔ f.victimAge < 14 := by
  unfold art359_2UnderFourteenBound
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art359_2_under_fourteen_bound_negated_iff (f : SolicitingUnderageGirlAgeFacts) :
    art359_2UnderFourteenBound.expected f = .negated ↔ 14 ≤ f.victimAge := by
  unfold art359_2UnderFourteenBound
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art359_2_under_fourteen_bound_edges :
    art359_2UnderFourteenBound.expected ⟨0⟩ = .established ∧
    art359_2UnderFourteenBound.expected ⟨13⟩ = .established ∧
    art359_2UnderFourteenBound.expected ⟨14⟩ = .negated ∧
    art359_2UnderFourteenBound.expected ⟨18⟩ = .negated := by
  decide

/-! ## 六、第359条第2款有期徒刑幅度：五年以上 = 60–180 个月（第45条、第99条） -/

@[legal_model] def art359_2FixedTermBounds :
    LegalModel (SolicitingProstitutionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 359 "2"
       "处五年以上有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第359条第2款“五年以上有期徒刑”的闭区间为60至180个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑的下限60个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第359条第2款“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（第45条十五年上限、第99条“以上”包括本数）；罚金不在本模型。"
     scopeNote := "只核第359条第2款有期徒刑的闭区间（第45条十五年上限、第99条“以上”包括本数）；罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art359_2_fixed_term_bounds_iff (f : SolicitingProstitutionFixedTermFacts) :
    art359_2FixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art359_2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art359_2_fixed_term_bounds_negated_iff
    (f : SolicitingProstitutionFixedTermFacts) :
    art359_2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art359_2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art359_2_fixed_term_bounds_edges :
    art359_2FixedTermBounds.expected ⟨59⟩ = .negated ∧
    art359_2FixedTermBounds.expected ⟨60⟩ = .established ∧
    art359_2FixedTermBounds.expected ⟨180⟩ = .established ∧
    art359_2FixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art359_1Elements.reading.source.provision.article.base,
        art359_1Elements.reading.source.provision.paragraph),
      (art359_1PenaltyTiers.reading.source.provision.article.base,
        art359_1PenaltyTiers.reading.source.provision.paragraph),
      (art359_1BasicFixedTermBounds.reading.source.provision.article.base,
        art359_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art359_1SeriousFixedTermBounds.reading.source.provision.article.base,
        art359_1SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art359_2Elements.reading.source.provision.article.base,
        art359_2Elements.reading.source.provision.paragraph),
      (art359_2UnderFourteenBound.reading.source.provision.article.base,
        art359_2UnderFourteenBound.reading.source.provision.paragraph),
      (art359_2FixedTermBounds.reading.source.provision.article.base,
        art359_2FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(359, "1"), (359, "1"), (359, "1"), (359, "1"), (359, "2"), (359, "2"), (359, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art359_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art359_1SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art359_2FixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalSolicitingProstitution
