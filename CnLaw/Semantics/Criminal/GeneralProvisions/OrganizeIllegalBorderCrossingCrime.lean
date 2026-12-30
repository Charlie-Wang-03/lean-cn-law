import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百一十八条：组织他人偷越国（边）境罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第三百一十八条第一款：组织他人偷越国（边）境的，处二年以上七年以下有期徒刑，并处罚金；
有下列情形之一的，处七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产：
（一）组织他人偷越国（边）境集团的首要分子；
（二）多次组织他人偷越国（边）境或者组织他人偷越国（边）境人数众多的；
（三）造成被组织人重伤、死亡的；
（四）剥夺或者限制被组织人人身自由的；
（五）以暴力、威胁方法抗拒检查的；
（六）违法所得数额巨大的；
（七）有其他特别严重情节的。
第二款：犯前款罪，对被组织人有杀害、伤害、强奸、拐卖等犯罪行为，或者对检查人员有杀害、
伤害等犯罪行为的，依照数罪并罚的规定处罚。

本模块按「第1款构成要件 → 第1款七项加重情形 → 第1款两档法定刑 → 第1款基本档、加重档
有期徒刑幅度 → 第2款数罪并罚规则」核验第318条：
第1款构成要件为“组织他人 ∧ 被组织者偷越国（边）境”；
七项加重情形中第（一）至（六）项为列举情形，第（七）项“其他特别严重情节”为兜底，
第（二）项本身为“多次组织 ∨ 人数众多”的选择关系；
两档法定刑为基本档（二年以上七年以下有期徒刑）与加重档（七年以上有期徒刑或者无期徒刑），互斥；
有期徒刑月数依第45条与第99条核定（基本档 24–84 个月、加重档 84–180 个月，无期徒刑不在本模型）。

本模块不认定立法缺陷。“偷越国（边）境”的认定、“集团的首要分子”“多次”“人数众多”
“重伤、死亡”“剥夺或者限制人身自由”“暴力、威胁方法”“违法所得数额巨大”“其他特别严重情节”
“杀害、伤害、强奸、拐卖等犯罪行为”的认定，罚金与没收财产、无期徒刑的适用，
自首立功、数罪并罚的具体刑期计算与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalOrganizeIllegalBorderCrossing

open CnLaw CnLaw.Organization

/-! ## 一、第318条第1款：组织他人偷越国（边）境罪的构成要件 -/

@[legal_model] structure OrganizeBorderCrossingFacts where
  /-- 实施了组织他人的行为。 -/
  organizesOthers : FactStatus
  /-- 被组织者偷越国（边）境。 -/
  othersCrossBorderIllegally : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art318_1Elements :
    LegalModel (OrganizeBorderCrossingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 318 "1"
       "组织他人偷越国（边）境的，处二年以上七年以下有期徒刑，并处罚金；有下列情形之一的，处七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产："
     methods := [.literal]
     conclusion := "组织他人并且被组织者偷越国（边）境的，第318条第1款组织他人偷越国（边）境罪的构成要件成立；组织他人行为或者被组织者偷越国（边）境任一不成立的不成立。"
     scopeNote := "只核第318条第1款的构成要件：组织他人 ∧ 被组织者偷越国（边）境；“偷越国（边）境”的认定与组织行为的具体方式由外部事实或有权解释核定。"
     externalFacts := ["是否实施了组织他人的行为，被组织者是否偷越国（边）境。"] },
   fun f => f.organizesOthers.and f.othersCrossBorderIllegally⟩

theorem art318_1_elements_iff (f : OrganizeBorderCrossingFacts) :
    art318_1Elements.expected f = .established ↔
      f.organizesOthers = .established ∧
        f.othersCrossBorderIllegally = .established := by
  unfold art318_1Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art318_1_elements_negated_iff (f : OrganizeBorderCrossingFacts) :
    art318_1Elements.expected f = .negated ↔
      f.organizesOthers = .negated ∨
        f.othersCrossBorderIllegally = .negated := by
  unfold art318_1Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art318_1_elements_edges :
    art318_1Elements.expected ⟨.established, .established⟩ = .established ∧
    art318_1Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art318_1Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art318_1Elements.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art318_1Elements.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-! ## 二、第318条第1款：七项加重情形（第（七）项为兜底） -/

@[legal_model] structure OrganizeBorderCrossingAggravatingFacts where
  /-- 第（一）项：组织他人偷越国（边）境集团的首要分子。 -/
  ringleaderOfOrganizingGroup : FactStatus
  /-- 第（二）项前半：多次组织他人偷越国（边）境。 -/
  organizesRepeatedly : FactStatus
  /-- 第（二）项后半：组织他人偷越国（边）境人数众多。 -/
  organizesManyPersons : FactStatus
  /-- 第（三）项：造成被组织人重伤、死亡。 -/
  causesSeriousInjuryOrDeath : FactStatus
  /-- 第（四）项：剥夺或者限制被组织人人身自由。 -/
  deprivesOrRestrictsPersonalFreedom : FactStatus
  /-- 第（五）项：以暴力、威胁方法抗拒检查。 -/
  resistsInspectionByViolenceOrThreat : FactStatus
  /-- 第（六）项：违法所得数额巨大。 -/
  hugeIllegalProceeds : FactStatus
  /-- 第（七）项：有其他特别严重情节（兜底）。 -/
  otherEspeciallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第318条第1款七项加重情形：第（一）至（六）项列举情形与第（七）项兜底情形为选择关系；
第（二）项“多次组织或者人数众多”本身也是选择关系。 -/
@[legal_model] def art318_1AggravatingCircumstances :
    LegalModel (OrganizeBorderCrossingAggravatingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 318 "1"
       "有下列情形之一的，处七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产：（一）组织他人偷越国（边）境集团的首要分子；（二）多次组织他人偷越国（边）境或者组织他人偷越国（边）境人数众多的；（三）造成被组织人重伤、死亡的；（四）剥夺或者限制被组织人人身自由的；（五）以暴力、威胁方法抗拒检查的；（六）违法所得数额巨大的；（七）有其他特别严重情节的。"
     methods := [.literal]
     conclusion := "具有第318条第1款第（一）至（七）项所列情形之一的，七项加重情形成立；第（一）至（七）项均不成立的不成立；第（七）项为兜底条款，本模型不将其收窄。"
     scopeNote := "只核第318条第1款七项加重情形的选择关系：第（一）至（六）项为列举情形，第（七）项“其他特别严重情节”为兜底；第（二）项包含“多次组织 ∨ 人数众多”两个选项；各项的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于第318条第1款第（一）至（七）项所列情形之一。"] },
   fun f =>
     (((((f.ringleaderOfOrganizingGroup.or
          (f.organizesRepeatedly.or f.organizesManyPersons)).or
         f.causesSeriousInjuryOrDeath).or
        f.deprivesOrRestrictsPersonalFreedom).or
       f.resistsInspectionByViolenceOrThreat).or
      f.hugeIllegalProceeds).or
     f.otherEspeciallySeriousCircumstances⟩

theorem art318_1_aggravating_circumstances_iff
    (f : OrganizeBorderCrossingAggravatingFacts) :
    art318_1AggravatingCircumstances.expected f = .established ↔
      f.ringleaderOfOrganizingGroup = .established ∨
        f.organizesRepeatedly = .established ∨
        f.organizesManyPersons = .established ∨
        f.causesSeriousInjuryOrDeath = .established ∨
        f.deprivesOrRestrictsPersonalFreedom = .established ∨
        f.resistsInspectionByViolenceOrThreat = .established ∨
        f.hugeIllegalProceeds = .established ∨
        f.otherEspeciallySeriousCircumstances = .established := by
  unfold art318_1AggravatingCircumstances
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art318_1_aggravating_circumstances_negated_iff
    (f : OrganizeBorderCrossingAggravatingFacts) :
    art318_1AggravatingCircumstances.expected f = .negated ↔
      f.ringleaderOfOrganizingGroup = .negated ∧
        f.organizesRepeatedly = .negated ∧
        f.organizesManyPersons = .negated ∧
        f.causesSeriousInjuryOrDeath = .negated ∧
        f.deprivesOrRestrictsPersonalFreedom = .negated ∧
        f.resistsInspectionByViolenceOrThreat = .negated ∧
        f.hugeIllegalProceeds = .negated ∧
        f.otherEspeciallySeriousCircumstances = .negated := by
  unfold art318_1AggravatingCircumstances
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art318_1_aggravating_circumstances_edges :
    art318_1AggravatingCircumstances.expected
        ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
        .established ∧
    art318_1AggravatingCircumstances.expected
        ⟨.negated, .established, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
        .established ∧
    art318_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .established, .negated, .negated, .negated, .negated, .negated⟩ =
        .established ∧
    art318_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .established, .negated, .negated, .negated, .negated⟩ =
        .established ∧
    art318_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .negated, .established, .negated, .negated, .negated⟩ =
        .established ∧
    art318_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .negated, .negated, .established, .negated, .negated⟩ =
        .established ∧
    art318_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .negated, .negated, .negated, .established, .negated⟩ =
        .established ∧
    art318_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .established⟩ =
        .established ∧
    art318_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
        .negated ∧
    art318_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .undetermined⟩ =
        .undetermined ∧
    art318_1AggravatingCircumstances.expected
        ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated, .undetermined⟩ =
        .established := by
  decide

/-! ## 三、第318条第1款：两档法定刑（基本档与加重档） -/

@[legal_model] structure OrganizeBorderCrossingPenaltyFacts where
  /-- 第318条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 具有第318条第1款第（一）至（七）项加重情形之一。 -/
  aggravatingCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第318条第1款两档法定刑分量：第一分量为“二年以上七年以下有期徒刑，并处罚金”基本档，
第二分量为“七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产”加重档。 -/
@[legal_model] def art318_1PenaltyTiers :
    LegalModel (OrganizeBorderCrossingPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 318 "1"
       "组织他人偷越国（边）境的，处二年以上七年以下有期徒刑，并处罚金；有下列情形之一的，处七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产："
     methods := [.literal, .systematic]
     conclusion := "第318条第1款构成要件成立且不具有七项加重情形之一的，处二年以上七年以下有期徒刑，并处罚金；构成要件成立且具有七项加重情形之一的，处七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。"
     scopeNote := "只核第318条第1款的两档法定刑选择；加重情形中第（七）项的认定、罚金、没收财产与无期徒刑、宣告刑裁量不在本模型。"
     externalFacts := ["第318条第1款的构成要件是否成立，是否具有第（一）至（七）项加重情形之一。"] },
   fun f =>
     (f.elementsEstablished.and f.aggravatingCircumstances.not,
      f.elementsEstablished.and f.aggravatingCircumstances)⟩

theorem art318_1_penalty_tiers_iff (f : OrganizeBorderCrossingPenaltyFacts) :
    ((art318_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.aggravatingCircumstances = .negated) ∧
    ((art318_1PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.aggravatingCircumstances = .established) := by
  unfold art318_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art318_1_penalty_tiers_negated_iff (f : OrganizeBorderCrossingPenaltyFacts) :
    ((art318_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.aggravatingCircumstances = .established) ∧
    ((art318_1PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.aggravatingCircumstances = .negated) := by
  unfold art318_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art318_1_penalty_tiers_exclusive (f : OrganizeBorderCrossingPenaltyFacts) :
    ¬ ((art318_1PenaltyTiers.expected f).1 = .established ∧
        (art318_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art318_1_penalty_tiers_edges :
    (art318_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art318_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art318_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art318_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art318_1PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art318_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art318_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art318_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 四、第318条第1款有期徒刑幅度：基本档 24–84 月、加重档 84–180 月（第45条、第99条） -/

@[legal_model] structure OrganizeBorderCrossingFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art318_1BasicFixedTermBounds :
    LegalModel (OrganizeBorderCrossingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 318 "1"
       "处二年以上七年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第318条第1款基本档“二年以上七年以下”的闭区间为24至84个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故二年以上七年以下为24至84个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第318条第1款基本档“二年以上七年以下有期徒刑”的宣告刑月数须在 24 至 84 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第318条第1款基本档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (24 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art318_1_basic_fixed_term_bounds_iff (f : OrganizeBorderCrossingFixedTermFacts) :
    art318_1BasicFixedTermBounds.expected f = .established ↔
      24 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art318_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art318_1_basic_fixed_term_bounds_negated_iff
    (f : OrganizeBorderCrossingFixedTermFacts) :
    art318_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 24 ∨ 84 < f.sentencedMonths := by
  unfold art318_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art318_1_basic_fixed_term_bounds_edges :
    art318_1BasicFixedTermBounds.expected ⟨23⟩ = .negated ∧
    art318_1BasicFixedTermBounds.expected ⟨24⟩ = .established ∧
    art318_1BasicFixedTermBounds.expected ⟨84⟩ = .established ∧
    art318_1BasicFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art318_1AggravatedFixedTermBounds :
    LegalModel (OrganizeBorderCrossingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 318 "1"
       "有下列情形之一的，处七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第318条第1款加重档“七年以上有期徒刑或者无期徒刑”中的有期徒刑上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故七年以上有期徒刑的下限为84个月，七年整本身在幅度内。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第318条第1款加重档“七年以上有期徒刑或者无期徒刑”中，选择有期徒刑时宣告刑月数须在 84 至 180 个月之间（第99条“以上”包括本数，第45条有期徒刑十五年上限）；无期徒刑不在本模型。"
     scopeNote := "只核第318条第1款加重档有期徒刑的闭区间（第45条十五年上限、第99条“以上”包括本数）；“或者无期徒刑”、罚金与没收财产、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art318_1_aggravated_fixed_term_bounds_iff
    (f : OrganizeBorderCrossingFixedTermFacts) :
    art318_1AggravatedFixedTermBounds.expected f = .established ↔
      84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art318_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art318_1_aggravated_fixed_term_bounds_negated_iff
    (f : OrganizeBorderCrossingFixedTermFacts) :
    art318_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 84 ∨ 180 < f.sentencedMonths := by
  unfold art318_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art318_1_aggravated_fixed_term_bounds_edges :
    art318_1AggravatedFixedTermBounds.expected ⟨83⟩ = .negated ∧
    art318_1AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art318_1AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art318_1AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 五、第318条第2款：数罪并罚规则的适用条件 -/

@[legal_model] structure OrganizeBorderCrossingCombinedPunishmentFacts where
  /-- 犯第318条第1款之罪。 -/
  commitsParagraphOneCrime : FactStatus
  /-- 对被组织人有杀害、伤害、强奸、拐卖等犯罪行为。 -/
  crimesAgainstOrganizedPersons : FactStatus
  /-- 对检查人员有杀害、伤害等犯罪行为。 -/
  crimesAgainstInspectors : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art318_2CombinedPunishmentRule :
    LegalModel (OrganizeBorderCrossingCombinedPunishmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 318 "2"
       "犯前款罪，对被组织人有杀害、伤害、强奸、拐卖等犯罪行为，或者对检查人员有杀害、伤害等犯罪行为的，依照数罪并罚的规定处罚。"
     methods := [.literal]
     conclusion := "犯第318条第1款罪，并且对被组织人有杀害、伤害、强奸、拐卖等犯罪行为或者对检查人员有杀害、伤害等犯罪行为的，第318条第2款数罪并罚规则成立，依照数罪并罚的规定处罚；前款罪不成立或者两类犯罪行为均不成立的不成立。"
     scopeNote := "只核第318条第2款数罪并罚规则的适用条件：犯前款罪 ∧（对被组织人有杀害、伤害、强奸、拐卖等犯罪行为 ∨ 对检查人员有杀害、伤害等犯罪行为）；具体犯罪行为的认定与第69条数罪并罚的具体刑期计算由外部规范或事实核定。"
     externalFacts := ["是否犯第318条第1款之罪，是否对被组织人有杀害、伤害、强奸、拐卖等犯罪行为，是否对检查人员有杀害、伤害等犯罪行为。"] },
   fun f =>
     f.commitsParagraphOneCrime.and
       (f.crimesAgainstOrganizedPersons.or f.crimesAgainstInspectors)⟩

theorem art318_2_combined_punishment_rule_iff
    (f : OrganizeBorderCrossingCombinedPunishmentFacts) :
    art318_2CombinedPunishmentRule.expected f = .established ↔
      f.commitsParagraphOneCrime = .established ∧
        (f.crimesAgainstOrganizedPersons = .established ∨
          f.crimesAgainstInspectors = .established) := by
  unfold art318_2CombinedPunishmentRule
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art318_2_combined_punishment_rule_negated_iff
    (f : OrganizeBorderCrossingCombinedPunishmentFacts) :
    art318_2CombinedPunishmentRule.expected f = .negated ↔
      f.commitsParagraphOneCrime = .negated ∨
        (f.crimesAgainstOrganizedPersons = .negated ∧
          f.crimesAgainstInspectors = .negated) := by
  unfold art318_2CombinedPunishmentRule
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art318_2_combined_punishment_rule_edges :
    art318_2CombinedPunishmentRule.expected ⟨.established, .established, .negated⟩ = .established ∧
    art318_2CombinedPunishmentRule.expected ⟨.established, .negated, .established⟩ = .established ∧
    art318_2CombinedPunishmentRule.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art318_2CombinedPunishmentRule.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art318_2CombinedPunishmentRule.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art318_2CombinedPunishmentRule.expected ⟨.negated, .undetermined, .established⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art318_1Elements.reading.source.provision.article.base,
        art318_1Elements.reading.source.provision.paragraph),
      (art318_1AggravatingCircumstances.reading.source.provision.article.base,
        art318_1AggravatingCircumstances.reading.source.provision.paragraph),
      (art318_1PenaltyTiers.reading.source.provision.article.base,
        art318_1PenaltyTiers.reading.source.provision.paragraph),
      (art318_1BasicFixedTermBounds.reading.source.provision.article.base,
        art318_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art318_1AggravatedFixedTermBounds.reading.source.provision.article.base,
        art318_1AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art318_2CombinedPunishmentRule.reading.source.provision.article.base,
        art318_2CombinedPunishmentRule.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(318, "1"), (318, "1"), (318, "1"), (318, "1"), (318, "1"), (318, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art318_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art318_1AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalOrganizeIllegalBorderCrossing
