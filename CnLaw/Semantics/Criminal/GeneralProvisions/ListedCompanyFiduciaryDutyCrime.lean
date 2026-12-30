import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百六十九条之一：背信损害上市公司利益罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章：
第一百六十九条之一第一款：上市公司的董事、监事、高级管理人员违背对公司的忠实义务，利用职务便利，
操纵上市公司从事下列行为之一，致使上市公司利益遭受重大损失的，处三年以下有期徒刑或者拘役，
并处或者单处罚金；致使上市公司利益遭受特别重大损失的，处三年以上七年以下有期徒刑，并处罚金：
（一）无偿向其他单位或者个人提供资金、商品、服务或者其他资产的；
（二）以明显不公平的条件，提供或者接受资金、商品、服务或者其他资产的；
（三）向明显不具有清偿能力的单位或者个人提供资金、商品、服务或者其他资产的；
（四）为明显不具有清偿能力的单位或者个人提供担保，或者无正当理由为其他单位或者个人提供担保的；
（五）无正当理由放弃债权、承担债务的；
（六）采用其他方式损害上市公司利益的。
第二款：上市公司的控股股东或者实际控制人，指使上市公司董事、监事、高级管理人员实施前款行为的，
依照前款的规定处罚。
第三款：犯前款罪的上市公司的控股股东或者实际控制人是单位的，对单位判处罚金，并对其直接负责的
主管人员和其他直接责任人员，依照第一款的规定处罚。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款基本档、特别重大损失档有期徒刑幅度 →
第2款控股股东、实际控制人指使规则 → 第3款单位犯罪规则」核验第169条之一：
第1款构成要件为“上市公司的董事、监事、高级管理人员 ∧ 违背对公司的忠实义务 ∧ 利用职务便利 ∧
操纵上市公司 ∧（第（一）至（六）项行为之一）∧ 致使上市公司利益遭受重大损失”；
第1款两档法定刑为基本档（三年以下有期徒刑或者拘役）与特别重大损失档（三年以上七年以下有期徒刑），互斥；
有期徒刑月数依第45条与第99条核定（基本档 6–36 个月、特别重大损失档 36–84 个月）。

本模块不认定立法缺陷。“上市公司的董事、监事、高级管理人员”“违背对公司的忠实义务”“利用职务便利”
“操纵上市公司”第（一）至（六）项行为的认定、“重大损失”“特别重大损失”的认定，“控股股东”
“实际控制人”“指使”“单位”“直接负责的主管人员和其他直接责任人员”的范围，罚金与拘役的适用，
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalListedCompanyFiduciaryDuty

open CnLaw CnLaw.Organization

/-! ## 一、第169条之一第1款：背信损害上市公司利益罪的构成要件 -/

@[legal_model] structure ListedCompanyFiduciaryFacts where
  /-- 主体为上市公司的董事、监事、高级管理人员。 -/
  isListedCompanyDirectorSupervisorOrSeniorManager : FactStatus
  /-- 违背对公司的忠实义务。 -/
  breachesFiduciaryDuty : FactStatus
  /-- 利用职务便利。 -/
  usesPositionConvenience : FactStatus
  /-- 操纵上市公司。 -/
  manipulatesListedCompany : FactStatus
  /-- 第（一）项：无偿向其他单位或者个人提供资金、商品、服务或者其他资产。 -/
  act1FreeProvision : FactStatus
  /-- 第（二）项：以明显不公平的条件，提供或者接受资金、商品、服务或者其他资产。 -/
  act2UnfairConditions : FactStatus
  /-- 第（三）项：向明显不具有清偿能力的单位或者个人提供资金、商品、服务或者其他资产。 -/
  act3InsolventCounterparty : FactStatus
  /-- 第（四）项：为明显不具有清偿能力的单位或者个人提供担保，或者无正当理由为其他单位或者个人提供担保。 -/
  act4GuaranteeForInsolventOrWithoutCause : FactStatus
  /-- 第（五）项：无正当理由放弃债权、承担债务。 -/
  act5WaivesClaimOrAssumesDebtWithoutCause : FactStatus
  /-- 第（六）项：采用其他方式损害上市公司利益。 -/
  act6OtherHarmToListedCompany : FactStatus
  /-- 致使上市公司利益遭受重大损失。 -/
  causesMajorLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art169_1Elements :
    LegalModel (ListedCompanyFiduciaryFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 169 1) "1"
       "上市公司的董事、监事、高级管理人员违背对公司的忠实义务，利用职务便利，操纵上市公司从事下列行为之一，致使上市公司利益遭受重大损失的，处三年以下有期徒刑或者拘役，并处或者单处罚金；致使上市公司利益遭受特别重大损失的，处三年以上七年以下有期徒刑，并处罚金："
     methods := [.literal]
     conclusion := "上市公司的董事、监事、高级管理人员违背对公司的忠实义务，利用职务便利，操纵上市公司从事第（一）至（六）项行为之一，致使上市公司利益遭受重大损失的，第169条之一第1款背信损害上市公司利益罪的构成要件成立；主体、忠实义务、职务便利、操纵、六项行为之一或者重大损失任一不成立的不成立。"
     scopeNote := "只核第169条之一第1款的构成要件：上市公司董事、监事、高级管理人员 ∧ 违背忠实义务 ∧ 利用职务便利 ∧ 操纵上市公司 ∧（第（一）至（六）项行为之一）∧ 致使重大损失；第（六）项“其他方式”为兜底，本模型不将其收窄；“重大损失”“忠实义务”等的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于上市公司的董事、监事、高级管理人员，是否违背对公司的忠实义务，是否利用职务便利，是否操纵上市公司，是否从事第（一）至（六）项行为之一，是否致使上市公司利益遭受重大损失。"] },
   fun f =>
     (((((f.isListedCompanyDirectorSupervisorOrSeniorManager.and
            f.breachesFiduciaryDuty).and
           f.usesPositionConvenience).and
          f.manipulatesListedCompany).and
         (((((f.act1FreeProvision.or f.act2UnfairConditions).or
             f.act3InsolventCounterparty).or
            f.act4GuaranteeForInsolventOrWithoutCause).or
           f.act5WaivesClaimOrAssumesDebtWithoutCause).or
          f.act6OtherHarmToListedCompany)).and
        f.causesMajorLoss)⟩

theorem art169_1_elements_iff (f : ListedCompanyFiduciaryFacts) :
    art169_1Elements.expected f = .established ↔
      f.isListedCompanyDirectorSupervisorOrSeniorManager = .established ∧
        f.breachesFiduciaryDuty = .established ∧
        f.usesPositionConvenience = .established ∧
        f.manipulatesListedCompany = .established ∧
        (f.act1FreeProvision = .established ∨
          f.act2UnfairConditions = .established ∨
          f.act3InsolventCounterparty = .established ∨
          f.act4GuaranteeForInsolventOrWithoutCause = .established ∨
          f.act5WaivesClaimOrAssumesDebtWithoutCause = .established ∨
          f.act6OtherHarmToListedCompany = .established) ∧
        f.causesMajorLoss = .established := by
  unfold art169_1Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art169_1_elements_negated_iff (f : ListedCompanyFiduciaryFacts) :
    art169_1Elements.expected f = .negated ↔
      f.isListedCompanyDirectorSupervisorOrSeniorManager = .negated ∨
        f.breachesFiduciaryDuty = .negated ∨
        f.usesPositionConvenience = .negated ∨
        f.manipulatesListedCompany = .negated ∨
        (f.act1FreeProvision = .negated ∧
          f.act2UnfairConditions = .negated ∧
          f.act3InsolventCounterparty = .negated ∧
          f.act4GuaranteeForInsolventOrWithoutCause = .negated ∧
          f.act5WaivesClaimOrAssumesDebtWithoutCause = .negated ∧
          f.act6OtherHarmToListedCompany = .negated) ∨
        f.causesMajorLoss = .negated := by
  unfold art169_1Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art169_1_elements_edges :
    art169_1Elements.expected ⟨.established, .established, .established, .established, .established, .negated, .negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art169_1Elements.expected ⟨.established, .established, .established, .established, .negated, .established, .negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art169_1Elements.expected ⟨.established, .established, .established, .established, .negated, .negated, .established, .negated, .negated, .negated, .established⟩ = .established ∧
    art169_1Elements.expected ⟨.established, .established, .established, .established, .negated, .negated, .negated, .established, .negated, .negated, .established⟩ = .established ∧
    art169_1Elements.expected ⟨.established, .established, .established, .established, .negated, .negated, .negated, .negated, .established, .negated, .established⟩ = .established ∧
    art169_1Elements.expected ⟨.established, .established, .established, .established, .negated, .negated, .negated, .negated, .negated, .established, .established⟩ = .established ∧
    art169_1Elements.expected ⟨.negated, .established, .established, .established, .established, .negated, .negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art169_1Elements.expected ⟨.established, .negated, .established, .established, .established, .negated, .negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art169_1Elements.expected ⟨.established, .established, .negated, .established, .established, .negated, .negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art169_1Elements.expected ⟨.established, .established, .established, .negated, .established, .negated, .negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art169_1Elements.expected ⟨.established, .established, .established, .established, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art169_1Elements.expected ⟨.established, .established, .established, .established, .negated, .negated, .negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art169_1Elements.expected ⟨.established, .established, .established, .established, .undetermined, .negated, .negated, .negated, .negated, .negated, .established⟩ = .undetermined ∧
    art169_1Elements.expected ⟨.undetermined, .established, .established, .established, .established, .negated, .negated, .negated, .negated, .negated, .established⟩ = .undetermined ∧
    art169_1Elements.expected ⟨.negated, .undetermined, .established, .established, .undetermined, .negated, .negated, .negated, .negated, .negated, .established⟩ = .negated := by
  decide

/-! ## 二、第169条之一第1款：两档法定刑（基本档与特别重大损失档） -/

@[legal_model] structure ListedCompanyPenaltyFacts where
  /-- 第169条之一第1款的构成要件成立（含致使上市公司利益遭受重大损失）。 -/
  elementsEstablished : FactStatus
  /-- 致使上市公司利益遭受特别重大损失。 -/
  causesSpecialMajorLoss : FactStatus
  deriving DecidableEq, Repr

/-- 第169条之一第1款两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役，并处或者单处罚金”基本档，
第二分量为“致使上市公司利益遭受特别重大损失的，处三年以上七年以下有期徒刑，并处罚金”档。 -/
@[legal_model] def art169_1PenaltyTiers :
    LegalModel (ListedCompanyPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 169 1) "1"
       "致使上市公司利益遭受重大损失的，处三年以下有期徒刑或者拘役，并处或者单处罚金；致使上市公司利益遭受特别重大损失的，处三年以上七年以下有期徒刑，并处罚金"
     methods := [.literal, .systematic]
     conclusion := "第169条之一第1款构成要件成立且未致使特别重大损失的，处三年以下有期徒刑或者拘役；构成要件成立且致使特别重大损失的，处三年以上七年以下有期徒刑；两档互斥。"
     scopeNote := "只核第169条之一第1款的两档法定刑选择；“特别重大损失”的认定、罚金与拘役不在本模型。"
     externalFacts := ["第169条之一第1款的构成要件是否成立，是否致使上市公司利益遭受特别重大损失。"] },
   fun f =>
     (f.elementsEstablished.and f.causesSpecialMajorLoss.not,
      f.elementsEstablished.and f.causesSpecialMajorLoss)⟩

theorem art169_1_penalty_tiers_iff (f : ListedCompanyPenaltyFacts) :
    ((art169_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.causesSpecialMajorLoss = .negated) ∧
    ((art169_1PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.causesSpecialMajorLoss = .established) := by
  unfold art169_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art169_1_penalty_tiers_negated_iff (f : ListedCompanyPenaltyFacts) :
    ((art169_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesSpecialMajorLoss = .established) ∧
    ((art169_1PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesSpecialMajorLoss = .negated) := by
  unfold art169_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art169_1_penalty_tiers_exclusive (f : ListedCompanyPenaltyFacts) :
    ¬ ((art169_1PenaltyTiers.expected f).1 = .established ∧
        (art169_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art169_1_penalty_tiers_edges :
    (art169_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art169_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art169_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art169_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art169_1PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art169_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art169_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art169_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第169条之一第1款有期徒刑幅度：基本档 6–36 月、特别重大损失档 36–84 月（第45条、第99条） -/

@[legal_model] structure ListedCompanyFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art169_1BasicFixedTermBounds :
    LegalModel (ListedCompanyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 169 1) "1"
       "处三年以下有期徒刑或者拘役，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第169条之一基本档“三年以下有期徒刑”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第169条之一第1款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役与罚金不在本模型。"
     scopeNote := "只核第169条之一第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art169_1_basic_fixed_term_bounds_iff (f : ListedCompanyFixedTermFacts) :
    art169_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art169_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art169_1_basic_fixed_term_bounds_negated_iff (f : ListedCompanyFixedTermFacts) :
    art169_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art169_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art169_1_basic_fixed_term_bounds_edges :
    art169_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art169_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art169_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art169_1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art169_1AggravatedFixedTermBounds :
    LegalModel (ListedCompanyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 169 1) "1"
       "致使上市公司利益遭受特别重大损失的，处三年以上七年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第169条之一特别重大损失档三年以上七年以下在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上七年以下为36至84个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第169条之一第1款特别重大损失档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第169条之一第1款特别重大损失档有期徒刑的闭区间（第99条以上以下包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art169_1_aggravated_fixed_term_bounds_iff (f : ListedCompanyFixedTermFacts) :
    art169_1AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art169_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art169_1_aggravated_fixed_term_bounds_negated_iff (f : ListedCompanyFixedTermFacts) :
    art169_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art169_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art169_1_aggravated_fixed_term_bounds_edges :
    art169_1AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art169_1AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art169_1AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art169_1AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第169条之一第2款：控股股东、实际控制人指使规则 -/

@[legal_model] structure ListedCompanyControllerInstigationFacts where
  /-- 主体为上市公司的控股股东或者实际控制人。 -/
  isControllingShareholderOrActualController : FactStatus
  /-- 指使上市公司董事、监事、高级管理人员。 -/
  instigatesDirectorSupervisorOrSeniorManager : FactStatus
  /-- 实施第1款行为。 -/
  implementsParagraphOneAct : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art169_2ControllerInstigationRule :
    LegalModel (ListedCompanyControllerInstigationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 169 1) "2"
       "上市公司的控股股东或者实际控制人，指使上市公司董事、监事、高级管理人员实施前款行为的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "上市公司的控股股东或者实际控制人，指使上市公司董事、监事、高级管理人员实施第1款行为的，第169条之一第2款控股股东、实际控制人指使规则成立，依照第1款的规定处罚；三者之一不成立的不成立。"
     scopeNote := "只核第169条之一第2款指使规则的适用条件：控股股东或者实际控制人 ∧ 指使董事、监事、高级管理人员 ∧ 实施前款行为；“前款行为”按第1款构成要件认定，“控股股东”“实际控制人”的范围由外部规范或事实核定。"
     externalFacts := ["是否属于上市公司的控股股东或者实际控制人，是否指使上市公司董事、监事、高级管理人员，是否实施第1款行为。"] },
   fun f =>
     (f.isControllingShareholderOrActualController.and
       f.instigatesDirectorSupervisorOrSeniorManager).and
       f.implementsParagraphOneAct⟩

theorem art169_2_controller_instigation_rule_iff
    (f : ListedCompanyControllerInstigationFacts) :
    art169_2ControllerInstigationRule.expected f = .established ↔
      f.isControllingShareholderOrActualController = .established ∧
        f.instigatesDirectorSupervisorOrSeniorManager = .established ∧
        f.implementsParagraphOneAct = .established := by
  unfold art169_2ControllerInstigationRule
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art169_2_controller_instigation_rule_negated_iff
    (f : ListedCompanyControllerInstigationFacts) :
    art169_2ControllerInstigationRule.expected f = .negated ↔
      f.isControllingShareholderOrActualController = .negated ∨
        f.instigatesDirectorSupervisorOrSeniorManager = .negated ∨
        f.implementsParagraphOneAct = .negated := by
  unfold art169_2ControllerInstigationRule
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art169_2_controller_instigation_rule_edges :
    art169_2ControllerInstigationRule.expected ⟨.established, .established, .established⟩ = .established ∧
    art169_2ControllerInstigationRule.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art169_2ControllerInstigationRule.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art169_2ControllerInstigationRule.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art169_2ControllerInstigationRule.expected ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    art169_2ControllerInstigationRule.expected ⟨.negated, .undetermined, .established⟩ = .negated := by
  decide

/-! ## 五、第169条之一第3款：单位犯罪规则 -/

@[legal_model] structure ListedCompanyControllerUnitCrimeFacts where
  /-- 犯前款罪的上市公司的控股股东或者实际控制人是单位。 -/
  isControllingShareholderOrActualControllerUnit : FactStatus
  /-- 犯前款罪。 -/
  commitsParagraphTwoCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art169_3UnitCrimeRule :
    LegalModel (ListedCompanyControllerUnitCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 169 1) "3"
       "犯前款罪的上市公司的控股股东或者实际控制人是单位的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。"
     methods := [.literal]
     conclusion := "犯第169条之一第2款罪的上市公司的控股股东或者实际控制人是单位的，第169条之一第3款单位犯罪规则成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。"
     scopeNote := "只核第169条之一第3款单位犯罪规则的触发：控股股东或者实际控制人是单位 ∧ 犯前款罪；对单位判处罚金与对直接负责的主管人员和其他直接责任人员依照第1款处罚的具体适用由外部核定。"
     externalFacts := ["犯前款罪的上市公司的控股股东或者实际控制人是否为单位，是否犯前款罪。"] },
   fun f =>
     f.isControllingShareholderOrActualControllerUnit.and f.commitsParagraphTwoCrime⟩

theorem art169_3_unit_crime_rule_iff (f : ListedCompanyControllerUnitCrimeFacts) :
    art169_3UnitCrimeRule.expected f = .established ↔
      f.isControllingShareholderOrActualControllerUnit = .established ∧
        f.commitsParagraphTwoCrime = .established := by
  unfold art169_3UnitCrimeRule
  simp only [FactStatus.and_eq_established_iff]

theorem art169_3_unit_crime_rule_negated_iff (f : ListedCompanyControllerUnitCrimeFacts) :
    art169_3UnitCrimeRule.expected f = .negated ↔
      f.isControllingShareholderOrActualControllerUnit = .negated ∨
        f.commitsParagraphTwoCrime = .negated := by
  unfold art169_3UnitCrimeRule
  simp only [FactStatus.and_eq_negated_iff]

theorem art169_3_unit_crime_rule_edges :
    art169_3UnitCrimeRule.expected ⟨.established, .established⟩ = .established ∧
    art169_3UnitCrimeRule.expected ⟨.negated, .established⟩ = .negated ∧
    art169_3UnitCrimeRule.expected ⟨.established, .negated⟩ = .negated ∧
    art169_3UnitCrimeRule.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art169_3UnitCrimeRule.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art169_1Elements.reading.source.provision.article,
        art169_1Elements.reading.source.provision.paragraph),
      (art169_1PenaltyTiers.reading.source.provision.article,
        art169_1PenaltyTiers.reading.source.provision.paragraph),
      (art169_1BasicFixedTermBounds.reading.source.provision.article,
        art169_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art169_1AggravatedFixedTermBounds.reading.source.provision.article,
        art169_1AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art169_2ControllerInstigationRule.reading.source.provision.article,
        art169_2ControllerInstigationRule.reading.source.provision.paragraph),
      (art169_3UnitCrimeRule.reading.source.provision.article,
        art169_3UnitCrimeRule.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 169 1 : ArticleId), "1"), ((.inserted 169 1 : ArticleId), "1"),
       ((.inserted 169 1 : ArticleId), "1"), ((.inserted 169 1 : ArticleId), "1"),
       ((.inserted 169 1 : ArticleId), "2"), ((.inserted 169 1 : ArticleId), "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art169_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art169_1AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalListedCompanyFiduciaryDuty
