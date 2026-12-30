import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百六十三条：非国家工作人员受贿罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章：
第一百六十三条第一款：公司、企业或者其他单位的工作人员，利用职务上的便利，索取他人财物或者非法收受他人财物，
为他人谋取利益，数额较大的，处三年以下有期徒刑或者拘役，并处罚金；数额巨大或者有其他严重情节的，
处三年以上十年以下有期徒刑，并处罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处罚金。
第二款：公司、企业或者其他单位的工作人员在经济往来中，利用职务上的便利，违反国家规定，收受各种名义的回扣、手续费，
归个人所有的，依照前款的规定处罚。
第三款：国有公司、企业或者其他国有单位中从事公务的人员和国有公司、企业或者其他国有单位委派到非国有公司、企业
以及其他单位从事公务的人员有前两款行为的，依照本法第三百八十五条、第三百八十六条的规定定罪处罚。

本模块按「第1款构成要件 → 第1款三档法定刑 → 第1款基本档、数额巨大档、数额特别巨大档有期徒刑幅度 →
第2款构成要件 → 第2款三档法定刑 → 第3款国有单位人员转致」核验第163条：
第1款构成要件为“公司、企业或者其他单位的工作人员 ∧ 利用职务上的便利 ∧（索取他人财物 ∨ 非法收受他人财物）∧
为他人谋取利益 ∧ 数额较大”；
第1款三档法定刑为基本档（三年以下）、数额巨大或者有其他严重情节档（三年以上十年以下）、
数额特别巨大或者有其他特别严重情节档（十年以上有期徒刑或者无期徒刑），三者互斥；
有期徒刑月数依第45条与第99条核定（6–36 / 36–120 / 120–180）。

本模块不认定立法缺陷。“公司、企业或者其他单位的工作人员”“利用职务上的便利”“为他人谋取利益”
“数额较大”“数额巨大或者有其他严重情节”“数额特别巨大或者有其他特别严重情节”“经济往来”“违反国家规定”
“回扣、手续费”“归个人所有”“国有公司、企业或者其他国有单位中从事公务的人员”的认定与数额标准，
罚金数额、无期徒刑、拘役的适用，第385条、第386条受贿罪的实体处罚，自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalNonStateStaffBribery

open CnLaw CnLaw.Organization

/-! ## 一、第163条第1款：非国家工作人员受贿罪的构成要件 -/

@[legal_model] structure NonStateStaffBriberyFacts where
  /-- 公司、企业或者其他单位的工作人员。 -/
  isCompanyOrOtherUnitStaff : FactStatus
  /-- 利用职务上的便利。 -/
  usesPositionConvenience : FactStatus
  /-- 索取他人财物。 -/
  solicitsProperty : FactStatus
  /-- 非法收受他人财物。 -/
  illegallyAcceptsProperty : FactStatus
  /-- 为他人谋取利益。 -/
  seeksBenefitsForOthers : FactStatus
  /-- 数额较大。 -/
  amountRelativelyLarge : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art163NonStateStaffBriberyElements :
    LegalModel (NonStateStaffBriberyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 163 "1"
       "公司、企业或者其他单位的工作人员，利用职务上的便利，索取他人财物或者非法收受他人财物，为他人谋取利益，数额较大的，处三年以下有期徒刑或者拘役，并处罚金"
     methods := [.literal]
     conclusion := "公司、企业或者其他单位的工作人员，利用职务上的便利，索取他人财物或者非法收受他人财物，为他人谋取利益，数额较大的，第163条第1款非国家工作人员受贿罪的构成要件成立；主体、职务便利、索取或非法收受、为他人谋取利益或数额较大任一不成立的不成立。"
     scopeNote := "只核第163条第1款的构成要件：公司、企业或者其他单位的工作人员 ∧ 利用职务上的便利 ∧（索取他人财物 ∨ 非法收受他人财物）∧ 为他人谋取利益 ∧ 数额较大；“公司、企业或者其他单位的工作人员”“利用职务上的便利”“为他人谋取利益”“数额较大”的认定及“为他人谋取利益”是否同为索取型所必需由外部事实或有权解释核定。"
     externalFacts := ["是否公司、企业或者其他单位的工作人员，是否利用职务上的便利，是否索取他人财物或者非法收受他人财物，是否为他人谋取利益，是否数额较大。"] },
   fun f =>
     ((((f.isCompanyOrOtherUnitStaff.and f.usesPositionConvenience).and
       (f.solicitsProperty.or f.illegallyAcceptsProperty)).and
       f.seeksBenefitsForOthers)).and f.amountRelativelyLarge⟩

theorem art163_non_state_staff_bribery_elements_iff (f : NonStateStaffBriberyFacts) :
    art163NonStateStaffBriberyElements.expected f = .established ↔
      f.isCompanyOrOtherUnitStaff = .established ∧
        f.usesPositionConvenience = .established ∧
        (f.solicitsProperty = .established ∨ f.illegallyAcceptsProperty = .established) ∧
        f.seeksBenefitsForOthers = .established ∧
        f.amountRelativelyLarge = .established := by
  unfold art163NonStateStaffBriberyElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art163_non_state_staff_bribery_elements_negated_iff (f : NonStateStaffBriberyFacts) :
    art163NonStateStaffBriberyElements.expected f = .negated ↔
      f.isCompanyOrOtherUnitStaff = .negated ∨
        f.usesPositionConvenience = .negated ∨
        (f.solicitsProperty = .negated ∧ f.illegallyAcceptsProperty = .negated) ∨
        f.seeksBenefitsForOthers = .negated ∨
        f.amountRelativelyLarge = .negated := by
  unfold art163NonStateStaffBriberyElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art163_non_state_staff_bribery_elements_edges :
    art163NonStateStaffBriberyElements.expected
        ⟨.established, .established, .established, .negated, .established, .established⟩ = .established ∧
    art163NonStateStaffBriberyElements.expected
        ⟨.established, .established, .negated, .established, .established, .established⟩ = .established ∧
    art163NonStateStaffBriberyElements.expected
        ⟨.negated, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art163NonStateStaffBriberyElements.expected
        ⟨.established, .established, .negated, .negated, .established, .established⟩ = .negated ∧
    art163NonStateStaffBriberyElements.expected
        ⟨.established, .established, .established, .negated, .negated, .established⟩ = .negated ∧
    art163NonStateStaffBriberyElements.expected
        ⟨.established, .established, .established, .negated, .established, .negated⟩ = .negated ∧
    art163NonStateStaffBriberyElements.expected
        ⟨.established, .established, .undetermined, .negated, .established, .established⟩ = .undetermined ∧
    art163NonStateStaffBriberyElements.expected
        ⟨.established, .established, .established, .negated, .established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第163条第1款：三档法定刑（基本档、数额巨大或者有其他严重情节档、数额特别巨大或者有其他特别严重情节档） -/

@[legal_model] structure NonStateBriberyPenaltyFacts where
  /-- 第163条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 数额巨大或者有其他严重情节。 -/
  amountHugeOrOtherSerious : FactStatus
  /-- 数额特别巨大或者有其他特别严重情节。 -/
  amountEspeciallyHugeOrOtherEspeciallySerious : FactStatus
  deriving DecidableEq, Repr

/-- 第163条第1款三档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“数额巨大或者有其他严重情节的，处三年以上十年以下有期徒刑”档，
第三分量为“数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑”档；
数额特别巨大或者有其他特别严重情节成立时进入第三档。 -/
@[legal_model] def art163PenaltyTiers :
    LegalModel (NonStateBriberyPenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 163 "1"
       "数额较大的，处三年以下有期徒刑或者拘役，并处罚金；数额巨大或者有其他严重情节的，处三年以上十年以下有期徒刑，并处罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且数额巨大或者有其他严重情节、数额特别巨大或者有其他特别严重情节均不成立的，处三年以下有期徒刑或者拘役；构成要件成立且数额巨大或者有其他严重情节、数额特别巨大或者有其他特别严重情节不成立的，处三年以上十年以下有期徒刑；构成要件成立且数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑。"
     scopeNote := "只核第163条第1条文字规定的三档法定刑选择；“数额巨大或者有其他严重情节”“数额特别巨大或者有其他特别严重情节”的认定由外部核定，作为独立三值输入，不假定前者为后者所蕴含（后者成立时直接进入第三档）；罚金不在本模型。"
     assumptions := ["“数额巨大或者有其他严重情节”与“数额特别巨大或者有其他特别严重情节”作为独立三值输入，不设为包含关系；后者成立时直接进入第三档。"]
     externalFacts := ["第163条第1款的构成要件是否成立，是否数额巨大或者有其他严重情节，是否数额特别巨大或者有其他特别严重情节。"] },
   fun f =>
     (f.elementsEstablished.and
        (f.amountHugeOrOtherSerious.not.and
          f.amountEspeciallyHugeOrOtherEspeciallySerious.not),
      f.elementsEstablished.and
        (f.amountHugeOrOtherSerious.and
          f.amountEspeciallyHugeOrOtherEspeciallySerious.not),
      f.elementsEstablished.and f.amountEspeciallyHugeOrOtherEspeciallySerious)⟩

theorem art163_penalty_tiers_iff (f : NonStateBriberyPenaltyFacts) :
    ((art163PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHugeOrOtherSerious = .negated ∧
        f.amountEspeciallyHugeOrOtherEspeciallySerious = .negated) ∧
    ((art163PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHugeOrOtherSerious = .established ∧
        f.amountEspeciallyHugeOrOtherEspeciallySerious = .negated) ∧
    ((art163PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧
        f.amountEspeciallyHugeOrOtherEspeciallySerious = .established) := by
  unfold art163PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art163_penalty_tiers_negated_iff (f : NonStateBriberyPenaltyFacts) :
    ((art163PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHugeOrOtherSerious = .established ∨
        f.amountEspeciallyHugeOrOtherEspeciallySerious = .established) ∧
    ((art163PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHugeOrOtherSerious = .negated ∨
        f.amountEspeciallyHugeOrOtherEspeciallySerious = .established) ∧
    ((art163PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.amountEspeciallyHugeOrOtherEspeciallySerious = .negated) := by
  unfold art163PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art163_penalty_tiers_exclusive (f : NonStateBriberyPenaltyFacts) :
    (¬ ((art163PenaltyTiers.expected f).1 = .established ∧
        (art163PenaltyTiers.expected f).2.1 = .established)) ∧
    (¬ ((art163PenaltyTiers.expected f).1 = .established ∧
        (art163PenaltyTiers.expected f).2.2 = .established)) ∧
    (¬ ((art163PenaltyTiers.expected f).2.1 = .established ∧
        (art163PenaltyTiers.expected f).2.2 = .established)) := by
  cases f with
  | mk e s es => cases e <;> cases s <;> cases es <;> decide

theorem art163_penalty_tiers_edges :
    (art163PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art163PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art163PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art163PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art163PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art163PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .negated ∧
    (art163PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art163PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .negated ∧
    (art163PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art163PenaltyTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art163PenaltyTiers.expected ⟨.established, .established, .established⟩).2.1 = .negated ∧
    (art163PenaltyTiers.expected ⟨.established, .established, .established⟩).2.2 = .established ∧
    (art163PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).1 = .negated ∧
    (art163PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art163PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .undetermined ∧
    (art163PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .negated := by
  decide

/-! ## 三、第163条第1款有期徒刑幅度：基本档 6–36 月、数额巨大档 36–120 月、数额特别巨大档 120–180 月（第45条、第99条） -/

@[legal_model] structure NonStateBriberyFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art163BasicFixedTermBounds :
    LegalModel (NonStateBriberyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 163 "1"
       "处三年以下有期徒刑或者拘役，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第163条第1款基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第163条第1款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、并处罚金不在本模型。"
     scopeNote := "只核第163条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役与并处罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art163_basic_fixed_term_bounds_iff (f : NonStateBriberyFixedTermFacts) :
    art163BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art163BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art163_basic_fixed_term_bounds_negated_iff (f : NonStateBriberyFixedTermFacts) :
    art163BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art163BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art163_basic_fixed_term_bounds_edges :
    art163BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art163BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art163BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art163BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art163HugeFixedTermBounds :
    LegalModel (NonStateBriberyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 163 "1"
       "数额巨大或者有其他严重情节的，处三年以上十年以下有期徒刑，并处罚金"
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
     conclusion := "第163条第1款数额巨大或者有其他严重情节档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；并处罚金不在本模型。"
     scopeNote := "只核第163条第1款数额巨大或者有其他严重情节档有期徒刑的闭区间（第99条以上以下包括本数）；并处罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art163_huge_fixed_term_bounds_iff (f : NonStateBriberyFixedTermFacts) :
    art163HugeFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art163HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art163_huge_fixed_term_bounds_negated_iff (f : NonStateBriberyFixedTermFacts) :
    art163HugeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art163HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art163_huge_fixed_term_bounds_edges :
    art163HugeFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art163HugeFixedTermBounds.expected ⟨36⟩ = .established ∧
    art163HugeFixedTermBounds.expected ⟨120⟩ = .established ∧
    art163HugeFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art163EspeciallyHugeFixedTermBounds :
    LegalModel (NonStateBriberyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 163 "1"
       "数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第163条第1款第三档有期徒刑的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑以120个月为下限且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第163条第1款第三档“十年以上有期徒刑或者无期徒刑”中有期徒刑的宣告刑月数须在 120 至 180 个月之间（含本数，第45条十五年上限）；无期徒刑、并处罚金不在本模型。"
     scopeNote := "只核第163条第1款第三档有期徒刑的闭区间（第99条以上包括本数、第45条十五年上限）；无期徒刑与并处罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art163_especially_huge_fixed_term_bounds_iff (f : NonStateBriberyFixedTermFacts) :
    art163EspeciallyHugeFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art163EspeciallyHugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art163_especially_huge_fixed_term_bounds_negated_iff (f : NonStateBriberyFixedTermFacts) :
    art163EspeciallyHugeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art163EspeciallyHugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art163_especially_huge_fixed_term_bounds_edges :
    art163EspeciallyHugeFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art163EspeciallyHugeFixedTermBounds.expected ⟨120⟩ = .established ∧
    art163EspeciallyHugeFixedTermBounds.expected ⟨180⟩ = .established ∧
    art163EspeciallyHugeFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第163条第2款：经济往来中收受回扣、手续费归个人所有的构成要件 -/

@[legal_model] structure RebateFeeElementsFacts where
  /-- 公司、企业或者其他单位的工作人员。 -/
  isCompanyOrOtherUnitStaff : FactStatus
  /-- 在经济往来中。 -/
  inEconomicDealings : FactStatus
  /-- 利用职务上的便利。 -/
  usesPositionConvenience : FactStatus
  /-- 违反国家规定。 -/
  violatesStateRegulations : FactStatus
  /-- 收受各种名义的回扣、手续费。 -/
  acceptsRebatesOrFeesInVariousNames : FactStatus
  /-- 归个人所有。 -/
  retainsForSelfAll : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art163RebateFeeElements :
    LegalModel (RebateFeeElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 163 "2"
       "公司、企业或者其他单位的工作人员在经济往来中，利用职务上的便利，违反国家规定，收受各种名义的回扣、手续费，归个人所有的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "公司、企业或者其他单位的工作人员在经济往来中，利用职务上的便利，违反国家规定，收受各种名义的回扣、手续费，归个人所有的，第163条第2款非国家工作人员受贿罪的构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第163条第2款的构成要件：公司、企业或者其他单位的工作人员 ∧ 在经济往来中 ∧ 利用职务上的便利 ∧ 违反国家规定 ∧ 收受各种名义的回扣、手续费 ∧ 归个人所有；“经济往来”“违反国家规定”“回扣、手续费”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否公司、企业或者其他单位的工作人员，是否在经济往来中，是否利用职务上的便利，是否违反国家规定，是否收受各种名义的回扣、手续费，是否归个人所有。"] },
   fun f =>
     (((((f.isCompanyOrOtherUnitStaff.and f.inEconomicDealings).and
       f.usesPositionConvenience).and f.violatesStateRegulations).and
       f.acceptsRebatesOrFeesInVariousNames)).and f.retainsForSelfAll⟩

theorem art163_rebate_fee_elements_iff (f : RebateFeeElementsFacts) :
    art163RebateFeeElements.expected f = .established ↔
      f.isCompanyOrOtherUnitStaff = .established ∧
        f.inEconomicDealings = .established ∧
        f.usesPositionConvenience = .established ∧
        f.violatesStateRegulations = .established ∧
        f.acceptsRebatesOrFeesInVariousNames = .established ∧
        f.retainsForSelfAll = .established := by
  unfold art163RebateFeeElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art163_rebate_fee_elements_negated_iff (f : RebateFeeElementsFacts) :
    art163RebateFeeElements.expected f = .negated ↔
      f.isCompanyOrOtherUnitStaff = .negated ∨
        f.inEconomicDealings = .negated ∨
        f.usesPositionConvenience = .negated ∨
        f.violatesStateRegulations = .negated ∨
        f.acceptsRebatesOrFeesInVariousNames = .negated ∨
        f.retainsForSelfAll = .negated := by
  unfold art163RebateFeeElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art163_rebate_fee_elements_edges :
    art163RebateFeeElements.expected
        ⟨.established, .established, .established, .established, .established, .established⟩ =
        .established ∧
    art163RebateFeeElements.expected
        ⟨.negated, .established, .established, .established, .established, .established⟩ =
        .negated ∧
    art163RebateFeeElements.expected
        ⟨.established, .negated, .established, .established, .established, .established⟩ =
        .negated ∧
    art163RebateFeeElements.expected
        ⟨.established, .established, .negated, .established, .established, .established⟩ =
        .negated ∧
    art163RebateFeeElements.expected
        ⟨.established, .established, .established, .negated, .established, .established⟩ =
        .negated ∧
    art163RebateFeeElements.expected
        ⟨.established, .established, .established, .established, .negated, .established⟩ =
        .negated ∧
    art163RebateFeeElements.expected
        ⟨.established, .established, .established, .established, .established, .negated⟩ =
        .negated ∧
    art163RebateFeeElements.expected
        ⟨.established, .established, .established, .established, .undetermined, .established⟩ =
        .undetermined := by
  decide

/-! ## 五、第163条第2款：依照第1款的三档法定刑处罚 -/

@[legal_model] structure RebateFeePenaltyFacts where
  /-- 第163条第2款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 数额巨大或者有其他严重情节。 -/
  amountHugeOrOtherSerious : FactStatus
  /-- 数额特别巨大或者有其他特别严重情节。 -/
  amountEspeciallyHugeOrOtherEspeciallySerious : FactStatus
  deriving DecidableEq, Repr

/-- 第163条第2款“依照前款的规定处罚”的三档法定刑分量：第一分量为基本档，
第二分量为数额巨大或者有其他严重情节档，第三分量为数额特别巨大或者有其他特别严重情节档。 -/
@[legal_model] def art163Paragraph2PenaltyTiers :
    LegalModel (RebateFeePenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 163 "2"
       "公司、企业或者其他单位的工作人员在经济往来中，利用职务上的便利，违反国家规定，收受各种名义的回扣、手续费，归个人所有的，依照前款的规定处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 163 "1"
         "数额较大的，处三年以下有期徒刑或者拘役，并处罚金；数额巨大或者有其他严重情节的，处三年以上十年以下有期徒刑，并处罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处罚金。",
         .relatedProvision,
         "第163条第2款“依照前款的规定处罚”指向第1款的三档法定刑（基本档、数额巨大或者有其他严重情节档、数额特别巨大或者有其他特别严重情节档）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第163条第2款构成要件成立且数额巨大或者有其他严重情节、数额特别巨大或者有其他特别严重情节均不成立的，依照第1款基本档处罚；数额巨大或者有其他严重情节的，依照第1款第二档；数额特别巨大或者有其他特别严重情节的，依照第1款第三档。"
     scopeNote := "只核第163条第2款依照第1款三档法定刑的选择；“数额巨大或者有其他严重情节”“数额特别巨大或者有其他特别严重情节”的认定由外部核定；罚金不在本模型。"
     assumptions := ["“数额巨大或者有其他严重情节”与“数额特别巨大或者有其他特别严重情节”作为独立三值输入；后者成立时直接进入第三档。"]
     externalFacts := ["第163条第2款的构成要件是否成立，是否数额巨大或者有其他严重情节，是否数额特别巨大或者有其他特别严重情节。"] },
   fun f =>
     (f.elementsEstablished.and
        (f.amountHugeOrOtherSerious.not.and
          f.amountEspeciallyHugeOrOtherEspeciallySerious.not),
      f.elementsEstablished.and
        (f.amountHugeOrOtherSerious.and
          f.amountEspeciallyHugeOrOtherEspeciallySerious.not),
      f.elementsEstablished.and f.amountEspeciallyHugeOrOtherEspeciallySerious)⟩

theorem art163_paragraph2_penalty_tiers_iff (f : RebateFeePenaltyFacts) :
    ((art163Paragraph2PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHugeOrOtherSerious = .negated ∧
        f.amountEspeciallyHugeOrOtherEspeciallySerious = .negated) ∧
    ((art163Paragraph2PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHugeOrOtherSerious = .established ∧
        f.amountEspeciallyHugeOrOtherEspeciallySerious = .negated) ∧
    ((art163Paragraph2PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧
        f.amountEspeciallyHugeOrOtherEspeciallySerious = .established) := by
  unfold art163Paragraph2PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art163_paragraph2_penalty_tiers_negated_iff (f : RebateFeePenaltyFacts) :
    ((art163Paragraph2PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHugeOrOtherSerious = .established ∨
        f.amountEspeciallyHugeOrOtherEspeciallySerious = .established) ∧
    ((art163Paragraph2PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHugeOrOtherSerious = .negated ∨
        f.amountEspeciallyHugeOrOtherEspeciallySerious = .established) ∧
    ((art163Paragraph2PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.amountEspeciallyHugeOrOtherEspeciallySerious = .negated) := by
  unfold art163Paragraph2PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art163_paragraph2_penalty_tiers_exclusive (f : RebateFeePenaltyFacts) :
    (¬ ((art163Paragraph2PenaltyTiers.expected f).1 = .established ∧
        (art163Paragraph2PenaltyTiers.expected f).2.1 = .established)) ∧
    (¬ ((art163Paragraph2PenaltyTiers.expected f).1 = .established ∧
        (art163Paragraph2PenaltyTiers.expected f).2.2 = .established)) ∧
    (¬ ((art163Paragraph2PenaltyTiers.expected f).2.1 = .established ∧
        (art163Paragraph2PenaltyTiers.expected f).2.2 = .established)) := by
  cases f with
  | mk e s es => cases e <;> cases s <;> cases es <;> decide

theorem art163_paragraph2_penalty_tiers_edges :
    (art163Paragraph2PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art163Paragraph2PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art163Paragraph2PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art163Paragraph2PenaltyTiers.expected ⟨.established, .established, .established⟩).2.2 = .established ∧
    (art163Paragraph2PenaltyTiers.expected ⟨.established, .established, .established⟩).2.1 = .negated ∧
    (art163Paragraph2PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).1 = .negated ∧
    (art163Paragraph2PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined := by
  decide

/-! ## 六、第163条第3款：国有单位从事公务人员的转致（第385条、第386条） -/

@[legal_model] structure StateStaffReferralFacts where
  /-- 国有公司、企业或者其他国有单位中从事公务的人员。 -/
  stateOwnedUnitPublicDutyPersonnel : FactStatus
  /-- 国有公司、企业或者其他国有单位委派到非国有公司、企业以及其他单位从事公务的人员。 -/
  dispatchedToNonStateUnitPublicDuty : FactStatus
  /-- 有第163条第1款或第2款行为。 -/
  commitsParagraph1Or2Acts : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art163StateStaffReferral :
    LegalModel (StateStaffReferralFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 163 "3"
       "国有公司、企业或者其他国有单位中从事公务的人员和国有公司、企业或者其他国有单位委派到非国有公司、企业以及其他单位从事公务的人员有前两款行为的，依照本法第三百八十五条、第三百八十六条的规定定罪处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 385 "1"
         "国家工作人员利用职务上的便利，索取他人财物的，或者非法收受他人财物，为他人谋取利益的，是受贿罪。",
         .relatedProvision,
         "第163条第3款转致的第385条设定受贿罪的成立条件。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 386 "1"
         "对犯受贿罪的，根据受贿所得数额及情节，依照本法第三百八十三条的规定处罚。索贿的从重处罚。",
         .relatedProvision,
         "第163条第3款转致的第386条设定受贿罪的处罚（依照第383条，索贿从重）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国有公司、企业或者其他国有单位中从事公务的人员，或者国有公司、企业或者其他国有单位委派到非国有公司、企业以及其他单位从事公务的人员，有第163条第1款或第2款行为的，第163条第3款转致规则成立（依照第385条、第386条的规定定罪处罚）。"
     scopeNote := "只核第163条第3款转致规则的触发：（国有公司、企业或者其他国有单位中从事公务的人员 ∨ 国有公司、企业或者其他国有单位委派到非国有公司、企业以及其他单位从事公务的人员）∧ 有前两款行为；第385条、第386条受贿罪的实体认定与处罚不在本模型。"
     externalFacts := ["是否国有公司、企业或者其他国有单位中从事公务的人员，是否受国有公司、企业或者其他国有单位委派到非国有公司、企业以及其他单位从事公务，是否有第163条第1款或第2款行为。"] },
   fun f =>
     (f.stateOwnedUnitPublicDutyPersonnel.or f.dispatchedToNonStateUnitPublicDuty).and
       f.commitsParagraph1Or2Acts⟩

theorem art163_state_staff_referral_iff (f : StateStaffReferralFacts) :
    art163StateStaffReferral.expected f = .established ↔
      (f.stateOwnedUnitPublicDutyPersonnel = .established ∨
        f.dispatchedToNonStateUnitPublicDuty = .established) ∧
        f.commitsParagraph1Or2Acts = .established := by
  unfold art163StateStaffReferral
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art163_state_staff_referral_negated_iff (f : StateStaffReferralFacts) :
    art163StateStaffReferral.expected f = .negated ↔
      (f.stateOwnedUnitPublicDutyPersonnel = .negated ∧
        f.dispatchedToNonStateUnitPublicDuty = .negated) ∨
        f.commitsParagraph1Or2Acts = .negated := by
  unfold art163StateStaffReferral
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art163_state_staff_referral_edges :
    art163StateStaffReferral.expected ⟨.established, .negated, .established⟩ = .established ∧
    art163StateStaffReferral.expected ⟨.negated, .established, .established⟩ = .established ∧
    art163StateStaffReferral.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art163StateStaffReferral.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art163StateStaffReferral.expected ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art163StateStaffReferral.expected ⟨.established, .negated, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art163NonStateStaffBriberyElements.reading.source.provision.article.base,
        art163NonStateStaffBriberyElements.reading.source.provision.paragraph),
      (art163PenaltyTiers.reading.source.provision.article.base,
        art163PenaltyTiers.reading.source.provision.paragraph),
      (art163BasicFixedTermBounds.reading.source.provision.article.base,
        art163BasicFixedTermBounds.reading.source.provision.paragraph),
      (art163HugeFixedTermBounds.reading.source.provision.article.base,
        art163HugeFixedTermBounds.reading.source.provision.paragraph),
      (art163EspeciallyHugeFixedTermBounds.reading.source.provision.article.base,
        art163EspeciallyHugeFixedTermBounds.reading.source.provision.paragraph),
      (art163RebateFeeElements.reading.source.provision.article.base,
        art163RebateFeeElements.reading.source.provision.paragraph),
      (art163Paragraph2PenaltyTiers.reading.source.provision.article.base,
        art163Paragraph2PenaltyTiers.reading.source.provision.paragraph),
      (art163StateStaffReferral.reading.source.provision.article.base,
        art163StateStaffReferral.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(163, "1"), (163, "1"), (163, "1"), (163, "1"), (163, "1"), (163, "2"), (163, "2"),
        (163, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条、第163条第1款、第385条、第386条），防止辅助法源条文错位。
example :
    [art163BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art163HugeFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art163EspeciallyHugeFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art163Paragraph2PenaltyTiers.supporting.map (fun s => s.provision.article.base),
     art163StateStaffReferral.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99], [163], [385, 386]] := rfl

end CnLaw.Semantics.CriminalNonStateStaffBribery
