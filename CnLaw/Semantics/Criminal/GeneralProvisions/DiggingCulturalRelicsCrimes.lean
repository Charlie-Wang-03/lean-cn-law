import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百二十八条：盗掘古文化遗址、古墓葬罪；盗掘古人类化石、古脊椎动物化石罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第三百二十八条第一款：盗掘具有历史、艺术、科学价值的古文化遗址、古墓葬的，处三年以上十年以下
有期徒刑，并处罚金；情节较轻的，处三年以下有期徒刑、拘役或者管制，并处罚金；有下列情形之一的，
处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产：
（一）盗掘确定为全国重点文物保护单位和省级文物保护单位的古文化遗址、古墓葬的；
（二）盗掘古文化遗址、古墓葬集团的首要分子；
（三）多次盗掘古文化遗址、古墓葬的；
（四）盗掘古文化遗址、古墓葬，并盗窃珍贵文物或者造成珍贵文物严重破坏的。
第二款：盗掘国家保护的具有科学价值的古人类化石和古脊椎动物化石的，依照前款的规定处罚。

本模块按「第1款构成要件 → 第1款四项加重情形 → 第1款三档法定刑 →
第1款基本档、情节较轻档、加重档有期徒刑幅度 → 第2款转致规则」核验第328条：
第1款构成要件为“盗掘 ∧ 对象为具有历史、艺术、科学价值的古文化遗址、古墓葬”；
第1款四项加重情形中第（四）项为“盗窃珍贵文物 ∨ 造成珍贵文物严重破坏”的选择关系，
第（一）项法条写“全国重点文物保护单位和省级文物保护单位”；
第1款三档法定刑为基本档（三年以上十年以下有期徒刑，并处罚金）、
情节较轻档（三年以下有期徒刑、拘役或者管制，并处罚金）与
加重档（十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产）；法条未明文规定“情节较轻”
与“有下列情形之一”并存时的适用顺序，本模型将列举加重情形置于优先，即具有列举情形之一者适用加重档，
不再属于情节较轻；
第2款为“盗掘国家保护的具有科学价值的古人类化石和古脊椎动物化石”，依照第1款的规定处罚；
有期徒刑月数依第45条与第99条核定（基本档 36–120 个月、情节较轻档 6–36 个月、
加重档有期徒刑部分 120–180 个月）；拘役、管制、无期徒刑、罚金与没收财产不在本模型。

本模块不认定立法缺陷。“盗掘”“具有历史、艺术、科学价值的古文化遗址、古墓葬”
“全国重点文物保护单位和省级文物保护单位”“首要分子”“多次”“珍贵文物”“严重破坏”
“国家保护的具有科学价值的古人类化石和古脊椎动物化石”的认定，拘役、管制、无期徒刑、
附加刑与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDiggingCulturalRelics

open CnLaw CnLaw.Organization

/-! ## 一、第328条第1款：盗掘古文化遗址、古墓葬罪的构成要件 -/

@[legal_model] structure DiggingCulturalSiteFacts where
  /-- 实施了盗掘行为。 -/
  digs : FactStatus
  /-- 盗掘对象为具有历史、艺术、科学价值的古文化遗址、古墓葬。 -/
  objectIsProtectedCulturalSite : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art328_1Elements :
    LegalModel (DiggingCulturalSiteFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 328 "1"
       "盗掘具有历史、艺术、科学价值的古文化遗址、古墓葬的，处三年以上十年以下有期徒刑，并处罚金；情节较轻的，处三年以下有期徒刑、拘役或者管制，并处罚金；有下列情形之一的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产："
     methods := [.literal]
     conclusion := "实施盗掘行为且盗掘对象为具有历史、艺术、科学价值的古文化遗址、古墓葬的，第328条第1款盗掘古文化遗址、古墓葬罪的构成要件成立；盗掘行为或者对象要件任一不成立的不成立。"
     scopeNote := "只核第328条第1款构成要件：盗掘 ∧ 盗掘对象为具有历史、艺术、科学价值的古文化遗址、古墓葬；“盗掘”与“具有历史、艺术、科学价值的古文化遗址、古墓葬”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否实施盗掘行为，盗掘对象是否为具有历史、艺术、科学价值的古文化遗址、古墓葬。"] },
   fun f => f.digs.and f.objectIsProtectedCulturalSite⟩

theorem art328_1_elements_iff (f : DiggingCulturalSiteFacts) :
    art328_1Elements.expected f = .established ↔
      f.digs = .established ∧ f.objectIsProtectedCulturalSite = .established := by
  unfold art328_1Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art328_1_elements_negated_iff (f : DiggingCulturalSiteFacts) :
    art328_1Elements.expected f = .negated ↔
      f.digs = .negated ∨ f.objectIsProtectedCulturalSite = .negated := by
  unfold art328_1Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art328_1_elements_edges :
    art328_1Elements.expected ⟨.established, .established⟩ = .established ∧
    art328_1Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art328_1Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art328_1Elements.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art328_1Elements.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-! ## 二、第328条第1款：四项加重情形 -/

@[legal_model] structure DiggingAggravatingFacts where
  /-- 第（一）项：盗掘确定为全国重点文物保护单位和省级文物保护单位的古文化遗址、古墓葬。 -/
  protectedSiteDesignation : FactStatus
  /-- 第（二）项：盗掘古文化遗址、古墓葬集团的首要分子。 -/
  syndicateLeader : FactStatus
  /-- 第（三）项：多次盗掘古文化遗址、古墓葬。 -/
  multipleDiggings : FactStatus
  /-- 第（四）项前半：盗掘古文化遗址、古墓葬，并盗窃珍贵文物。 -/
  stealsPreciousRelics : FactStatus
  /-- 第（四）项后半：盗掘古文化遗址、古墓葬，并造成珍贵文物严重破坏。 -/
  damagesPreciousRelics : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art328_1AggravatingCircumstances :
    LegalModel (DiggingAggravatingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 328 "1"
       "有下列情形之一的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产：（一）盗掘确定为全国重点文物保护单位和省级文物保护单位的古文化遗址、古墓葬的；（二）盗掘古文化遗址、古墓葬集团的首要分子；（三）多次盗掘古文化遗址、古墓葬的；（四）盗掘古文化遗址、古墓葬，并盗窃珍贵文物或者造成珍贵文物严重破坏的。"
     methods := [.literal]
     conclusion := "具有第328条第1款第（一）至（四）项所列情形之一（其中第（四）项为“盗窃珍贵文物 ∨ 造成珍贵文物严重破坏”）的，第328条第1款加重情形成立；各项均不成立的不成立。"
     scopeNote := "只核第328条第1款第（一）至（四）项加重情形；“确定为全国重点文物保护单位和省级文物保护单位”（原文用“和”，其规范含义由有权解释核定）、“首要分子”“多次”“珍贵文物”“严重破坏”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否盗掘确定为全国重点文物保护单位和省级文物保护单位的古文化遗址、古墓葬，是否盗掘古文化遗址、古墓葬集团的首要分子，是否多次盗掘，是否盗窃珍贵文物，是否造成珍贵文物严重破坏。"] },
   fun f =>
     f.protectedSiteDesignation.or
       (f.syndicateLeader.or
         (f.multipleDiggings.or (f.stealsPreciousRelics.or f.damagesPreciousRelics)))⟩

theorem art328_1_aggravating_circumstances_iff (f : DiggingAggravatingFacts) :
    art328_1AggravatingCircumstances.expected f = .established ↔
      f.protectedSiteDesignation = .established ∨
        f.syndicateLeader = .established ∨
        f.multipleDiggings = .established ∨
        f.stealsPreciousRelics = .established ∨
        f.damagesPreciousRelics = .established := by
  unfold art328_1AggravatingCircumstances
  simp only [FactStatus.or_eq_established_iff]

theorem art328_1_aggravating_circumstances_negated_iff
    (f : DiggingAggravatingFacts) :
    art328_1AggravatingCircumstances.expected f = .negated ↔
      f.protectedSiteDesignation = .negated ∧
        f.syndicateLeader = .negated ∧
        f.multipleDiggings = .negated ∧
        f.stealsPreciousRelics = .negated ∧
        f.damagesPreciousRelics = .negated := by
  unfold art328_1AggravatingCircumstances
  simp only [FactStatus.or_eq_negated_iff]

theorem art328_1_aggravating_circumstances_edges :
    art328_1AggravatingCircumstances.expected
        ⟨.established, .negated, .negated, .negated, .negated⟩ = .established ∧
    art328_1AggravatingCircumstances.expected
        ⟨.negated, .established, .negated, .negated, .negated⟩ = .established ∧
    art328_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .established, .negated, .negated⟩ = .established ∧
    art328_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .established, .negated⟩ = .established ∧
    art328_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art328_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art328_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .undetermined, .negated⟩ = .undetermined ∧
    art328_1AggravatingCircumstances.expected
        ⟨.negated, .negated, .negated, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 三、第328条第1款：三档法定刑（基本档、情节较轻档与加重档） -/

@[legal_model] structure DiggingPenaltyFacts where
  /-- 第328条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节较轻。 -/
  minorCircumstances : FactStatus
  /-- 具有第328条第1款第（一）至（四）项加重情形之一。 -/
  aggravatingCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第328条第1款三档法定刑分量：第一分量为“三年以上十年以下有期徒刑，并处罚金”基本档，
第二分量为“情节较轻的，处三年以下有期徒刑、拘役或者管制，并处罚金”情节较轻档，
第三分量为“有下列情形之一的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产”加重档。
列举加重情形优先：具有列举情形之一者适用加重档，不再属于情节较轻。 -/
@[legal_model] def art328_1PenaltyTiers :
    LegalModel (DiggingPenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 328 "1"
       "盗掘具有历史、艺术、科学价值的古文化遗址、古墓葬的，处三年以上十年以下有期徒刑，并处罚金；情节较轻的，处三年以下有期徒刑、拘役或者管制，并处罚金；有下列情形之一的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产："
     methods := [.literal, .systematic]
     conclusion := "第328条第1款构成要件成立、情节较轻不成立且不具有四项加重情形之一的 → 基本档（三年以上十年以下有期徒刑，并处罚金）；构成要件成立、情节较轻成立且不具有四项加重情形之一的 → 情节较轻档（三年以下有期徒刑、拘役或者管制，并处罚金）；构成要件成立且具有四项加重情形之一的 → 加重档（十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产）；三档互斥。"
     scopeNote := "只核第328条第1款三档法定刑选择；法条未明文规定“情节较轻”与“有下列情形之一”并存时的适用顺序，本模型按列举加重情形优先（具有列举情形之一者适用加重档，不再属于情节较轻）；“情节较轻”与加重情形的认定、拘役、管制、无期徒刑、附加刑与宣告刑裁量不在本模型。"
     externalFacts := ["第328条第1款的构成要件是否成立，是否情节较轻，是否具有第（一）至（四）项加重情形之一。"] },
   fun f =>
     (f.elementsEstablished.and (f.minorCircumstances.not.and f.aggravatingCircumstances.not),
      f.elementsEstablished.and (f.minorCircumstances.and f.aggravatingCircumstances.not),
      f.elementsEstablished.and f.aggravatingCircumstances)⟩

theorem art328_1_penalty_tiers_iff (f : DiggingPenaltyFacts) :
    ((art328_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.minorCircumstances = .negated ∧
        f.aggravatingCircumstances = .negated) ∧
    ((art328_1PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.minorCircumstances = .established ∧
        f.aggravatingCircumstances = .negated) ∧
    ((art328_1PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.aggravatingCircumstances = .established) := by
  unfold art328_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art328_1_penalty_tiers_negated_iff (f : DiggingPenaltyFacts) :
    ((art328_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.minorCircumstances = .established ∨
        f.aggravatingCircumstances = .established) ∧
    ((art328_1PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.minorCircumstances = .negated ∨
        f.aggravatingCircumstances = .established) ∧
    ((art328_1PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.aggravatingCircumstances = .negated) := by
  unfold art328_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art328_1_penalty_tiers_exclusive (f : DiggingPenaltyFacts) :
    ¬ ((art328_1PenaltyTiers.expected f).1 = .established ∧
        (art328_1PenaltyTiers.expected f).2.1 = .established) ∧
    ¬ ((art328_1PenaltyTiers.expected f).1 = .established ∧
        (art328_1PenaltyTiers.expected f).2.2 = .established) ∧
    ¬ ((art328_1PenaltyTiers.expected f).2.1 = .established ∧
        (art328_1PenaltyTiers.expected f).2.2 = .established) := by
  cases f with
  | mk e s a => cases e <;> cases s <;> cases a <;> decide

theorem art328_1_penalty_tiers_edges :
    (art328_1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art328_1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art328_1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art328_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art328_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art328_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .negated ∧
    (art328_1PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art328_1PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .negated ∧
    (art328_1PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art328_1PenaltyTiers.expected ⟨.established, .established, .established⟩).2.1 = .negated ∧
    (art328_1PenaltyTiers.expected ⟨.established, .established, .established⟩).2.2 = .established ∧
    (art328_1PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).1 = .negated ∧
    (art328_1PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).2.1 = .negated ∧
    (art328_1PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).2.2 = .negated ∧
    (art328_1PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art328_1PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .undetermined ∧
    (art328_1PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .negated ∧
    (art328_1PenaltyTiers.expected ⟨.established, .negated, .undetermined⟩).1 = .undetermined ∧
    (art328_1PenaltyTiers.expected ⟨.established, .negated, .undetermined⟩).2.1 = .negated ∧
    (art328_1PenaltyTiers.expected ⟨.established, .negated, .undetermined⟩).2.2 = .undetermined := by
  decide

/-! ## 四、第328条第1款有期徒刑幅度：基本档 36–120 月、情节较轻档 6–36 月、加重档有期徒刑部分 120–180 月（第45条、第99条） -/

@[legal_model] structure DiggingFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art328_1BasicFixedTermBounds :
    LegalModel (DiggingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 328 "1"
       "处三年以上十年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第328条第1款基本档“三年以上十年以下”的闭区间为36至120个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第328条第1款基本档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（第45条总则幅度、第99条“以上”“以下”包括本数）；罚金不在本模型。"
     scopeNote := "只核第328条第1款基本档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art328_1_basic_fixed_term_bounds_iff (f : DiggingFixedTermFacts) :
    art328_1BasicFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art328_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art328_1_basic_fixed_term_bounds_negated_iff (f : DiggingFixedTermFacts) :
    art328_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art328_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art328_1_basic_fixed_term_bounds_edges :
    art328_1BasicFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art328_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art328_1BasicFixedTermBounds.expected ⟨120⟩ = .established ∧
    art328_1BasicFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art328_1MinorFixedTermBounds :
    LegalModel (DiggingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 328 "1"
       "情节较轻的，处三年以下有期徒刑、拘役或者管制，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第328条第1款情节较轻档“三年以下”的闭区间为6至36个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下为6至36个月且上限36个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第328条第1款情节较轻档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。"
     scopeNote := "只核第328条第1款情节较轻档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art328_1_minor_fixed_term_bounds_iff (f : DiggingFixedTermFacts) :
    art328_1MinorFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art328_1MinorFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art328_1_minor_fixed_term_bounds_negated_iff (f : DiggingFixedTermFacts) :
    art328_1MinorFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art328_1MinorFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art328_1_minor_fixed_term_bounds_edges :
    art328_1MinorFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art328_1MinorFixedTermBounds.expected ⟨6⟩ = .established ∧
    art328_1MinorFixedTermBounds.expected ⟨36⟩ = .established ∧
    art328_1MinorFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art328_1AggravatedFixedTermBounds :
    LegalModel (DiggingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 328 "1"
       "处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第328条第1款加重档“十年以上有期徒刑”的有期徒刑幅度为120至180个月，在总则幅度内；无期徒刑不在本模型。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下限120个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第328条第1款加重档“十年以上有期徒刑或者无期徒刑”的有期徒刑宣告刑月数须在 120 至 180 个月之间（第45条十五年上限、第99条“以上”包括本数）；无期徒刑、罚金或者没收财产不在本模型。"
     scopeNote := "只核第328条第1款加重档有期徒刑部分的闭区间（第45条十五年上限、第99条“以上”包括本数）；无期徒刑、罚金或者没收财产与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art328_1_aggravated_fixed_term_bounds_iff (f : DiggingFixedTermFacts) :
    art328_1AggravatedFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art328_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art328_1_aggravated_fixed_term_bounds_negated_iff
    (f : DiggingFixedTermFacts) :
    art328_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art328_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art328_1_aggravated_fixed_term_bounds_edges :
    art328_1AggravatedFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art328_1AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art328_1AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art328_1AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 五、第328条第2款：盗掘古人类化石、古脊椎动物化石的转致规则 -/

@[legal_model] structure DiggingFossilFacts where
  /-- 实施了盗掘行为。 -/
  digs : FactStatus
  /-- 对象属于国家保护的具有科学价值的古人类化石和古脊椎动物化石。 -/
  objectIsProtectedScientificFossil : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art328_2ReferralRule :
    LegalModel (DiggingFossilFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 328 "2"
       "盗掘国家保护的具有科学价值的古人类化石和古脊椎动物化石的，依照前款的规定处罚。"
     methods := [.literal, .systematic]
     conclusion := "盗掘国家保护的具有科学价值的古人类化石和古脊椎动物化石的，第328条第2款转致规则成立，依照第1款的规定处罚；盗掘行为或者对象要件任一不成立的不成立。"
     scopeNote := "只核第328条第2款的适用条件：盗掘 ∧ 对象属于国家保护的具有科学价值的古人类化石和古脊椎动物化石；“前款”指第328条第1款，其构成要件、四项加重情形与三档法定刑见本模块第1款模型，本模型不重复展开；“国家保护”“具有科学价值”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否实施盗掘行为，对象是否为国家保护的具有科学价值的古人类化石和古脊椎动物化石。"] },
   fun f => f.digs.and f.objectIsProtectedScientificFossil⟩

theorem art328_2_referral_rule_iff (f : DiggingFossilFacts) :
    art328_2ReferralRule.expected f = .established ↔
      f.digs = .established ∧ f.objectIsProtectedScientificFossil = .established := by
  unfold art328_2ReferralRule
  simp only [FactStatus.and_eq_established_iff]

theorem art328_2_referral_rule_negated_iff (f : DiggingFossilFacts) :
    art328_2ReferralRule.expected f = .negated ↔
      f.digs = .negated ∨ f.objectIsProtectedScientificFossil = .negated := by
  unfold art328_2ReferralRule
  simp only [FactStatus.and_eq_negated_iff]

theorem art328_2_referral_rule_edges :
    art328_2ReferralRule.expected ⟨.established, .established⟩ = .established ∧
    art328_2ReferralRule.expected ⟨.negated, .established⟩ = .negated ∧
    art328_2ReferralRule.expected ⟨.established, .negated⟩ = .negated ∧
    art328_2ReferralRule.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art328_2ReferralRule.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art328_1Elements.reading.source.provision.article.base,
        art328_1Elements.reading.source.provision.paragraph),
      (art328_1AggravatingCircumstances.reading.source.provision.article.base,
        art328_1AggravatingCircumstances.reading.source.provision.paragraph),
      (art328_1PenaltyTiers.reading.source.provision.article.base,
        art328_1PenaltyTiers.reading.source.provision.paragraph),
      (art328_1BasicFixedTermBounds.reading.source.provision.article.base,
        art328_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art328_1MinorFixedTermBounds.reading.source.provision.article.base,
        art328_1MinorFixedTermBounds.reading.source.provision.paragraph),
      (art328_1AggravatedFixedTermBounds.reading.source.provision.article.base,
        art328_1AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art328_2ReferralRule.reading.source.provision.article.base,
        art328_2ReferralRule.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(328, "1"), (328, "1"), (328, "1"), (328, "1"), (328, "1"), (328, "1"), (328, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art328_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art328_1MinorFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art328_1AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalDiggingCulturalRelics
