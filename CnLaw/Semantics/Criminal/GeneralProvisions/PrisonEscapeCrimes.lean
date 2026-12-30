import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百一十七条：组织越狱罪、暴动越狱罪、聚众持械劫狱罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第三百一十七条第一款：组织越狱的首要分子和积极参加的，处五年以上有期徒刑；其他参加的，
处五年以下有期徒刑或者拘役。
第二款：暴动越狱或者聚众持械劫狱的首要分子和积极参加的，处十年以上有期徒刑或者无期徒刑；
情节特别严重的，处死刑；其他参加的，处三年以上十年以下有期徒刑。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款两档有期徒刑幅度 →
第2款构成要件 → 第2款三档法定刑 → 第2款三项有期徒刑幅度」核验第317条：
第1款构成要件为“组织越狱 ∧（首要分子 ∨ 积极参加的 ∨ 其他参加的）”；
第1款两档为“首要分子和积极参加的 → 五年以上有期徒刑”与“其他参加的 → 五年以下有期徒刑或者拘役”；
第2款构成要件为“（暴动越狱 ∨ 聚众持械劫狱）∧（首要分子 ∨ 积极参加的 ∨ 其他参加的）”；
第2款三档为“首要分子和积极参加的 → 十年以上有期徒刑或者无期徒刑”
“首要分子和积极参加的且情节特别严重的 → 死刑”“其他参加的 → 三年以上十年以下有期徒刑”；
有期徒刑月数依第45条与第99条核定（五年以上 60–180、五年以下 6–60、十年以上 120–180、
三年以上十年以下 36–120）；无期徒刑、死刑与拘役不在本模型。

本模块不认定立法缺陷。“组织越狱”“暴动越狱”“聚众持械劫狱”“首要分子”“积极参加的”
“其他参加的”“情节特别严重”的认定，无期徒刑、死刑、拘役及附加刑，自首立功、数罪并罚与
宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPrisonEscape

open CnLaw CnLaw.Organization

/-! ## 一、第317条第1款：组织越狱罪的构成要件 -/

@[legal_model] structure OrganizingPrisonEscapeFacts where
  /-- 组织越狱。 -/
  organizesPrisonEscape : FactStatus
  /-- 首要分子。 -/
  isRingleader : FactStatus
  /-- 积极参加的。 -/
  isActiveParticipant : FactStatus
  /-- 其他参加的。 -/
  isOtherParticipant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art317_1Elements :
    LegalModel (OrganizingPrisonEscapeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 317 "1"
       "组织越狱的首要分子和积极参加的，处五年以上有期徒刑；其他参加的，处五年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "组织越狱，且属于首要分子、积极参加的或者其他参加的，第317条第1款组织越狱罪的构成要件成立；组织越狱行为或者参加者身份不成立的不成立。"
     scopeNote := "只核第317条第1款的构成要件：组织越狱 ∧（首要分子 ∨ 积极参加的 ∨ 其他参加的）；“组织越狱”“首要分子”“积极参加的”“其他参加的”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否组织越狱，是否首要分子，是否积极参加的，是否其他参加的。"] },
   fun f =>
     f.organizesPrisonEscape.and
       ((f.isRingleader.or f.isActiveParticipant).or f.isOtherParticipant)⟩

theorem art317_1_elements_iff (f : OrganizingPrisonEscapeFacts) :
    art317_1Elements.expected f = .established ↔
      f.organizesPrisonEscape = .established ∧
        (f.isRingleader = .established ∨ f.isActiveParticipant = .established ∨
          f.isOtherParticipant = .established) := by
  unfold art317_1Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art317_1_elements_negated_iff (f : OrganizingPrisonEscapeFacts) :
    art317_1Elements.expected f = .negated ↔
      f.organizesPrisonEscape = .negated ∨
        (f.isRingleader = .negated ∧ f.isActiveParticipant = .negated ∧
          f.isOtherParticipant = .negated) := by
  unfold art317_1Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art317_1_elements_edges :
    art317_1Elements.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art317_1Elements.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art317_1Elements.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art317_1Elements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art317_1Elements.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art317_1Elements.expected ⟨.undetermined, .established, .negated, .negated⟩ = .undetermined ∧
    art317_1Elements.expected ⟨.established, .undetermined, .negated, .negated⟩ = .undetermined ∧
    art317_1Elements.expected ⟨.established, .negated, .undetermined, .negated⟩ = .undetermined ∧
    art317_1Elements.expected ⟨.established, .established, .undetermined, .negated⟩ = .established := by
  decide

/-! ## 二、第317条第1款：两档法定刑（首要分子和积极参加的档、其他参加的档） -/

/-- 第317条第1款两档法定刑分量：第一分量为“首要分子和积极参加的，处五年以上有期徒刑”档，
第二分量为“其他参加的，处五年以下有期徒刑或者拘役”档。其他参加的按文义指首要分子和积极参加的
以外的参加者，故第二分量要求首要分子与积极参加的均为否定且其他参加的成立。 -/
@[legal_model] def art317_1PenaltyTiers :
    LegalModel (OrganizingPrisonEscapeFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 317 "1"
       "组织越狱的首要分子和积极参加的，处五年以上有期徒刑；其他参加的，处五年以下有期徒刑或者拘役。"
     methods := [.literal, .systematic]
     conclusion := "组织越狱且属于首要分子或积极参加的 → 处五年以上有期徒刑；组织越狱且属于其他参加的 → 处五年以下有期徒刑或者拘役；两档互斥。"
     scopeNote := "只核第317条第1款两档法定刑选择：首要分子和积极参加的档优先，其他参加的档要求首要分子与积极参加的均为否定；拘役不在本模型。"
     externalFacts := ["是否组织越狱，是否首要分子，是否积极参加的，是否其他参加的。"] },
   fun f =>
     (f.organizesPrisonEscape.and (f.isRingleader.or f.isActiveParticipant),
      ((f.organizesPrisonEscape.and f.isRingleader.not).and
        f.isActiveParticipant.not).and f.isOtherParticipant)⟩

theorem art317_1_penalty_tiers_iff (f : OrganizingPrisonEscapeFacts) :
    ((art317_1PenaltyTiers.expected f).1 = .established ↔
      f.organizesPrisonEscape = .established ∧
        (f.isRingleader = .established ∨ f.isActiveParticipant = .established)) ∧
    ((art317_1PenaltyTiers.expected f).2 = .established ↔
      f.organizesPrisonEscape = .established ∧ f.isRingleader = .negated ∧
        f.isActiveParticipant = .negated ∧ f.isOtherParticipant = .established) := by
  unfold art317_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]
  grind

theorem art317_1_penalty_tiers_negated_iff (f : OrganizingPrisonEscapeFacts) :
    ((art317_1PenaltyTiers.expected f).1 = .negated ↔
      f.organizesPrisonEscape = .negated ∨
        (f.isRingleader = .negated ∧ f.isActiveParticipant = .negated)) ∧
    ((art317_1PenaltyTiers.expected f).2 = .negated ↔
      f.organizesPrisonEscape = .negated ∨ f.isRingleader = .established ∨
        f.isActiveParticipant = .established ∨ f.isOtherParticipant = .negated) := by
  unfold art317_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]
  grind

theorem art317_1_penalty_tiers_exclusive (f : OrganizingPrisonEscapeFacts) :
    ¬ ((art317_1PenaltyTiers.expected f).1 = .established ∧
        (art317_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk o r a x => cases o <;> cases r <;> cases a <;> cases x <;> decide

theorem art317_1_penalty_tiers_edges :
    (art317_1PenaltyTiers.expected ⟨.established, .established, .negated, .negated⟩).1 = .established ∧
    (art317_1PenaltyTiers.expected ⟨.established, .negated, .established, .negated⟩).1 = .established ∧
    (art317_1PenaltyTiers.expected ⟨.established, .negated, .negated, .established⟩).2 = .established ∧
    (art317_1PenaltyTiers.expected ⟨.established, .established, .negated, .negated⟩).2 = .negated ∧
    (art317_1PenaltyTiers.expected ⟨.negated, .established, .established, .established⟩).1 = .negated ∧
    (art317_1PenaltyTiers.expected ⟨.negated, .established, .established, .established⟩).2 = .negated ∧
    (art317_1PenaltyTiers.expected ⟨.established, .negated, .negated, .negated⟩).1 = .negated ∧
    (art317_1PenaltyTiers.expected ⟨.established, .negated, .negated, .negated⟩).2 = .negated ∧
    (art317_1PenaltyTiers.expected ⟨.established, .undetermined, .negated, .negated⟩).1 = .undetermined ∧
    (art317_1PenaltyTiers.expected ⟨.established, .undetermined, .negated, .negated⟩).2 = .negated ∧
    (art317_1PenaltyTiers.expected ⟨.established, .negated, .negated, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第317条第1款有期徒刑幅度：首要分子和积极参加的档 60–180 月、其他参加的档 6–60 月（第45条、第99条） -/

@[legal_model] structure PrisonEscapeFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art317_1PrincipalActiveFixedTermBounds :
    LegalModel (PrisonEscapeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 317 "1"
       "组织越狱的首要分子和积极参加的，处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第317条第1款“五年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑的下限为60个月，五年整本身在幅度内。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第317条第1款首要分子和积极参加的档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（第99条“以上”包括本数、第45条有期徒刑十五年上限）。"
     scopeNote := "只核第317条第1款首要分子和积极参加的档有期徒刑的闭区间（第45条十五年上限、第99条“以上”包括本数）；减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art317_1_principal_active_fixed_term_bounds_iff (f : PrisonEscapeFixedTermFacts) :
    art317_1PrincipalActiveFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art317_1PrincipalActiveFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art317_1_principal_active_fixed_term_bounds_negated_iff
    (f : PrisonEscapeFixedTermFacts) :
    art317_1PrincipalActiveFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art317_1PrincipalActiveFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art317_1_principal_active_fixed_term_bounds_edges :
    art317_1PrincipalActiveFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art317_1PrincipalActiveFixedTermBounds.expected ⟨60⟩ = .established ∧
    art317_1PrincipalActiveFixedTermBounds.expected ⟨180⟩ = .established ∧
    art317_1PrincipalActiveFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

@[legal_model] def art317_1OtherParticipantFixedTermBounds :
    LegalModel (PrisonEscapeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 317 "1"
       "其他参加的，处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第317条第1款“五年以下有期徒刑”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第317条第1款其他参加的档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第317条第1款其他参加的档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art317_1_other_participant_fixed_term_bounds_iff (f : PrisonEscapeFixedTermFacts) :
    art317_1OtherParticipantFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art317_1OtherParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art317_1_other_participant_fixed_term_bounds_negated_iff
    (f : PrisonEscapeFixedTermFacts) :
    art317_1OtherParticipantFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art317_1OtherParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art317_1_other_participant_fixed_term_bounds_edges :
    art317_1OtherParticipantFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art317_1OtherParticipantFixedTermBounds.expected ⟨6⟩ = .established ∧
    art317_1OtherParticipantFixedTermBounds.expected ⟨60⟩ = .established ∧
    art317_1OtherParticipantFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 四、第317条第2款：暴动越狱罪、聚众持械劫狱罪的构成要件 -/

@[legal_model] structure RiotEscapeAndArmedRescueFacts where
  /-- 暴动越狱。 -/
  commitsRiotEscape : FactStatus
  /-- 聚众持械劫狱。 -/
  gathersCrowdForArmedJailbreak : FactStatus
  /-- 首要分子。 -/
  isRingleader : FactStatus
  /-- 积极参加的。 -/
  isActiveParticipant : FactStatus
  /-- 其他参加的。 -/
  isOtherParticipant : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art317_2Elements :
    LegalModel (RiotEscapeAndArmedRescueFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 317 "2"
       "暴动越狱或者聚众持械劫狱的首要分子和积极参加的，处十年以上有期徒刑或者无期徒刑；情节特别严重的，处死刑；其他参加的，处三年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "实施暴动越狱或者聚众持械劫狱，且属于首要分子、积极参加的或者其他参加的，第317条第2款暴动越狱罪、聚众持械劫狱罪的构成要件成立；行为或者参加者身份不成立的不成立。"
     scopeNote := "只核第317条第2款的构成要件：（暴动越狱 ∨ 聚众持械劫狱）∧（首要分子 ∨ 积极参加的 ∨ 其他参加的）；“暴动越狱”“聚众持械劫狱”“首要分子”“积极参加的”“其他参加的”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否暴动越狱，是否聚众持械劫狱，是否首要分子，是否积极参加的，是否其他参加的。"] },
   fun f =>
     (f.commitsRiotEscape.or f.gathersCrowdForArmedJailbreak).and
       ((f.isRingleader.or f.isActiveParticipant).or f.isOtherParticipant)⟩

theorem art317_2_elements_iff (f : RiotEscapeAndArmedRescueFacts) :
    art317_2Elements.expected f = .established ↔
      (f.commitsRiotEscape = .established ∨
        f.gathersCrowdForArmedJailbreak = .established) ∧
        (f.isRingleader = .established ∨ f.isActiveParticipant = .established ∨
          f.isOtherParticipant = .established) := by
  unfold art317_2Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art317_2_elements_negated_iff (f : RiotEscapeAndArmedRescueFacts) :
    art317_2Elements.expected f = .negated ↔
      (f.commitsRiotEscape = .negated ∧
        f.gathersCrowdForArmedJailbreak = .negated) ∨
        (f.isRingleader = .negated ∧ f.isActiveParticipant = .negated ∧
          f.isOtherParticipant = .negated) := by
  unfold art317_2Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art317_2_elements_edges :
    art317_2Elements.expected ⟨.established, .negated, .established, .negated, .negated, .negated⟩ = .established ∧
    art317_2Elements.expected ⟨.negated, .established, .negated, .established, .negated, .negated⟩ = .established ∧
    art317_2Elements.expected ⟨.negated, .established, .negated, .negated, .established, .negated⟩ = .established ∧
    art317_2Elements.expected ⟨.negated, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art317_2Elements.expected ⟨.established, .negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art317_2Elements.expected ⟨.undetermined, .negated, .established, .negated, .negated, .negated⟩ = .undetermined ∧
    art317_2Elements.expected ⟨.established, .negated, .undetermined, .negated, .negated, .negated⟩ = .undetermined ∧
    art317_2Elements.expected ⟨.established, .negated, .established, .undetermined, .negated, .negated⟩ = .established := by
  decide

/-! ## 五、第317条第2款：三档法定刑（首要分子和积极参加的档、情节特别严重档、其他参加的档） -/

/-- 第317条第2款三档法定刑分量：第一分量为“首要分子和积极参加的，处十年以上有期徒刑或者无期徒刑”档；
第二分量为“首要分子和积极参加的，情节特别严重的，处死刑”档；第三分量为“其他参加的，
处三年以上十年以下有期徒刑”档。情节特别严重的按体系位置限于前段首要分子和积极参加的，
其他参加的档要求首要分子与积极参加的均为否定。 -/
@[legal_model] def art317_2PenaltyTiers :
    LegalModel (RiotEscapeAndArmedRescueFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 317 "2"
       "暴动越狱或者聚众持械劫狱的首要分子和积极参加的，处十年以上有期徒刑或者无期徒刑；情节特别严重的，处死刑；其他参加的，处三年以上十年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "暴动越狱或者聚众持械劫狱的首要分子和积极参加的 → 处十年以上有期徒刑或者无期徒刑；其中情节特别严重的 → 处死刑；其他参加的 → 处三年以上十年以下有期徒刑；三档互斥。"
     scopeNote := "只核第317条第2款三档法定刑选择：情节特别严重的死刑档限于前段首要分子和积极参加的；其他参加的档要求首要分子与积极参加的均为否定；无期徒刑与死刑的执行、附加刑不在本模型。"
     externalFacts := ["是否暴动越狱，是否聚众持械劫狱，是否首要分子，是否积极参加的，是否其他参加的，是否情节特别严重。"] },
   fun f =>
     (((f.commitsRiotEscape.or f.gathersCrowdForArmedJailbreak).and
         (f.isRingleader.or f.isActiveParticipant)).and
        f.especiallySeriousCircumstances.not,
      ((f.commitsRiotEscape.or f.gathersCrowdForArmedJailbreak).and
         (f.isRingleader.or f.isActiveParticipant)).and
        f.especiallySeriousCircumstances,
      (((f.commitsRiotEscape.or f.gathersCrowdForArmedJailbreak).and
          f.isRingleader.not).and
         f.isActiveParticipant.not).and
        f.isOtherParticipant)⟩

theorem art317_2_penalty_tiers_iff (f : RiotEscapeAndArmedRescueFacts) :
    ((art317_2PenaltyTiers.expected f).1 = .established ↔
      (f.commitsRiotEscape = .established ∨
        f.gathersCrowdForArmedJailbreak = .established) ∧
        (f.isRingleader = .established ∨ f.isActiveParticipant = .established) ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art317_2PenaltyTiers.expected f).2.1 = .established ↔
      (f.commitsRiotEscape = .established ∨
        f.gathersCrowdForArmedJailbreak = .established) ∧
        (f.isRingleader = .established ∨ f.isActiveParticipant = .established) ∧
        f.especiallySeriousCircumstances = .established) ∧
    ((art317_2PenaltyTiers.expected f).2.2 = .established ↔
      (f.commitsRiotEscape = .established ∨
        f.gathersCrowdForArmedJailbreak = .established) ∧
        f.isRingleader = .negated ∧ f.isActiveParticipant = .negated ∧
        f.isOtherParticipant = .established) := by
  unfold art317_2PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]
  grind

theorem art317_2_penalty_tiers_negated_iff (f : RiotEscapeAndArmedRescueFacts) :
    ((art317_2PenaltyTiers.expected f).1 = .negated ↔
      (f.commitsRiotEscape = .negated ∧
        f.gathersCrowdForArmedJailbreak = .negated) ∨
        (f.isRingleader = .negated ∧ f.isActiveParticipant = .negated) ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art317_2PenaltyTiers.expected f).2.1 = .negated ↔
      (f.commitsRiotEscape = .negated ∧
        f.gathersCrowdForArmedJailbreak = .negated) ∨
        (f.isRingleader = .negated ∧ f.isActiveParticipant = .negated) ∨
        f.especiallySeriousCircumstances = .negated) ∧
    ((art317_2PenaltyTiers.expected f).2.2 = .negated ↔
      (f.commitsRiotEscape = .negated ∧
        f.gathersCrowdForArmedJailbreak = .negated) ∨
        f.isRingleader = .established ∨ f.isActiveParticipant = .established ∨
        f.isOtherParticipant = .negated) := by
  unfold art317_2PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]
  grind

theorem art317_2_penalty_tiers_exclusive (f : RiotEscapeAndArmedRescueFacts) :
    ¬ ((art317_2PenaltyTiers.expected f).1 = .established ∧
        (art317_2PenaltyTiers.expected f).2.1 = .established) ∧
    ¬ ((art317_2PenaltyTiers.expected f).1 = .established ∧
        (art317_2PenaltyTiers.expected f).2.2 = .established) ∧
    ¬ ((art317_2PenaltyTiers.expected f).2.1 = .established ∧
        (art317_2PenaltyTiers.expected f).2.2 = .established) := by
  cases f with
  | mk r a g s o e => cases r <;> cases a <;> cases g <;> cases s <;> cases o <;> cases e <;> decide

theorem art317_2_penalty_tiers_edges :
    (art317_2PenaltyTiers.expected ⟨.established, .negated, .established, .negated, .negated, .negated⟩).1 = .established ∧
    (art317_2PenaltyTiers.expected ⟨.established, .negated, .established, .negated, .negated, .negated⟩).2.1 = .negated ∧
    (art317_2PenaltyTiers.expected ⟨.established, .negated, .established, .negated, .negated, .established⟩).2.1 = .established ∧
    (art317_2PenaltyTiers.expected ⟨.established, .negated, .established, .negated, .negated, .established⟩).1 = .negated ∧
    (art317_2PenaltyTiers.expected ⟨.negated, .established, .negated, .negated, .established, .negated⟩).2.2 = .established ∧
    (art317_2PenaltyTiers.expected ⟨.negated, .established, .negated, .negated, .established, .negated⟩).1 = .negated ∧
    (art317_2PenaltyTiers.expected ⟨.negated, .established, .negated, .negated, .established, .negated⟩).2.1 = .negated ∧
    (art317_2PenaltyTiers.expected ⟨.negated, .negated, .established, .established, .established, .established⟩).1 = .negated ∧
    (art317_2PenaltyTiers.expected ⟨.negated, .negated, .established, .established, .established, .established⟩).2.1 = .negated ∧
    (art317_2PenaltyTiers.expected ⟨.negated, .negated, .established, .established, .established, .established⟩).2.2 = .negated ∧
    (art317_2PenaltyTiers.expected ⟨.established, .negated, .undetermined, .negated, .negated, .negated⟩).1 = .undetermined ∧
    (art317_2PenaltyTiers.expected ⟨.established, .negated, .undetermined, .negated, .negated, .negated⟩).2.2 = .negated := by
  decide

/-! ## 六、第317条第2款有期徒刑幅度：首要分子和积极参加的档 120–180 月、其他参加的档 36–120 月（第45条、第99条） -/

@[legal_model] def art317_2PrincipalActiveFixedTermBounds :
    LegalModel (PrisonEscapeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 317 "2"
       "暴动越狱或者聚众持械劫狱的首要分子和积极参加的，处十年以上有期徒刑或者无期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第317条第2款“十年以上有期徒刑或者无期徒刑”中的有期徒刑上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下限为120个月，十年整本身在幅度内。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第317条第2款首要分子和积极参加的档“十年以上有期徒刑或者无期徒刑”中，选择有期徒刑时宣告刑月数须在 120 至 180 个月之间（第99条“以上”包括本数、第45条有期徒刑十五年上限）；无期徒刑不在本模型。"
     scopeNote := "只核第317条第2款首要分子和积极参加的档有期徒刑的闭区间（第45条十五年上限、第99条“以上”包括本数）；“或者无期徒刑”、死刑、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art317_2_principal_active_fixed_term_bounds_iff (f : PrisonEscapeFixedTermFacts) :
    art317_2PrincipalActiveFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art317_2PrincipalActiveFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art317_2_principal_active_fixed_term_bounds_negated_iff
    (f : PrisonEscapeFixedTermFacts) :
    art317_2PrincipalActiveFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art317_2PrincipalActiveFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art317_2_principal_active_fixed_term_bounds_edges :
    art317_2PrincipalActiveFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art317_2PrincipalActiveFixedTermBounds.expected ⟨120⟩ = .established ∧
    art317_2PrincipalActiveFixedTermBounds.expected ⟨180⟩ = .established ∧
    art317_2PrincipalActiveFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

@[legal_model] def art317_2OtherParticipantFixedTermBounds :
    LegalModel (PrisonEscapeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 317 "2"
       "其他参加的，处三年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第317条第2款其他参加的档“三年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第317条第2款其他参加的档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第317条第2款其他参加的档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art317_2_other_participant_fixed_term_bounds_iff (f : PrisonEscapeFixedTermFacts) :
    art317_2OtherParticipantFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art317_2OtherParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art317_2_other_participant_fixed_term_bounds_negated_iff
    (f : PrisonEscapeFixedTermFacts) :
    art317_2OtherParticipantFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art317_2OtherParticipantFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art317_2_other_participant_fixed_term_bounds_edges :
    art317_2OtherParticipantFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art317_2OtherParticipantFixedTermBounds.expected ⟨36⟩ = .established ∧
    art317_2OtherParticipantFixedTermBounds.expected ⟨120⟩ = .established ∧
    art317_2OtherParticipantFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art317_1Elements.reading.source.provision.article.base,
        art317_1Elements.reading.source.provision.paragraph),
      (art317_1PenaltyTiers.reading.source.provision.article.base,
        art317_1PenaltyTiers.reading.source.provision.paragraph),
      (art317_1PrincipalActiveFixedTermBounds.reading.source.provision.article.base,
        art317_1PrincipalActiveFixedTermBounds.reading.source.provision.paragraph),
      (art317_1OtherParticipantFixedTermBounds.reading.source.provision.article.base,
        art317_1OtherParticipantFixedTermBounds.reading.source.provision.paragraph),
      (art317_2Elements.reading.source.provision.article.base,
        art317_2Elements.reading.source.provision.paragraph),
      (art317_2PenaltyTiers.reading.source.provision.article.base,
        art317_2PenaltyTiers.reading.source.provision.paragraph),
      (art317_2PrincipalActiveFixedTermBounds.reading.source.provision.article.base,
        art317_2PrincipalActiveFixedTermBounds.reading.source.provision.paragraph),
      (art317_2OtherParticipantFixedTermBounds.reading.source.provision.article.base,
        art317_2OtherParticipantFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(317, "1"), (317, "1"), (317, "1"), (317, "1"),
       (317, "2"), (317, "2"), (317, "2"), (317, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art317_1PrincipalActiveFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art317_1OtherParticipantFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art317_2PrincipalActiveFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art317_2OtherParticipantFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalPrisonEscape
