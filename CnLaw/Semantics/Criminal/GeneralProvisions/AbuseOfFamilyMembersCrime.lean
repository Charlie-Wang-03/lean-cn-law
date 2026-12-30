import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百六十条：虐待罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
虐待家庭成员，情节恶劣的，处二年以下有期徒刑、拘役或者管制。
犯前款罪，致使被害人重伤、死亡的，处二年以上七年以下有期徒刑。
第一款罪，告诉的才处理，但被害人没有能力告诉，或者因受到强制、威吓无法告诉的除外。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度 → 告诉才处理与例外」核验第260条：
构成要件为“虐待家庭成员 ∧ 情节恶劣”；
第1款基本档为二年以下有期徒刑（第45条、第99条核定 6–24 个月），
第2款加重档为二年以上七年以下有期徒刑（24–84 个月），以“犯前款罪，致使被害人重伤、死亡”为条件；
第3款“第一款罪，告诉的才处理，但被害人没有能力告诉，或者因受到强制、威吓无法告诉的除外”
以两项例外均不成立为告诉才处理的成立条件；该款仅适用于第1款之罪。

本模块不认定立法缺陷。“虐待家庭成员”“情节恶劣”“重伤”“死亡”“没有能力告诉”
“因受到强制、威吓无法告诉”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAbuseOfFamilyMembers

open CnLaw CnLaw.Organization

/-! ## 一、第260条第1款：虐待罪的构成要件 -/

@[legal_model] structure AbuseOfFamilyMembersElementFacts where
  /-- 虐待家庭成员。 -/
  abusesFamilyMember : FactStatus
  /-- 情节恶劣。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art260AbuseElements :
    LegalModel (AbuseOfFamilyMembersElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 260 "1"
       "虐待家庭成员，情节恶劣的，处二年以下有期徒刑、拘役或者管制。"
     methods := [.literal]
     conclusion := "虐待家庭成员，情节恶劣的，第260条虐待罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第260条第1款的构成要件：虐待家庭成员 ∧ 情节恶劣；“虐待家庭成员”“情节恶劣”的认定由外部事实或有权解释核定；法定刑与告诉才处理另由本模块相应模型核定。"
     externalFacts := ["是否虐待家庭成员，是否情节恶劣。"] },
   fun f => f.abusesFamilyMember.and f.seriousCircumstances⟩

theorem art260_abuse_elements_iff (f : AbuseOfFamilyMembersElementFacts) :
    art260AbuseElements.expected f = .established ↔
      f.abusesFamilyMember = .established ∧ f.seriousCircumstances = .established := by
  unfold art260AbuseElements
  simp only [FactStatus.and_eq_established_iff]

theorem art260_abuse_elements_negated_iff (f : AbuseOfFamilyMembersElementFacts) :
    art260AbuseElements.expected f = .negated ↔
      f.abusesFamilyMember = .negated ∨ f.seriousCircumstances = .negated := by
  unfold art260AbuseElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art260_abuse_elements_edges :
    art260AbuseElements.expected ⟨.established, .established⟩ = .established ∧
    art260AbuseElements.expected ⟨.negated, .established⟩ = .negated ∧
    art260AbuseElements.expected ⟨.established, .negated⟩ = .negated ∧
    art260AbuseElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第260条两档法定刑：第1款基本档与第2款加重档 -/

@[legal_model] structure AbuseOfFamilyMembersPenaltyFacts where
  /-- 第260条第1款的构成要件成立（虐待家庭成员 ∧ 情节恶劣）。 -/
  elementsEstablished : FactStatus
  /-- 致使被害人重伤。 -/
  victimSeriousInjury : FactStatus
  /-- 致使被害人死亡。 -/
  victimDeath : FactStatus
  deriving DecidableEq, Repr

/-- 第260条两档法定刑分量：第一分量为第1款“二年以下有期徒刑、拘役或者管制”基本档，
第二分量为第2款“二年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art260PenaltyTiers :
    LegalModel (AbuseOfFamilyMembersPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 260 "1"
       "虐待家庭成员，情节恶劣的，处二年以下有期徒刑、拘役或者管制。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 260 "2"
         "犯前款罪，致使被害人重伤、死亡的，处二年以上七年以下有期徒刑。",
         .relatedProvision,
         "第260条第2款以“犯前款罪，致使被害人重伤、死亡”为条件，处二年以上七年以下有期徒刑（加重档）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未致使被害人重伤、死亡的，适用第260条第1款基本档；构成要件成立且致使被害人重伤或者死亡的，适用第260条第2款加重档。"
     scopeNote := "只核第260条基本档与加重档的选择；是否致使被害人重伤、死亡的认定与宣告刑裁量由外部核定。"
     externalFacts := ["虐待罪的构成要件是否成立，是否致使被害人重伤，是否致使被害人死亡。"] },
   fun f =>
     (f.elementsEstablished.and (f.victimSeriousInjury.or f.victimDeath).not,
      f.elementsEstablished.and (f.victimSeriousInjury.or f.victimDeath))⟩

theorem art260_penalty_tiers_iff (f : AbuseOfFamilyMembersPenaltyFacts) :
    ((art260PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        (f.victimSeriousInjury = .negated ∧ f.victimDeath = .negated)) ∧
    ((art260PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        (f.victimSeriousInjury = .established ∨ f.victimDeath = .established)) := by
  unfold art260PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art260_penalty_tiers_negated_iff (f : AbuseOfFamilyMembersPenaltyFacts) :
    ((art260PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        (f.victimSeriousInjury = .established ∨ f.victimDeath = .established)) ∧
    ((art260PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        (f.victimSeriousInjury = .negated ∧ f.victimDeath = .negated)) := by
  unfold art260PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art260_penalty_tiers_exclusive (f : AbuseOfFamilyMembersPenaltyFacts) :
    ¬ ((art260PenaltyTiers.expected f).1 = .established ∧
        (art260PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e i d => cases e <;> cases i <;> cases d <;> decide

theorem art260_penalty_tiers_edges :
    (art260PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art260PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2 = .negated ∧
    (art260PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art260PenaltyTiers.expected ⟨.established, .established, .negated⟩).2 = .established ∧
    (art260PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art260PenaltyTiers.expected ⟨.established, .negated, .established⟩).2 = .established ∧
    (art260PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art260PenaltyTiers.expected ⟨.negated, .established, .established⟩).2 = .negated ∧
    (art260PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art260PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2 = .undetermined := by
  decide

/-! ## 三、第260条有期徒刑幅度：基本档 6–24 月、加重档 24–84 月（第45条、第99条） -/

@[legal_model] structure AbuseOfFamilyMembersFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art260BasicFixedTermBounds :
    LegalModel (AbuseOfFamilyMembersFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 260 "1"
       "处二年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，基本档二年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下以24个月为上界且包括24个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第260条基本档“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第260条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24))⟩

theorem art260_basic_fixed_term_bounds_iff (f : AbuseOfFamilyMembersFixedTermFacts) :
    art260BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24 := by
  unfold art260BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art260_basic_fixed_term_bounds_negated_iff (f : AbuseOfFamilyMembersFixedTermFacts) :
    art260BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 24 < f.sentencedMonths := by
  unfold art260BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art260_basic_fixed_term_bounds_edges :
    art260BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art260BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art260BasicFixedTermBounds.expected ⟨24⟩ = .established ∧
    art260BasicFixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

@[legal_model] def art260AggravatedFixedTermBounds :
    LegalModel (AbuseOfFamilyMembersFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 260 "2"
       "处二年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故二年以上七年以下为闭区间 24 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第260条加重档“二年以上七年以下有期徒刑”的宣告刑月数须在 24 至 84 个月之间（含本数）。"
     scopeNote := "只核第260条第2款加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (24 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art260_aggravated_fixed_term_bounds_iff (f : AbuseOfFamilyMembersFixedTermFacts) :
    art260AggravatedFixedTermBounds.expected f = .established ↔
      24 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art260AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art260_aggravated_fixed_term_bounds_negated_iff (f : AbuseOfFamilyMembersFixedTermFacts) :
    art260AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 24 ∨ 84 < f.sentencedMonths := by
  unfold art260AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art260_aggravated_fixed_term_bounds_edges :
    art260AggravatedFixedTermBounds.expected ⟨23⟩ = .negated ∧
    art260AggravatedFixedTermBounds.expected ⟨24⟩ = .established ∧
    art260AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art260AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第260条第3款：第一款罪告诉才处理与两项例外 -/

@[legal_model] structure AbuseOfFamilyMembersComplaintFacts where
  /-- 是否属于第260条第1款之罪（第3款“第一款罪，告诉的才处理”仅适用于第1款之罪）。 -/
  isParagraphOneOffence : FactStatus
  /-- 被害人没有能力告诉。 -/
  victimLacksCapacityToTell : FactStatus
  /-- 被害人因受到强制、威吓无法告诉。 -/
  victimCoercedOrThreatened : FactStatus
  deriving DecidableEq, Repr

/-- “告诉才处理”是否成立：属第1款之罪，且两项例外（被害人没有能力告诉；因受到强制、威吓无法告诉）均不成立时成立；
非第1款之罪（第2款之罪）时不成立；任一例外成立时不成立（按公诉程序处理）。 -/
@[legal_model] def art260ComplaintRequired :
    LegalModel (AbuseOfFamilyMembersComplaintFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 260 "3"
       "第一款罪，告诉的才处理，但被害人没有能力告诉，或者因受到强制、威吓无法告诉的除外。"
     methods := [.literal, .systematic]
     conclusion := "属第260条第1款之罪，且两项例外（被害人没有能力告诉；被害人因受到强制、威吓无法告诉）均不成立时，告诉才处理成立；非第1款之罪（第2款之罪）时不成立；任一项例外成立时不适用告诉才处理。"
     scopeNote := "只核第260条第3款第一款罪告诉才处理：以“属第1款之罪”为门控入参，并以被害人没有能力告诉、因受到强制、威吓无法告诉两项例外为排除；该款仅适用于第1款之罪，第2款之罪不适用告诉才处理；“没有能力告诉”“因受到强制、威吓无法告诉”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于第1款之罪，被害人是否没有能力告诉，被害人是否因受到强制、威吓无法告诉。"] },
   fun f =>
     f.isParagraphOneOffence.and (f.victimLacksCapacityToTell.or f.victimCoercedOrThreatened).not⟩

theorem art260_complaint_required_iff (f : AbuseOfFamilyMembersComplaintFacts) :
    art260ComplaintRequired.expected f = .established ↔
      f.isParagraphOneOffence = .established ∧
        (f.victimLacksCapacityToTell = .negated ∧ f.victimCoercedOrThreatened = .negated) := by
  unfold art260ComplaintRequired
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_negated_iff]

theorem art260_complaint_required_negated_iff (f : AbuseOfFamilyMembersComplaintFacts) :
    art260ComplaintRequired.expected f = .negated ↔
      f.isParagraphOneOffence = .negated ∨
        (f.victimLacksCapacityToTell = .established ∨
          f.victimCoercedOrThreatened = .established) := by
  unfold art260ComplaintRequired
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff]

theorem art260_complaint_required_edges :
    -- 仅切换“属第1款之罪”门控的对照：两例外均否定时，属第1款之罪成立 → 成立，非第1款之罪（否定） → 不成立
    art260ComplaintRequired.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art260ComplaintRequired.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art260ComplaintRequired.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art260ComplaintRequired.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art260ComplaintRequired.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art260ComplaintRequired.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art260ComplaintRequired.expected ⟨.undetermined, .established, .negated⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art260AbuseElements.reading.source.provision.article.base,
        art260AbuseElements.reading.source.provision.paragraph),
      (art260PenaltyTiers.reading.source.provision.article.base,
        art260PenaltyTiers.reading.source.provision.paragraph),
      (art260BasicFixedTermBounds.reading.source.provision.article.base,
        art260BasicFixedTermBounds.reading.source.provision.paragraph),
      (art260AggravatedFixedTermBounds.reading.source.provision.article.base,
        art260AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art260ComplaintRequired.reading.source.provision.article.base,
        art260ComplaintRequired.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(260, "1"), (260, "1"), (260, "1"), (260, "2"), (260, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art260BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art260AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

-- 核对第260条两档法定刑模型所援引的第2款辅助法源条号。
example :
    art260PenaltyTiers.supporting.map (fun s => s.provision.article.base) = [260] := rfl

end CnLaw.Semantics.CriminalAbuseOfFamilyMembers
