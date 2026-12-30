import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百零八条之一：泄露不应公开的案件信息罪等

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第三百零八条之一第一款：司法工作人员、辩护人、诉讼代理人或者其他诉讼参与人，泄露依法不公开审理的
案件中不应当公开的信息，造成信息公开传播或者其他严重后果的，处三年以下有期徒刑、拘役或者管制，
并处或者单处罚金。
第二款：有前款行为，泄露国家秘密的，依照本法第三百九十八条的规定定罪处罚。
第三款：公开披露、报道第一款规定的案件信息，情节严重的，依照第一款的规定处罚。
第四款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，
依照第一款的规定处罚。

本模块按「第1款构成要件 → 第1款有期徒刑幅度 → 第2款泄露国家秘密转致规则 →
第3款公开披露、报道案件信息构成要件 → 第4款单位犯罪规则」核验第308条之一：
第1款构成要件为“（司法工作人员 ∨ 辩护人 ∨ 诉讼代理人 ∨ 其他诉讼参与人）∧
泄露依法不公开审理的案件中不应当公开的信息 ∧（造成信息公开传播 ∨ 造成其他严重后果）”；
第1款有期徒刑为三年以下（6–36 个月，依第45条与第99条核定）；
第2款以“有前款行为 ∧ 泄露国家秘密”为转致第398条定罪处罚的适用条件；
第3款以“公开披露、报道第1款规定的案件信息 ∧ 情节严重”为构成要件，依照第1款的规定处罚；
第4款以“单位 ∧ 犯前款罪”为单位犯罪规则的触发条件。

本模块不认定立法缺陷。“依法不公开审理的案件中不应当公开的信息”的认定，“司法工作人员”“辩护人”
“诉讼代理人”“其他诉讼参与人”的范围，“信息公开传播或者其他严重后果”“国家秘密”“情节严重”
“单位”“直接负责的主管人员和其他直接责任人员”的认定，拘役、管制与罚金，第398条的犯罪构成，
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalNonPublicCaseInfoLeak

open CnLaw CnLaw.Organization

/-! ## 一、第308条之一第1款：泄露不应公开的案件信息罪的构成要件 -/

@[legal_model] structure NonPublicCaseInformationFacts where
  /-- 主体为司法工作人员。 -/
  isJudicialStaff : FactStatus
  /-- 主体为辩护人。 -/
  isDefender : FactStatus
  /-- 主体为诉讼代理人。 -/
  isLitigationAgent : FactStatus
  /-- 主体为其他诉讼参与人。 -/
  isOtherLitigationParticipant : FactStatus
  /-- 泄露依法不公开审理的案件中不应当公开的信息。 -/
  leaksNonPublicCaseInformation : FactStatus
  /-- 造成信息公开传播。 -/
  causesPublicDissemination : FactStatus
  /-- 造成其他严重后果。 -/
  causesOtherSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art308_1Elements :
    LegalModel (NonPublicCaseInformationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 308 1) "1"
       "司法工作人员、辩护人、诉讼代理人或者其他诉讼参与人，泄露依法不公开审理的案件中不应当公开的信息，造成信息公开传播或者其他严重后果的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "（司法工作人员 ∨ 辩护人 ∨ 诉讼代理人 ∨ 其他诉讼参与人）∧ 泄露依法不公开审理的案件中不应当公开的信息 ∧（造成信息公开传播 ∨ 造成其他严重后果）的，第308条之一第1款泄露不应公开的案件信息罪的构成要件成立；主体、泄露行为、严重后果任一不成立的不成立。"
     scopeNote := "只核第308条之一第1款的构成要件：（四类主体之一）∧ 泄露不应当公开的信息 ∧（信息公开传播 ∨ 其他严重后果）；“依法不公开审理”“不应当公开的信息”“其他严重后果”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于司法工作人员、辩护人、诉讼代理人或者其他诉讼参与人，是否泄露依法不公开审理的案件中不应当公开的信息，是否造成信息公开传播或者其他严重后果。"] },
   fun f =>
     ((f.isJudicialStaff.or (f.isDefender.or (f.isLitigationAgent.or f.isOtherLitigationParticipant))).and
       f.leaksNonPublicCaseInformation).and
       (f.causesPublicDissemination.or f.causesOtherSeriousConsequences)⟩

theorem art308_1_elements_iff (f : NonPublicCaseInformationFacts) :
    art308_1Elements.expected f = .established ↔
      (f.isJudicialStaff = .established ∨
        f.isDefender = .established ∨
        f.isLitigationAgent = .established ∨
        f.isOtherLitigationParticipant = .established) ∧
        f.leaksNonPublicCaseInformation = .established ∧
        (f.causesPublicDissemination = .established ∨
          f.causesOtherSeriousConsequences = .established) := by
  unfold art308_1Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art308_1_elements_negated_iff (f : NonPublicCaseInformationFacts) :
    art308_1Elements.expected f = .negated ↔
      (f.isJudicialStaff = .negated ∧
        f.isDefender = .negated ∧
        f.isLitigationAgent = .negated ∧
        f.isOtherLitigationParticipant = .negated) ∨
        f.leaksNonPublicCaseInformation = .negated ∨
        (f.causesPublicDissemination = .negated ∧
          f.causesOtherSeriousConsequences = .negated) := by
  unfold art308_1Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art308_1_elements_edges :
    art308_1Elements.expected ⟨.established, .negated, .negated, .negated, .established, .established, .negated⟩ = .established ∧
    art308_1Elements.expected ⟨.negated, .established, .negated, .negated, .established, .negated, .established⟩ = .established ∧
    art308_1Elements.expected ⟨.negated, .negated, .established, .negated, .established, .established, .negated⟩ = .established ∧
    art308_1Elements.expected ⟨.negated, .negated, .negated, .established, .established, .negated, .established⟩ = .established ∧
    art308_1Elements.expected ⟨.negated, .negated, .negated, .negated, .established, .established, .negated⟩ = .negated ∧
    art308_1Elements.expected ⟨.established, .negated, .negated, .negated, .negated, .established, .negated⟩ = .negated ∧
    art308_1Elements.expected ⟨.established, .negated, .negated, .negated, .established, .negated, .negated⟩ = .negated ∧
    art308_1Elements.expected ⟨.established, .negated, .negated, .negated, .established, .undetermined, .negated⟩ = .undetermined ∧
    art308_1Elements.expected ⟨.negated, .undetermined, .negated, .negated, .established, .established, .negated⟩ = .undetermined ∧
    art308_1Elements.expected ⟨.established, .negated, .negated, .negated, .undetermined, .negated, .negated⟩ = .negated ∧
    art308_1Elements.expected ⟨.negated, .negated, .negated, .negated, .undetermined, .established, .negated⟩ = .negated := by
  decide

/-! ## 二、第308条之一第1款有期徒刑幅度：三年以下 6–36 月（第45条、第99条） -/

@[legal_model] structure NonPublicCaseInfoFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art308_1BasicFixedTermBounds :
    LegalModel (NonPublicCaseInfoFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 308 1) "1"
       "处三年以下有期徒刑、拘役或者管制，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第308条之一第1款“三年以下有期徒刑”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第308条之一第1款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制与罚金不在本模型。"
     scopeNote := "只核第308条之一第1款有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art308_1_basic_fixed_term_bounds_iff (f : NonPublicCaseInfoFixedTermFacts) :
    art308_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art308_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art308_1_basic_fixed_term_bounds_negated_iff (f : NonPublicCaseInfoFixedTermFacts) :
    art308_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art308_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art308_1_basic_fixed_term_bounds_edges :
    art308_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art308_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art308_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art308_1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第308条之一第2款：泄露国家秘密转致第398条的规则 -/

@[legal_model] structure NonPublicCaseInfoStateSecretFacts where
  /-- 有第1款行为。 -/
  commitsParagraphOneAct : FactStatus
  /-- 泄露国家秘密。 -/
  leaksStateSecret : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art308_2StateSecretCrossReference :
    LegalModel (NonPublicCaseInfoStateSecretFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 308 1) "2"
       "有前款行为，泄露国家秘密的，依照本法第三百九十八条的规定定罪处罚。"
     methods := [.literal]
     conclusion := "有第308条之一第1款行为且泄露国家秘密的，第308条之一第2款转致规则成立，依照本法第三百九十八条的规定定罪处罚；两者之一不成立的不成立。"
     scopeNote := "只核第308条之一第2款转致规则的适用条件：有前款行为 ∧ 泄露国家秘密；第三百九十八条的犯罪构成与刑罚由该条专门模型或外部规范核定，本模型不展开。"
     externalFacts := ["是否有第308条之一第1款行为，是否泄露国家秘密。"] },
   fun f => f.commitsParagraphOneAct.and f.leaksStateSecret⟩

theorem art308_2_state_secret_cross_reference_iff (f : NonPublicCaseInfoStateSecretFacts) :
    art308_2StateSecretCrossReference.expected f = .established ↔
      f.commitsParagraphOneAct = .established ∧ f.leaksStateSecret = .established := by
  unfold art308_2StateSecretCrossReference
  simp only [FactStatus.and_eq_established_iff]

theorem art308_2_state_secret_cross_reference_negated_iff (f : NonPublicCaseInfoStateSecretFacts) :
    art308_2StateSecretCrossReference.expected f = .negated ↔
      f.commitsParagraphOneAct = .negated ∨ f.leaksStateSecret = .negated := by
  unfold art308_2StateSecretCrossReference
  simp only [FactStatus.and_eq_negated_iff]

theorem art308_2_state_secret_cross_reference_edges :
    art308_2StateSecretCrossReference.expected ⟨.established, .established⟩ = .established ∧
    art308_2StateSecretCrossReference.expected ⟨.negated, .established⟩ = .negated ∧
    art308_2StateSecretCrossReference.expected ⟨.established, .negated⟩ = .negated ∧
    art308_2StateSecretCrossReference.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art308_2StateSecretCrossReference.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-! ## 四、第308条之一第3款：公开披露、报道案件信息罪的构成要件 -/

@[legal_model] structure PublicDisclosureCaseInfoFacts where
  /-- 公开披露、报道第1款规定的案件信息。 -/
  publiclyDisclosesOrReports : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art308_3PublicDisclosureElements :
    LegalModel (PublicDisclosureCaseInfoFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 308 1) "3"
       "公开披露、报道第一款规定的案件信息，情节严重的，依照第一款的规定处罚。"
     methods := [.literal]
     conclusion := "公开披露、报道第308条之一第1款规定的案件信息且情节严重的，第308条之一第3款公开披露、报道案件信息罪的构成要件成立，依照第1款的规定处罚；两者之一不成立的不成立。"
     scopeNote := "只核第308条之一第3款的构成要件：公开披露、报道第1款规定的案件信息 ∧ 情节严重；依照第1款的规定处罚；“公开披露、报道”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否公开披露、报道第308条之一第1款规定的案件信息，是否情节严重。"] },
   fun f => f.publiclyDisclosesOrReports.and f.seriousCircumstances⟩

theorem art308_3_public_disclosure_elements_iff (f : PublicDisclosureCaseInfoFacts) :
    art308_3PublicDisclosureElements.expected f = .established ↔
      f.publiclyDisclosesOrReports = .established ∧
        f.seriousCircumstances = .established := by
  unfold art308_3PublicDisclosureElements
  simp only [FactStatus.and_eq_established_iff]

theorem art308_3_public_disclosure_elements_negated_iff (f : PublicDisclosureCaseInfoFacts) :
    art308_3PublicDisclosureElements.expected f = .negated ↔
      f.publiclyDisclosesOrReports = .negated ∨
        f.seriousCircumstances = .negated := by
  unfold art308_3PublicDisclosureElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art308_3_public_disclosure_elements_edges :
    art308_3PublicDisclosureElements.expected ⟨.established, .established⟩ = .established ∧
    art308_3PublicDisclosureElements.expected ⟨.negated, .established⟩ = .negated ∧
    art308_3PublicDisclosureElements.expected ⟨.established, .negated⟩ = .negated ∧
    art308_3PublicDisclosureElements.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art308_3PublicDisclosureElements.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-! ## 五、第308条之一第4款：单位犯罪规则 -/

@[legal_model] structure NonPublicCaseInfoUnitCrimeFacts where
  /-- 行为主体为单位。 -/
  isUnit : FactStatus
  /-- 单位犯前款罪（第308条之一第3款之罪）。 -/
  commitsParagraphThreeCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art308_4UnitCrimeRule :
    LegalModel (NonPublicCaseInfoUnitCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 308 1) "4"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第308条之一第3款罪的，第308条之一第4款单位犯罪规则成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。"
     scopeNote := "只核第308条之一第4款单位犯罪规则的触发：行为主体为单位 ∧ 单位犯前款罪；对单位判处罚金与对直接负责的主管人员和其他直接责任人员依照第1款处罚的具体适用由外部核定。"
     externalFacts := ["行为主体是否为单位，单位是否犯第308条之一第3款罪。"] },
   fun f => f.isUnit.and f.commitsParagraphThreeCrime⟩

theorem art308_4_unit_crime_rule_iff (f : NonPublicCaseInfoUnitCrimeFacts) :
    art308_4UnitCrimeRule.expected f = .established ↔
      f.isUnit = .established ∧
        f.commitsParagraphThreeCrime = .established := by
  unfold art308_4UnitCrimeRule
  simp only [FactStatus.and_eq_established_iff]

theorem art308_4_unit_crime_rule_negated_iff (f : NonPublicCaseInfoUnitCrimeFacts) :
    art308_4UnitCrimeRule.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsParagraphThreeCrime = .negated := by
  unfold art308_4UnitCrimeRule
  simp only [FactStatus.and_eq_negated_iff]

theorem art308_4_unit_crime_rule_edges :
    art308_4UnitCrimeRule.expected ⟨.established, .established⟩ = .established ∧
    art308_4UnitCrimeRule.expected ⟨.negated, .established⟩ = .negated ∧
    art308_4UnitCrimeRule.expected ⟨.established, .negated⟩ = .negated ∧
    art308_4UnitCrimeRule.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art308_4UnitCrimeRule.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art308_1Elements.reading.source.provision.article,
        art308_1Elements.reading.source.provision.paragraph),
      (art308_1BasicFixedTermBounds.reading.source.provision.article,
        art308_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art308_2StateSecretCrossReference.reading.source.provision.article,
        art308_2StateSecretCrossReference.reading.source.provision.paragraph),
      (art308_3PublicDisclosureElements.reading.source.provision.article,
        art308_3PublicDisclosureElements.reading.source.provision.paragraph),
      (art308_4UnitCrimeRule.reading.source.provision.article,
        art308_4UnitCrimeRule.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 308 1 : ArticleId), "1"), ((.inserted 308 1 : ArticleId), "1"),
       ((.inserted 308 1 : ArticleId), "2"), ((.inserted 308 1 : ArticleId), "3"),
       ((.inserted 308 1 : ArticleId), "4")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art308_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99]] := rfl

end CnLaw.Semantics.CriminalNonPublicCaseInfoLeak
